-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapAverages

/-!
# Synchronization of bounded single-site replica statistics

The covariance interpolation compares the full Gibbs replica law to its
image under any transposition inside the common large cube. Testing this
comparison on a site value times the difference of window averages gives
synchronization even on sub-range windows.
-/

@[expose] public section

namespace KacSpinGlass

open Filter Topology

namespace Spatial

theorem cube_inclusion {d L k n : ℕ} (x : Torus d L) (h : k ≤ n) : cube x k ⊆ cube x n := by
  intro y hy
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨fun i => Fin.castLE h (v i), Finset.mem_univ _, rfl⟩

theorem growing_cube {d : ℕ} (hd : 1 ≤ d) {L s : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto s atTop atTop) (x : ∀ n, Torus d (L n)) :
    Tendsto (fun n => ((cube (x n) (s n)).card : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun k => ?_)
  filter_upwards [hL.eventually (eventually_ge_atTop k), hs.eventually (eventually_ge_atTop k)]
    with n hn hn'
  exact (Nat.le_self_pow (by omega : d ≠ 0) k).trans ((card_cube (x n) hn).symm.trans_le
    (Finset.card_le_card (cube_inclusion (x n) hn')))

theorem long_side {L : ℕ → ℕ} {R : ℕ → ℝ} {c : ℝ} (hR : Tendsto R atTop atTop)
    (hc : 0 < c) (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1+c)) atTop atTop) :
    Tendsto L atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hR.eventually (eventually_ge_atTop (k : ℝ)),
    range_side hR hc hLR] with n hn h
  exact_mod_cast hn.trans h

end Spatial

/-- Proposition 3.4. A direct transposition argument using Proposition 3.2. -/
theorem prop_3_4_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ)
    {k : ℕ} (f : (Fin k → Bool) → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (x x' : ∀ n, Torus d (L n)) (s s' : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hs' : Tendsto s' atTop atTop)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
      (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0) := by
  have hL := Spatial.long_side hR hc hLR
  have hD := Spatial.growing_cube hd hL hs x
  have hE := Spatial.growing_cube hd hL hs' x'
  have hi := (hD.inv_tendsto_atTop.const_mul 4).add (hE.inv_tendsto_atTop.const_mul 4)
  norm_num at hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hperm := Spatial.swap_limit hd hK hβ hAL hc hca hR hLR A₀ k (ε / 4) (by positivity)
  filter_upwards [hD.eventually (eventually_gt_atTop 0), hE.eventually (eventually_gt_atTop 0),
    hi.eventually (gt_mem_nhds (half_pos hε)), hperm] with n hn hn' hfin hswap
  have hd' := Finset.card_pos.mp (Nat.cast_pos.mp hn)
  have he' := Finset.card_pos.mp (Nat.cast_pos.mp hn')
  obtain ⟨o, h₁, h₂⟩ := hdiam n
  let a := kacCoeff (kacProfile K (R n) (L n)) β
  have hu := Spatial.synchronize a f hf hd' he' (fun z hz w hw => hswap o z (h₁ hz) w (h₂ hw))
  rw [Real.dist_eq, sub_zero, kacMoment, Spatial.mass_avg]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun s _ => mul_nonneg (Spatial.mass_nn _ _) (sq_nonneg _)))]
  refine lt_of_le_of_lt hu ?_
  rw [div_eq_mul_inv (4 : ℝ), div_eq_mul_inv (4 : ℝ)]
  linarith only [hfin]

end KacSpinGlass
