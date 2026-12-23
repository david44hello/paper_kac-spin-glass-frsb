-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapCovariance
public import KacSpinGlass.Proofs.SwapRange

/-!
# Uniform smallness of an arbitrary swap inside a super-range cube
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open Filter Topology

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

private theorem first_moment {J : Λ → ℝ} {β u : ℝ} {x y : Λ} (hu : 0 < u)
    (h : gap J β x y ≤ u ^ 2) :
    (kacPairMean J β fun σ τ => |smoothOverlap J σ τ x - smoothOverlap J σ τ y|) ≤ u := by
  let F := fun σ τ => smoothOverlap J σ τ x - smoothOverlap J σ τ y
  have hh (σ τ) : 2 * u * |F σ τ| ≤ (F σ τ) ^ 2 + u ^ 2 := by
    nlinarith only [sq_nonneg (|F σ τ| - u), sq_abs (F σ τ)]
  have hb := avg_mono J β hh
  rw [avg_scale, avg_add _ _ (fun σ τ => (F σ τ) ^ 2) (fun _ _ => u ^ 2), avg_const] at hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * u)
  exact hb.trans ((add_le_add_left h _).trans_eq (by ring))

noncomputable def swapConst (k : ℕ) (β : ℝ) : ℝ :=
  responseConst k (4 * β ^ 2) * (β ^ 2 * 3)

private theorem swap_test {J : Λ → ℝ} (hj : IsCouplingProfile J) {β u : ℝ} (x y : Λ)
    (hu : 0 < u) (hm : ∀ z, J z ≤ u) (hg : gap J β x y ≤ u ^ 2)
    {k : ℕ} (f : Tuple Λ k → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |expectation (kacCoeff J β) (fun s => f (fun i => swapSpin x y (s i))) -
      expectation (kacCoeff J β) f| ≤ swapConst k β * u := by
  rw [← swapped_expect]
  refine (comparison _ _ (by positivity : 0 ≤ 4 * β ^ 2)
    (swap_uniform hj β x y) (swap_diag hj β x y) f hf).trans ?_
  unfold swapConst
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold responseConst; positivity)
  refine (avg_mono J β (fun σ τ => swap_est hj β x y σ τ hm)).trans ?_
  rw [avg_scale, avg_add, avg_const]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (first_moment hu hg) _)
    (sq_nonneg β)).trans_eq (by ring)

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK β c Cβ : ℝ}
  {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ}

omit [∀ n, NeZero (L n)] in
theorem range_side (hR : Tendsto R atTop atTop) (hc : 0 < c)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1+c)) atTop atTop) :
    ∀ᶠ n in atTop, R n ≤ L n := by
  filter_upwards [hR.eventually (eventually_ge_atTop 1),
    hLR.eventually (eventually_ge_atTop 1)] with n hn hh
  have hp := zero_lt_one.trans_le hn
  refine le_trans ?_ ((one_le_div (by positivity : 0 < R n ^ (1+c))).mp hh)
  exact (Real.rpow_one (R n)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith))

theorem gap_limit (hd : 1 ≤ d) (hK : Admissible d K rK) (hβ : 1 < β)
    (hAL : ALFiniteSizeBound β (skLimit β) Cβ) (hc : 0 < c) (hca : c < rateExponent d / 12)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1+c)) atTop atTop) (A₀ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ o : Torus d (L n),
      ∀ x ∈ cube o ⌊A₀ * R n ^ (1 + c)⌋₊, ∀ y ∈ cube o ⌊A₀ * R n ^ (1 + c)⌋₊,
      gap (kacProfile K (R n) (L n)) β x y ≤ ε := by
  obtain ⟨R₁, h₁, hrate⟩ := theorem_1_1_b_proof hd hK
  obtain ⟨C, hC⟩ := hrate β Cβ hβ hAL
  have ht := ((prop_3_2_exponent_proof hca).comp hR).const_mul
    (4 * (d : ℝ) ^ 2 * |A₀| ^ 2 * |C|)
  norm_num at ht
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε), hR.eventually (eventually_ge_atTop R₁),
    range_side hR hc hLR] with n hl hn hL o x hx y hy
  have h0 := zero_lt_one.trans_le (h₁.trans hn)
  obtain ⟨P, hp, he, _, hE⟩ := hC (R n) hn (L n) hL
  have hz := (pow_pos h0 d).trans_le
    (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK h0)
  have hj := sec_1_1_kacProfile_coupling_proof hK h0 hz (L n)
  have hval := he.symm.trans_le (hE.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have hs := steps_of_energy h0 hj hp hval
  have hb : (⌊A₀ * R n ^ (1+c)⌋₊ : ℝ) ≤ |A₀| * R n ^ (1+c) :=
    le_trans (Nat.cast_le.mpr (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (le_abs_self A₀) (by positivity : 0 ≤ R n ^ (1+c)))))
      (Nat.floor_le (by positivity))
  refine (cube_gap hs (by positivity) hx hy).trans (le_trans ?_ hl.le)
  calc
    _ ≤ 4 * (d : ℝ) ^ 2 * (|A₀| * R n ^ (1+c)) ^ 2 *
        (|C| * R n ^ (-(rateExponent d / 6)) / R n ^ 2) := by gcongr
    _ = _ := by rw [mul_pow |A₀|, sq_abs]; ring

/-- Any bounded replica statistic is asymptotically unchanged under one
transposition in the cube. No assumption on the separation of the two
sites is needed. -/
theorem swap_limit (hd : 1 ≤ d) (hK : Admissible d K rK) (hβ : 1 < β)
    (hAL : ALFiniteSizeBound β (skLimit β) Cβ) (hc : 0 < c) (hca : c < rateExponent d / 12)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1+c)) atTop atTop) (A₀ : ℝ) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ o : Torus d (L n),
      ∀ x ∈ cube o ⌊A₀ * R n ^ (1+c)⌋₊, ∀ y ∈ cube o ⌊A₀ * R n ^ (1+c)⌋₊,
      ∀ f : Tuple (Torus d (L n)) k → ℝ, (∀ s, |f s| ≤ 1) →
      let a := kacCoeff (kacProfile K (R n) (L n)) β
      |expectation a (fun s => f (fun i => swapSpin x y (s i))) - expectation a f| ≤ ε := by
  intro ε hε
  have hn : 0 ≤ swapConst k β := by unfold swapConst responseConst; positivity
  let u := ε / (swapConst k β + 1)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
    range_decay hd hK hR (range_side hR hc hLR) u hu,
    gap_limit hd hK hβ hAL hc hca hR hLR A₀ (u ^ 2)
        (by positivity)] with n h0 hm hg o x hx y hy f hf
  have hz := (pow_pos h0 d).trans_le
    (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK h0)
  have hj := sec_1_1_kacProfile_coupling_proof hK h0 hz (L n)
  refine (swap_test hj x y hu hm (hg o x hx y hy) f hf).trans ?_
  exact (mul_le_mul_of_nonneg_right (show swapConst k β ≤ swapConst k β + 1 by linarith)
    hu.le).trans_eq (mul_div_cancel₀ ε (by positivity : swapConst k β + 1 ≠ 0))

end KacSpinGlass.Spatial
