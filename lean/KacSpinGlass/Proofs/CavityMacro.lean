-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavityCube

/-!
# Uniform cavity covariance synchronization for super-range cubes
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open Filter Topology

variable {R : ℕ → ℝ} {W : ℕ → ℕ}

private theorem large (hR : Tendsto R atTop atTop)
    (hWR : Tendsto (fun n => (W n : ℝ) / R n) atTop atTop) :
    ∀ᶠ n in atTop, 0 < W n ∧ R n ≤ (W n : ℝ) := by
  filter_upwards [hR.eventually (eventually_gt_atTop 0), hWR.eventually
    (eventually_ge_atTop 1)] with n hR0 hw
  have hh := (one_le_div hR0).mp hw
  exact ⟨Nat.cast_pos.mp (hR0.trans_le hh), hh⟩

theorem strip_limit (hR : Tendsto R atTop atTop)
    (hWR : Tendsto (fun n => (W n : ℝ) / R n) atTop atTop) {rK : ℝ} (hr : 0 ≤ rK) (d : ℕ) :
    Tendsto (fun n => strip (W n) ⌈R n * rK⌉₊ d) atTop (𝓝 0) := by
  let u := fun n => (2 : ℝ) * ⌈R n * rK⌉₊ / W n
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hWR.inv_tendsto_atTop).const_mul (2 * (rK+1))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => show 0 ≤ u n by unfold u; positivity) ?_
    filter_upwards [hR.eventually (eventually_ge_atTop 1)] with n hn
    unfold u
    simp only [Pi.inv_apply, inv_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ R n * rK by positivity)]
  have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hu).pow d)
  rw [sub_zero, one_pow, sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [large hR hWR, hu.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  have hw : (0 : ℝ) < W n := Nat.cast_pos.mpr hn.1
  have hle : 2 * ⌈R n * rK⌉₊ ≤ W n := by
    have h' := (div_lt_one hw).mp h
    exact_mod_cast h'.le
  simp only [strip, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hw.ne', u]

/-- For `W/R → ∞` and `W = O(R^(1+c))` the estimate holds uniformly over
the cube and the position of its corner, for every sequence of tori
large enough to accommodate the cubes. -/
theorem macro_cavity {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β Cβ c : ℝ} (hβ : 1 < β)
    (hAL : ALFiniteSizeBound β (skLimit β) Cβ) (hc : c < rateExponent d / 12)
    {L W : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hWR : Tendsto (fun n => (W n : ℝ) / R n) atTop atTop)
    (hw : ∀ᶠ n in atTop, W n ≤ L n)
    {B : ℝ} (hb : ∀ᶠ n in atTop, (W n : ℝ) ≤ B * R n ^ (1+c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ o : Torus d (L n), ∀ x ∈ cube o (W n),
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (∑ y, kacProfile K (R n) (L n) (x-y) * (spin (σ 0 y) * spin (σ 1 y)) -
          overlap (cube o (W n)) (σ 0) (σ 1)) ^ 2) ≤ ε := by
  obtain ⟨R₁, h₁, hrate⟩ := theorem_1_1_b_proof hd hK
  obtain ⟨C, hC⟩ := hrate β Cβ hβ hAL
  have hr := Oscillation_rK_nonneg hK
    ((pow_pos (zero_lt_one : (0 : ℝ) < 1) d).trans_le
      (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK zero_lt_one))
  have ht := ((prop_3_2_exponent_proof hc).comp hR).const_mul
    (8 * (d : ℝ) ^ 2 * B ^ 2 * |C|)
  have hu := ht.add ((((strip_limit hR hWR hr d).const_mul 2).pow 2).const_mul 2)
  norm_num at hu
  intro ε hε
  filter_upwards [hu.eventually (gt_mem_nhds hε), hR.eventually (eventually_ge_atTop R₁),
    large hR hWR, hw, hb] with n hl hn hW hw' hb' o x hx
  have h0 := zero_lt_one.trans_le (h₁.trans hn)
  have hL : R n ≤ L n := hW.2.trans (Nat.cast_le.mpr hw')
  obtain ⟨P, hp, he, _, hE⟩ := hC (R n) hn (L n) hL
  have hz := (pow_pos h0 d).trans_le
    (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK h0)
  have hj := sec_1_1_kacProfile_coupling_proof hK h0 hz (L n)
  have hval := he.symm.trans_le (hE.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have hs := steps_of_energy h0 hj hp hval
  refine (cavity_bound hK h0 hz hW.1 hw' o x hx hs (by positivity)).trans ?_
  refine le_trans (add_le_add ?_ le_rfl) hl.le
  calc
    _ ≤ 2 * (4 * (d : ℝ) ^ 2 * (B * R n ^ (1+c)) ^ 2 *
        (|C| * R n ^ (-(rateExponent d / 6)) / R n ^ 2)) := by gcongr
    _ = _ := by ring

end KacSpinGlass.Spatial
