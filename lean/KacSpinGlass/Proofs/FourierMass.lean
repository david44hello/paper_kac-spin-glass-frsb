-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.Poisson
public import KacSpinGlass.Proofs.TorusPositivity

/-!
# Rapid decay of the lattice mass error

After the zero mode has been removed, every lattice frequency has norm
at least one. Dedicate `k` powers of Schwartz decay to the dilation `R`
and `2d` more to an absolutely summable function of the lattice index.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}

private noncomputable def freq (R : ℝ) (m : Fin d → ℤ) (i : Fin d) :=
  R * (2 * Real.pi * (m i : ℝ))

private noncomputable def point (R : ℝ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => R * (m i : ℝ))

private noncomputable def majorant (m : Fin d → ℤ) :=
  ∏ i, ((1 + |(m i : ℝ)|) ^ 2)⁻¹

private theorem spectrum (hK : Admissible d K rK) :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∀ (R : ℝ) (m : Fin d → ℤ),
      cosTransform K (freq R m) = (F (point R m)).re := by
  let f := fun x => (K x : ℂ)
  have hs : ContDiff ℝ ∞ f := complex_coe_smooth.comp hK.smooth
  have hc : HasCompactSupport K := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) rK) fun x hx => ?_
    by_contra hn
    apply hx
    simpa [Metric.mem_closedBall] using hK.support x hn
  have hf : HasCompactSupport f := hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hf.comp_homeomorph e.toHomeomorph).toSchwartzMap (hs.comp e.contDiff)
  refine ⟨𝓕 G, fun R m => ?_⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp e.symm.toHomeomorph.measurableEmbedding]
  let H := fun x : Fin d → ℝ => Complex.exp (↑(-(∑ i, freq R m i * x i)) * Complex.I) * f x
  have hcont : Continuous H := by
    have := hs.continuous
    unfold H
    fun_prop
  have hI : Integrable H := hcont.integrable_of_hasCompactSupport hf.mul_left
  have hre : (∫ x, H x).re = ∫ x, (H x).re := (integral_re hI).symm
  have hmul (x : Fin d → ℝ) : -2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (point R m) =
      -(∑ i, freq R m i * x i) := by
    simp only [point, PiLp.inner_apply, Real.inner_apply,
      Finset.mul_sum, ← Finset.sum_neg_distrib, freq]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hmul, smul_eq_mul]
  change cosTransform K (freq R m) = (∫ x, H x).re
  rw [hre]
  unfold cosTransform
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold H f
  dsimp only
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

private theorem tail_bound (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ m : Fin d → ℤ, m ≠ 0 →
      ‖F (point R m)‖ ≤ C / R ^ k * majorant m := by
  let n := k + 2 * d
  let C := (2 : ℝ) ^ n * ((Finset.Iic (n,0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) F)
  have hc (x) : (1 + ‖x‖) ^ n * ‖F x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n,0))
        (k := n) (n := 0) le_rfl le_rfl F x)
  refine ⟨C, (show 0 ≤ (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ n * ‖F 0‖ by
    positivity).trans (hc 0), ?_⟩
  intro R hR m hm
  have hR0 := zero_lt_one.trans_le hR
  let x := point R m
  have hcoord (i : Fin d) : R * |(m i : ℝ)| ≤ ‖x‖ := by
    simpa only [x, point, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, abs_of_pos hR0] using
      PiLp.norm_apply_le x i
  have hx : R ≤ 1 + ‖x‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : (1 : ℤ) ≤ |m i| := by
      change m i ≠ 0 at hi
      exact Int.add_one_le_of_lt (abs_pos.mpr hi)
    have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast hi'
    exact (le_mul_of_one_le_right hR0.le h1).trans
      ((hcoord i).trans (le_add_of_nonneg_left zero_le_one))
  have hp : ∏ i, (1 + |(m i : ℝ)|) ^ 2 ≤ (1 + ‖x‖) ^ (2*d) := by
    calc
      _ ≤ ∏ _i : Fin d, (1 + ‖x‖) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
        exact (le_mul_of_one_le_left (abs_nonneg _) hR).trans (hcoord i)
      _ = _ := by simp [pow_mul]
  have hh := mul_le_mul (pow_le_pow_left₀ hR0.le hx k) hp (by positivity) (by positivity)
  rw [← pow_add] at hh
  rw [majorant, Finset.prod_inv_distrib, ← div_eq_mul_inv, div_div]
  exact (le_div_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (hc x))

private theorem mass_formula (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) :
    HasSum (fun m : Fin d → ℤ => cosTransform K (freq R m)) (latticeMass K R / R ^ d) := by
  obtain ⟨hf,hc,he⟩ := TorusPositivity_scaled_props hK hR
  obtain ⟨hs,eq⟩ := lemma_2_1_poisson_summation_proof d _ hf hc he 0
  have heq : (∑' y : Fin d → ℤ, K (fun i => (y i : ℝ) / R) *
      Real.cos (∑ i, (0 : Fin d → ℝ) i * y i)) = latticeMass K R := by
    simp [latticeMass]
  rw [heq] at eq
  have h := hs.hasSum
  rw [← eq] at h
  refine (h.div_const (R ^ d)).congr_fun ?_
  intro m
  simp only [zero_add, TorusPositivity_cosTransform_scale K hR,
    mul_div_cancel_left₀ _ (pow_ne_zero d hR.ne')]
  rfl

/-- The relative error in the lattice normalization decays faster than
any prescribed inverse power of the range. -/
theorem mass_error (hK : Admissible d K rK) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → |latticeMass K R / R ^ d - 1| ≤ C / R ^ k := by
  obtain ⟨F, hF⟩ := spectrum hK
  obtain ⟨C, hC, htail⟩ := tail_bound F k
  have hw : Summable (majorant (d := d)) := weight d
  have hw0 (m : Fin d → ℤ) : 0 ≤ majorant m := by unfold majorant; positivity
  refine ⟨C * (∑' m : Fin d → ℤ, majorant m), mul_nonneg hC (tsum_nonneg hw0), ?_⟩
  intro R hR
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hz : HasSum (fun m : Fin d → ℤ => if m = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have he := (mass_formula hK hp).sub hz
  have hb (m : Fin d → ℤ) :
      |cosTransform K (freq R m) - (if m = 0 then 1 else 0)| ≤ C / R ^ k * majorant m := by
    by_cases hm : m = 0
    · subst m
      have h0 : cosTransform K (freq R 0) = 1 := by simp [cosTransform, freq, hK.integral_eq_one]
      rw [h0, ite_eq_left rfl, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hw0 _)
    · rw [ite_eq_right hm, sub_zero, hF]
      exact (Complex.abs_re_le_norm _).trans (htail R hR m hm)
  rw [← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  refine le_trans (he.summable.norm.tsum_le_tsum (fun m => ?_) (hw.mul_left (C / R ^ k))) ?_
  · exact (Real.norm_eq_abs _).trans_le (hb m)
  · rw [tsum_mul_left]
    exact le_of_eq (by ring)

end Lattice

theorem lemma_2_1_mass_proof {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → |latticeMass K R / R ^ d - 1| ≤ C / R ^ k :=
  Lattice.mass_error hK k

end KacSpinGlass
