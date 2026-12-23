-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityCont
public import KacSpinGlass.Limit.Defs

/-!
# The Gaussian field with independent noises

For vectors `w i` in the unit ball the variables `z i = Y (w i) + β √(1 - ‖w i‖²) η i`, with
independent standard Gaussian `η i`, are a centered Gaussian vector with covariance `β² corr w`,
where `corr w` is the matrix of inner products with diagonal `1`. So `cavGauss n m A (β² corr w)` is
a mean over the field and the noises (`cavGauss_corr`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ## Scalar Gaussian variables -/

section Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

theorem hasLaw_of_charFun (hX : AEMeasurable X P) {s : ℝ}
    (h : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-((s ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) :
    HasLaw X (gaussianReal 0 (Real.toNNReal (s ^ 2))) P := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr
    inferInstance
  refine ⟨hX, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hX (by fun_prop)]
  have h1 := h t
  convert h1 using 3
  · push_cast
    ring_nf
  · rw [Real.coe_toNNReal _ (sq_nonneg s)]
    push_cast
    ring

omit [IsProbabilityMeasure P] in
theorem hasLaw_exp {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) P ∧
      ∫ ω, Real.exp (t * X ω) ∂P = Real.exp (v * t ^ 2 / 2) := by
  constructor
  · have h : Integrable (fun x : ℝ => Real.exp (t * x)) (P.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    exact h.comp_aemeasurable hX.aemeasurable
  · have h := mgf_gaussianReal hX t
    rwa [mgf, zero_mul, zero_add] at h

omit [IsProbabilityMeasure P] in
theorem hasLaw_cosh {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    Integrable (fun ω => Real.cosh (t * X ω)) P ∧
      ∫ ω, Real.cosh (t * X ω) ∂P = Real.exp (v * t ^ 2 / 2) := by
  have h1 := hasLaw_exp hX t
  have h2 := hasLaw_exp hX (-t)
  simp only [neg_mul, neg_sq] at h2
  simp_rw [Real.cosh_eq]
  refine ⟨(h1.1.add h2.1).div_const 2, ?_⟩
  rw [integral_div, integral_add h1.1 h2.1, h1.2, h2.2]
  ring

omit [IsProbabilityMeasure P] in
theorem hasLaw_sinh {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    Integrable (fun ω => Real.sinh (t * X ω)) P ∧ ∫ ω, Real.sinh (t * X ω) ∂P = 0 := by
  have h1 := hasLaw_exp hX t
  have h2 := hasLaw_exp hX (-t)
  simp only [neg_mul, neg_sq] at h2
  simp_rw [Real.sinh_eq]
  refine ⟨(h1.1.sub h2.1).div_const 2, ?_⟩
  rw [integral_div, integral_sub h1.1 h2.1, h1.2, h2.2]
  ring

end Scalar

/-! ## The field at one vector -/

section Field

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- The characteristic function of the field at finitely many vectors, for any finite index. -/
theorem IsGaussField.charFun_fintype (hY : IsGaussField β γ Y) {κ : Type} [Fintype κ] (w : κ → E)
    (t : κ → ℝ) :
    ∫ g, Complex.exp (Complex.I * ((∑ i, t i * Y (w i) g : ℝ) : ℂ)) ∂γ =
      Complex.exp (-((β ^ 2 * ‖∑ i, t i • w i‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have h := hY.charFun (Fintype.card κ) (w ∘ (Fintype.equivFin κ).symm)
    (t ∘ (Fintype.equivFin κ).symm)
  simp only [Function.comp_apply] at h
  rw [(Fintype.equivFin κ).symm.sum_comp fun i => t i • w i] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [(Fintype.equivFin κ).symm.sum_comp fun i => t i * Y (w i) g]

theorem IsGaussField.measurable_field (hY : IsGaussField β γ Y) (v : E) : Measurable (Y v) :=
  hY.meas.comp measurable_prodMk_left

theorem IsGaussField.hasLaw (hY : IsGaussField β γ Y) (v : E) :
    HasLaw (Y v) (gaussianReal 0 (Real.toNNReal ((β * ‖v‖) ^ 2))) γ := by
  have := hY.prob
  refine hasLaw_of_charFun (hY.measurable_field v).aemeasurable fun t => ?_
  have h := hY.charFun_fintype (fun _ : Unit => v) fun _ => t
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 3
  ring

theorem IsGaussField.cosh (hY : IsGaussField β γ Y) (v : E) (t : ℝ) :
    Integrable (fun g => Real.cosh (t * Y v g)) γ ∧
      ∫ g, Real.cosh (t * Y v g) ∂γ = Real.exp (β ^ 2 * ‖v‖ ^ 2 * t ^ 2 / 2) := by
  have := hY.prob
  have h := hasLaw_cosh (hY.hasLaw v) t
  rwa [Real.coe_toNNReal _ (sq_nonneg _), mul_pow] at h

end Field

/-! ## The field with noises -/

section Noise

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- The matrix of inner products with diagonal `1`. -/
noncomputable def corr (w : κ → E) : κ → κ → ℝ := fun i j => if i = j then 1 else ⟪w i, w j⟫

/-- The standard deviation of the noise at a vector. -/
noncomputable def noiseSd (β : ℝ) (v : E) : ℝ := β * Real.sqrt (1 - ‖v‖ ^ 2)

/-- The field at a vector `v` with a noise `x`. -/
noncomputable def noisy (β : ℝ) (y : E → ℝ) (p : E × ℝ) : ℝ := y p.1 + noiseSd β p.1 * p.2

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem noiseSd_sq {v : E} (hv : ‖v‖ ≤ 1) : noiseSd β v ^ 2 = β ^ 2 * (1 - ‖v‖ ^ 2) := by
  have h : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
  rw [noiseSd, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h)]

omit [MeasurableSpace E] in
/-- The quadratic form of the covariance. -/
theorem corr_form {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1) (t : κ → ℝ) :
    ∑ i, ∑ j, t i * t j * (β ^ 2 * corr w i j) =
      β ^ 2 * ‖∑ i, t i • w i‖ ^ 2 + ∑ i, (t i * noiseSd β (w i)) ^ 2 := by
  have h1 : ‖∑ i, t i • w i‖ ^ 2 = ∑ i, ∑ j, t i * t j * ⟪w i, w j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 (i j : κ) : t i * t j * (β ^ 2 * corr w i j) =
      β ^ 2 * (t i * t j * ⟪w i, w j⟫) + if i = j then (t i * noiseSd β (w i)) ^ 2 else 0 := by
    unfold corr
    split_ifs with h
    · subst h
      rw [mul_pow, noiseSd_sq (hw i), real_inner_self_eq_norm_sq]
      ring
    · ring
  simp_rw [h2, Finset.sum_add_distrib, h1, Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [MeasurableSpace E] [Fintype κ] in
theorem corr_symm (w : κ → E) (i j : κ) : corr w i j = corr w j i := by
  unfold corr
  rw [real_inner_comm]
  simp only [eq_comm]

omit [MeasurableSpace E] in
theorem corr_posSemidef {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1) :
    (Matrix.of fun i j => β ^ 2 * corr w i j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext i j
    simp [corr_symm w i j]
  · rw [star_trivial, dot_mulVec]
    simp only [Matrix.of_apply]
    rw [corr_form hw]
    positivity

/-- The characteristic function of the field with noises. -/
theorem noisy_charFun (hY : IsGaussField β γ Y) {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1) (t : κ → ℝ) :
    ∫ p : Γ × (κ → ℝ), Complex.exp (Complex.I *
        ((∑ i, t i * noisy β (fun v => Y v p.1) (w i, p.2 i) : ℝ) : ℂ)) ∂(γ.prod (stdGaussian κ)) =
      Complex.exp (-(((∑ i, ∑ j, t i * t j * (β ^ 2 * corr w i j)) / 2 : ℝ) : ℂ)) := by
  have := hY.prob
  have h1 (p : Γ × (κ → ℝ)) : Complex.exp (Complex.I *
      ((∑ i, t i * noisy β (fun v => Y v p.1) (w i, p.2 i) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((∑ i, t i * Y (w i) p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((∑ i, t i * noiseSd β (w i) * p.2 i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold noisy
    ring
  simp_rw [h1]
  rw [integral_prod_mul (fun g => Complex.exp (Complex.I * ((∑ i, t i * Y (w i) g : ℝ) : ℂ)))
    (fun x : κ → ℝ => Complex.exp (Complex.I * ((∑ i, t i * noiseSd β (w i) * x i : ℝ) : ℂ))),
    hY.charFun_fintype, charFun_linear, ← Complex.exp_add, corr_form hw]
  congr 1
  push_cast
  ring

theorem measurable_noisy (hY : IsGaussField β γ Y) [BorelSpace E] {Z : Type*} [MeasurableSpace Z]
    {f : Z → E} {f₁ : Z → Γ} {f₂ : Z → ℝ} (h : Measurable f) (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) : Measurable fun z => noisy β (fun v => Y v (f₁ z)) (f z, f₂ z) := by
  unfold noisy noiseSd
  exact (hY.meas.comp (h.prodMk h₁)).add
    ((measurable_const.mul (((h.norm.pow_const 2).const_sub 1).sqrt)).mul h₂)

/-- One coordinate of the field with noises has variance `β²`. -/
theorem noisy_hasLaw [BorelSpace E] (hY : IsGaussField β γ Y) {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1)
    (i : κ) : HasLaw (fun p : Γ × (κ → ℝ) => noisy β (fun v => Y v p.1) (w i, p.2 i))
      (gaussianReal 0 (Real.toNNReal (β ^ 2))) (γ.prod (stdGaussian κ)) := by
  have := hY.prob
  refine hasLaw_of_charFun (measurable_noisy hY measurable_const measurable_fst
    ((measurable_pi_apply i).comp measurable_snd)).aemeasurable fun t => ?_
  have h := noisy_charFun hY hw (Pi.single i t)
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_ite, mul_zero] at h
  rw [h]
  congr 3
  simp [corr]
  ring

theorem noisy_cosh [BorelSpace E] (hY : IsGaussField β γ Y) {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1)
    (i : κ) (t : ℝ) :
    Integrable (fun p : Γ × (κ → ℝ) => Real.cosh (t * noisy β (fun v => Y v p.1) (w i, p.2 i)))
        (γ.prod (stdGaussian κ)) ∧
      ∫ p, Real.cosh (t * noisy β (fun v => Y v p.1) (w i, p.2 i)) ∂(γ.prod (stdGaussian κ)) =
        Real.exp (β ^ 2 * t ^ 2 / 2) := by
  have := hY.prob
  have h := hasLaw_cosh (noisy_hasLaw hY hw i) t
  rwa [Real.coe_toNNReal _ (sq_nonneg _)] at h

/-- **The Gaussian average of the cavity ratio** is a mean over the field and the noises. -/
theorem cavGauss_corr [BorelSpace E] (hY : IsGaussField β γ Y) {n m : ℕ} (A : Finset (Fin n))
    {w : Fin n ⊕ Fin m → E} (hw : ∀ i, ‖w i‖ ≤ 1) :
    cavGauss n m A (Matrix.of fun i j => β ^ 2 * corr w i j) =
      ∫ p : Γ × (Fin n ⊕ Fin m → ℝ), cavFun n m A
        (fun i => noisy β (fun v => Y v p.1) (w i, p.2 i))
        ∂(γ.prod (stdGaussian (Fin n ⊕ Fin m))) := by
  have := hY.prob
  refine (cavGauss_eq A (X := fun i (p : Γ × (Fin n ⊕ Fin m → ℝ)) =>
    noisy β (fun v => Y v p.1) (w i, p.2 i)) (fun i => ?_) (corr_posSemidef hw)
    (noisy_charFun hY hw)).symm
  exact (measurable_noisy hY measurable_const measurable_fst
    ((measurable_pi_apply i).comp measurable_snd)).aemeasurable

end Noise

end KacSpinGlass.Limit
