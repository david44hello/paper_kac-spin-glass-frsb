-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedLimitEnv
public import KacSpinGlass.Limit.TypedLimitStep

/-!
# The typed Gaussian average as a mean over one field

For vectors in the unit ball, `typedGauss m A (b_i b_j corr_ij)` is the mean of the cavity ratio of
the noisy values `b_i (z(v_i) + √(1 - ‖v_i‖²) η_i)` of one field `z` (`tlim_gauss_corr`). For
independent vectors the mean over the vectors and the field can be taken in the other order
(`tlim_swap`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

section Field

variable {Γ E : Type*} [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : Measure Γ} {z : E → Γ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {m : ℕ} (A : Finset ι)

/-! ## The Gaussian average -/

omit [BorelSpace E] in
/-- The characteristic function of the noisy values with their own inverse temperatures. -/
theorem tlim_val_charFun {κ : Type} [Fintype κ] [DecidableEq κ] (hz : IsGaussField 1 γ z)
    {w : κ → E × E} (hw : ∀ i, ‖(w i).1‖ ≤ 1) (b : κ → ℝ) (t : κ → ℝ) :
    ∫ p : Γ × (κ → ℝ), Complex.exp (Complex.I *
        ((∑ i, t i * tlimVal (b i) (fun v => z v p.1) (w i, p.2 i) : ℝ) : ℂ))
        ∂(γ.prod (stdGaussian κ)) =
      Complex.exp (-(((∑ i, ∑ j, t i * t j * tlimScale b (corr fun i => (w i).1) i j) / 2 : ℝ) :
        ℂ)) := by
  have h := noisy_charFun hz (w := fun i => (w i).1) hw fun i => t i * b i
  have h1 (i j : κ) : t i * b i * (t j * b j) * (1 ^ 2 * corr (fun i => (w i).1) i j) =
      t i * t j * tlimScale b (corr fun i => (w i).1) i j := by
    simp only [tlimScale, Matrix.of_apply]
    ring
  simp_rw [h1] at h
  rw [← h]
  simp only [tlimVal, mul_assoc]

theorem tlim_measurable_noisyVal (hz : IsGaussField 1 γ z) (c : ℝ) {Z : Type*}
    [MeasurableSpace Z] {f₁ : Z → E × E} {f₂ : Z → Γ} {f₃ : Z → ℝ} (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable fun q => tlimVal c (fun v => z v (f₂ q)) (f₁ q, f₃ q) :=
  (measurable_noisy hz h₁.fst h₂ h₃).const_mul c

/-- **The Gaussian average of the typed cavity ratio** is a mean over the field and the noises. -/
theorem tlim_gauss_corr (hz : IsGaussField 1 γ z) {w : ι ⊕ ι × Fin m → E × E}
    (hw : ∀ i, ‖(w i).1‖ ≤ 1) :
    typedGauss m A (tlimScale (auxBeta b m) (corr fun i => (w i).1)) =
      ∫ p : Γ × (ι ⊕ ι × Fin m → ℝ), typedCavFun m A
        (fun i => tlimVal (auxBeta b m i) (fun v => z v p.1) (w i, p.2 i))
        ∂(γ.prod (stdGaussian (ι ⊕ ι × Fin m))) := by
  have := hz.prob
  have : IsProbabilityMeasure (stdGaussian (ι ⊕ ι × Fin m)) := by
    unfold stdGaussian; infer_instance
  refine (gaussLaw_integral (X := fun i (p : Γ × (ι ⊕ ι × Fin m → ℝ)) =>
    tlimVal (auxBeta b m i) (fun v => z v p.1) (w i, p.2 i)) (fun i => ?_)
    (tlim_scale_posSemidef (auxBeta b m) (corr_mem hw).1)
    (tlim_val_charFun hz hw (auxBeta b m)) (tlim_measurable_cavFun m A)).symm
  exact (tlim_measurable_noisyVal hz _ measurable_const measurable_fst
    ((measurable_pi_apply i).comp measurable_snd)).aemeasurable

/-! ## The integrand -/

variable {T : (ι → E × E) → ℝ} {B : ℝ}

/-- The integrand of the Gaussian average: a function of the vectors, the field and the noises. -/
noncomputable def tlimFun (m : ℕ) (A : Finset ι) (T : (ι → E × E) → ℝ) (b : ι → ℝ)
    (z : E → Γ → ℝ) (w : ι ⊕ ι × Fin m → E × E) (g : Γ) (s : ι ⊕ ι × Fin m → ℝ) : ℝ :=
  T (fun a => w (.inl a)) *
    typedCavFun m A fun i => tlimVal (auxBeta b m i) (fun v => z v g) (w i, s i)

theorem tlim_measurable_fun (hz : IsGaussField 1 γ z) (hT : Measurable T) (m : ℕ) {Z : Type*}
    [MeasurableSpace Z] {f₁ : Z → ι ⊕ ι × Fin m → E × E} {f₂ : Z → Γ} {f₃ : Z → ι ⊕ ι × Fin m → ℝ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable fun q => tlimFun m A T b z (f₁ q) (f₂ q) (f₃ q) := by
  unfold tlimFun
  refine (hT.comp (by fun_prop)).mul ((tlim_measurable_cavFun m A).comp
    (Measurable.of_eval fun i => ?_))
  exact tlim_measurable_noisyVal hz _ (by fun_prop) h₂ (by fun_prop)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] in
/-- The integrand is bounded by a sum of hyperbolic cosines. -/
theorem tlim_fun_le (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (w : ι ⊕ ι × Fin m → E × E) (g : Γ)
    (s : ι ⊕ ι × Fin m → ℝ) :
    |tlimFun m A T b z w g s| ≤ B * (1 + ∑ a : ι, 2 * Real.cosh (Fintype.card ι * b a *
      noisy 1 (fun v => z v g) ((w (.inl a)).1, s (.inl a)))) := by
  unfold tlimFun
  rw [abs_mul]
  refine mul_le_mul (hB _) ((tlim_cavFun_abs_le m A _).trans ?_) (abs_nonneg _) hB0
  have h2 := prodCosh_le (fun a : ι => tlimVal (b a) (fun v => z v g) (w (.inl a), s (.inl a))) 1
  simp only [pow_one, one_mul] at h2
  refine h2.trans (add_le_add le_rfl (Finset.sum_le_sum fun a _ => le_of_eq ?_))
  rw [Real.cosh_eq, tlimVal]
  ring_nf

/-! ## Exchange of the vectors and the field -/

/-- One noisy value is integrable jointly in the vectors, the field and the noises. -/
theorem tlim_cosh_joint {κ : Type} [Fintype κ] [DecidableEq κ] (hz : IsGaussField 1 γ z)
    {ν : κ → Measure (E × E)} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ∀ᵐ v ∂ν i, ‖v.1‖ ≤ 1) (i : κ) (t : ℝ) :
    Integrable (fun q : (κ → E × E) × (Γ × (κ → ℝ)) =>
        Real.cosh (t * noisy 1 (fun v => z v q.2.1) ((q.1 i).1, q.2.2 i)))
      ((Measure.pi ν).prod (γ.prod (stdGaussian κ))) := by
  have := hz.prob
  have : IsProbabilityMeasure (stdGaussian κ) := by unfold stdGaussian; infer_instance
  have hm : Measurable fun q : (κ → E × E) × (Γ × (κ → ℝ)) =>
      Real.cosh (t * noisy 1 (fun v => z v q.2.1) ((q.1 i).1, q.2.2 i)) :=
    Real.measurable_cosh.comp ((measurable_noisy hz (by fun_prop) (by fun_prop)
      (by fun_prop)).const_mul t)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [tlim_ae_pi hν] with w hw
    exact (noisy_cosh hz (w := fun i => (w i).1) hw i t).1
  · refine (integrable_const (Real.exp (1 ^ 2 * t ^ 2 / 2))).congr ?_
    filter_upwards [tlim_ae_pi hν] with w hw
    simp_rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact (noisy_cosh hz (w := fun i => (w i).1) hw i t).2.symm

theorem tlim_fun_integrable (hz : IsGaussField 1 γ z) {ν : ι ⊕ ι × Fin m → Measure (E × E)}
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ∀ᵐ v ∂ν i, ‖v.1‖ ≤ 1) (hT : Measurable T)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) :
    Integrable (fun q : (ι ⊕ ι × Fin m → E × E) × (Γ × (ι ⊕ ι × Fin m → ℝ)) =>
        tlimFun m A T b z q.1 q.2.1 q.2.2)
      ((Measure.pi ν).prod (γ.prod (stdGaussian (ι ⊕ ι × Fin m)))) := by
  have := hz.prob
  have : IsProbabilityMeasure (stdGaussian (ι ⊕ ι × Fin m)) := by
    unfold stdGaussian; infer_instance
  have hm : Measurable fun q : (ι ⊕ ι × Fin m → E × E) × (Γ × (ι ⊕ ι × Fin m → ℝ)) =>
      tlimFun m A T b z q.1 q.2.1 q.2.2 :=
    tlim_measurable_fun A hz hT m measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  have h0 (a : ι) := (tlim_cosh_joint hz hν (Sum.inl a) (Fintype.card ι * b a)).const_mul 2
  exact Integrable.mono' (((integrable_const (1 : ℝ)).add
    (integrable_finsetSum Finset.univ fun a _ => h0 a)).const_mul B) hm.aestronglyMeasurable
    (ae_of_all _ fun q => tlim_fun_le A hB0 hB q.1 q.2.1 q.2.2)

variable {μ : ι → Measure (E × E)} [∀ l, IsProbabilityMeasure (μ l)]

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace Γ] in
/-- `tlimAux` as an integral over the vectors and the noises. -/
theorem tlimAux_eq (m : ℕ) (T : (ι → E × E) → ℝ) (g : Γ) :
    tlimAux m A T b μ (fun v => z v g) =
      ∫ q : (ι ⊕ ι × Fin m → E × E) × (ι ⊕ ι × Fin m → ℝ), tlimFun m A T b z q.1 g q.2
        ∂((Measure.pi fun i => μ (tlimOwner m i)).prod (stdGaussian (ι ⊕ ι × Fin m))) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (E × E) ℝ (ι ⊕ ι × Fin m)
    (fun i => μ (tlimOwner m i)) fun _ => gaussianReal 0 1
  exact hmp.integral_comp' fun q : (ι ⊕ ι × Fin m → E × E) × (ι ⊕ ι × Fin m → ℝ) =>
    tlimFun m A T b z q.1 g q.2

/-- **Exchange of the vectors and the field.** -/
theorem tlim_swap (hz : IsGaussField 1 γ z) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1) (hT : Measurable T)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    ∫ w, (∫ q : Γ × (ι ⊕ ι × Fin m → ℝ), tlimFun m A T b z w q.1 q.2
        ∂(γ.prod (stdGaussian (ι ⊕ ι × Fin m)))) ∂(Measure.pi fun i => μ (tlimOwner m i)) =
      ∫ g, tlimAux m A T b μ (fun v => z v g) ∂γ := by
  have := hz.prob
  have : IsProbabilityMeasure (stdGaussian (ι ⊕ ι × Fin m)) := by
    unfold stdGaussian; infer_instance
  have hi := tlim_fun_integrable (b := b) A hz (fun i => hμ (tlimOwner m i)) hT hB0 hB
  have hmp := measurePreserving_rotate (Measure.pi fun i => μ (tlimOwner m i)) γ
    (stdGaussian (ι ⊕ ι × Fin m))
  have hm : Measurable fun q : Γ × ((ι ⊕ ι × Fin m → E × E) × (ι ⊕ ι × Fin m → ℝ)) =>
      tlimFun m A T b z q.2.1 q.1 q.2.2 :=
    tlim_measurable_fun A hz hT m (measurable_fst.comp measurable_snd) measurable_fst
      (measurable_snd.comp measurable_snd)
  have hi' := (hmp.integrable_comp hm.aestronglyMeasurable).mp hi
  have h1 := integral_map hmp.measurable.aemeasurable (μ := (Measure.pi fun i =>
    μ (tlimOwner m i)).prod (γ.prod (stdGaussian (ι ⊕ ι × Fin m)))) hm.aestronglyMeasurable
  rw [hmp.map_eq, integral_prod _ hi', integral_prod _ hi] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun g => (tlimAux_eq A m T g).symm)

/-- The mean over the vectors of the Gaussian average, for one environment. -/
theorem tlim_gauss_mean (hz : IsGaussField 1 γ z) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    ∫ w, T (fun a => w (.inl a)) * typedGauss m A
        (tlimScale (auxBeta b m) (corr fun i => (w i).1))
        ∂(Measure.pi fun i => μ (tlimOwner m i)) =
      ∫ g, tlimAux m A T b μ (fun v => z v g) ∂γ := by
  rw [← tlim_swap A hz hμ hT hB0 hB m]
  refine integral_congr_ae ?_
  filter_upwards [tlim_ae_pi fun i => hμ (tlimOwner m i)] with w hw
  rw [tlim_gauss_corr A hz hw, ← integral_const_mul]
  rfl

end Field

end KacSpinGlass.Limit
