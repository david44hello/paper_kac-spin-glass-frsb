-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitTilt
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Integrating over the field

* `field_weight_integrable`, `field_weight_ae`: the mean over the field and the environment of
  `∫ radial (tβ) v · cosh (t Y v) G(dv)` is `exp ((tβ)² / 2)`, so all weights are integrable almost
  surely, and all powers of the normalization are integrable (`tiltZ_pow_le`).
* `aux_swap`: for one law `G`, the mean over the vectors of the Gaussian average is the mean over
  the field of `auxMean`.
* `gaussMean_tendsto`: for a random law `G`, the mean over the vectors of
  `T · cavGauss n m A (β² corr)` converges, for `m → ∞`, to the mean of `T ∏ tanh Y` under the
  cavity law.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ## Moments of the weights -/

section Weight

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ} {γ : Measure Γ}
  {Y : E → Γ → ℝ} (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) [IsProbabilityMeasure Q]

/-- The weight `radial (tβ) v · cosh (t Y v)` at the point `g` of the field. -/
noncomputable def fieldWeight (β t : ℝ) (Y : E → Γ → ℝ) (g : Γ) (v : E) : ℝ :=
  radial (t * β) v * Real.cosh (t * Y v g)

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [MeasurableSpace Γ] in
theorem fieldWeight_nonneg (t : ℝ) (g : Γ) (v : E) : 0 ≤ fieldWeight β t Y g v :=
  mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [MeasurableSpace Γ] in
theorem fieldWeight_one (g : Γ) :
    fieldWeight β 1 Y g = fun v => radial β v * Real.cosh (Y v g) := by
  funext v
  simp [fieldWeight]

theorem measurable_fieldWeight (hY : IsGaussField β γ Y) (t : ℝ) :
    Measurable fun p : Γ × E => fieldWeight β t Y p.1 p.2 := by
  have h1 := (isTiltWeight_radial (E := E) (t * β)).meas
  exact (h1.comp measurable_snd).mul (Real.measurable_cosh.comp
    ((hY.meas.comp (measurable_snd.prodMk measurable_fst)).const_mul t))

omit [BorelSpace E] in
theorem lintegral_fieldWeight (hY : IsGaussField β γ Y) (t : ℝ) (v : E) :
    ∫⁻ g, ENNReal.ofReal (fieldWeight β t Y g v) ∂γ =
      ENNReal.ofReal (Real.exp ((t * β) ^ 2 / 2)) := by
  obtain ⟨h1, h2⟩ := hY.cosh v t
  unfold fieldWeight
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
    (ae_of_all _ fun g => fieldWeight_nonneg (Y := Y) t g v), integral_const_mul, h2, radial,
    ← Real.exp_add]
  congr 2
  ring

omit [IsMarkovKernel G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_lintegral_env [IsSFiniteKernel G] {f : (Ω₀ × Γ) × E → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun q : Ω₀ × Γ => ∫⁻ v, f (q, v) ∂G q.1 :=
  hf.lintegral_kernel_prod_right' (κ := G.comap Prod.fst measurable_fst)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_env_snd {f : Γ × E → ℝ} (hf : Measurable f) :
    Measurable fun p : (Ω₀ × Γ) × E => f (p.1.2, p.2) := hf.comp (by fun_prop)

theorem measurable_weight_env (hY : IsGaussField β γ Y) (t : ℝ) :
    Measurable fun p : (Ω₀ × Γ) × E => fieldWeight β t Y p.1.2 p.2 :=
  measurable_env_snd (measurable_fieldWeight hY t)

theorem measurable_weight_lintegral (hY : IsGaussField β γ Y) (t : ℝ) :
    Measurable fun q : Ω₀ × Γ => ∫⁻ v, ENNReal.ofReal (fieldWeight β t Y q.2 v) ∂G q.1 :=
  measurable_lintegral_env G (measurable_weight_env hY t).ennreal_ofReal

theorem lintegral_fieldWeight_kernel (hY : IsGaussField β γ Y) (t : ℝ) :
    ∫⁻ q, ∫⁻ v, ENNReal.ofReal (fieldWeight β t Y q.2 v) ∂G q.1 ∂(Q.prod γ) =
      ENNReal.ofReal (Real.exp ((t * β) ^ 2 / 2)) := by
  have := hY.prob
  have hm := (measurable_fieldWeight hY t).ennreal_ofReal
  have h1 := measurable_weight_lintegral G hY t
  rw [lintegral_prod _ h1.aemeasurable]
  have h2 (ω : Ω₀) : ∫⁻ g, ∫⁻ v, ENNReal.ofReal (fieldWeight β t Y g v) ∂G ω ∂γ =
      ENNReal.ofReal (Real.exp ((t * β) ^ 2 / 2)) := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_fieldWeight hY t]
    simp
  simp_rw [h2]
  simp

/-- For almost every environment and field the weights are integrable. -/
theorem field_weight_ae (hY : IsGaussField β γ Y) (t : ℝ) :
    ∀ᵐ q ∂(Q.prod γ), Integrable (fieldWeight β t Y q.2) (G q.1) := by
  have hm := measurable_fieldWeight hY t
  have h1 := measurable_weight_lintegral G hY t
  have h2 := ae_lt_top h1 (by
    rw [lintegral_fieldWeight_kernel G Q hY t]
    exact ENNReal.ofReal_ne_top)
  filter_upwards [h2] with q hq
  refine ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => fieldWeight_nonneg t q.2 v)]

/-- The mean weight is integrable over the environment and the field. -/
theorem field_weight_integrable (hY : IsGaussField β γ Y) (t : ℝ) :
    Integrable (fun q : Ω₀ × Γ => ∫ v, fieldWeight β t Y q.2 v ∂G q.1) (Q.prod γ) := by
  have hm := measurable_fieldWeight hY t
  have h1 := measurable_weight_lintegral G hY t
  have h2 := integrable_toReal_of_lintegral_ne_top h1.aemeasurable (μ := Q.prod γ) (by
    rw [lintegral_fieldWeight_kernel G Q hY t]
    exact ENNReal.ofReal_ne_top)
  refine h2.congr (ae_of_all _ fun q => ?_)
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => fieldWeight_nonneg t q.2 v)
    (hm.comp measurable_prodMk_left).aestronglyMeasurable).symm

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem noisy_scale (t : ℝ) (y : E → ℝ) (p : E × ℝ) :
    noisy (t * β) (fun v => t * y v) p = t * noisy β y p := by
  unfold noisy noiseSd
  ring

theorem cosh_pow_le (n : ℕ) (x : ℝ) : Real.cosh x ^ n ≤ 2 * Real.cosh (n * x) := by
  have h1 : Real.cosh x ^ n ≤ Real.exp (n * |x|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs x) n
  have h2 := exp_abs_le ((n : ℝ) * x)
  rw [abs_mul, Nat.abs_cast] at h2
  rw [Real.cosh_eq (n * x)]
  linarith

omit [InnerProductSpace ℝ E] in
/-- Powers of the normalization are at most a mean weight (Jensen's inequality). -/
theorem tiltZ_pow_le {G : Measure E} [IsProbabilityMeasure G] {y : E → ℝ} (hy : Measurable y)
    (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) (n : ℕ)
    (hn : Integrable (fun v => radial (n * β) v * Real.cosh (n * y v)) G) :
    tiltZ G (radial β) y ^ n ≤ 2 * ∫ v, radial (n * β) v * Real.cosh (n * y v) ∂G := by
  obtain ⟨h1, h2⟩ := noiseLaw_cosh hy hG hi
  obtain ⟨h3, h4⟩ := noiseLaw_cosh (hy.const_mul (n : ℝ)) hG hn
  simp_rw [noisy_scale] at h3 h4
  have h5 : Integrable (fun p => Real.cosh (noisy β y p) ^ n) (noiseLaw G) := by
    refine (h3.const_mul 2).mono' ((Real.measurable_cosh.comp
      (measurable_noisy_fix hy)).pow_const n).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _)]
    exact cosh_pow_le n _
  have h6 := (convexOn_pow n).map_integral_le (μ := noiseLaw G) (continuous_pow n).continuousOn
    isClosed_Ici (ae_of_all _ fun p => (Real.cosh_pos (noisy β y p)).le) h1 h5
  rw [h2] at h6
  refine h6.trans ((integral_mono h5 (h3.const_mul 2) fun p => cosh_pow_le n _).trans_eq ?_)
  rw [integral_const_mul, h4, tiltZ]

end Weight

/-! ## Exchange of the field and the vectors, for one law -/

section Swap

variable {Γ E : Type*} [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}
  {G : Measure E} [IsProbabilityMeasure G]

/-- The triple (vectors, field, noises) in the order (field, vectors, noises). -/
theorem measurePreserving_rotate {X₁ X₂ X₃ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace X₃] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (μ₃ : Measure X₃)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    MeasurePreserving (fun z : X₁ × (X₂ × X₃) => (z.2.1, (z.1, z.2.2)))
      (μ₁.prod (μ₂.prod μ₃)) (μ₂.prod (μ₁.prod μ₃)) := by
  have h1 := (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm
  have h2 := (Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id μ₃)
  exact (measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp (h2.comp h1)

/-- One noisy value is integrable jointly in the vectors, the field and the noises. -/
theorem noisy_cosh_joint {κ : Type} [Fintype κ] [DecidableEq κ] (hY : IsGaussField β γ Y)
    (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) (i : κ) (t : ℝ) :
    Integrable (fun z : (κ → E) × (Γ × (κ → ℝ)) =>
        Real.cosh (t * noisy β (fun v => Y v z.2.1) (z.1 i, z.2.2 i)))
      ((Measure.pi fun _ => G).prod (γ.prod (stdGaussian κ))) := by
  have := hY.prob
  have : IsProbabilityMeasure (stdGaussian κ) := by unfold stdGaussian; infer_instance
  have hm : Measurable fun z : (κ → E) × (Γ × (κ → ℝ)) =>
      Real.cosh (t * noisy β (fun v => Y v z.2.1) (z.1 i, z.2.2 i)) :=
    Real.measurable_cosh.comp ((measurable_noisy hY (by fun_prop) (by fun_prop)
      (by fun_prop)).const_mul t)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_pi_ball hG] with w hw using (noisy_cosh hY hw i t).1
  · refine (integrable_const (Real.exp (β ^ 2 * t ^ 2 / 2))).congr ?_
    filter_upwards [ae_pi_ball hG] with w hw
    simp_rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact (noisy_cosh hY hw i t).2.symm

variable {n : ℕ} (A : Finset (Fin n)) {T : (Fin n → E) → ℝ} {B : ℝ}

/-- The integrand of the Gaussian average: a function of the vectors, the field and the noises. -/
noncomputable def auxFun (n m : ℕ) (A : Finset (Fin n)) (T : (Fin n → E) → ℝ) (β : ℝ)
    (Y : E → Γ → ℝ) (w : Fin n ⊕ Fin m → E) (g : Γ) (x : Fin n ⊕ Fin m → ℝ) : ℝ :=
  T (fun a => w (.inl a)) * cavFun n m A fun i => noisy β (fun v => Y v g) (w i, x i)

theorem measurable_auxFun (hY : IsGaussField β γ Y) (hT : Measurable T) (m : ℕ) {Z : Type*}
    [MeasurableSpace Z] {f₁ : Z → Fin n ⊕ Fin m → E} {f₂ : Z → Γ} {f₃ : Z → Fin n ⊕ Fin m → ℝ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable fun z => auxFun n m A T β Y (f₁ z) (f₂ z) (f₃ z) := by
  unfold auxFun
  refine (hT.comp (by fun_prop)).mul ((cavFun_measurable A).comp (Measurable.of_eval fun i => ?_))
  exact measurable_noisy hY (by fun_prop) h₂ (by fun_prop)

theorem auxFun_integrable (hY : IsGaussField β γ Y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) (hT : Measurable T)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    Integrable (fun z : (Fin n ⊕ Fin m → E) × (Γ × (Fin n ⊕ Fin m → ℝ)) =>
        auxFun n m A T β Y z.1 z.2.1 z.2.2)
      ((Measure.pi fun _ => G).prod (γ.prod (stdGaussian (Fin n ⊕ Fin m)))) := by
  have := hY.prob
  have : IsProbabilityMeasure (stdGaussian (Fin n ⊕ Fin m)) := by
    unfold stdGaussian; infer_instance
  have h0 (a : Fin n) := (noisy_cosh_joint (κ := Fin n ⊕ Fin m) hY hG (Sum.inl a)
    (n : ℝ)).const_mul 2
  have h1 : Integrable (fun z : (Fin n ⊕ Fin m → E) × (Γ × (Fin n ⊕ Fin m → ℝ)) =>
      B * (1 + ∑ a : Fin n, 2 * Real.cosh (n * noisy β (fun v => Y v z.2.1)
        (z.1 (.inl a), z.2.2 (.inl a)))))
      ((Measure.pi fun _ => G).prod (γ.prod (stdGaussian (Fin n ⊕ Fin m)))) :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun a _ => h0 a)).const_mul B
  have hm : Measurable fun z : (Fin n ⊕ Fin m → E) × (Γ × (Fin n ⊕ Fin m → ℝ)) =>
      auxFun n m A T β Y z.1 z.2.1 z.2.2 :=
    measurable_auxFun A hY hT m measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  refine Integrable.mono' h1 hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold auxFun
  rw [norm_mul]
  refine mul_le_mul (hB _) ((cavFun_abs_le A _).trans ?_) (norm_nonneg _) hB0
  have h2 := prodCosh_le (fun a : Fin n => noisy β (fun v => Y v z.2.1)
    (z.1 (.inl a), z.2.2 (.inl a))) 1
  simp only [pow_one, one_mul, Fintype.card_fin] at h2
  refine h2.trans (add_le_add le_rfl (Finset.sum_le_sum fun a _ => le_of_eq ?_))
  rw [Real.cosh_eq, neg_mul]
  ring

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace Γ] in
/-- `auxMean` as an integral over the vectors and the noises. -/
theorem auxMean_eq (m : ℕ) (T : (Fin n → E) → ℝ) (g : Γ) :
    auxMean n m A T β G (fun v => Y v g) =
      ∫ q : (Fin n ⊕ Fin m → E) × (Fin n ⊕ Fin m → ℝ), auxFun n m A T β Y q.1 g q.2
        ∂((Measure.pi fun _ => G).prod (stdGaussian (Fin n ⊕ Fin m))) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow E ℝ (Fin n ⊕ Fin m) (fun _ => G)
    fun _ => gaussianReal 0 1
  exact hmp.integral_comp' fun q : (Fin n ⊕ Fin m → E) × (Fin n ⊕ Fin m → ℝ) =>
    auxFun n m A T β Y q.1 g q.2

/-- **Exchange of the vectors and the field.** -/
theorem aux_swap (hY : IsGaussField β γ Y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) (hT : Measurable T)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    ∫ w, (∫ q : Γ × (Fin n ⊕ Fin m → ℝ), auxFun n m A T β Y w q.1 q.2
        ∂(γ.prod (stdGaussian (Fin n ⊕ Fin m)))) ∂(Measure.pi fun _ => G) =
      ∫ g, auxMean n m A T β G (fun v => Y v g) ∂γ := by
  have := hY.prob
  have : IsProbabilityMeasure (stdGaussian (Fin n ⊕ Fin m)) := by
    unfold stdGaussian; infer_instance
  have hi := auxFun_integrable A hY hG hT hB0 hB m
  have hmp := measurePreserving_rotate (Measure.pi fun _ : Fin n ⊕ Fin m => G) γ
    (stdGaussian (Fin n ⊕ Fin m))
  have hm : Measurable fun z : Γ × ((Fin n ⊕ Fin m → E) × (Fin n ⊕ Fin m → ℝ)) =>
      auxFun n m A T β Y z.2.1 z.1 z.2.2 :=
    measurable_auxFun A hY hT m (measurable_fst.comp measurable_snd) measurable_fst
      (measurable_snd.comp measurable_snd)
  have hi' := (hmp.integrable_comp hm.aestronglyMeasurable).mp hi
  have h1 := integral_map hmp.measurable.aemeasurable (μ := (Measure.pi fun _ => G).prod
    (γ.prod (stdGaussian (Fin n ⊕ Fin m)))) hm.aestronglyMeasurable
  rw [hmp.map_eq, integral_prod _ hi', integral_prod _ hi] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun g => (auxMean_eq A m T g).symm)

end Swap

end KacSpinGlass.Limit
