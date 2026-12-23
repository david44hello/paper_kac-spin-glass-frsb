-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitGram

/-!
# Many auxiliary replicas, for a test function that depends on the environment

The statements of `CavityLimitGram.lean` for a test `T ω v` of the environment `ω` and of the
displayed vectors `v`, and for a random law that lives on the unit ball almost surely.

* `jstep_mean_tendsto`: for `m → ∞` the mean over `n + m` vectors of
  `T ω · cavGauss n m A (β² corr)` converges to the mean of
  `T ω ∏_{a ∈ A} tanh Y(v_a)` under the cavity law.
* `jstep_gram_tendsto`: the same for the test functions of the overlap array of the vectors, with a
  further bounded factor `H ω v`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

section Mean

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ} {γ : Measure Γ}
  {Y : E → Γ → ℝ} (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) [IsProbabilityMeasure Q]
  {n : ℕ} (A : Finset (Fin n)) {T : Ω₀ → (Fin n → E) → ℝ} {B : ℝ}

theorem jstep_measurable_auxFun (hY : IsGaussField β γ Y)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (m : ℕ) {Z : Type*}
    [MeasurableSpace Z] {f₀ : Z → Ω₀} {f₁ : Z → Fin n ⊕ Fin m → E} {f₂ : Z → Γ}
    {f₃ : Z → Fin n ⊕ Fin m → ℝ} (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) :
    Measurable fun z => auxFun n m A (T (f₀ z)) β Y (f₁ z) (f₂ z) (f₃ z) := by
  have h4 : Measurable fun z => (f₀ z, fun a : Fin n => f₁ z (.inl a)) :=
    h₀.prodMk (by fun_prop)
  unfold auxFun
  refine (hT.comp h4).mul ((cavFun_measurable A).comp (Measurable.of_eval fun i => ?_))
  exact measurable_noisy hY (by fun_prop) h₂ (by fun_prop)

theorem jstep_measurable_auxMean (hY : IsGaussField β γ Y)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (m : ℕ) :
    StronglyMeasurable fun q : Ω₀ × Γ =>
      auxMean n m A (T q.1) β (G q.1) fun v => Y v q.2 := by
  let F : Ω₀ → (Fin n ⊕ Fin m → E × ℝ) → Γ → ℝ := fun ω p g =>
    auxFun n m A (T ω) β Y (fun i => (p i).1) g fun i => (p i).2
  have hF : Measurable fun z : (Ω₀ × Γ) × (ℕ → E × ℝ) =>
      F z.1.1 (fun i => z.2 (idx n m i)) z.1.2 :=
    jstep_measurable_auxFun A hY hT m (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 := hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := (iidKernel (pairKer G)).comap Prod.fst measurable_fst)
  have h3 : (fun q : Ω₀ × Γ => auxMean n m A (T q.1) β (G q.1) fun v => Y v q.2) = fun q =>
      ∫ v : ℕ → E × ℝ, F q.1 (fun i => v (idx n m i)) q.2 ∂(iidKernel (pairKer G) q.1) := by
    refine funext fun q => ?_
    have hF' : Measurable fun p : Fin n ⊕ Fin m → E × ℝ => F q.1 p q.2 :=
      jstep_measurable_auxFun A hY hT m measurable_const (by fun_prop) measurable_const
        (by fun_prop)
    have h2 := iid_integral_inj (noiseLaw (G q.1)) (idx_injective n m) hF'.aestronglyMeasurable
    rw [← pairKer_apply] at h2
    rw [auxMean, ← pairKer_apply]
    exact h2.symm
  rw [h3]
  exact h1

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsMarkovKernel G] [IsProbabilityMeasure Q] in
/-- The vectors are in the unit ball for almost every environment and field. -/
theorem jstep_ball_prod (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) :
    ∀ᵐ q ∂(Q.prod γ), ∀ᵐ v ∂G q.1, ‖v‖ ≤ 1 :=
  Measure.quasiMeasurePreserving_fst.ae hG

/-- The bound of `auxMean` for almost every environment and field. -/
theorem jstep_auxMean_ae_le (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hB0 : 0 ≤ B) (hB : ∀ ω v, |T ω v| ≤ B) :
    ∀ᵐ q ∂(Q.prod γ), ∀ m, ‖auxMean n m A (T q.1) β (G q.1) fun v => Y v q.2‖ ≤
      B * (2 * ∫ v, fieldWeight β n Y q.2 v ∂G q.1) := by
  filter_upwards [field_weight_ae G Q hY 1, field_weight_ae G Q hY n,
    jstep_ball_prod (γ := γ) G Q hG] with q h1 h2 hq m
  have h1' : Integrable (fun v => radial β v * Real.cosh (Y v q.2)) (G q.1) := by
    rwa [fieldWeight_one] at h1
  have hy : Measurable fun v => Y v q.2 := hY.meas.comp measurable_prodMk_right
  exact (auxMean_abs_le A hy hq h1' hB0 (hB q.1) m).trans
    (mul_le_mul_of_nonneg_left (tiltZ_pow_le hy hq h1' n h2) hB0)

theorem jstep_auxMean_integrable (hY : IsGaussField β γ Y)
    (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (hB0 : 0 ≤ B)
    (hB : ∀ ω v, |T ω v| ≤ B) (m : ℕ) :
    Integrable (fun q : Ω₀ × Γ => auxMean n m A (T q.1) β (G q.1) fun v => Y v q.2)
      (Q.prod γ) :=
  Integrable.mono' (((field_weight_integrable G Q hY n).const_mul 2).const_mul B)
    (jstep_measurable_auxMean G A hY hT m).aestronglyMeasurable
    ((jstep_auxMean_ae_le G Q A hY hG hB0 hB).mono fun _ h => h m)

/-- The mean of the Gaussian average over the vectors is the mean of `auxMean` over the environment
and the field. -/
theorem jstep_mean_eq (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (hB0 : 0 ≤ B)
    (hB : ∀ ω v, |T ω v| ≤ B) (m : ℕ) :
    ∫ ω, ∫ w, T ω (fun a => w (.inl a)) *
        cavGauss n m A (Matrix.of fun i j => β ^ 2 * corr w i j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin m => G ω) ∂Q =
      ∫ q, auxMean n m A (T q.1) β (G q.1) (fun v => Y v q.2) ∂(Q.prod γ) := by
  have := hY.prob
  rw [integral_prod _ (jstep_auxMean_integrable G Q A hY hG hT hB0 hB m)]
  refine integral_congr_ae ?_
  filter_upwards [hG] with ω hω
  rw [← aux_swap (T := T ω) A hY hω (hT.comp measurable_prodMk_left) hB0 (hB ω) m]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_ball hω] with w hw
  rw [cavGauss_corr hY A hw, ← integral_const_mul]
  rfl

omit [BorelSpace E] in
theorem jstep_measurable_tanh (hY : IsGaussField β γ Y) {Z : Type*} [MeasurableSpace Z]
    {f₁ : Z → E} {f₂ : Z → Γ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun z => Real.tanh (Y (f₁ z) (f₂ z)) :=
  continuous_tanh_real.measurable.comp (hY.meas.comp (h₁.prodMk h₂))

/-- The mean of `T ∏ tanh Y` under the cavity law, as an iterated integral. -/
theorem jstep_cavityLaw_integral (hY : IsGaussField β γ Y)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (hB : ∀ ω v, |T ω v| ≤ B) :
    ∫ p, T p.1.1 (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas =
      ∫ q, ∫ v, T q.1 v * ∏ a ∈ A, Real.tanh (Y (v a) q.2)
        ∂(Measure.pi fun _ => tiltMeasure (G q.1) (radial β) fun v => Y v q.2) ∂(Q.prod γ) := by
  have := hY.prob
  have hk := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY.meas
  have hT' : Measurable fun p : (Ω₀ × Γ) × (Fin n → E) => T p.1.1 p.2 :=
    hT.comp (g := fun p : Ω₀ × (Fin n → E) => T p.1 p.2)
      (f := fun p : (Ω₀ × Γ) × (Fin n → E) => (p.1.1, p.2)) (by fun_prop)
  have hf : Measurable fun p : (Ω₀ × Γ) × (Fin n → E) =>
      T p.1.1 p.2 * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2) :=
    hT'.mul (Finset.measurable_fun_prod _ fun a _ =>
      jstep_measurable_tanh hY (by fun_prop) (by fun_prop))
  have hf' : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) =>
      T p.1.1 (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2) :=
    hf.comp (g := fun p : (Ω₀ × Γ) × (Fin n → E) =>
        T p.1.1 p.2 * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2))
      (f := fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun a : Fin n => p.2 a)) (by fun_prop)
  refine sampleLaw_integral_inj (P := Q.prod γ)
    (κ := tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
    (e := fun a : Fin n => (a : ℕ)) Fin.val_injective
    (f := fun q v => T q.1 v * ∏ a ∈ A, Real.tanh (Y (v a) q.2)) hf
    (Integrable.of_bound hf'.aestronglyMeasurable B (ae_of_all _ fun p => ?_))
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hB _ _)
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => (Real.abs_tanh_lt_one _).le

/-- **Many auxiliary replicas under a random law**, for a test that depends on the environment. -/
theorem jstep_mean_tendsto (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable fun p : Ω₀ × (Fin n → E) => T p.1 p.2) (hB0 : 0 ≤ B)
    (hB : ∀ ω v, |T ω v| ≤ B) :
    Tendsto (fun m => ∫ ω, ∫ w, T ω (fun a => w (.inl a)) *
        cavGauss n m A (Matrix.of fun i j => β ^ 2 * corr w i j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin m => G ω) ∂Q) atTop
      (𝓝 (∫ p, T p.1.1 (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas)) := by
  simp_rw [jstep_mean_eq G Q A hY hG hT hB0 hB]
  rw [jstep_cavityLaw_integral G Q A hY hT hB]
  refine tendsto_integral_of_dominated_convergence
    (fun q => B * (2 * ∫ v, fieldWeight β n Y q.2 v ∂G q.1))
    (fun m => (jstep_measurable_auxMean G A hY hT m).aestronglyMeasurable)
    (((field_weight_integrable G Q hY n).const_mul 2).const_mul B)
    (fun m => (jstep_auxMean_ae_le G Q A hY hG hB0 hB).mono fun _ h => h m) ?_
  filter_upwards [field_weight_ae G Q hY 1, jstep_ball_prod (γ := γ) G Q hG] with q h1 hq
  have h1' : Integrable (fun v => radial β v * Real.cosh (Y v q.2)) (G q.1) := by
    rwa [fieldWeight_one] at h1
  exact auxMean_tendsto A (hY.meas.comp measurable_prodMk_right) hq h1'
    (hT.comp measurable_prodMk_left) (hB q.1)

end Mean

/-! ## Test functions of the overlap array and of the marks -/

section Gram

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {β : ℝ}
  {γ : Measure Γ} {Y : E → Γ → ℝ} (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀)
  [IsProbabilityMeasure Q] {n : ℕ} {H : Ω₀ → (Fin n → E) → ℝ}

/-- The mean of a function of a block of the overlap array, times a function of the environment and
of the displayed vectors. -/
theorem jstep_integral_gram (hH : Measurable fun p : Ω₀ × (Fin n → E) => H p.1 p.2)
    (hH1 : ∀ ω v, |H ω v| ≤ 1) (m : ℕ) (F : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ) :
    ∫ p, F (fun i j => gram p.2 (idx n m i) (idx n m j)) * H p.1 (fun a => p.2 a)
        ∂sampleLaw Q G =
      ∫ ω, ∫ w, F (corr w) * H ω (fun a => w (.inl a))
        ∂(Measure.pi fun _ : Fin n ⊕ Fin m => G ω) ∂Q := by
  simp_rw [gram_corr (idx_injective n m)]
  have hf : Measurable fun p : Ω₀ × (Fin n ⊕ Fin m → E) =>
      F (corr p.2) * H p.1 (fun a => p.2 (.inl a)) :=
    (F.continuous.measurable.comp (measurable_corr.comp measurable_snd)).mul
      (hH.comp (g := fun p : Ω₀ × (Fin n → E) => H p.1 p.2)
        (f := fun p : Ω₀ × (Fin n ⊕ Fin m → E) => (p.1, fun a => p.2 (.inl a))) (by fun_prop))
  refine sampleLaw_integral_inj (P := Q) (κ := G) (idx_injective n m)
    (f := fun ω w => F (corr w) * H ω (fun a => w (.inl a))) hf ?_
  refine Integrable.of_bound (hf.comp
    (g := fun p : Ω₀ × (Fin n ⊕ Fin m → E) => F (corr p.2) * H p.1 (fun a => p.2 (.inl a)))
    (f := fun p : Ω₀ × (ℕ → E) => (p.1, fun i => p.2 (idx n m i)))
    (by fun_prop)).aestronglyMeasurable ‖F‖ (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hH1 _ _)).trans (F.norm_coe_le_norm _)

/-- **Many auxiliary replicas**, for test functions of the overlap array of the vectors times a
bounded function of the environment and of the displayed vectors. -/
theorem jstep_gram_tendsto (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (A : Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {B : ℝ}
    (hB : ∀ M, |T M| ≤ B) (hH : Measurable fun p : Ω₀ × (Fin n → E) => H p.1 p.2)
    (hH1 : ∀ ω v, |H ω v| ≤ 1)
    (F : ∀ m, (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ)
    (hF : ∀ m, ∀ M ∈ corrSet (Fin n ⊕ Fin m), F m M = T (fun a b => M (.inl a) (.inl b)) *
      cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j)) :
    Tendsto (fun m => ∫ p, F m (fun i j => gram p.2 (idx n m i) (idx n m j)) *
        H p.1 (fun a => p.2 a) ∂sampleLaw Q G) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * H p.1.1 (fun a => p.2 a) *
          ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 := jstep_mean_tendsto G Q A hY hG (T := fun ω v => T (corr v) * H ω v) (B := B)
    ((hT.measurable.comp (measurable_corr.comp measurable_snd)).mul hH) hB0 fun ω v => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hH1 _ _)).trans (hB _)
  simp_rw [block_gram]
  refine h1.congr fun m => ?_
  rw [jstep_integral_gram G Q hH hH1 m]
  refine integral_congr_ae ?_
  filter_upwards [hG] with ω hω
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_ball hω] with w hw
  have h2 : (corr fun a : Fin n => w (.inl a)) =
      fun a b => corr w (Sum.inl a : Fin n ⊕ Fin m) (.inl b) := by
    funext a b
    simp only [corr, Sum.inl.injEq]
  rw [hF m _ (corr_mem hw), h2]
  ring

end Gram

end KacSpinGlass.Limit
