-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitFinite
public import KacSpinGlass.Limit.CavityLimitMean
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Topology.TietzeExtension

/-!
# Many auxiliary replicas under a random law of vectors

* `gaussMean_tendsto`: for a random law `G` on the unit ball, the mean over `n + m` vectors of
  `T · cavGauss n m A (β² corr)` converges, for `m → ∞`, to the mean of `T ∏_{a ∈ A} tanh Y(v_a)`
  under the cavity law.
* `exists_cavTest`: the test function `T(M) · cavGauss n m A (β² M)` of a correlation matrix extends
  to a bounded continuous function of all arrays.
* `gramMean_tendsto`: the first statement for the law of the overlap array of the vectors.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

/-- The labels of the displayed replicas are `0, …, n-1`, those of the auxiliary replicas are
`n, …, n+m-1`. -/
def idx (n m : ℕ) : Fin n ⊕ Fin m → ℕ := Sum.elim (fun a => a) fun j => n + j

theorem idx_injective (n m : ℕ) : Function.Injective (idx n m) := by
  rintro (a | j) (b | l) h <;> simp only [idx, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem continuous_tanh_real : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-! ## Passage to the limit in the number of auxiliary replicas -/

section Limit

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ} {γ : Measure Γ}
  {Y : E → Γ → ℝ} (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) [IsProbabilityMeasure Q]
  {n : ℕ} (A : Finset (Fin n)) {T : (Fin n → E) → ℝ} {B : ℝ}

/-- The random law of a vector and a noise. -/
noncomputable def pairKer : Kernel Ω₀ (E × ℝ) := G ×ₖ Kernel.const Ω₀ (gaussianReal 0 1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem pairKer_apply (ω : Ω₀) : pairKer G ω = noiseLaw (G ω) := by
  rw [pairKer, Kernel.prod_apply, Kernel.const_apply, noiseLaw]

instance : IsMarkovKernel (pairKer G) := by unfold pairKer; infer_instance

theorem measurable_auxMean (hY : IsGaussField β γ Y) (hT : Measurable T) (m : ℕ) :
    StronglyMeasurable fun q : Ω₀ × Γ => auxMean n m A T β (G q.1) fun v => Y v q.2 := by
  let F : (Fin n ⊕ Fin m → E × ℝ) → Γ → ℝ := fun p g =>
    auxFun n m A T β Y (fun i => (p i).1) g fun i => (p i).2
  have hF : Measurable fun z : (Ω₀ × Γ) × (ℕ → E × ℝ) => F (fun i => z.2 (idx n m i)) z.1.2 :=
    measurable_auxFun A hY hT m (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 := hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := (iidKernel (pairKer G)).comap Prod.fst measurable_fst)
  have h3 : (fun q : Ω₀ × Γ => auxMean n m A T β (G q.1) fun v => Y v q.2) = fun q =>
      ∫ v : ℕ → E × ℝ, F (fun i => v (idx n m i)) q.2 ∂(iidKernel (pairKer G) q.1) := by
    refine funext fun q => ?_
    have hF' : Measurable fun p : Fin n ⊕ Fin m → E × ℝ => F p q.2 :=
      measurable_auxFun A hY hT m (by fun_prop) measurable_const (by fun_prop)
    have h2 := iid_integral_inj (noiseLaw (G q.1)) (idx_injective n m) hF'.aestronglyMeasurable
    rw [← pairKer_apply] at h2
    rw [auxMean, ← pairKer_apply]
    exact h2.symm
  rw [h3]
  exact h1

/-- The bound of `auxMean` for almost every environment and field. -/
theorem auxMean_ae_le (hY : IsGaussField β γ Y) (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) :
    ∀ᵐ q ∂(Q.prod γ), ∀ m, ‖auxMean n m A T β (G q.1) fun v => Y v q.2‖ ≤
      B * (2 * ∫ v, fieldWeight β n Y q.2 v ∂G q.1) := by
  filter_upwards [field_weight_ae G Q hY 1, field_weight_ae G Q hY n] with q h1 h2 m
  have h1' : Integrable (fun v => radial β v * Real.cosh (Y v q.2)) (G q.1) := by
    rwa [fieldWeight_one] at h1
  have hy : Measurable fun v => Y v q.2 := hY.meas.comp measurable_prodMk_right
  exact (auxMean_abs_le A hy (hG q.1) h1' hB0 hB m).trans
    (mul_le_mul_of_nonneg_left (tiltZ_pow_le hy (hG q.1) h1' n h2) hB0)

theorem auxMean_integrable (hY : IsGaussField β γ Y) (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    Integrable (fun q : Ω₀ × Γ => auxMean n m A T β (G q.1) fun v => Y v q.2) (Q.prod γ) :=
  Integrable.mono' (((field_weight_integrable G Q hY n).const_mul 2).const_mul B)
    (measurable_auxMean G A hY hT m).aestronglyMeasurable
    ((auxMean_ae_le G Q A hY hG hB0 hB).mono fun _ h => h m)

/-- The mean of the Gaussian average over the vectors is the mean of `auxMean` over the environment
and the field. -/
theorem gaussMean_eq (hY : IsGaussField β γ Y) (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    ∫ ω, ∫ w, T (fun a => w (.inl a)) *
        cavGauss n m A (Matrix.of fun i j => β ^ 2 * corr w i j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin m => G ω) ∂Q =
      ∫ q, auxMean n m A T β (G q.1) (fun v => Y v q.2) ∂(Q.prod γ) := by
  have := hY.prob
  rw [integral_prod _ (auxMean_integrable G Q A hY hG hT hB0 hB m)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [← aux_swap A hY (hG ω) hT hB0 hB m]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_ball (hG ω)] with w hw
  rw [cavGauss_corr hY A hw, ← integral_const_mul]
  rfl

/-- The mean of `T ∏ tanh Y` under the cavity law, as an iterated integral. -/
theorem cavityLaw_tanh_integral (hY : IsGaussField β γ Y) (hT : Measurable T)
    (hB : ∀ v, |T v| ≤ B) :
    ∫ p, T (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas =
      ∫ q, ∫ v, T v * ∏ a ∈ A, Real.tanh (Y (v a) q.2)
        ∂(Measure.pi fun _ => tiltMeasure (G q.1) (radial β) fun v => Y v q.2) ∂(Q.prod γ) := by
  have := hY.prob
  have hk := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY.meas
  have hY' {Z : Type _} [MeasurableSpace Z] {f₁ : Z → E} {f₂ : Z → Γ} (h₁ : Measurable f₁)
      (h₂ : Measurable f₂) : Measurable fun z => Real.tanh (Y (f₁ z) (f₂ z)) :=
    continuous_tanh_real.measurable.comp (hY.meas.comp (h₁.prodMk h₂))
  have hf : Measurable fun p : (Ω₀ × Γ) × (Fin n → E) =>
      T p.2 * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2) :=
    (hT.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun a _ =>
      hY' (by fun_prop) (by fun_prop))
  have hf' : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) =>
      T (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2) :=
    hf.comp (g := fun p : (Ω₀ × Γ) × (Fin n → E) => T p.2 * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2))
      (f := fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun a : Fin n => p.2 a)) (by fun_prop)
  refine sampleLaw_integral_inj (P := Q.prod γ)
    (κ := tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
    (e := fun a : Fin n => (a : ℕ)) Fin.val_injective
    (f := fun q v => T v * ∏ a ∈ A, Real.tanh (Y (v a) q.2)) hf
    (Integrable.of_bound hf'.aestronglyMeasurable B (ae_of_all _ fun p => ?_))
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hB _)
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => (Real.abs_tanh_lt_one _).le

/-- **Many auxiliary replicas under a random law.** -/
theorem gaussMean_tendsto (hY : IsGaussField β γ Y) (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) :
    Tendsto (fun m => ∫ ω, ∫ w, T (fun a => w (.inl a)) *
        cavGauss n m A (Matrix.of fun i j => β ^ 2 * corr w i j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin m => G ω) ∂Q) atTop
      (𝓝 (∫ p, T (fun a => p.2 a) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas)) := by
  simp_rw [gaussMean_eq G Q A hY hG hT hB0 hB]
  rw [cavityLaw_tanh_integral G Q A hY hT hB]
  refine tendsto_integral_of_dominated_convergence
    (fun q => B * (2 * ∫ v, fieldWeight β n Y q.2 v ∂G q.1))
    (fun m => (measurable_auxMean G A hY hT m).aestronglyMeasurable)
    (((field_weight_integrable G Q hY n).const_mul 2).const_mul B)
    (fun m => (auxMean_ae_le G Q A hY hG hB0 hB).mono fun _ h => h m) ?_
  filter_upwards [field_weight_ae G Q hY 1] with q h1
  have h1' : Integrable (fun v => radial β v * Real.cosh (Y v q.2)) (G q.1) := by
    rwa [fieldWeight_one] at h1
  exact auxMean_tendsto A (hY.meas.comp measurable_prodMk_right) (hG q.1) h1' hT hB

end Limit

/-! ## The test function of the auxiliary replicas -/

section Test

variable {κ : Type} [Fintype κ]

/-- The correlation matrices. -/
def corrSet (κ : Type) [Fintype κ] : Set (κ → κ → ℝ) :=
  {M | (Matrix.of M).PosSemidef ∧ ∀ i, M i i = 1}

theorem isClosed_corrSet : IsClosed (corrSet κ) := by
  have h : IsClosed {M : κ → κ → ℝ | ∀ i, M i i = 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  exact IsClosed.inter (Matrix.posSemidef_is_closed (𝕜 := ℝ) (n := κ)) h

theorem isCompact_corrSet [DecidableEq κ] : IsCompact (corrSet κ) :=
  (covSet_compact (κ := κ) 1).of_isClosed_subset isClosed_corrSet fun M hM =>
    ⟨hM.1, fun i => by rw [hM.2 i, one_pow]⟩

theorem scale_mem_covSet [DecidableEq κ] (β : ℝ) {M : κ → κ → ℝ} (hM : M ∈ corrSet κ) :
    (fun i j => β ^ 2 * M i j) ∈ covSet κ β := by
  refine ⟨?_, fun i => by simp [hM.2 i]⟩
  exact hM.1.smul (sq_nonneg β)

theorem cavTest_continuousOn (β : ℝ) {n m : ℕ} (A : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    ContinuousOn (fun M : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ =>
        T (fun a b => M (.inl a) (.inl b)) * cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j))
      (corrSet (Fin n ⊕ Fin m)) := by
  have h1 : ContinuousOn (fun M : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ =>
      cavGauss n m A (Matrix.of M)) (covSet (Fin n ⊕ Fin m) β) := cavGauss_continuousOn_le A β
  have h2 : Continuous fun (M : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) i j => β ^ 2 * M i j := by
    fun_prop
  have h3 : Continuous fun M : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ =>
      T fun a b => M (.inl a) (.inl b) := hT.comp (by fun_prop)
  exact h3.continuousOn.mul (h1.comp h2.continuousOn fun M hM => scale_mem_covSet β hM)

/-- The test function `T(M) · cavGauss n m A (β² M)` of a correlation matrix extends to a bounded
continuous function of all arrays. -/
theorem exists_cavTest (β : ℝ) (n m : ℕ) (A : Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ}
    (hT : Continuous T) :
    ∃ F : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ, ∀ M ∈ corrSet (Fin n ⊕ Fin m),
      F M = T (fun a b => M (.inl a) (.inl b)) *
        cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j) := by
  have hc := cavTest_continuousOn β (m := m) A hT
  have : CompactSpace (corrSet (Fin n ⊕ Fin m)) := isCompact_iff_compactSpace.mp isCompact_corrSet
  let f : C(corrSet (Fin n ⊕ Fin m), ℝ) := ⟨_, hc.domRestrict⟩
  obtain ⟨F, -, hF⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact f) isClosed_corrSet
  exact ⟨F, fun M hM => congrArg (fun φ => φ ⟨M, hM⟩) hF⟩

omit [Fintype κ] in
theorem gram_corr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]
    {e : κ → ℕ} (he : Function.Injective e) (v : ℕ → E) :
    (fun i j => gram v (e i) (e j)) = corr fun i => v (e i) := by
  funext i j
  simp only [gram, corr, he.eq_iff]

theorem corr_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]
    {w : κ → E} (hw : ∀ i, ‖w i‖ ≤ 1) : corr w ∈ corrSet κ := by
  refine ⟨?_, fun i => by simp [corr]⟩
  have h := corr_posSemidef (β := 1) hw
  simpa using h

end Test

/-! ## The law of the overlap array of the vectors -/

section Law

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {β : ℝ}
  {γ : Measure Γ} {Y : E → Γ → ℝ} (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀)
  [IsProbabilityMeasure Q]

theorem measurable_corr {κ : Type} [DecidableEq κ] : Measurable (corr : (κ → E) → κ → κ → ℝ) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold corr
  split_ifs
  · exact measurable_const
  · exact Measurable.inner (measurable_pi_apply i) (measurable_pi_apply j)

theorem climit_measurable_gram : Measurable (gram : (ℕ → E) → Arr) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold gram
  split_ifs
  · exact measurable_const
  · exact Measurable.inner (measurable_pi_apply i) (measurable_pi_apply j)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem block_gram (n : ℕ) (v : ℕ → E) : block n (gram v) = corr fun a : Fin n => v a :=
  gram_corr Fin.val_injective v

/-- The mean of a function of a block of the overlap array. -/
theorem integral_gram_idx {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → ℕ}
    (he : Function.Injective e) (F : (κ → κ → ℝ) →ᵇ ℝ) :
    ∫ R, F (fun i j => R (e i) (e j)) ∂((sampleLaw Q G).map fun p => gram p.2) =
      ∫ ω, ∫ w, F (corr w) ∂(Measure.pi fun _ : κ => G ω) ∂Q := by
  have hm : Measurable fun p : Ω₀ × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hF : Measurable fun R : Arr => F fun i j => R (e i) (e j) :=
    (F.continuous.comp (show Continuous fun (R : Arr) i j => R (e i) (e j) by fun_prop)).measurable
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  simp_rw [gram_corr he]
  have hf : Measurable fun p : Ω₀ × (κ → E) => F (corr p.2) :=
    F.continuous.measurable.comp (measurable_corr.comp measurable_snd)
  refine sampleLaw_integral_inj (P := Q) (κ := G) he (f := fun _ w => F (corr w)) hf ?_
  exact Integrable.of_bound (hf.comp (g := fun p : Ω₀ × (κ → E) => F (corr p.2))
    (f := fun p : Ω₀ × (ℕ → E) => (p.1, fun i => p.2 (e i))) (by fun_prop)).aestronglyMeasurable
    ‖F‖ (ae_of_all _ fun p => F.norm_coe_le_norm _)

/-- **Many auxiliary replicas**, for the law of the overlap array of the vectors. -/
theorem gramMean_tendsto (hY : IsGaussField β γ Y) (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {n : ℕ}
    (A : Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {B : ℝ}
    (hB : ∀ M, |T M| ≤ B)
    (F : ∀ m, (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ)
    (hF : ∀ m, ∀ M ∈ corrSet (Fin n ⊕ Fin m), F m M = T (fun a b => M (.inl a) (.inl b)) *
      cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j)) :
    Tendsto (fun m => ∫ R, F m (fun i j => R (idx n m i) (idx n m j))
        ∂((sampleLaw Q G).map fun p => gram p.2)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas)) := by
  have h1 := gaussMean_tendsto G Q A hY hG (T := fun v => T (corr v))
    (hT.measurable.comp measurable_corr) ((abs_nonneg _).trans (hB 0)) (fun v => hB _)
  simp_rw [block_gram]
  refine h1.congr fun m => ?_
  rw [integral_gram_idx G Q (idx_injective n m)]
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae ?_)
  filter_upwards [ae_pi_ball (hG ω)] with w hw
  rw [hF m _ (corr_mem hw)]
  congr 2
  funext a b
  simp only [corr, Sum.inl.injEq]

end Law

end KacSpinGlass.Limit
