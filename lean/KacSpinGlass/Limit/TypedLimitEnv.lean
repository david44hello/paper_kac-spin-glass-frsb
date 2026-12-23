-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitMean
public import KacSpinGlass.Limit.TypedCavity

/-!
# Many auxiliary replicas for each displayed one: the limit for one environment

Every displayed replica `l` has its own law `μ l` of pairs of vectors, its own inverse temperature
`b l`, and `m` auxiliary replicas of the same kind. `tlimAux` is the mean of
`T(v) · typedCavFun m A` of the noisy values of the field. It is a product (`tlimAux_split`), it is
at most `sup|T| ∏_l Z_l` (`tlimAux_abs_le`), and for `m → ∞` it converges to the mean of
`T(v) ∏_{l ∈ A} tanh (b_l y(v_l))` under the product of the reweighted laws (`tlimAux_tendsto`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Products of probability measures -/

section Products

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The product of reweighted laws is the reweighted product. -/
theorem tlim_pi_withDensity {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {φ : ι → X → ℝ} (h0 : ∀ i x, 0 ≤ φ i x) (hi : ∀ i, Integrable (φ i) (μ i))
    [∀ i, IsProbabilityMeasure ((μ i).withDensity fun x => ENNReal.ofReal (φ i x))] :
    (Measure.pi fun i => (μ i).withDensity fun x => ENNReal.ofReal (φ i x)) =
      (Measure.pi μ).withDensity fun v => ENNReal.ofReal (∏ i, φ i (v i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hP : Integrable (fun v : ι → X => ∏ i, φ i (v i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := φ) hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal
    hP.integrableOn (ae_of_all _ fun v => Finset.prod_nonneg fun i _ => h0 i _),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (f := φ),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn
    (ae_of_all _ (h0 i))]

/-- The mean of a product over `l` of functions of the family `(l, j)`, `j < m`. -/
theorem tlim_integral_curry {ν : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)] {m : ℕ}
    (h : ι → (Fin m → X) → ℝ) :
    ∫ q : ι × Fin m → X, ∏ l, h l (fun j => q (l, j)) ∂(Measure.pi fun p => ν p.1) =
      ∏ l, ∫ q, h l q ∂(Measure.pi fun _ : Fin m => ν l) := by
  have h1 := Measure.infinitePi_map_curry (ι := ι) (κ := Fin m) fun l _ => ν l
  simp only [Measure.infinitePi_eq_pi] at h1
  have h2 : MeasurePreserving (MeasurableEquiv.curry ι (Fin m) X)
      (Measure.pi fun p : ι × Fin m => ν p.1) (Measure.pi fun l => Measure.pi fun _ => ν l) :=
    ⟨MeasurableEquiv.measurable _, h1⟩
  rw [← integral_fintype_prod_eq_prod (f := h)]
  exact h2.integral_comp' fun q : ι → Fin m → X => ∏ l, h l (q l)

theorem tlim_ae_pi {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {p : X → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ i, p x) : ∀ᵐ v ∂(Measure.pi μ), ∀ i, p (v i) :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := μ)).eventually (h i)

end Products

/-! ## The cavity ratio -/

section Ratio

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tlim_cavFun_eq (m : ℕ) (A : Finset ι) (x : ι ⊕ ι × Fin m → ℝ) :
    typedCavFun m A x =
      cavNum A (fun a => x (.inl a)) * ∏ l, (cavDen m fun j => x (.inr (l, j)))⁻¹ := by
  rw [cavNum_eq, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem tlim_inv_den_le (m : ℕ) (x : Fin m → ℝ) : |(cavDen m x)⁻¹| ≤ 1 := by
  simpa using inv_cavDen_pow_le 1 m x

theorem tlim_cavFun_abs_le (m : ℕ) (A : Finset ι) (x : ι ⊕ ι × Fin m → ℝ) :
    |typedCavFun m A x| ≤ ∏ a, Real.cosh (x (.inl a)) := by
  rw [tlim_cavFun_eq, abs_mul, Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (cavNum_abs_le _ _)
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => tlim_inv_den_le m _

theorem tlim_measurable_cavNum (A : Finset ι) : Measurable (cavNum A) := by
  unfold cavNum
  refine Finset.measurable_fun_prod _ fun a _ => ?_
  split_ifs <;> fun_prop

theorem tlim_measurable_cavFun (m : ℕ) (A : Finset ι) : Measurable (typedCavFun m A) := by
  simp_rw [funext (tlim_cavFun_eq m A)]
  exact ((tlim_measurable_cavNum A).comp (by fun_prop)).mul (Finset.measurable_fun_prod _ fun l _ =>
    ((measurable_cavDen m).comp (g := cavDen m)
      (f := fun x : ι ⊕ ι × Fin m → ℝ => fun j => x (.inr (l, j))) (by fun_prop)).inv)

end Ratio

/-! ## One label -/

section Label

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ} {y : E → ℝ}

/-- The noisy value `b (y(v) + √(1 - ‖v‖²) s)` of the field at the first coordinate `v`. -/
noncomputable def tlimVal (b : ℝ) (y : E → ℝ) (p : (E × E) × ℝ) : ℝ := b * noisy 1 y (p.1.1, p.2)

/-- The weight of a label with the inverse temperature `b` for one field `y`. -/
noncomputable def tlimWeight (b : ℝ) (y : E → ℝ) (v : E × E) : ℝ :=
  radial b v.1 * Real.cosh (b * y v.1)

omit [InnerProductSpace ℝ E] in
theorem tlimVal_eq (p : (E × E) × ℝ) :
    tlimVal b y p = noisy b (fun v => b * y v) (p.1.1, p.2) := by
  rw [tlimVal, ← noisy_scale, mul_one]

omit [InnerProductSpace ℝ E] in
theorem tlimWeight_pos (v : E × E) : 0 < tlimWeight b y v :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
theorem tlim_measurable_val (hy : Measurable y) : Measurable (tlimVal b y) := by
  rw [funext (tlimVal_eq (b := b) (y := y))]
  exact (measurable_noisy_fix (hy.const_mul b)).comp (by fun_prop)

omit [InnerProductSpace ℝ E] in
theorem tlim_measurable_weight (hy : Measurable y) : Measurable (tlimWeight b y) := by
  unfold tlimWeight radial
  fun_prop

variable {μ : Measure (E × E)} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] in
/-- The normalization as a mean over a vector and a noise. -/
theorem tlim_label_cosh (hy : Measurable y) (hμ : ∀ᵐ v ∂μ, ‖v.1‖ ≤ 1)
    (hi : Integrable (tlimWeight b y) μ) :
    Integrable (fun p => Real.cosh (tlimVal b y p)) (μ.prod (gaussianReal 0 1)) ∧
      ∫ p, Real.cosh (tlimVal b y p) ∂(μ.prod (gaussianReal 0 1)) = ∫ v, tlimWeight b y v ∂μ := by
  have hm : Measurable fun p => Real.cosh (tlimVal b y p) :=
    Real.measurable_cosh.comp (tlim_measurable_val hy)
  have h1 : Integrable (fun p => Real.cosh (tlimVal b y p)) (μ.prod (gaussianReal 0 1)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, hi.congr ?_⟩
    · filter_upwards [hμ] with v hv
      simp_rw [tlimVal_eq]
      exact (noisy_mean hv).1.1
    · filter_upwards [hμ] with v hv
      simp_rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), tlimVal_eq]
      exact (noisy_mean (β := b) (y := fun v => b * y v) hv).1.2.symm
  refine ⟨h1, ?_⟩
  rw [integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with v hv
  simp_rw [tlimVal_eq]
  exact (noisy_mean hv).1.2

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tlim_label_ge_one (hμ : ∀ᵐ v ∂μ, ‖v.1‖ ≤ 1) (hi : Integrable (tlimWeight b y) μ) :
    1 ≤ ∫ v, tlimWeight b y v ∂μ := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) hi (by
    filter_upwards [hμ] with v hv
    refine one_le_mul_of_one_le_of_one_le (Real.one_le_exp ?_) (Real.one_le_cosh _)
    have h1 : ‖v.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    have := mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)
    linarith)
  rwa [integral_const, probReal_univ, one_smul] at h

omit [InnerProductSpace ℝ E] in
/-- **The law of large numbers** for the normalization of one label. -/
theorem tlim_label_tendsto (hy : Measurable y) (hμ : ∀ᵐ v ∂μ, ‖v.1‖ ≤ 1)
    (hi : Integrable (tlimWeight b y) μ) :
    Tendsto (fun m : ℕ => ∫ q : Fin m → (E × E) × ℝ, (cavDen m fun j => tlimVal b y (q j))⁻¹
      ∂(Measure.pi fun _ => μ.prod (gaussianReal 0 1))) atTop
      (𝓝 ((∫ v, tlimWeight b y v ∂μ)⁻¹)) := by
  obtain ⟨h1, h2⟩ := tlim_label_cosh hy hμ hi
  have h3 := inv_cavDen_tendsto (tlim_measurable_val hy) h1 1
  simp only [pow_one] at h3
  rwa [h2] at h3

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem tlim_tiltBy_eq {w : E × E → ℝ} (hi : Integrable w μ) :
    tiltBy μ w = μ.withDensity fun v => ENNReal.ofReal (w v / ∫ v', w v' ∂μ) := by
  unfold tiltBy
  exact ite_eq_left hi

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tlim_tiltBy_prob {w : E × E → ℝ} (hw : ∀ v, 0 < w v) :
    IsProbabilityMeasure (tiltBy μ w) := by
  by_cases h : Integrable w μ
  · have hZ : 0 < ∫ v, w v ∂μ := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hw v).le) h).2 ?_
      rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun v => (hw v).ne']
      simp
    refine ⟨?_⟩
    rw [tlim_tiltBy_eq h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Eventually.of_forall fun v => (div_pos (hw v) hZ).le), integral_div, div_self hZ.ne',
      ENNReal.ofReal_one]
  · have h1 : tiltBy μ w = μ := by
      unfold tiltBy
      exact ite_eq_right h
    rw [h1]
    infer_instance

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem tlim_tiltBy_ac (w : E × E → ℝ) : tiltBy μ w ≪ μ := by
  unfold tiltBy
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

end Label

/-! ## One environment -/

section Env

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {y : E → ℝ}
  {μ : ι → Measure (E × E)} [∀ l, IsProbabilityMeasure (μ l)] (A : Finset ι)
  {T : (ι → E × E) → ℝ} {B : ℝ}

/-- The displayed replica to which a replica belongs. -/
def tlimOwner (m : ℕ) : ι ⊕ ι × Fin m → ι := Sum.elim id Prod.fst

/-- The mean over the displayed and auxiliary vectors with noises. -/
noncomputable def tlimAux (m : ℕ) (A : Finset ι) (T : (ι → E × E) → ℝ) (b : ι → ℝ)
    (μ : ι → Measure (E × E)) (y : E → ℝ) : ℝ :=
  ∫ p : ι ⊕ ι × Fin m → (E × E) × ℝ, T (fun a => (p (.inl a)).1) *
    typedCavFun m A (fun i => tlimVal (auxBeta b m i) y (p i))
    ∂(Measure.pi fun i => (μ (tlimOwner m i)).prod (gaussianReal 0 1))

omit [InnerProductSpace ℝ E] [BorelSpace E] in
/-- The displayed replicas and the auxiliary replicas of each of them are independent. -/
theorem tlimAux_split (m : ℕ) (T : (ι → E × E) → ℝ) :
    tlimAux m A T b μ y =
      (∫ p : ι → (E × E) × ℝ, T (fun a => (p a).1) * cavNum A (fun a => tlimVal (b a) y (p a))
        ∂(Measure.pi fun a => (μ a).prod (gaussianReal 0 1))) *
      ∏ l, ∫ q : Fin m → (E × E) × ℝ, (cavDen m fun j => tlimVal (b l) y (q j))⁻¹
        ∂(Measure.pi fun _ => (μ l).prod (gaussianReal 0 1)) := by
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ ι × Fin m => (E × E) × ℝ)
    fun i => (μ (tlimOwner m i)).prod (gaussianReal 0 1)
  have h1 := tlim_integral_curry (ν := fun l => (μ l).prod (gaussianReal 0 1)) (m := m)
    fun l q => (cavDen m fun j => tlimVal (b l) y (q j))⁻¹
  rw [← h1, ← integral_prod_mul, tlimAux]
  refine Eq.trans ?_ (hmp.integral_comp' fun q : (ι → (E × E) × ℝ) × (ι × Fin m → (E × E) × ℝ) =>
    (T (fun a => (q.1 a).1) * cavNum A (fun a => tlimVal (b a) y (q.1 a))) *
      ∏ l, (cavDen m fun j => tlimVal (b l) y (q.2 (l, j)))⁻¹)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [tlim_cavFun_eq, ← mul_assoc]
  rfl

/-- The displayed factor after averaging the noise. -/
noncomputable def tlimFac (b : ι → ℝ) (y : E → ℝ) (A : Finset ι) (a : ι) (v : E × E) : ℝ :=
  radial (b a) v.1 * if a ∈ A then Real.sinh (b a * y v.1) else Real.cosh (b a * y v.1)

omit [InnerProductSpace ℝ E] in
theorem tlim_num_integrable (hy : Measurable y) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hi : ∀ l, Integrable (tlimWeight (b l) y) (μ l)) (hT : Measurable T) (hB : ∀ v, |T v| ≤ B) :
    Integrable (fun p : ι → (E × E) × ℝ => T (fun a => (p a).1) *
      cavNum A fun a => tlimVal (b a) y (p a))
      (Measure.pi fun a => (μ a).prod (gaussianReal 0 1)) := by
  refine Integrable.bdd_mul (c := B) ?_ (hT.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => hB _)
  refine Integrable.fintype_prod (f := fun a p => if a ∈ A then Real.sinh (tlimVal (b a) y p) else
    Real.cosh (tlimVal (b a) y p)) fun a => ?_
  have hc := (tlim_label_cosh hy (hμ a) (hi a)).1
  split_ifs
  · refine hc.mono' (Real.measurable_sinh.comp (tlim_measurable_val hy)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    exact abs_sinh_le _
  · exact hc

omit [InnerProductSpace ℝ E] in
/-- Averaging the noises of the displayed replicas. -/
theorem tlim_num_mean (hy : Measurable y) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hi : ∀ l, Integrable (tlimWeight (b l) y) (μ l)) (hT : Measurable T) (hB : ∀ v, |T v| ≤ B) :
    ∫ p : ι → (E × E) × ℝ, T (fun a => (p a).1) * cavNum A (fun a => tlimVal (b a) y (p a))
        ∂(Measure.pi fun a => (μ a).prod (gaussianReal 0 1)) =
      ∫ v, T v * ∏ a, tlimFac b y A a (v a) ∂(Measure.pi μ) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (E × E) ℝ ι μ fun _ => gaussianReal 0 1
  let g : (ι → E × E) × (ι → ℝ) → ℝ := fun q =>
    T q.1 * cavNum A fun a => tlimVal (b a) y (q.1 a, q.2 a)
  have hg : Integrable g ((Measure.pi μ).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
      (tlim_num_integrable A hy hμ hi hT hB)
  refine (hmp.integral_comp' g).trans ?_
  rw [integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [tlim_ae_pi hμ] with v hv
  change ∫ x : ι → ℝ, T v * cavNum A (fun a => tlimVal (b a) y (v a, x a)) ∂_ = _
  rw [integral_const_mul]
  congr 1
  unfold cavNum
  rw [integral_fintype_prod_eq_prod (f := fun a x => if a ∈ A then
    Real.sinh (tlimVal (b a) y (v a, x)) else Real.cosh (tlimVal (b a) y (v a, x)))]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold tlimFac
  simp_rw [tlimVal_eq]
  split_ifs
  · exact (noisy_mean (hv a)).2.2
  · exact (noisy_mean (hv a)).1.2

omit [InnerProductSpace ℝ E] in
/-- A bound that does not depend on the number of auxiliary replicas. -/
theorem tlimAux_abs_le (hy : Measurable y) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hi : ∀ l, Integrable (tlimWeight (b l) y) (μ l)) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    |tlimAux m A T b μ y| ≤ B * ∏ l, ∫ v, tlimWeight (b l) y v ∂μ l := by
  have h1 : |∏ l, ∫ q : Fin m → (E × E) × ℝ, (cavDen m fun j => tlimVal (b l) y (q j))⁻¹
      ∂(Measure.pi fun _ => (μ l).prod (gaussianReal 0 1))| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
    have := norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun _ : Fin m => (μ l).prod (gaussianReal 0 1))
      (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le
        (tlim_inv_den_le m fun j => tlimVal (b l) y (q j)))
    simpa using this
  have hc (l : ι) := tlim_label_cosh hy (hμ l) (hi l)
  have h2 : |∫ p : ι → (E × E) × ℝ, T (fun a => (p a).1) *
      cavNum A (fun a => tlimVal (b a) y (p a))
      ∂(Measure.pi fun a => (μ a).prod (gaussianReal 0 1))| ≤
        B * ∏ l, ∫ v, tlimWeight (b l) y v ∂μ l := by
    have hP : Integrable (fun p : ι → (E × E) × ℝ => ∏ a, Real.cosh (tlimVal (b a) y (p a)))
        (Measure.pi fun a => (μ a).prod (gaussianReal 0 1)) :=
      Integrable.fintype_prod (f := fun a p => Real.cosh (tlimVal (b a) y p)) fun a => (hc a).1
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hP.const_mul B) (ae_of_all _ fun p => ?_)).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (hB _) (cavNum_abs_le A _) (norm_nonneg _) hB0
    · rw [integral_const_mul, integral_fintype_prod_eq_prod
        (f := fun a p => Real.cosh (tlimVal (b a) y p))]
      simp_rw [(hc _).2]
  rw [tlimAux_split, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans h2

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tlim_density_mul_tanh (Z : ι → ℝ) (v : ι → E × E) :
    (∏ a, tlimWeight (b a) y (v a) / Z a) * ∏ a ∈ A, Real.tanh (b a * y (v a).1) =
      (∏ a, (Z a)⁻¹) * ∏ a, tlimFac b y A a (v a) := by
  have h1 : ∏ a ∈ A, Real.tanh (b a * y (v a).1) =
      ∏ a, if a ∈ A then Real.tanh (b a * y (v a).1) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold tlimFac tlimWeight
  split_ifs
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (b a * y (v a).1)).ne']
  · ring

omit [InnerProductSpace ℝ E] in
/-- The mean of a product of hyperbolic tangents under the product of the reweighted laws. -/
theorem tlim_tilt_mean (hy : Measurable y) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hi : ∀ l, Integrable (tlimWeight (b l) y) (μ l)) (T : (ι → E × E) → ℝ) :
    ∫ v, T v * ∏ a ∈ A, Real.tanh (b a * y (v a).1)
        ∂(Measure.pi fun a => tiltBy (μ a) (tlimWeight (b a) y)) =
      (∏ l, (∫ v, tlimWeight (b l) y v ∂μ l)⁻¹) *
        ∫ v, T v * ∏ a, tlimFac b y A a (v a) ∂(Measure.pi μ) := by
  have hZ (l : ι) : 0 < ∫ v, tlimWeight (b l) y v ∂μ l :=
    zero_lt_one.trans_le (tlim_label_ge_one (hμ l) (hi l))
  have hp (l : ι) := tlim_tiltBy_prob (μ := μ l) (tlimWeight_pos (b := b l) (y := y))
  simp_rw [tlim_tiltBy_eq (hi _)] at hp ⊢
  have h0 (l : ι) (v : E × E) :
      0 ≤ tlimWeight (b l) y v / ∫ v', tlimWeight (b l) y v' ∂μ l :=
    div_nonneg (tlimWeight_pos v).le (hZ l).le
  have hm : Measurable fun w : ι → E × E =>
      ENNReal.ofReal (∏ a, tlimWeight (b a) y (w a) / ∫ v', tlimWeight (b a) y v' ∂μ a) :=
    (Finset.measurable_fun_prod _ fun a _ => ((tlim_measurable_weight hy).comp
      (measurable_pi_apply a)).div_const _).ennreal_ofReal
  rw [tlim_pi_withDensity h0 fun l => (hi l).div_const _,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun a _ => h0 a _), mul_left_comm,
    tlim_density_mul_tanh A, mul_left_comm]

omit [InnerProductSpace ℝ E] in
/-- **Many auxiliary replicas** give the product of the reweighted laws. -/
theorem tlimAux_tendsto (hy : Measurable y) (hμ : ∀ l, ∀ᵐ v ∂μ l, ‖v.1‖ ≤ 1)
    (hi : ∀ l, Integrable (tlimWeight (b l) y) (μ l)) (hT : Measurable T) (hB : ∀ v, |T v| ≤ B) :
    Tendsto (fun m => tlimAux m A T b μ y) atTop
      (𝓝 (∫ v, T v * ∏ a ∈ A, Real.tanh (b a * y (v a).1)
        ∂(Measure.pi fun a => tiltBy (μ a) (tlimWeight (b a) y)))) := by
  simp_rw [tlimAux_split]
  rw [tlim_tilt_mean A hy hμ hi T, tlim_num_mean A hy hμ hi hT hB, mul_comm]
  exact (tendsto_finsetProd _ fun l _ => tlim_label_tendsto hy (hμ l) (hi l)).const_mul _

end Env

end KacSpinGlass.Limit
