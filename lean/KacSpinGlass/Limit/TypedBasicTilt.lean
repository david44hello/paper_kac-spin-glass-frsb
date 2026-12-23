-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimit
public import KacSpinGlass.Limit.TypedDefs

/-!
# The typed limit system as a joint law, and its labels of one type

* `IsGaussField.const_mul`: `β z` is a Gaussian field with the parameter `β` if `z` has the
  parameter `1`.
* `typedTiltKernel`: the reweighted random law `typedTilt` as a kernel; `typedLaw` is the joint law
  of the environment, the field and the samples of all labels, and `typedMean_eq_integral` writes
  `typedMean` as the integral with respect to it.
* `typedTilt_map_fst`: the first coordinate of `typedTilt` has the one-temperature law `tiltKernel`
  of the first coordinate `fstKernel G`.
* `typedMean_type`: the mean of a function of the first coordinates of the labels of type `a` is its
  mean under the one-temperature law `cavityLaw`.
-/

@[expose] public section

namespace KacSpinGlass.Limit.TypedBasic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## The scaled field -/

section Scale

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] {γ : Measure Γ} {z : E → Γ → ℝ}

theorem integral_sq_mul_sub (β : ℝ) (f g : Γ → ℝ) :
    ∫ ω, (β * f ω - β * g ω) ^ 2 ∂γ = β ^ 2 * ∫ ω, (f ω - g ω) ^ 2 ∂γ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  ring

/-- A multiple of a Gaussian field. -/
theorem _root_.KacSpinGlass.Limit.IsGaussField.const_mul (hz : IsGaussField 1 γ z) (β : ℝ) :
    IsGaussField β γ fun v g => β * z v g where
  prob := hz.prob
  meas := measurable_const.mul hz.meas
  charFun n v t := by
    have h := hz.charFun n v fun j => β * t j
    have h1 : ∑ j, (β * t j) • v j = β • ∑ j, t j • v j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow, one_mul] at h
    rw [← h]
    congr 1
    funext g
    congr 3
    exact Finset.sum_congr rfl fun j _ => by ring
  approx := by
    obtain ⟨Y', h1, h2, h3, h4⟩ := hz.approx
    refine ⟨fun m v g => β * Y' m v g, fun m => measurable_const.mul (h1 m),
      fun m g => continuous_const.mul (h2 m g), fun m v => ?_, fun v => ?_⟩
    · rw [integral_sq_mul_sub]
      have := h3 m v
      rw [one_pow, one_mul] at this
      exact mul_le_mul_of_nonneg_left this (sq_nonneg β)
    · simp_rw [integral_sq_mul_sub]
      simpa using (h4 v).const_mul (β ^ 2)

end Scale

/-! ## The reweighting as a kernel -/

section Tilt

variable {Ω₀ Γ V : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace V]

theorem isProbabilityMeasure_tiltBy (G : Measure V) [IsProbabilityMeasure G] {w : V → ℝ}
    (hw : ∀ v, 0 < w v) : IsProbabilityMeasure (tiltBy G w) := by
  unfold tiltBy
  split_ifs with h
  · have hZ : 0 < ∫ v, w v ∂G := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hw v).le) h).2 ?_
      rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun v => (hw v).ne']
      simp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Eventually.of_forall fun v => (div_pos (hw v) hZ).le), integral_div,
      div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

theorem tiltBy_ac (G : Measure V) (w : V → ℝ) : tiltBy G w ≪ G := by
  unfold tiltBy
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

/-- The reweighting by a jointly measurable weight is measurable in the environment. -/
theorem measurable_tiltBy (G : Kernel Ω₀ V) [IsMarkovKernel G] {w : Γ → V → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    Measurable fun q : Ω₀ × Γ => tiltBy (G q.1) (w q.2) := by
  classical
  let G' : Kernel (Ω₀ × Γ) V := G.comap Prod.fst measurable_fst
  let f : Ω₀ × Γ → V → ℝ := fun p v => w p.2 v
  have hf : Measurable (Function.uncurry f) :=
    hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {p | Integrable (f p) (G' p)} := by
    have h : {p | Integrable (f p) (G' p)} = {p | ∫⁻ v, ‖f p v‖ₑ ∂G' p < ⊤} := by
      ext p
      exact ⟨fun h => h.2, fun h => ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
    rw [h]
    exact measurableSet_lt (Measurable.lintegral_kernel_prod_right hf.enorm) measurable_const
  have hZ : Measurable fun p => ∫ v, f p v ∂G' p :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := G') hf.stronglyMeasurable).measurable
  let D : Ω₀ × Γ → V → ENNReal := fun p v => ENNReal.ofReal (f p v / ∫ w, f p w ∂G' p)
  have hD : Measurable (Function.uncurry D) := (hf.div (hZ.comp measurable_fst)).ennreal_ofReal
  have key : (fun q : Ω₀ × Γ => tiltBy (G q.1) (w q.2))
      = Kernel.piecewise hs (Kernel.withDensity G' D) G' := by
    funext p
    rw [Kernel.piecewise_apply, Kernel.withDensity_apply _ hD]
    rfl
  rw [key]
  exact Kernel.measurable _

/-- Reweighting by a function of the image is reweighting of the image. -/
theorem tiltBy_map {V' : Type*} [MeasurableSpace V'] (G : Measure V) {p : V → V'}
    (hp : Measurable p) {u : V' → ℝ} (hu : Measurable u) :
    (tiltBy G fun v => u (p v)).map p = tiltBy (G.map p) u := by
  have h1 : Integrable u (G.map p) ↔ Integrable (fun v => u (p v)) G :=
    integrable_map_measure hu.aestronglyMeasurable hp.aemeasurable
  unfold tiltBy
  by_cases h : Integrable (fun v => u (p v)) G
  · rw [ite_eq_left h, ite_eq_left (h1.2 h),
      integral_map hp.aemeasurable hu.aestronglyMeasurable]
    have hd : Measurable fun v' => ENNReal.ofReal (u v' / ∫ v, u (p v) ∂G) :=
      (hu.div_const _).ennreal_ofReal
    ext s hs
    rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs), withDensity_apply _ hs,
      setLIntegral_map hs hd hp]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]

end Tilt

/-! ## The joint law of the typed limit system -/

section Law

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace Γ] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem typedWeight_pos (β : ℝ) (z : E → Γ → ℝ) (g : Γ) (w : E × E) : 0 < typedWeight β z g w :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem measurable_typedWeight (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measurable (Function.uncurry (typedWeight β z)) := by
  have h1 : Measurable fun q : Γ × E × E => z q.2.1 q.1 :=
    hz.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  exact ((isTiltWeight_radial (E := E) β).meas.comp (measurable_fst.comp measurable_snd)).mul
    (Real.measurable_cosh.comp (measurable_const.mul h1))

/-- The reweighted random law of one type, as a kernel. -/
noncomputable def typedTiltKernel (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ)
    {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2) : Kernel (Ω₀ × Γ) (E × E) where
  toFun q := typedTilt G β z q
  measurable' := measurable_tiltBy G (measurable_typedWeight β hz)

instance isMarkovKernel_typedTiltKernel (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ)
    {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    IsMarkovKernel (typedTiltKernel G β hz) :=
  ⟨fun q => isProbabilityMeasure_tiltBy _ (typedWeight_pos β z q.2)⟩

variable (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)]
  (Q₀ : Measure Ω₀) (γ : Measure Γ) {z : E → Γ → ℝ}

/-- One draw of both types. -/
noncomputable def typedPairKernel (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Kernel (Ω₀ × Γ) ((E × E) × (E × E)) :=
  typedTiltKernel (G false) (β false) hz ×ₖ typedTiltKernel (G true) (β true) hz

instance isMarkovKernel_typedPairKernel (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    IsMarkovKernel (typedPairKernel β G hz) := by
  unfold typedPairKernel
  infer_instance

/-- The joint law of the environment, the field, and the samples of all labels. -/
noncomputable def typedLaw (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measure ((Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) :=
  sampleLaw (Q₀.prod γ) (typedPairKernel β G hz)

instance isProbabilityMeasure_typedLaw [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ]
    (hz : Measurable fun p : E × Γ => z p.1 p.2) : IsProbabilityMeasure (typedLaw β G Q₀ γ hz) := by
  unfold typedLaw
  infer_instance

theorem typedPairKernel_apply (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) :
    typedPairKernel β G hz q =
      (typedTilt (G false) (β false) z q).prod (typedTilt (G true) (β true) z q) :=
  Kernel.prod_apply _ _ q

variable {β G Q₀ γ}

/-- **`typedMean` is the integral with respect to `typedLaw`.** -/
theorem typedMean_eq_integral [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ]
    (hz : Measurable fun p : E × Γ => z p.1 p.2)
    {f : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ}
    (hf : Integrable (fun p => f p.1 p.2) (typedLaw β G Q₀ γ hz)) :
    typedMean β G Q₀ γ z f = ∫ p, f p.1 p.2 ∂typedLaw β G Q₀ γ hz := by
  unfold typedLaw at hf ⊢
  rw [sampleLaw_integral hf]
  simp_rw [typedPairKernel_apply]
  rfl

end Law

/-! ## The labels of one type -/

section Same

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The random law of the first coordinate. -/
noncomputable def fstKernel (G : Kernel Ω₀ (E × E)) : Kernel Ω₀ E := G.map Prod.fst

instance isMarkovKernel_fstKernel (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] :
    IsMarkovKernel (fstKernel G) :=
  Kernel.IsMarkovKernel.map G measurable_fst

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem fstKernel_apply (G : Kernel Ω₀ (E × E)) (ω : Ω₀) : fstKernel G ω = (G ω).map Prod.fst :=
  Kernel.map_apply G measurable_fst ω

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- The one-temperature field of the type with inverse temperature `β` is jointly measurable. -/
theorem measurable_const_field {z : E → Γ → ℝ} (β : ℝ)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measurable fun p : E × Γ => (fun v g => β * z v g) p.1 p.2 :=
  measurable_const.mul hz

/-- The first coordinate of the reweighted law is the reweighted first coordinate. -/
theorem typedTilt_map_fst (G : Kernel Ω₀ (E × E)) (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) :
    (typedTilt G β z q).map Prod.fst =
      tiltMeasure (fstKernel G q.1) (radial β) fun v => β * z v q.2 := by
  have hu : Measurable fun v : E => radial β v * Real.cosh (β * z v q.2) :=
    (isTiltWeight_radial (E := E) β).meas.mul (Real.measurable_cosh.comp
      (measurable_const.mul (hz.comp (measurable_id.prodMk measurable_const))))
  rw [fstKernel_apply]
  exact tiltBy_map (G q.1) measurable_fst hu

/-- The first coordinates of the samples of type `a`. -/
def typeVec {V : Type*} (a : Bool) (v : ℕ → (V × V) × (V × V)) : ℕ → V :=
  fun i => (tsample v (a, i)).1

/-- The coordinate of one draw of both types that belongs to the type `a`. -/
def typeCoord {V : Type*} (a : Bool) (w : V × V) : V := if a then w.2 else w.1

theorem measurable_typeCoord {V : Type*} [MeasurableSpace V] (a : Bool) :
    Measurable (typeCoord a : V × V → V) := by
  cases a
  · exact measurable_fst
  · exact measurable_snd

theorem tsample_eq {V : Type*} (v : ℕ → V × V) (l : TLabel) :
    tsample v l = typeCoord l.1 (v l.2) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_typeVec (a : Bool) : Measurable (typeVec (V := E) a) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp ((measurable_typeCoord a).comp (measurable_pi_apply i))

theorem prod_map_typeCoord {V : Type*} [MeasurableSpace V] (P : Bool → Measure V)
    [∀ a, IsProbabilityMeasure (P a)] (a : Bool) :
    ((P false).prod (P true)).map (typeCoord a) = P a := by
  cases a
  · exact measurePreserving_fst.map_eq
  · exact measurePreserving_snd.map_eq

variable {β : Bool → ℝ} {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]
  {z : E → Γ → ℝ}

omit [MeasurableSpace Γ] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem isProbabilityMeasure_typedTilt (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ)
    (z : E → Γ → ℝ) (q : Ω₀ × Γ) : IsProbabilityMeasure (typedTilt G β z q) :=
  isProbabilityMeasure_tiltBy _ (typedWeight_pos β z q.2)

/-- The law of the first coordinates of the labels of type `a`, given the environment. -/
theorem iid_map_typeVec (a : Bool) (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) :
    (Measure.infinitePi fun _ : ℕ => (typedTilt (G false) (β false) z q).prod
        (typedTilt (G true) (β true) z q)).map (typeVec a) =
      Measure.infinitePi fun _ : ℕ =>
        tiltKernel (fstKernel (G a)) (radial (β a)) (fun v g => β a * z v g)
          (isTiltWeight_radial (β a)).meas (measurable_const_field (β a) hz) q := by
  have hP (b : Bool) := isProbabilityMeasure_typedTilt (G b) (β b) z q
  have hm : Measurable fun w : (E × E) × (E × E) => (typeCoord a w).1 :=
    measurable_fst.comp (measurable_typeCoord a)
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => (typedTilt (G false) (β false) z q).prod
    (typedTilt (G true) (β true) z q)) (fun _ => hm)
  refine h.trans ?_
  congr 1
  funext _
  rw [tiltKernel_apply, ← typedTilt_map_fst (G a) (β a) hz q,
    ← prod_map_typeCoord (fun b => typedTilt (G b) (β b) z q) a,
    Measure.map_map measurable_fst (measurable_typeCoord a)]
  rfl

variable (β G Q₀ γ) in
/-- The one-temperature law of the first coordinates of the labels of type `a`. -/
noncomputable abbrev typeLaw (hz : Measurable fun p : E × Γ => z p.1 p.2) (a : Bool) :
    Measure ((Ω₀ × Γ) × (ℕ → E)) :=
  cavityLaw (fstKernel (G a)) Q₀ γ (isTiltWeight_radial (β a)) (Y := fun v g => β a * z v g)
    (measurable_const_field (β a) hz)

/-- **The labels of type `a`**: the mean of a function of their first coordinates is the mean under
the one-temperature law. -/
theorem typedMean_type (a : Bool) (hz : Measurable fun p : E × Γ => z p.1 p.2)
    {F : (Ω₀ × Γ) × (ℕ → E) → ℝ} (hF : Measurable F)
    (hi : Integrable F (typeLaw β G Q₀ γ hz a)) :
    typedMean β G Q₀ γ z (fun q v => F (q, typeVec a v)) = ∫ p, F p ∂typeLaw β G Q₀ γ hz a := by
  have hk := isMarkovKernel_tiltKernel (fstKernel (G a)) (isTiltWeight_radial (E := E) (β a))
    (Y := fun v g => β a * z v g) (measurable_const_field (β a) hz)
  unfold typeLaw cavityLaw at hi ⊢
  rw [sampleLaw_integral hi]
  unfold typedMean
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h1 : Measurable fun u : ℕ → E => F (q, u) := hF.comp measurable_prodMk_left
  dsimp only
  rw [← iid_map_typeVec a hz q, integral_map (measurable_typeVec a).aemeasurable
    h1.aestronglyMeasurable]

end Same

end KacSpinGlass.Limit.TypedBasic
