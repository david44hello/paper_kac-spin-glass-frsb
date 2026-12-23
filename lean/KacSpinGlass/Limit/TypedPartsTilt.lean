-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TiltIBP
public import KacSpinGlass.Limit.TypedPartsBase
public import KacSpinGlass.Limit.TypedPartsField
public import KacSpinGlass.Limit.TypedPartsSample

/-!
# The typed reweighted laws and their densities

* `firstLaw G`: the law of the first coordinate, which carries the field.
* `tiltLaw`: the law of all typed samples from the reweighted laws, `baseKer`: from the laws `G a`.
* `typedW`: the density of finitely many samples of `tiltLaw` with respect to `baseKer`.
* `integral_tiltLaw`, `integrable_tiltLaw_iff`: the density formula for a fixed environment and
  field.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## Reweighting by a positive function -/

section TiltBy

variable {V : Type*} [MeasurableSpace V] (G : Measure V) [IsProbabilityMeasure G] {w : V → ℝ}

theorem tiltBy_of_integrable (hi : Integrable w G) :
    tiltBy G w = G.withDensity fun v => ENNReal.ofReal (w v / ∫ v', w v' ∂G) := by
  rw [tiltBy, ite_eq_left hi]

theorem tiltBy_absolutelyContinuous (w : V → ℝ) : tiltBy G w ≪ G := by
  unfold tiltBy
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

theorem isProbabilityMeasure_tiltBy (hw : ∀ v, 0 < w v) : IsProbabilityMeasure (tiltBy G w) := by
  unfold tiltBy
  split_ifs with h
  · have hZ : 0 < ∫ v, w v ∂G := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hw v).le) h).2 ?_
      rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun v => (hw v).ne']
      simp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Filter.Eventually.of_forall fun v => (div_pos (hw v) hZ).le), integral_div,
      div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

end TiltBy

section System

variable {Ω₀ Γ E ι : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype ι]

/-! ## The first coordinate -/

/-- The law of the first coordinate. -/
noncomputable def firstLaw (G : Kernel Ω₀ (E × E)) : Kernel Ω₀ E := G.map Prod.fst

instance isMarkovKernel_firstLaw (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] :
    IsMarkovKernel (firstLaw G) := Kernel.IsMarkovKernel.map G measurable_fst

theorem firstLaw_apply (G : Kernel Ω₀ (E × E)) (ω : Ω₀) :
    firstLaw G ω = (G ω).map Prod.fst := Kernel.map_apply G measurable_fst ω

theorem ae_firstLaw {G : Kernel Ω₀ (E × E)} {ω : Ω₀} (hG : ∀ᵐ w ∂G ω, ‖w.1‖ ≤ 1) :
    ∀ᵐ w ∂firstLaw G ω, ‖w‖ ≤ 1 := by
  rw [firstLaw_apply, ae_map_iff measurable_fst.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  exact hG

theorem parts_typedWeight_pos (β : ℝ) (z : E → Γ → ℝ) (g : Γ) (w : E × E) :
    0 < typedWeight β z g w := mul_pos (Real.exp_pos _) (Real.cosh_pos _)

variable {z : E → Γ → ℝ}

theorem measurable_section (hz : Measurable fun p : E × Γ => z p.1 p.2) (g : Γ) :
    Measurable fun w => z w g := hz.comp (measurable_id.prodMk measurable_const)

theorem tiltZ_firstLaw (G : Kernel Ω₀ (E × E)) (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (β : ℝ) (ω : Ω₀) (g : Γ) :
    tiltZ (firstLaw G ω) (radial β) (fun w => β * z w g) = ∫ w, typedWeight β z g w ∂G ω := by
  have hm : Measurable fun w : E => radial β w * Real.cosh (β * z w g) :=
    (isTiltWeight_radial β).meas.mul
      (Real.measurable_cosh.comp ((measurable_section hz g).const_mul β))
  rw [tiltZ, firstLaw_apply, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem tiltD_firstLaw (G : Kernel Ω₀ (E × E)) (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (β : ℝ) (ω : Ω₀) (g : Γ) {k : E → ℝ} (hk : Measurable k) :
    tiltD (firstLaw G ω) (radial β) (fun w => β * z w g) k
      = ∫ w, radial β w.1 * (k w.1 * Real.sinh (β * z w.1 g)) ∂G ω := by
  have hm : Measurable fun w : E => radial β w * (k w * Real.sinh (β * z w g)) :=
    (isTiltWeight_radial β).meas.mul (hk.mul
      (Real.measurable_sinh.comp ((measurable_section hz g).const_mul β)))
  rw [tiltD, firstLaw_apply, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]

/-! ## The laws of all samples -/

instance isProbabilityMeasure_typedTilt (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ)
    (z : E → Γ → ℝ) (q : Ω₀ × Γ) : IsProbabilityMeasure (typedTilt G β z q) :=
  isProbabilityMeasure_tiltBy _ (parts_typedWeight_pos β z q.2)

/-- The law of all samples for a fixed environment and field. -/
noncomputable def tiltLaw (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) (z : E → Γ → ℝ)
    (q : Ω₀ × Γ) : Measure (ℕ → (E × E) × (E × E)) :=
  typedLaw fun b => typedTilt (G b) (β b) z q

theorem typedMean_eq (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) (Q₀ : Measure Ω₀)
    (γ : Measure Γ) (z : E → Γ → ℝ) (f : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ) :
    typedMean β G Q₀ γ z f = ∫ q, ∫ v, f q v ∂tiltLaw β G z q ∂(Q₀.prod γ) := rfl

variable (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)]

/-- The law of all samples from the laws `G a ω`. -/
noncomputable def baseKer : Kernel Ω₀ (ℕ → (E × E) × (E × E)) := iidKernel (G false ×ₖ G true)

instance isMarkovKernel_baseKer : IsMarkovKernel (baseKer G) :=
  inferInstanceAs (IsMarkovKernel (iidKernel _))

theorem baseKer_apply (ω : Ω₀) : baseKer G ω = typedLaw fun b => G b ω := by
  change (Measure.infinitePi fun _ : ℕ => (G false ×ₖ G true) ω) = _
  rw [Kernel.prod_apply]
  rfl

/-! ## The density -/

variable (β : Bool → ℝ)

/-- The density of `typedTilt (G b)` with respect to `G b`. -/
noncomputable def typedDens (z : E → Γ → ℝ) (q : Ω₀ × Γ) (b : Bool) (w : E × E) : ℝ :=
  typedWeight (β b) z q.2 w / ∫ w', typedWeight (β b) z q.2 w' ∂G b q.1

/-- The density of the samples of finitely many labels with the types `τ l`. -/
noncomputable def typedW (z : E → Γ → ℝ) (τ : ι → Bool) (q : Ω₀ × Γ) (u : ι → E × E) : ℝ :=
  partsW (fun l => firstLaw (G (τ l)) q.1) (fun l => radial (β (τ l)))
    (scaledField (fun l => β (τ l)) z q.2) fun l => (u l).1

theorem typedDens_nonneg (z : E → Γ → ℝ) (q : Ω₀ × Γ) (b : Bool) (w : E × E) :
    0 ≤ typedDens G β z q b w :=
  div_nonneg (parts_typedWeight_pos _ _ _ _).le (integral_nonneg fun _ =>
      (parts_typedWeight_pos _ _ _ _).le)

theorem measurable_typedDens (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) (b : Bool) :
    Measurable (typedDens G β z q b) :=
  (((isTiltWeight_radial (β b)).meas.comp measurable_fst).mul (Real.measurable_cosh.comp
    (((measurable_section hz q.2).comp measurable_fst).const_mul (β b)))).div_const _

theorem prod_typedDens (hz : Measurable fun p : E × Γ => z p.1 p.2) (τ : ι → Bool) (q : Ω₀ × Γ)
    (u : ι → E × E) : ∏ l, typedDens G β z q (τ l) (u l) = typedW G β z τ q u :=
  Finset.prod_congr rfl fun l _ => by
    rw [typedDens, ← tiltZ_firstLaw (G (τ l)) hz (β (τ l)) q.1 q.2]
    rfl

/-- The weights of both types are integrable. -/
def GoodEnv (z : E → Γ → ℝ) (q : Ω₀ × Γ) : Prop :=
  ∀ b, Integrable (typedWeight (β b) z q.2) (G b q.1)

variable {G β}

theorem GoodEnv.tilt_eq {q : Ω₀ × Γ} (hq : GoodEnv G β z q) (b : Bool) :
    typedTilt (G b) (β b) z q
      = (G b q.1).withDensity fun w => ENNReal.ofReal (typedDens G β z q b w) :=
  tiltBy_of_integrable _ (hq b)

theorem GoodEnv.tiltLaw_eq {q : Ω₀ × Γ} (hq : GoodEnv G β z q) : tiltLaw β G z q
    = typedLaw fun b => (G b q.1).withDensity fun w => ENNReal.ofReal (typedDens G β z q b w) :=
  congrArg typedLaw (funext hq.tilt_eq)

theorem GoodEnv.prob {q : Ω₀ × Γ} (hq : GoodEnv G β z q) (b : Bool) : IsProbabilityMeasure
    ((G b q.1).withDensity fun w => ENNReal.ofReal (typedDens G β z q b w)) :=
  hq.tilt_eq b ▸ inferInstance

/-- **The density formula** for a fixed environment and field. -/
theorem integral_tiltLaw (hz : Measurable fun p : E × Γ => z p.1 p.2) {q : Ω₀ × Γ}
    (hq : GoodEnv G β z q) {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → E × E) → ℝ}
    (hH : Measurable H) :
    ∫ v, H (fun l => tsample v (t l)) ∂tiltLaw β G z q
      = ∫ v, typedW G β z (fun l => (t l).1) q (fun l => tsample v (t l))
          * H (fun l => tsample v (t l)) ∂baseKer G q.1 := by
  have := hq.prob
  rw [hq.tiltLaw_eq, integral_typedLaw_density (fun b => G b q.1) (measurable_typedDens G β hz q)
    (typedDens_nonneg G β z q) ht hH, baseKer_apply]
  simp only [← prod_typedDens G β hz]

theorem integrable_tiltLaw_iff (hz : Measurable fun p : E × Γ => z p.1 p.2) {q : Ω₀ × Γ}
    (hq : GoodEnv G β z q) {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → E × E) → ℝ}
    (hH : Measurable H) :
    Integrable (fun v => H fun l => tsample v (t l)) (tiltLaw β G z q)
      ↔ Integrable (fun v => typedW G β z (fun l => (t l).1) q (fun l => tsample v (t l))
          * H fun l => tsample v (t l)) (baseKer G q.1) := by
  have := hq.prob
  rw [hq.tiltLaw_eq, integrable_typedLaw_density (fun b => G b q.1)
    (measurable_typedDens G β hz q) (typedDens_nonneg G β z q) ht hH, baseKer_apply]
  simp only [← prod_typedDens G β hz]

/-- The mean of a further sample is `D / Z`. -/
theorem integral_typedTilt (hz : Measurable fun p : E × Γ => z p.1 p.2) {q : Ω₀ × Γ}
    (hq : GoodEnv G β z q) (b : Bool) {k : E → ℝ} (hk : Measurable k) :
    ∫ w, k w.1 * Real.tanh (β b * z w.1 q.2) ∂typedTilt (G b) (β b) z q
      = tiltD (firstLaw (G b) q.1) (radial (β b)) (fun w => β b * z w q.2) k
        / tiltZ (firstLaw (G b) q.1) (radial (β b)) fun w => β b * z w q.2 := by
  rw [hq.tilt_eq b, integral_withDensity_eq_integral_toReal_smul
    (measurable_typedDens G β hz q b).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    tiltZ_firstLaw _ hz, tiltD_firstLaw _ hz _ _ _ hk, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have h1 := (Real.cosh_pos (β b * z w.1 q.2)).ne'
  change (ENNReal.ofReal (typedDens G β z q b w)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (typedDens_nonneg G β z q b w)]
  simp only [smul_eq_mul, typedDens, typedWeight]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-! ## Measurability of the density -/

theorem measurable_scaled (hz : Measurable fun p : E × Γ => z p.1 p.2) (t : ℝ) :
    Measurable fun p : E × Γ => t * z p.1 p.2 := hz.const_mul t

theorem measurable_first (l : ι) :
    Measurable fun p : (Ω₀ × Γ) × (ι → E × E) => (p.2 l).1 :=
  measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)

theorem measurable_label_field (hz : Measurable fun p : E × Γ => z p.1 p.2) (t : ℝ) (l : ι) :
    Measurable fun p : (Ω₀ × Γ) × (ι → E × E) => t * z (p.2 l).1 p.1.2 :=
  (measurable_scaled hz t).comp (f := fun p : (Ω₀ × Γ) × (ι → E × E) => ((p.2 l).1, p.1.2))
    ((measurable_first l).prodMk (measurable_snd.comp measurable_fst))

theorem measurable_typedW (hz : Measurable fun p : E × Γ => z p.1 p.2) (τ : ι → Bool) :
    Measurable fun p : (Ω₀ × Γ) × (ι → E × E) => typedW G β z τ p.1 p.2 :=
  Finset.measurable_prod _ fun l _ => (((isTiltWeight_radial (β (τ l))).meas.comp
    (measurable_first l)).mul (Real.measurable_cosh.comp (measurable_label_field hz _ l))).div
      ((measurable_tiltZ (firstLaw (G (τ l))) (isTiltWeight_radial (β (τ l))).meas
        (Y := fun w g => β (τ l) * z w g) (measurable_scaled hz (β (τ l)))).comp measurable_fst)

/-- The quotients `D / Z` depend measurably on the environment, the field and the samples. -/
theorem measurable_typedQ (hz : Measurable fun p : E × Γ => z p.1 p.2) (b : Bool) (s : ℝ) (i : ι) :
    Measurable fun p : (Ω₀ × Γ) × (ι → E × E) =>
      tiltD (firstLaw (G b) p.1.1) (radial (β b)) (fun w => β b * z w p.1.2)
        (fun w => s * ⟪(p.2 i).1, w⟫)
        / tiltZ (firstLaw (G b) p.1.1) (radial (β b)) fun w => β b * z w p.1.2 := by
  have h1 : Measurable fun p : (Ω₀ × Γ) × (ι → E × E) => (p.1, fun _ : Fin 1 => (p.2 i).1) :=
    measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_first i)
  have h2 := (measurable_tiltD_eval (firstLaw (G b)) (isTiltWeight_radial (β b))
    (Y := fun w g => β b * z w g) (measurable_scaled hz (β b)) (0 : Fin 1)).comp h1
  have h0 : Measurable fun p : (Ω₀ × Γ) × (ι → E × E) => p.1 := measurable_fst
  have h3 := (measurable_tiltZ (firstLaw (G b)) (isTiltWeight_radial (β b)).meas
    (Y := fun w g => β b * z w g) (measurable_scaled hz (β b))).comp h0
  simp only [← mul_tiltD]
  exact (h2.const_mul s).div h3

end System

end KacSpinGlass.Limit
