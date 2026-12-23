-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Tilt
public import Mathlib.Probability.ConditionalProbability

/-!
# Restriction of the cavity law to a set of vectors

`B` is a set of vectors on which the weight `a` is constant, for example a sphere for a radial
weight. `sphereEnv Q G B` is the law of the environment conditioned on `G ω B > 0`, and
`condKernel G hB ω` is the law `G ω` conditioned on `B`.

* `tilt_cond`: conditioning on `B` commutes with the reweighting, and the weight `a` drops out.
* `sphere_restrict`: the cavity law of the restricted objects is a reweighting of the cavity law.
* `ae_tilt_pos_iff`: the reweighted law charges `B` exactly where `G ω` does.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## One law -/

section One

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {a y : E → ℝ} {B : Set E}

theorem measurable_dens (ha : Measurable a) (hy : Measurable y) (z : ℝ) :
    Measurable fun v => ENNReal.ofReal (a v * Real.cosh (y v) / z) :=
  ((ha.mul (Real.measurable_cosh.comp hy)).div_const _).ennreal_ofReal

theorem tiltMeasure_of_integrable (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) :
    tiltMeasure μ a y
      = μ.withDensity fun v => ENNReal.ofReal (a v * Real.cosh (y v) / tiltZ μ a y) := by
  rw [tiltMeasure, ite_eq_left hi]

theorem tiltZ_pos (ha : IsTiltWeight a) (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) :
    0 < tiltZ μ a y := by
  have hpos : ∀ v, 0 < a v * Real.cosh (y v) := fun v => mul_pos (ha.pos v) (Real.cosh_pos _)
  refine (integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) hi).2 ?_
  rw [show Function.support (fun v => a v * Real.cosh (y v)) = Set.univ from
    Set.eq_univ_of_forall fun v => (hpos v).ne']
  simp

theorem tiltMeasure_absolutelyContinuous : tiltMeasure μ a y ≪ μ := by
  by_cases hi : Integrable (fun v => a v * Real.cosh (y v)) μ
  · rw [tiltMeasure_of_integrable hi]; exact withDensity_absolutelyContinuous _ _
  · rw [tiltMeasure, ite_eq_right hi]

theorem absolutelyContinuous_tiltMeasure (ha : IsTiltWeight a) (hy : Measurable y) :
    μ ≪ tiltMeasure μ a y := by
  by_cases hi : Integrable (fun v => a v * Real.cosh (y v)) μ
  · rw [tiltMeasure_of_integrable hi]
    refine withDensity_absolutelyContinuous' (measurable_dens ha.meas hy _).aemeasurable
      (.of_forall fun v => ?_)
    exact (ENNReal.ofReal_pos.2 (div_pos (mul_pos (ha.pos v) (Real.cosh_pos _))
      (tiltZ_pos ha hi))).ne'
  · rw [tiltMeasure, ite_eq_right hi]

theorem tiltMeasure_eq_zero_iff (ha : IsTiltWeight a) (hy : Measurable y) :
    tiltMeasure μ a y B = 0 ↔ μ B = 0 :=
  ⟨fun h => absolutelyContinuous_tiltMeasure ha hy h, fun h => tiltMeasure_absolutelyContinuous h⟩

/-- Two probability measures that are multiples of one measure are equal. -/
theorem eq_of_smul {ρ ν ν' : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {c c' : ℝ≥0∞} (h : ν = c • ρ) (h' : ν' = c' • ρ) : ν = ν' := by
  have h1 : c * ρ Set.univ = 1 := by simpa [h] using measure_univ (μ := ν)
  have h2 : c' * ρ Set.univ = 1 := by simpa [h'] using measure_univ (μ := ν')
  have h3 : c = c' := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.eq_inv_of_mul_eq_one_left h2]
  rw [h, h', h3]

theorem integrable_cosh_cond (hB : MeasurableSet B) {α : ℝ} (hα : 0 < α) (hc : ∀ v ∈ B, a v = α)
    (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) (h0 : μ B ≠ 0) :
    Integrable (fun v => 1 * Real.cosh (y v)) (μ[|B]) := by
  have h1 : IntegrableOn (fun v => a v * Real.cosh (y v)) B μ := hi.integrableOn
  have h2 : IntegrableOn (fun v => 1 * Real.cosh (y v)) B μ := by
    refine (h1.const_mul α⁻¹).congr ?_
    filter_upwards [ae_restrict_mem hB] with v hv
    rw [hc v hv, ← mul_assoc, inv_mul_cancel₀ hα.ne']
  exact Integrable.smul_measure h2 (ENNReal.inv_ne_top.2 h0)

/-- Conditioning on `B` commutes with the reweighting, and a weight that is constant on `B` drops
out. -/
theorem tilt_cond (ha : IsTiltWeight a) (hy : Measurable y) (hB : MeasurableSet B) {α : ℝ}
    (hc : ∀ v ∈ B, a v = α) (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) (h0 : μ B ≠ 0) :
    tiltMeasure (μ[|B]) (fun _ => 1) y = (tiltMeasure μ a y)[|B] := by
  have hα : 0 < α := by
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero h0
    exact hc v hv ▸ ha.pos v
  have hp := isProbabilityMeasure_tiltMeasure μ (y := y) ha.pos
  have hp1 : IsProbabilityMeasure (μ[|B]) := cond_isProbabilityMeasure h0
  have hp2 : IsProbabilityMeasure ((tiltMeasure μ a y)[|B]) :=
    cond_isProbabilityMeasure fun h => h0 ((tiltMeasure_eq_zero_iff ha hy).1 h)
  have hp3 := isProbabilityMeasure_tiltMeasure (μ[|B]) (a := fun _ => 1) (y := y)
    fun _ => one_pos
  have hcosh : Measurable fun v => ENNReal.ofReal (Real.cosh (y v)) :=
    (Real.measurable_cosh.comp hy).ennreal_ofReal
  refine eq_of_smul (ρ := (μ.restrict B).withDensity fun v => ENNReal.ofReal (Real.cosh (y v)))
    (c := ENNReal.ofReal (tiltZ (μ[|B]) (fun _ => 1) y)⁻¹ * (μ B)⁻¹)
    (c' := (tiltMeasure μ a y B)⁻¹ * ENNReal.ofReal (α / tiltZ μ a y)) ?_ ?_
  · rw [tiltMeasure_of_integrable (integrable_cosh_cond hB hα hc hi h0), mul_smul]
    have h1 : (fun v => ENNReal.ofReal (1 * Real.cosh (y v) / tiltZ (μ[|B]) (fun _ => 1) y))
        = ENNReal.ofReal (tiltZ (μ[|B]) (fun _ => 1) y)⁻¹
          • fun v => ENNReal.ofReal (Real.cosh (y v)) := by
      funext v
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2
        (tiltZ_nonneg isTiltWeight_one)), one_mul, div_eq_inv_mul]
    rw [h1, withDensity_smul _ hcosh, ProbabilityTheory.cond, withDensity_smul_measure]
  · rw [ProbabilityTheory.cond, mul_smul]
    congr 1
    rw [tiltMeasure_of_integrable hi, restrict_withDensity hB, ← withDensity_smul _ hcosh]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hB] with v hv
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (div_nonneg hα.le (tiltZ_nonneg ha)),
      hc v hv, div_mul_eq_mul_div]

/-- `n` independent draws from a conditioned law. -/
theorem pi_cond {ν : Measure E} [IsProbabilityMeasure ν] (hB : MeasurableSet B) (h0 : ν B ≠ 0)
    (n : ℕ) : (Measure.pi fun _ : Fin n => ν[|B])
      = (Measure.pi fun _ : Fin n => ν).withDensity
          fun v => ∏ l, B.indicator (fun _ => (ν B)⁻¹) (v l) := by
  have h1 : ν[|B] = ν.withDensity (B.indicator fun _ => (ν B)⁻¹) := by
    rw [withDensity_indicator hB, withDensity_const, ProbabilityTheory.cond]
  have hp1 : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure h0
  rw [h1] at hp1 ⊢
  exact pi_withDensity ν (measurable_const.indicator hB) n

theorem integral_pi_cond {ν : Measure E} [IsProbabilityMeasure ν] (hB : MeasurableSet B)
    (h0 : ν B ≠ 0) {n : ℕ} (F : (Fin n → E) → ℝ) :
    ∫ v, F v ∂(Measure.pi fun _ : Fin n => ν[|B])
      = ∫ v, F v * ((∏ l, B.indicator (fun _ => (1 : ℝ)) (v l)) * (ν.real B ^ n)⁻¹)
          ∂(Measure.pi fun _ : Fin n => ν) := by
  have hm : Measurable fun v : Fin n → E => ∏ l, B.indicator (fun _ => (ν B)⁻¹) (v l) :=
    Finset.measurable_prod _ fun l _ => (measurable_const.indicator hB).comp (measurable_pi_apply l)
  have hf : ∀ x : E, (B.indicator (fun _ => (ν B)⁻¹) x).toReal
      = B.indicator (fun _ => (1 : ℝ)) x * (ν.real B)⁻¹ := fun x => by
    by_cases hx : x ∈ B <;> simp [hx, Measure.real, ENNReal.toReal_inv]
  have hlt : ∀ x : E, B.indicator (fun _ => (ν B)⁻¹) x < ∞ := fun x => by
    by_cases hx : x ∈ B
    · simpa [hx] using pos_iff_ne_zero.2 h0
    · simp [hx]
  rw [pi_cond hB h0, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun v => ENNReal.prod_lt_top fun l _ => hlt _)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [ENNReal.toReal_prod, hf, Finset.prod_mul_distrib, smul_eq_mul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  ring

end One

/-! ## The restricted environment and the restricted random law -/

section Restrict

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The random law conditioned on `B`; `G ω` itself where `G ω B = 0`. -/
noncomputable def condKernel (G : Kernel Ω₀ E) [IsMarkovKernel G] {B : Set E}
    (hB : MeasurableSet B) : Kernel Ω₀ E where
  toFun ω := open Classical in if G ω B = 0 then G ω else (G ω)[|B]
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : (fun ω => (if G ω B = 0 then G ω else (G ω)[|B]) s)
        = fun ω => if G ω B = 0 then G ω s else (G ω B)⁻¹ * G ω (B ∩ s) := by
      funext ω
      split_ifs
      · rfl
      · exact cond_apply hB _ _
    rw [h]
    exact Measurable.ite (G.measurable_coe hB (measurableSet_singleton 0)) (G.measurable_coe hs)
      ((G.measurable_coe hB).inv.mul (G.measurable_coe (hB.inter hs)))

/-- The law of the environment, conditioned on `G ω B > 0`. -/
noncomputable def sphereEnv (Q : Measure Ω₀) (G : Kernel Ω₀ E) (B : Set E) : Measure Ω₀ :=
  Q[|{ω | 0 < G ω B}]

variable {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
  {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ} {B : Set E}

theorem condKernel_apply_of_pos (hB : MeasurableSet B) {ω : Ω₀} (h : G ω B ≠ 0) :
    condKernel G hB ω = (G ω)[|B] := by
  classical
  change (if G ω B = 0 then G ω else (G ω)[|B]) = _
  rw [ite_eq_right h]

theorem condKernel_apply_of_eq_zero (hB : MeasurableSet B) {ω : Ω₀} (h : G ω B = 0) :
    condKernel G hB ω = G ω := by
  classical
  change (if G ω B = 0 then G ω else (G ω)[|B]) = _
  rw [ite_eq_left h]

instance (hB : MeasurableSet B) : IsMarkovKernel (condKernel G hB) := by
  refine ⟨fun ω => ?_⟩
  by_cases h : G ω B = 0
  · rw [condKernel_apply_of_eq_zero hB h]; infer_instance
  · rw [condKernel_apply_of_pos hB h]; exact cond_isProbabilityMeasure h

theorem measurableSet_charge (G : Kernel Ω₀ E) (hB : MeasurableSet B) :
    MeasurableSet {ω | 0 < G ω B} :=
  measurableSet_lt measurable_const (G.measurable_coe hB)

theorem isProbabilityMeasure_sphereEnv (hp : Q {ω | 0 < G ω B} ≠ 0) :
    IsProbabilityMeasure (sphereEnv Q G B) := cond_isProbabilityMeasure hp

theorem ae_sphereEnv_pos (hB : MeasurableSet B) : ∀ᵐ ω ∂sphereEnv Q G B, 0 < G ω B :=
  ae_cond_mem (measurableSet_charge G hB)

/-- Under the restricted law the vectors lie in `B`. -/
theorem ae_condKernel_mem (hB : MeasurableSet B) :
    ∀ᵐ ω ∂sphereEnv Q G B, ∀ᵐ v ∂condKernel G hB ω, v ∈ B := by
  filter_upwards [ae_sphereEnv_pos hB] with ω hω
  rw [condKernel_apply_of_pos hB hω.ne']
  exact ae_cond_mem hB

/-- The unit ball hypothesis passes to the restricted law. -/
theorem ae_condKernel_ball (hB : MeasurableSet B) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) :
    ∀ᵐ ω ∂sphereEnv Q G B, ∀ᵐ v ∂condKernel G hB ω, ‖v‖ ≤ 1 := by
  have h1 : ∀ᵐ ω ∂sphereEnv Q G B, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1 := cond_absolutelyContinuous.ae_le hball
  filter_upwards [ae_sphereEnv_pos hB, h1] with ω hω h2
  rw [condKernel_apply_of_pos hB hω.ne']
  exact cond_absolutelyContinuous.ae_le h2

/-- The reweighted law charges `B` where `G ω` does. -/
theorem tiltKernel_pos_iff (ha : IsTiltWeight a) (hY : Measurable fun p : E × Γ => Y p.1 p.2)
    (p : Ω₀ × Γ) : 0 < (tiltKernel G a Y ha.meas hY p).real B ↔ 0 < G p.1 B := by
  have hy : Measurable fun v => Y v p.2 := hY.comp (measurable_id.prodMk measurable_const)
  have hp := isProbabilityMeasure_tiltMeasure (G p.1) (y := fun v => Y v p.2) ha.pos
  rw [tiltKernel_apply, Measure.real, ENNReal.toReal_pos_iff, pos_iff_ne_zero, pos_iff_ne_zero,
    ne_eq, tiltMeasure_eq_zero_iff ha hy]
  exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩

theorem ae_tilt_pos_iff (ha : IsTiltWeight a) (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    ∀ᵐ p ∂Q.prod γ, 0 < (tiltKernel G a Y ha.meas hY p).real B ↔ 0 < G p.1 B :=
  .of_forall fun p => tiltKernel_pos_iff ha hY p

/-- An expectation over the restricted environment. -/
theorem integral_sphereEnv [SFinite γ] (hB : MeasurableSet B) (hp : Q {ω | 0 < G ω B} ≠ 0)
    (I : Ω₀ × Γ → ℝ) :
    Q.real {ω | 0 < G ω B} * ∫ p, I p ∂(sphereEnv Q G B).prod γ
      = ∫ p, {p : Ω₀ × Γ | 0 < G p.1 B}.indicator I p ∂Q.prod γ := by
  have hS := measurableSet_charge G hB
  have hS' : MeasurableSet {p : Ω₀ × Γ | 0 < G p.1 B} := hS.preimage measurable_fst
  have h1 : (sphereEnv Q G B).prod γ = (Q {ω | 0 < G ω B})⁻¹
      • (Q.prod γ).restrict {p : Ω₀ × Γ | 0 < G p.1 B} := by
    rw [sphereEnv, ProbabilityTheory.cond, Measure.prod_smul_left]
    congr 1
    conv_lhs => rw [← Measure.restrict_univ (μ := γ)]
    rw [Measure.prod_restrict]
    congr 1
    ext p
    simp
  rw [h1, integral_smul_measure, integral_indicator hS', ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc, Measure.real, mul_inv_cancel₀, one_mul]
  exact (ENNReal.toReal_pos hp (measure_ne_top _ _)).ne'

/-- The factor that turns the cavity law into the cavity law of the restricted objects: all `n`
vectors lie in `B`, over the `n`-th power of the conditional probability `w` of `B`; it is `0`
where `w = 0`. -/
noncomputable def sphereW (ν : Measure E) (B : Set E) (n : ℕ) (v : Fin n → E) : ℝ :=
  (∏ l, B.indicator (fun _ => (1 : ℝ)) (v l)) * (ν.real B ^ n)⁻¹
    * (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (ν.real B)

theorem sphereW_nonneg (ν : Measure E) (n : ℕ) (v : Fin n → E) : 0 ≤ sphereW ν B n v :=
  mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (inv_nonneg.2 (pow_nonneg measureReal_nonneg n)))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem measurable_sphereW {α : Type*} [MeasurableSpace α] (κ : Kernel α E) [IsMarkovKernel κ]
    (hB : MeasurableSet B) (n : ℕ) :
    Measurable fun q : α × (Fin n → E) => sphereW (κ q.1) B n q.2 := by
  have h1 : Measurable fun q : α × (Fin n → E) => (κ q.1).real B :=
    ((κ.measurable_coe hB).ennreal_toReal).comp measurable_fst
  exact ((Finset.measurable_prod _ fun l _ => (measurable_const.indicator hB).comp
    ((measurable_pi_apply l).comp measurable_snd)).mul (h1.pow_const n).inv).mul
    ((measurable_const.indicator measurableSet_Ioi).comp h1)

theorem integral_mul_sphereW {ν : Measure E} [IsProbabilityMeasure ν] (hB : MeasurableSet B)
    (h0 : ν B ≠ 0) {n : ℕ} (F : (Fin n → E) → ℝ) :
    ∫ v, F v * sphereW ν B n v ∂(Measure.pi fun _ : Fin n => ν)
      = ∫ v, F v ∂(Measure.pi fun _ : Fin n => ν[|B]) := by
  have hpos : ν.real B ∈ Set.Ioi (0 : ℝ) := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  rw [integral_pi_cond hB h0]
  simp only [sphereW, Set.indicator_of_mem hpos, mul_one]

theorem sphereW_eq_zero {ν : Measure E} (h0 : ν B = 0) {n : ℕ} (v : Fin n → E) :
    sphereW ν B n v = 0 := by
  simp [sphereW, Measure.real, h0]

theorem integrable_sphereW {ν : Measure E} [IsProbabilityMeasure ν] (hB : MeasurableSet B)
    (n : ℕ) : Integrable (sphereW ν B n) (Measure.pi fun _ : Fin n => ν) := by
  have h1 : Integrable (fun v : Fin n → E => ∏ l, B.indicator (fun _ => (1 : ℝ)) (v l))
      (Measure.pi fun _ : Fin n => ν) :=
    Integrable.fintype_prod fun _ => (integrable_const (1 : ℝ)).indicator hB
  exact (h1.mul_const _).mul_const _

theorem integral_sphereW_le {ν : Measure E} [IsProbabilityMeasure ν] (hB : MeasurableSet B)
    (n : ℕ) : ∫ v, sphereW ν B n v ∂(Measure.pi fun _ : Fin n => ν) ≤ 1 := by
  by_cases h0 : ν B = 0
  · simp [sphereW_eq_zero h0]
  · have := cond_isProbabilityMeasure h0
    have key := integral_mul_sphereW hB h0 (n := n) fun _ => 1
    simp only [one_mul] at key
    rw [key]; simp

/-- An expectation of a bounded function over the environment and `n` draws. -/
theorem integral_sampleLaw {α : Type*} [MeasurableSpace α] (P : Measure α) [SFinite P]
    (κ : Kernel α E) [IsMarkovKernel κ] {n : ℕ} {F : α × (Fin n → E) → ℝ} (hF : Measurable F)
    (hi : Integrable F (P ⊗ₘ piKernel κ n)) :
    ∫ p, F (p.1, fun l => p.2 l) ∂sampleLaw P κ
      = ∫ p, ∫ v, F (p, v) ∂(Measure.pi fun _ => κ p) ∂P := by
  have hm : Measurable fun p : α × (ℕ → E) => (p.1, fun l : Fin n => p.2 l) :=
    measurable_fst.prodMk ((measurable_restr n).comp measurable_snd)
  rw [← integral_map (φ := fun p : α × (ℕ → E) => (p.1, fun l : Fin n => p.2 l))
    hm.aemeasurable hF.aestronglyMeasurable, sampleLaw_map, Measure.integral_compProd hi]
  simp only [piKernel_apply]

theorem integrable_mul_sphereW {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (κ : Kernel α E) [IsMarkovKernel κ] (hB : MeasurableSet B) {n : ℕ}
    {F : α × (Fin n → E) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ q, |F q| ≤ C) :
    Integrable (fun q => F q * sphereW (κ q.1) B n q.2) (P ⊗ₘ piKernel κ n) := by
  have hW := measurable_sphereW κ hB n
  have h1 : Integrable (fun q : α × (Fin n → E) => sphereW (κ q.1) B n q.2)
      (P ⊗ₘ piKernel κ n) := by
    refine (Measure.integrable_compProd_iff hW.aestronglyMeasurable).2 ⟨.of_forall fun p => ?_, ?_⟩
    · rw [piKernel_apply]; exact integrable_sphereW hB n
    · refine Integrable.of_bound ?_ 1 (.of_forall fun p => ?_)
      · exact hW.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), piKernel_apply]
        simp only [Real.norm_of_nonneg (sphereW_nonneg _ _ _)]
        exact integral_sphereW_le hB n
  exact h1.bdd_mul (c := C) hF.aestronglyMeasurable (.of_forall fun q => hC q)

/-- **Restriction to a set of vectors.** Let `a` be constant on `B`, and let `G ω B > 0` with
positive probability. An expectation under the cavity law of the restricted environment, the
restricted random law and the weight `1` is an expectation under the original cavity law, with the
factor `∏ 1_B(v_i) / w ^ n` on `w > 0`, where `w` is the mass of `B` under the reweighted law. -/
theorem sphere_restrict (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) (hB : MeasurableSet B) {α : ℝ} (hc : ∀ v ∈ B, a v = α)
    (hp : 0 < Q.real {ω | 0 < G ω B}) {n : ℕ} {F : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hF : Measurable F) (hFb : ∃ C, ∀ q, |F q| ≤ C) :
    Q.real {ω | 0 < G ω B} * ∫ p, F (p.1, fun l => p.2 l)
        ∂cavityLaw (condKernel G hB) (sphereEnv Q G B) γ isTiltWeight_one h.meas
      = ∫ p, F (p.1, fun l => p.2 l)
          * ((∏ i : Fin n, B.indicator (fun _ => (1 : ℝ)) (p.2 i))
            * ((tiltKernel G a Y ha.meas h.meas p.1).real B ^ n)⁻¹
            * (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
                ((tiltKernel G a Y ha.meas h.meas p.1).real B))
          ∂cavityLaw G Q γ ha h.meas := by
  obtain ⟨C, hC⟩ := hFb
  have := h.prob
  have hp' : Q {ω | 0 < G ω B} ≠ 0 := fun h0 => hp.ne' (by simp [Measure.real, h0])
  have := isProbabilityMeasure_sphereEnv hp'
  have hM := isMarkovKernel_tiltKernel G ha h.meas
  have hM1 := isMarkovKernel_tiltKernel (condKernel G hB) isTiltWeight_one h.meas
  have h1 := integral_sampleLaw ((sphereEnv Q G B).prod γ)
    (tiltKernel (condKernel G hB) (fun _ => 1) Y isTiltWeight_one.meas h.meas) hF
    (Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hC))
  have h2 := integral_sampleLaw (Q.prod γ) (tiltKernel G a Y ha.meas h.meas)
    (hF.mul (measurable_sphereW _ hB n))
    (integrable_mul_sphereW (Q.prod γ) (tiltKernel G a Y ha.meas h.meas) hB hF hC)
  refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
  rw [integral_sphereEnv hB hp']
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_weight h.law hball ha] with p hi
  have hy : Measurable fun v => Y v p.2 := h.meas.comp (measurable_id.prodMk measurable_const)
  have hpm := isProbabilityMeasure_tiltMeasure (G p.1) (y := fun v => Y v p.2) ha.pos
  by_cases h0 : G p.1 B = 0
  · have h3 : tiltMeasure (G p.1) a (fun v => Y v p.2) B = 0 := (tiltMeasure_eq_zero_iff ha hy).2 h0
    rw [Set.indicator_of_notMem (by simp [h0])]
    simp only [tiltKernel_apply, Pi.mul_apply, sphereW_eq_zero h3, mul_zero, integral_zero]
  · have h3 : tiltMeasure (G p.1) a (fun v => Y v p.2) B ≠ 0 := fun h' =>
      h0 ((tiltMeasure_eq_zero_iff ha hy).1 h')
    have hmem : p ∈ {p : Ω₀ × Γ | 0 < G p.1 B} := pos_iff_ne_zero.2 h0
    rw [Set.indicator_of_mem hmem]
    simp only [tiltKernel_apply, condKernel_apply_of_pos hB h0, tilt_cond ha hy hB hc hi h0]
    exact (integral_mul_sphereW hB h3 fun v => F (p, v)).symm

end Restrict

end KacSpinGlass.Limit
