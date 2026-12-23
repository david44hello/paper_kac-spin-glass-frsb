-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblyInputs
public import KacSpinGlass.Limit.AssemblyBasic
public import KacSpinGlass.Limit.AssemblyPair

/-!
# Restriction of the cavity law to a set on which the weight is constant

`sphere_restrict_repaired`: for `n ≥ 1` vectors and a set `B` on which the weight is constant,

`Q{G(B) > 0} · E_B[F] = E[F · (∏_{l < n} 1_B(v_l)) · w^{-n}]`,

where `w` is the mass of `B` under the reweighted law and `E_B` the expectation for the environment
and the random law conditioned on `B`. The proof: the reweighted law of the conditioned law is the
conditioned reweighted law (`tiltMeasure_cond`), and the factor `w^{-1}` appears once per vector
(`integral_infinitePi_cond`).
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

/-! ## One law -/

section OneLaw

variable {E : Type*} [MeasurableSpace E]

/-- Two probability measures that are multiples of one measure are equal. -/
theorem eq_of_smul_of_isProbabilityMeasure {m μ₁ μ₂ : Measure E} [h₁ : IsProbabilityMeasure μ₁]
    [h₂ : IsProbabilityMeasure μ₂] {a b : ℝ≥0∞} (ha : μ₁ = a • m) (hb : μ₂ = b • m) : μ₁ = μ₂ := by
  have h1 : a * m univ = 1 := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← ha]; exact measure_univ
  have h2 : b * m univ = 1 := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← hb]; exact measure_univ
  have h3 : a = b := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.eq_inv_of_mul_eq_one_left h2]
  rw [ha, hb, h3]

/-- The law of the first `n` vectors of an i.i.d. sequence. -/
theorem infinitePi_map_fin (π : Measure E) [IsProbabilityMeasure π] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => π).map (fun v (l : Fin n) => v l)
      = Measure.pi fun _ : Fin n => π := by
  have hm : Measurable fun (v : ℕ → E) (l : Fin n) => v l :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set E := fun i => if h : i < n then s ⟨i, h⟩ else univ
  have ht : ∀ i, MeasurableSet (t i) := fun i => by
    by_cases h : i < n
    · simpa only [t, h, dite_true] using hs ⟨i, h⟩
    · simp only [t, h, dite_false, MeasurableSet.univ]
  have he : (fun (v : ℕ → E) (l : Fin n) => v l) ⁻¹' univ.pi s = (Finset.range n : Set ℕ).pi t := by
    ext v
    simp only [mem_preimage, Finset.coe_range, Set.mem_pi, mem_Iio]
    refine ⟨fun h i hi => ?_, fun h l _ => ?_⟩
    · simpa only [t, hi, dite_true] using h ⟨i, hi⟩ (mem_univ _)
    · simpa only [t, l.2, dite_true] using h l l.2
  rw [he, Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_range]
  exact Finset.prod_congr rfl fun l _ => by simp only [t, l.2, dite_true]

/-- The product of conditioned laws. -/
theorem pi_cond (π : Measure E) [IsProbabilityMeasure π] {B : Set E} (hB : MeasurableSet B)
    (h0 : π B ≠ 0) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ProbabilityTheory.cond π B)
      = ((π B)⁻¹) ^ n • (Measure.pi fun _ : Fin n => π).restrict (univ.pi fun _ => B) := by
  have := cond_isProbabilityMeasure (μ := π) h0
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    Measure.pi_pi, smul_eq_mul]
  simp only [cond_apply hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inter_comm]

theorem indicator_univ_pi (B : Set E) {n : ℕ} (F : (Fin n → E) → ℝ) (x : Fin n → E) :
    (univ.pi fun _ : Fin n => B).indicator F x = F x * ∏ l, B.indicator (1 : E → ℝ) (x l) := by
  by_cases h : ∀ l, x l ∈ B
  · rw [indicator_of_mem (mem_univ_pi.2 h),
      Finset.prod_eq_one fun l _ => indicator_of_mem (h l) (1 : E → ℝ), mul_one]
  · rw [indicator_of_notMem fun hx => h (mem_univ_pi.1 hx)]
    push Not at h
    obtain ⟨l, hl⟩ := h
    have h0 : ∏ l, B.indicator (1 : E → ℝ) (x l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl (1 : E → ℝ))
    rw [h0, mul_zero]

/-- The first `n` vectors of a sample of the conditioned law: one factor `1/π(B)` per vector. -/
theorem integral_infinitePi_cond (π : Measure E) [IsProbabilityMeasure π] {B : Set E}
    (hB : MeasurableSet B) (h0 : π B ≠ 0) {n : ℕ} {F : (Fin n → E) → ℝ} (hF : Measurable F) :
    haveI := cond_isProbabilityMeasure (μ := π) h0
    ∫ v, F (fun l => v l) ∂(Measure.infinitePi fun _ : ℕ => ProbabilityTheory.cond π B)
      = ∫ v, F (fun l => v l) * (∏ l : Fin n, B.indicator (1 : E → ℝ) (v l)) * ((π.real B)⁻¹) ^ n
          ∂(Measure.infinitePi fun _ : ℕ => π) := by
  have := cond_isProbabilityMeasure (μ := π) h0
  have hm : Measurable fun (v : ℕ → E) (l : Fin n) => v l :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  have hBn : MeasurableSet (univ.pi fun _ : Fin n => B) := MeasurableSet.univ_pi fun _ => hB
  have h1 : ∫ v, F (fun l => v l) ∂(Measure.infinitePi fun _ : ℕ => ProbabilityTheory.cond π B)
      = ∫ x, F x ∂(Measure.pi fun _ : Fin n => ProbabilityTheory.cond π B) := by
    rw [← infinitePi_map_fin, integral_map hm.aemeasurable hF.aestronglyMeasurable]
  have h2 : ∫ v, (univ.pi fun _ : Fin n => B).indicator F (fun l => v l)
        ∂(Measure.infinitePi fun _ : ℕ => π)
      = ∫ x, (univ.pi fun _ : Fin n => B).indicator F x ∂(Measure.pi fun _ : Fin n => π) := by
    rw [← infinitePi_map_fin, integral_map hm.aemeasurable
      (hF.indicator hBn).aestronglyMeasurable]
  rw [integral_mul_const, h1, pi_cond π hB h0, integral_smul_measure, ← integral_indicator hBn,
    ← h2, ENNReal.toReal_pow, ENNReal.toReal_inv, smul_eq_mul, mul_comm]
  simp only [indicator_univ_pi]
  rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reweighted law as a density. -/
theorem tiltMeasure_eq {π : Measure E} {a y : E → ℝ}
    (hi : Integrable (fun v => a v * Real.cosh (y v)) π) :
    tiltMeasure π a y = π.withDensity fun v =>
      ENNReal.ofReal (a v * Real.cosh (y v) / tiltZ π a y) := by
  unfold tiltMeasure
  exact ite_eq_left hi

/-- **The reweighting of the conditioned law is the conditioned reweighted law**, on a set on which
the weight is constant. -/
theorem tiltMeasure_cond (π : Measure E) [IsProbabilityMeasure π] {a y : E → ℝ}
    (ha : ∀ v, 0 < a v) {B : Set E} (hB : MeasurableSet B) {a₀ : ℝ} (haB : ∀ v ∈ B, a v = a₀)
    (h0 : π B ≠ 0) (ht0 : tiltMeasure π a y B ≠ 0)
    (hi : Integrable (fun v => a v * Real.cosh (y v)) π) (hy : Measurable y) :
    tiltMeasure (ProbabilityTheory.cond π B) (fun _ => 1) y
      = ProbabilityTheory.cond (tiltMeasure π a y) B := by
  have := cond_isProbabilityMeasure (μ := π) h0
  have hp := isProbabilityMeasure_tiltMeasure π (y := y) ha
  have := cond_isProbabilityMeasure (μ := tiltMeasure π a y) ht0
  have := isProbabilityMeasure_tiltMeasure (ProbabilityTheory.cond π B) (y := y)
    (a := fun _ => 1) fun _ => one_pos
  obtain ⟨v₀, hv₀⟩ : B.Nonempty := nonempty_of_measure_ne_zero h0
  have ha0 : 0 < a₀ := haB v₀ hv₀ ▸ ha v₀
  have hcm : Measurable fun v => ENNReal.ofReal (Real.cosh (y v)) :=
    (Real.measurable_cosh.comp hy).ennreal_ofReal
  have hiB : Integrable (fun v => 1 * Real.cosh (y v)) (ProbabilityTheory.cond π B) := by
    have h1 : Integrable (fun v => a₀⁻¹ * (a v * Real.cosh (y v))) (π.restrict B) :=
      (hi.mono_measure Measure.restrict_le_self).const_mul _
    refine ((h1.congr ?_).smul_measure (ENNReal.inv_ne_top.2 h0))
    filter_upwards [ae_restrict_mem hB] with v hv
    rw [haB v hv, ← mul_assoc, inv_mul_cancel₀ ha0.ne']
  -- both laws are multiples of `cosh(y) π` on `B`
  set m := (π.restrict B).withDensity fun v => ENNReal.ofReal (Real.cosh (y v)) with hm
  have hdens : ∀ (c : ℝ), 0 ≤ c → (π.restrict B).withDensity (fun v =>
      ENNReal.ofReal (c * Real.cosh (y v))) = ENNReal.ofReal c • m := fun c hc => by
    rw [hm, ← withDensity_smul _ hcm]
    refine withDensity_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc]
  have hZ1 : 0 ≤ tiltZ (ProbabilityTheory.cond π B) (fun _ => 1) y :=
    integral_nonneg fun v => by positivity
  have hZ2 : 0 ≤ tiltZ π a y :=
    integral_nonneg fun v => (mul_pos (ha v) (Real.cosh_pos _)).le
  refine eq_of_smul_of_isProbabilityMeasure (m := m)
    (a := (π B)⁻¹ * ENNReal.ofReal (tiltZ (ProbabilityTheory.cond π B) (fun _ => 1) y)⁻¹)
    (b := (tiltMeasure π a y B)⁻¹ * ENNReal.ofReal (a₀ / tiltZ π a y)) ?_ ?_
  · rw [tiltMeasure_eq hiB, mul_smul, ← hdens _ (inv_nonneg.2 hZ1), ProbabilityTheory.cond,
      withDensity_smul_measure]
    simp only [one_mul, div_eq_inv_mul]
  · rw [ProbabilityTheory.cond, mul_smul, ← hdens _ (div_nonneg ha0.le hZ2)]
    congr 1
    rw [tiltMeasure_eq hi, restrict_withDensity hB]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hB] with v hv
    rw [haB v hv, div_mul_eq_mul_div]

end OneLaw

/-! ## The random law -/

section RandomLaw

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
  {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ}

theorem measurableSet_posMass {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet {ω | G ω B ≠ 0} :=
  (G.measurable_coe hB (measurableSet_singleton 0)).compl

/-- The kernel `condKernel` is the conditioned law. -/
theorem condKernel_eq {B : Set E} (hB : MeasurableSet B) {ω : Ω₀} (hω : G ω B ≠ 0) :
    condKernel G hB ω = ProbabilityTheory.cond (G ω) B := by
  have hf : Measurable (Function.uncurry fun (ω : Ω₀) (v : E) =>
      B.indicator (fun _ => (G ω B)⁻¹) v) := by
    have h1 : Measurable fun q : Ω₀ × E => (G q.1 B)⁻¹ :=
      ((G.measurable_coe hB).comp measurable_fst).inv
    exact h1.indicator (measurable_snd hB)
  classical
  have he : condKernel G hB ω
      = (G ω).withDensity fun v => B.indicator (fun _ => (G ω B)⁻¹) v :=
    ((Kernel.piecewise_apply (s := {ω | G ω B ≠ 0}) (hs := measurableSet_posMass hB) ω).trans
      (ite_eq_left hω)).trans (Kernel.withDensity_apply _ hf ω)
  rw [he, ProbabilityTheory.cond, ← withDensity_const, ← withDensity_indicator hB]

variable (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (hY : IsGaussField β γ Y)
include hG ha hY

/-- The normalization is finite for almost every environment and field. -/
theorem ae_integrable_tilt :
    ∀ᵐ q ∂Q.prod γ, Integrable (fun v => a v * Real.cosh (Y v q.2)) (G q.1) := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G ha hY.meas
  obtain ⟨A, hA⟩ := ha.bdd
  have h1 : ∀ᵐ q ∂Q.prod γ, ∀ᵐ v ∂G q.1, ‖v‖ ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hG
  have h2 : Integrable (fun p : (Ω₀ × Γ) × (ℕ → E) => Real.exp (1 * |Y (p.2 0) p.1.2|))
      ((Q.prod γ) ⊗ₘ iidKernel (tiltKernel G a Y ha.meas hY.meas)) := exp_moment hG ha hY 1 0
  filter_upwards [h1, ((Measure.integrable_compProd_iff h2.aestronglyMeasurable).1 h2).1]
    with q hq hq'
  by_contra hni
  have hYq : Measurable fun v => Y v q.2 := hY.meas.comp (measurable_id.prodMk measurable_const)
  have hm := measurePreserving_eval_infinitePi
    (fun _ : ℕ => tiltKernel G a Y ha.meas hY.meas q) 0
  have h3 : Integrable (fun v => Real.exp (1 * |Y v q.2|))
      (tiltKernel G a Y ha.meas hY.meas q) :=
    (hm.integrable_comp (by fun_prop : Measurable _).aestronglyMeasurable).1 hq'
  have h4 : tiltKernel G a Y ha.meas hY.meas q = G q.1 := ite_eq_right hni
  rw [h4] at h3
  refine hni ((h3.const_mul A).mono'
    (ha.meas.mul (Real.measurable_cosh.comp hYq)).aestronglyMeasurable (hq.mono fun v hv => ?_))
  rw [Real.norm_of_nonneg (mul_pos (ha.pos v) (Real.cosh_pos _)).le, one_mul]
  exact mul_le_mul (hA v hv) (cosh_le_exp_abs _) (Real.cosh_pos _).le
    ((ha.pos v).le.trans (hA v hv))

/-- Under the conditioned environment, the reweighted law of the conditioned random law is the
conditioned reweighted law, and `B` has positive mass. -/
theorem ae_tiltKernel_cond {B : Set E} (hB : MeasurableSet B) {a₀ : ℝ} (haB : ∀ v ∈ B, a v = a₀) :
    ∀ᵐ q ∂(condEnv G Q B).prod γ, tiltKernel G a Y ha.meas hY.meas q B ≠ 0 ∧
      tiltKernel (condKernel G hB) (fun _ : E => (1 : ℝ)) Y isTiltWeight_one.meas hY.meas q
        = ProbabilityTheory.cond (tiltKernel G a Y ha.meas hY.meas q) B := by
  have := hY.prob
  have hac : (condEnv G Q B).prod γ ≪ Q.prod γ :=
    cond_absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have h1 : ∀ᵐ q ∂(condEnv G Q B).prod γ, G q.1 B ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (measurableSet_posMass hB))
  filter_upwards [h1, hac.ae_le (tilt_null_iff hG ha hY hB),
    hac.ae_le (ae_integrable_tilt hG ha hY)] with q hq hq' hi
  have h0 : tiltKernel G a Y ha.meas hY.meas q B ≠ 0 := fun h => hq (hq'.1 h)
  have hYq : Measurable fun v => Y v q.2 := hY.meas.comp (measurable_id.prodMk measurable_const)
  refine ⟨h0, ?_⟩
  rw [tiltKernel_apply, condKernel_eq hB hq]
  exact tiltMeasure_cond (G q.1) ha.pos hB haB hq h0 hi hYq

end RandomLaw

/-! ## The restriction -/

section Restriction

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
  {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ}

/-- The integrand of the restriction formula for one law has the bound of `F`. -/
theorem integral_abs_restrict_le (π : Measure E) [IsProbabilityMeasure π] {B : Set E}
    (hB : MeasurableSet B) {n : ℕ} (hn : 1 ≤ n) {F : (Fin n → E) → ℝ} (hF : Measurable F) {D : ℝ}
    (hD : ∀ x, |F x| ≤ D) :
    ∫ v, ‖F (fun l => v l) * (∏ l : Fin n, B.indicator (1 : E → ℝ) (v l)) * ((π.real B)⁻¹) ^ n‖
      ∂(Measure.infinitePi fun _ : ℕ => π) ≤ D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD fun _ => 0)
  by_cases h0 : π B = 0
  · have hw : (π.real B)⁻¹ ^ n = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero, inv_zero, zero_pow (by omega)]
    simp only [hw, mul_zero, norm_zero, integral_zero, hD0]
  · have := cond_isProbabilityMeasure (μ := π) h0
    have h := integral_infinitePi_cond π hB h0 (F := fun x => |F x|) (by fun_prop)
    have he : ∀ v : ℕ → E,
        ‖F (fun l => v l) * (∏ l : Fin n, B.indicator (1 : E → ℝ) (v l)) * ((π.real B)⁻¹) ^ n‖
          = |F fun l => v l| * (∏ l : Fin n, B.indicator (1 : E → ℝ) (v l)) *
            ((π.real B)⁻¹) ^ n := fun v => by
      have h1 : 0 ≤ ∏ l : Fin n, B.indicator (1 : E → ℝ) (v l) :=
        Finset.prod_nonneg fun l _ => indicator_nonneg (fun _ _ => zero_le_one) _
      have hw : 0 ≤ ((π.real B)⁻¹) ^ n := pow_nonneg (inv_nonneg.2 measureReal_nonneg) n
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hw, Real.norm_eq_abs]
    simp only [he]
    rw [← h]
    have hle := norm_integral_le_of_norm_le_const (C := D)
      (μ := Measure.infinitePi fun _ : ℕ => ProbabilityTheory.cond π B)
      (f := fun v : ℕ → E => |F fun l => v l|) (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hD _)
    rw [probReal_univ, mul_one] at hle
    exact (le_abs_self _).trans hle

/-- **Restriction to a set `B` on which the weight is constant**, for `n ≥ 1` vectors. -/
theorem sphere_restrict_repaired (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a)
    (hY : IsGaussField β γ Y) {B : Set E} (hB : MeasurableSet B) {a₀ : ℝ}
    (haB : ∀ v ∈ B, a v = a₀) {n : ℕ} (hn : 1 ≤ n) {F : (Ω₀ × Γ) → (Fin n → E) → ℝ}
    (hF : Measurable fun p : (Ω₀ × Γ) × (Fin n → E) => F p.1 p.2) (hFb : ∃ D, ∀ q x, |F q x| ≤ D) :
    Q.real {ω | G ω B ≠ 0} * ∫ p, F p.1 (fun l => p.2 l)
        ∂cavityLaw (condKernel G hB) (condEnv G Q B) γ isTiltWeight_one hY.meas
      = ∫ p, F p.1 (fun l => p.2 l) * (∏ l : Fin n, B.indicator (1 : E → ℝ) (p.2 l)) *
          (((tiltKernel G a Y ha.meas hY.meas p.1).real B)⁻¹) ^ n
          ∂cavityLaw G Q γ ha hY.meas := by
  obtain ⟨D, hD⟩ := hFb
  have := hY.prob
  have := isMarkovKernel_tiltKernel G ha hY.meas
  have := isMarkovKernel_tiltKernel (condKernel G hB) (isTiltWeight_one (E := E)) hY.meas
  set κ := tiltKernel G a Y ha.meas hY.meas with hκ
  let f : (Ω₀ × Γ) × (ℕ → E) → ℝ := fun p =>
    F p.1 (fun l => p.2 l) * (∏ l : Fin n, B.indicator (1 : E → ℝ) (p.2 l)) *
      (((κ p.1).real B)⁻¹) ^ n
  have hres : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun l : Fin n => p.2 l) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun l =>
      (measurable_pi_apply (l : ℕ)).comp measurable_snd)
  have hFm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => F p.1 (fun l => p.2 l) := hF.comp hres
  have hind : Measurable (B.indicator (1 : E → ℝ)) := measurable_one.indicator hB
  have hpm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) =>
      ∏ l : Fin n, B.indicator (1 : E → ℝ) (p.2 l) := Finset.measurable_prod _ fun l _ =>
    hind.comp ((measurable_pi_apply (l : ℕ)).comp measurable_snd)
  have hwm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => (((κ p.1).real B)⁻¹) ^ n :=
    (((κ.measurable_coe hB).comp measurable_fst).ennreal_toReal.inv).pow_const n
  have hfm : Measurable f := (hFm.mul hpm).mul hwm
  -- integrability under the full law
  have hfi : Integrable f ((Q.prod γ) ⊗ₘ iidKernel κ) := by
    refine (Measure.integrable_compProd_iff hfm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun q => ?_, ?_⟩
    · refine Integrable.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable
        (D * 1 * (((κ q).real B)⁻¹) ^ n) (Eventually.of_forall fun v => ?_)
      have h1 : ‖∏ l : Fin n, B.indicator (1 : E → ℝ) (v l)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
        by_cases h : v l ∈ B
        · rw [indicator_of_mem h]; simp
        · rw [indicator_of_notMem h]; simp
      change ‖F q _ * _ * _‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (((κ q).real B)⁻¹) ^ n)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hD q _) h1 (norm_nonneg _)
        ((abs_nonneg _).trans (hD q fun l => v l))) (by positivity)
    · have hsm := StronglyMeasurable.integral_kernel_prod_right' (κ := iidKernel κ)
        hfm.norm.stronglyMeasurable
      refine Integrable.of_bound hsm.aestronglyMeasurable D (Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
      exact integral_abs_restrict_le (κ q) hB hn (hF.comp measurable_prodMk_left) (hD q)
  let H : Ω₀ × Γ → ℝ := fun q => ∫ v, f (q, v) ∂iidKernel κ q
  have hright : ∫ p, f p ∂((Q.prod γ) ⊗ₘ iidKernel κ) = ∫ q, H q ∂Q.prod γ :=
    Measure.integral_compProd hfi
  -- the conditioned law
  have hFi : Integrable (fun p : (Ω₀ × Γ) × (ℕ → E) => F p.1 (fun l => p.2 l))
      (((condEnv G Q B).prod γ) ⊗ₘ iidKernel (tiltKernel (condKernel G hB)
        (fun _ : E => (1 : ℝ)) Y isTiltWeight_one.meas hY.meas)) := by
    have : IsFiniteMeasure (condEnv G Q B) :=
      inferInstanceAs (IsFiniteMeasure (ProbabilityTheory.cond Q {ω | G ω B ≠ 0}))
    exact Integrable.of_bound hFm.aestronglyMeasurable D (Eventually.of_forall fun p => hD _ _)
  have : IsFiniteMeasure (condEnv G Q B) :=
    inferInstanceAs (IsFiniteMeasure (ProbabilityTheory.cond Q {ω | G ω B ≠ 0}))
  have hleft : ∫ p, F p.1 (fun l => p.2 l)
      ∂(((condEnv G Q B).prod γ) ⊗ₘ iidKernel (tiltKernel (condKernel G hB)
        (fun _ : E => (1 : ℝ)) Y isTiltWeight_one.meas hY.meas))
      = ∫ q, H q ∂(condEnv G Q B).prod γ := by
    rw [Measure.integral_compProd hFi]
    refine integral_congr_ae ?_
    filter_upwards [ae_tiltKernel_cond hG ha hY hB haB] with q hq
    have h := integral_infinitePi_cond (κ q) hB hq.1 (F := F q) (hF.comp measurable_prodMk_left)
    simp only [iidKernel_apply, hq.2]
    exact h
  -- the environments without mass on `B`
  set S : Set (Ω₀ × Γ) := {ω | G ω B ≠ 0} ×ˢ univ with hS
  have hSm : MeasurableSet S := (measurableSet_posMass hB).prod MeasurableSet.univ
  have hoff : ∫ q, H q ∂Q.prod γ = ∫ q in S, H q ∂Q.prod γ := by
    rw [← integral_indicator hSm]
    refine integral_congr_ae ?_
    filter_upwards [tilt_null_iff hG ha hY hB] with q hq
    by_cases hqS : q ∈ S
    · rw [indicator_of_mem hqS]
    · rw [indicator_of_notMem hqS]
      have h0 : G q.1 B = 0 := by
        by_contra h
        exact hqS ⟨h, mem_univ _⟩
      have hw : ((κ q).real B)⁻¹ ^ n = 0 := by
        rw [measureReal_def, hq.2 h0, ENNReal.toReal_zero, inv_zero, zero_pow (by omega)]
      simp only [H, f, hw, mul_zero, integral_zero]
  have henv : (condEnv G Q B).prod γ = (Q {ω | G ω B ≠ 0})⁻¹ • (Q.prod γ).restrict S := by
    rw [condEnv, ProbabilityTheory.cond, Measure.prod_smul_left, hS, ← Measure.prod_restrict,
      Measure.restrict_univ]
  change _ * ∫ p, F p.1 (fun l => p.2 l)
      ∂(((condEnv G Q B).prod γ) ⊗ₘ iidKernel (tiltKernel (condKernel G hB)
        (fun _ : E => (1 : ℝ)) Y isTiltWeight_one.meas hY.meas))
    = ∫ p, f p ∂((Q.prod γ) ⊗ₘ iidKernel κ)
  rw [hleft, hright, hoff, henv, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc]
  by_cases h0 : Q {ω | G ω B ≠ 0} = 0
  · have hSz : (Q.prod γ).restrict S = 0 := by
      rw [Measure.restrict_eq_zero, hS, Measure.prod_prod, h0, zero_mul]
    rw [hSz, integral_zero_measure, mul_zero]
  · rw [measureReal_def, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩),
      one_mul]

end Restriction

end KacSpinGlass.Limit.Assembly
