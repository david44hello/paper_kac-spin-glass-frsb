-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.StateLaw
public import KacSpinGlass.Limit.VolumeLawBorel
public import KacSpinGlass.Proofs.InfiniteVolume
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Moments.Variance

/-!
# The infinite-volume-first limit: transfer and existence

* `tendsto_of_volume_limits`: if for every large `R` a statistic `F R L` tends to `Γ R` along some
  sizes `L → ∞`, and if `F (R_n) (L_n)` tends to `lim` for all sequences with `R_n → ∞`,
  `L_n / R_n^{1+c} → ∞` and `L_n` above a prescribed size, then `Γ R → lim` as `R → ∞`.
* `tendsto_variance_of_law`, `variance_le_of_tail`: the variance of a bounded continuous function
  passes to limits in distribution, and it is small if the function is concentrated.
* `exists_isVolumeLimit`, `exists_isVolumeLimitPair`: limits in distribution of the periodic Gibbs
  measures exist, because the space of laws is compact.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

/-- **Transfer to the infinite-volume-first limit**, by contradiction-free diagonal selection. -/
theorem tendsto_of_volume_limits {c : ℝ} (F : ∀ (_ : ℝ) (L : ℕ) [NeZero L], ℝ) (Γ : ℝ → ℝ)
    (M : ℝ → ℕ) (lim : ℝ)
    (hΓ : ∀ᶠ R in atTop, ∃ (L : ℕ → ℕ) (_ : ∀ k, NeZero (L k)), Tendsto L atTop atTop ∧
      Tendsto (fun k => F R (L k)) atTop (𝓝 (Γ R)))
    (hF : ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop → (∀ n, M (R n) ≤ L n) →
        Tendsto (fun n => F (R n) (L n)) atTop (𝓝 lim)) :
    Tendsto Γ atTop (𝓝 lim) := by
  rw [tendsto_iff_seq_tendsto]
  intro R hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually hΓ)
  rw [← tendsto_add_atTop_iff_nat N]
  have hR' : Tendsto (fun n => R (n + N)) atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  have hex : ∀ n : ℕ, ∃ (L : ℕ) (_ : NeZero L),
      max ⌈((n : ℝ) + 1) * |R (n + N) ^ (1 + c)|⌉₊ (M (R (n + N))) ≤ L ∧
        dist (F (R (n + N)) L) (Γ (R (n + N))) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨L, hL, h1, h2⟩ := hN (n + N) (Nat.le_add_left N n)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk1, hk2⟩ := ((h1.eventually_ge_atTop
      (max ⌈((n : ℝ) + 1) * |R (n + N) ^ (1 + c)|⌉₊ (M (R (n + N))))).and
        (h2.eventually (Metric.ball_mem_nhds _ hpos))).exists
    exact ⟨L k, hL k, hk1, hk2⟩
  choose L hL h1 h2 using hex
  refine (hF L (fun n => R (n + N)) hR' (infvol_ratio_tendsto c hR' L fun n => ?_)
    fun n => (le_max_right _ _).trans (h1 n)).congr_dist ?_
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (h1 n))
  · exact squeeze_zero (fun n => dist_nonneg) (fun n => (h2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- There are sequences `R_n → ∞`, `L_n` with `L_n / R_n^{1+c} → ∞`. -/
theorem exists_volume_sequence (c : ℝ) : ∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (R : ℕ → ℝ),
    Tendsto R atTop atTop ∧ Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop := by
  have hR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun n => ⌈((n : ℝ) + 1) * |(n : ℝ) ^ (1 + c)|⌉₊ + 1, fun n => ⟨Nat.succ_ne_zero _⟩,
    fun n => (n : ℝ), hR, infvol_ratio_tendsto c hR _ fun n => ?_⟩
  refine (Nat.le_ceil _).trans ?_
  push_cast
  linarith

/-! ## Variances -/

section Variance

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- The variance of a bounded continuous function passes to limits in distribution. -/
theorem tendsto_variance_of_law {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {ℒ : Measure Z}
    [IsProbabilityMeasure ℒ] {X : ∀ k, Ω k → Z} (hX : ∀ k, Measurable (X k))
    (h : ∀ Ψ : Z →ᵇ ℝ, Tendsto (fun k => ∫ g, Ψ (X k g) ∂P k) atTop (𝓝 (∫ z, Ψ z ∂ℒ)))
    (Φ : Z →ᵇ ℝ) :
    Tendsto (fun k => variance (fun g => Φ (X k g)) (P k)) atTop (𝓝 (variance Φ ℒ)) := by
  have hm : Measurable Φ := Φ.continuous.measurable
  have h1 : ∀ k, variance (fun g => Φ (X k g)) (P k) =
      ∫ g, (Φ * Φ) (X k g) ∂P k - (∫ g, Φ (X k g) ∂P k) ^ 2 := fun k => by
    have hk : Measurable fun g => Φ (X k g) := hm.comp (hX k)
    rw [variance_eq_sub (MemLp.of_bound hk.aestronglyMeasurable ‖Φ‖
      (Eventually.of_forall fun g => Φ.norm_coe_le_norm _))]
    simp [pow_two]
  have h2 : variance Φ ℒ = ∫ z, (Φ * Φ) z ∂ℒ - (∫ z, Φ z ∂ℒ) ^ 2 := by
    rw [variance_eq_sub (MemLp.of_bound hm.aestronglyMeasurable ‖Φ‖
      (Eventually.of_forall fun g => Φ.norm_coe_le_norm _))]
    simp [pow_two]
  simp only [h1, h2]
  exact (h (Φ * Φ)).sub ((h Φ).pow 2)

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] in
/-- The variance of a bounded function that is close to a constant with high probability. -/
theorem variance_le_of_tail {P : Measure Z} [IsProbabilityMeasure P] {X : Z → ℝ}
    (hX : Measurable X) {M a ε : ℝ} (hM : ∀ z, |X z - a| ≤ M) :
    variance X P ≤ ε ^ 2 + M ^ 2 * P.real {z | ε ≤ |X z - a|} := by
  have h0 : Measurable fun z => |X z - a| := by fun_prop
  have hs : MeasurableSet {z | ε ≤ |X z - a|} := measurableSet_le measurable_const h0
  have hb : ∀ z, (X z - a) ^ 2 ≤ M ^ 2 := fun z => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2
  have hi : Integrable (fun z => (X z - a) ^ 2) P :=
    Integrable.of_bound ((hX.sub_const a).pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hb z)
  have h1 : variance X P ≤ ∫ z, (X z - a) ^ 2 ∂P := by
    rw [← variance_sub_const hX.aestronglyMeasurable a]
    exact variance_le_expectation_sq (hX.sub_const a).aestronglyMeasurable
  have h2 : ∀ z, (X z - a) ^ 2 ≤ ε ^ 2 + M ^ 2 * {z | ε ≤ |X z - a|}.indicator (fun _ => 1) z := by
    intro z
    by_cases hz : ε ≤ |X z - a|
    · rw [indicator_of_mem (show z ∈ {z | ε ≤ |X z - a|} from hz), mul_one]
      linarith [hb z, sq_nonneg ε]
    · rw [indicator_of_notMem (show z ∉ {z | ε ≤ |X z - a|} from hz), mul_zero, add_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hz).le 2
  have hi2 : Integrable ({z | ε ≤ |X z - a|}.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const 1).indicator hs
  calc variance X P ≤ ∫ z, (X z - a) ^ 2 ∂P := h1
    _ ≤ ∫ z, (ε ^ 2 + M ^ 2 * {z | ε ≤ |X z - a|}.indicator (fun _ => 1) z) ∂P :=
        integral_mono hi ((integrable_const _).add (hi2.const_mul _)) h2
    _ = _ := by
        rw [integral_add (integrable_const _) (hi2.const_mul _), integral_const_mul,
          integral_indicator_const _ hs]
        simp

end Variance

/-! ## Existence of the limits -/

section Existence

/-- Random points of a compact metrizable space have limits in distribution along a subsequence. -/
theorem exists_limit_in_law {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {X : ∀ k, Ω k → Z} (hX : ∀ k, Measurable (X k)) :
    ∃ (φ : ℕ → ℕ) (ℒ : Measure Z), StrictMono φ ∧ IsProbabilityMeasure ℒ ∧
      ∀ Ψ : Z →ᵇ ℝ, Tendsto (fun k => ∫ g, Ψ (X (φ k) g) ∂P (φ k)) atTop (𝓝 (∫ z, Ψ z ∂ℒ)) := by
  have hp : ∀ k, IsProbabilityMeasure ((P k).map (X k)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff (hX k).aemeasurable).2 inferInstance
  let ρ : ℕ → ProbabilityMeasure Z := fun k => ⟨(P k).map (X k), hp k⟩
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let _ : MetricSpace (ProbabilityMeasure Z) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨ℒ, φ, hφ, h⟩ := CompactSpace.tendsto_subseq ρ
  refine ⟨φ, ℒ, hφ, inferInstance, fun Ψ => ?_⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h Ψ
  refine h1.congr fun k => ?_
  exact integral_map (hX _).aemeasurable Ψ.continuous.aestronglyMeasurable

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)

include hK hR

/-- Limits in distribution of the periodic Gibbs measures exist at every range `R > 0` and every
temperature. -/
theorem exists_isVolumeLimit (β : ℝ) : ∃ ℒ, IsVolumeLimit K R β ℒ := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  obtain ⟨φ, ℒ, hφ, hp, h⟩ := exists_limit_in_law
    (P := fun k : ℕ => stdGaussian (Torus d (k + 1) × Torus d (k + 1)))
    (fun k => measurable_periodicLaw (kacProfile K R (k + 1)) β)
  exact ⟨ℒ, hp, fun k => φ k + 1, fun k => inferInstance,
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop, h⟩

/-- The same for two temperatures with common disorder. -/
theorem exists_isVolumeLimitPair (β₁ β₂ : ℝ) : ∃ ℒ, IsVolumeLimitPair K R β₁ β₂ ℒ := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  obtain ⟨φ, ℒ, hφ, hp, h⟩ := exists_limit_in_law
    (P := fun k : ℕ => stdGaussian (Torus d (k + 1) × Torus d (k + 1)))
    (fun k => (measurable_periodicLaw (kacProfile K R (k + 1)) β₁).prodMk
      (measurable_periodicLaw (kacProfile K R (k + 1)) β₂))
  exact ⟨ℒ, hp, fun k => φ k + 1, fun k => inferInstance,
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop, h⟩

end Existence

end KacSpinGlass
