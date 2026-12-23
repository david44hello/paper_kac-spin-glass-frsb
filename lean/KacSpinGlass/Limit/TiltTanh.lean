-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Tilt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The means `tanh Y(v)` of the added spins

`exists_slice_approx`: a jointly measurable function `M a v` with values in `[-1, 1]` is a limit in
the mean of jointly measurable functions that are continuous in the vector `v`. With `M = tanh Y`
this gives the fields `ball`, `meas`, `bound` and `approx` of `IsSpinSystem` for the reweighted law
(`tiltKernel_ball`, `measurable_tanh_field`, `abs_tanh_le_one`, `tanh_approx`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Approximation by functions that are continuous in the vector -/

section Slice

variable {α E : Type*} [MeasurableSpace α] [PseudoMetricSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- The set `S` is a limit in the mean of functions with values in `[0, 1]` that are continuous in
the second variable. -/
def SliceSet (ρ : Measure (α × E)) (S : Set (α × E)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ψ : α × E → ℝ, Measurable ψ ∧ (∀ p, ψ p ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a, Continuous fun v => ψ (a, v)) ∧ ∫ p, |S.indicator (fun _ => (1 : ℝ)) p - ψ p| ∂ρ ≤ ε

/-- The projection onto `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clampUnit : Continuous clampUnit := by unfold clampUnit; fun_prop

theorem clampUnit_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

theorem abs_cut_sub_le (l x y : ℝ) : |max l (min 1 x) - max l (min 1 y)| ≤ |x - y| := by
  rw [max_comm l, max_comm l, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa using abs_min_sub_min_le_max x 1 y 1

theorem abs_clamp_sub_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := abs_cut_sub_le 0 x y

theorem abs_sub_clamp_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    |x - clampUnit y| ≤ |x - y| := by
  conv_lhs => rw [← clampUnit_of_mem hx]
  exact abs_clamp_sub_le x y

theorem indicator_one_mem {β : Type*} (S : Set β) (p : β) :
    S.indicator (fun _ => (1 : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p ∈ S <;> simp [hp]

variable {ρ : Measure (α × E)} [IsFiniteMeasure ρ]

theorem integrable_ind {S : Set (α × E)} (hS : MeasurableSet S) :
    Integrable (S.indicator fun _ => (1 : ℝ)) ρ := (integrable_const _).indicator hS

theorem integrable_of_mem {ψ : α × E → ℝ} (hψ : Measurable ψ) (h : ∀ p, ψ p ∈ Set.Icc (0 : ℝ) 1) :
    Integrable ψ ρ :=
  Integrable.of_bound hψ.aestronglyMeasurable 1 (.of_forall fun p => by
    rw [Real.norm_of_nonneg (h p).1]; exact (h p).2)

theorem sliceSet_empty : SliceSet ρ (∅ : Set (α × E)) := fun ε hε =>
  ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => continuous_const, by
    simpa using hε.le⟩

theorem sliceSet_prod {A : Set α} {B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    SliceSet ρ (A ×ˢ B) := by
  intro ε hε
  obtain ⟨g, hg, hgi⟩ := ((integrable_const (1 : ℝ)).indicator hB :
    Integrable (B.indicator fun _ => (1 : ℝ))
      (ρ.map Prod.snd)).exists_boundedContinuous_integral_sub_le hε
  have hgm : Measurable fun p : α × E => clampUnit (g p.2) :=
    continuous_clampUnit.measurable.comp (g.continuous.measurable.comp measurable_snd)
  have hind : Measurable fun p : α × E => A.indicator (fun _ => (1 : ℝ)) p.1 :=
    (measurable_const.indicator hA).comp measurable_fst
  refine ⟨fun p => A.indicator (fun _ => (1 : ℝ)) p.1 * clampUnit (g p.2), hind.mul hgm, fun p =>
      ?_,
    fun a => ?_, ?_⟩
  · have h1 := indicator_one_mem A p.1
    have h2 := clampUnit_mem (g p.2)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  · have hc := (continuous_clampUnit.comp g.continuous).const_mul (A.indicator (fun _ => (1 : ℝ)) a)
    exact hc
  · have hm : Measurable fun v : E => ‖B.indicator (fun _ => (1 : ℝ)) v - g v‖ :=
      ((measurable_const.indicator hB).sub g.continuous.measurable).norm
    rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] at hg
    refine (integral_mono_of_nonneg (.of_forall fun p => abs_nonneg _) ?_
      (.of_forall fun p => ?_)).trans hg
    · exact (((integrable_const (1 : ℝ)).indicator hB).sub hgi).norm.comp_measurable measurable_snd
    · have h2 := abs_sub_clamp_le (indicator_one_mem B p.2) (g p.2)
      by_cases hp : p.1 ∈ A
      · by_cases hq : p.2 ∈ B <;> simpa [hp, hq] using h2
      · simp [hp]

theorem sliceSet_compl {S : Set (α × E)} (h : SliceSet ρ S) : SliceSet ρ Sᶜ := by
  intro ε hε
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h ε hε
  refine ⟨fun p => 1 - ψ p, measurable_const.sub h1, fun p => ⟨by linarith [(h2 p).2],
    by linarith [(h2 p).1]⟩, fun a => continuous_const.sub (h3 a), le_of_eq_of_le ?_ h4⟩
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : p ∈ S
  · simp [hp, abs_sub_comm]
  · simp [hp]

/-- The indicator of a disjoint union is the limit of the partial sums, in the mean. -/
theorem exists_partial_sum {S : ℕ → Set (α × E)} (hd : Pairwise (Function.onFun Disjoint S))
    (hS : ∀ i, MeasurableSet (S i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∫ p, |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
      - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p| ∂ρ ≤ ε := by
  have hle : ∀ (N : ℕ) p, ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p
      ≤ (⋃ i, S i).indicator (fun _ => (1 : ℝ)) p := fun N p => by
    by_cases hp : p ∈ ⋃ i, S i
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
      rw [Set.indicator_of_mem hp]
      calc ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p
          ≤ ∑ i ∈ Finset.range N, if i = k then 1 else 0 := Finset.sum_le_sum fun i _ => by
            split_ifs with hi
            · exact (indicator_one_mem _ _).2
            · rw [Set.indicator_of_notMem fun hpi => Set.disjoint_left.1 (hd hi) hpi hk]
        _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem hp]
      refine (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => hp ?_) _).le
      exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hlim : ∀ p, Tendsto (fun N => |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
      - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p|) atTop (𝓝 0) := fun p => by
    refine tendsto_const_nhds.congr' ?_
    by_cases hp : p ∈ ⋃ i, S i
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
      filter_upwards [eventually_gt_atTop k] with N hN
      have h1 : 1 ≤ ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p := by
        refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun i =>
          (S i).indicator (fun _ => (1 : ℝ)) p) (fun i _ => (indicator_one_mem _ _).1)
          (Finset.mem_range.2 hN))
        simp [hk]
      have h2 := hle N p
      rw [Set.indicator_of_mem hp] at h2 ⊢
      rw [le_antisymm h2 h1, sub_self, abs_zero]
    · refine .of_forall fun N => ?_
      have h1 := hle N p
      have h2 : 0 ≤ ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p :=
        Finset.sum_nonneg fun i _ => (indicator_one_mem _ _).1
      rw [Set.indicator_of_notMem hp] at h1 ⊢
      change (0 : ℝ) = |0 - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p|
      rw [le_antisymm h1 h2, sub_self, abs_zero]
  have hm : ∀ N : ℕ, Measurable fun p => |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
      - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p| := fun N =>
    continuous_abs.measurable.comp ((measurable_const.indicator (.iUnion hS)).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.indicator (hS i)))
  have key : Tendsto (fun N => ∫ p, |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
      - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p| ∂ρ) atTop
      (𝓝 (∫ _p, (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (hm N).aestronglyMeasurable) (integrable_const _)
      (fun N => .of_forall fun p => ?_) (.of_forall hlim)
    have h2 : 0 ≤ ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p :=
      Finset.sum_nonneg fun i _ => (indicator_one_mem _ _).1
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.2 (hle N p))]
    linarith [(indicator_one_mem (⋃ i, S i) p).2]
  rw [integral_zero] at key
  obtain ⟨N, hN⟩ := (key.eventually (ge_mem_nhds hε)).exists
  exact ⟨N, hN⟩

theorem sum_ind_mem {S : ℕ → Set (α × E)} (hd : Pairwise (Function.onFun Disjoint S)) (N : ℕ)
    (p : α × E) : ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p
      ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← Finset.indicator_biUnion_apply _ _ fun i _ j _ hij => hd hij]
  exact indicator_one_mem _ _

theorem sliceSet_iUnion {S : ℕ → Set (α × E)} (hd : Pairwise (Function.onFun Disjoint S))
    (hS : ∀ i, MeasurableSet (S i)) (h : ∀ i, SliceSet ρ (S i)) : SliceSet ρ (⋃ i, S i) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_partial_sum (ρ := ρ) hd hS (half_pos hε)
  have hδ : 0 < ε / 2 / (N + 1) := by positivity
  choose ψ h1 h2 h3 h4 using fun i => h i _ hδ
  have hsm : Measurable fun p => ∑ i ∈ Finset.range N, ψ i p :=
    Finset.measurable_sum _ fun i _ => h1 i
  have hi1 : ∀ i, Integrable (fun p => |(S i).indicator (fun _ => (1 : ℝ)) p - ψ i p|) ρ :=
    fun i => ((integrable_ind (hS i)).sub (integrable_of_mem (h1 i) (h2 i))).abs
  have hi2 : Integrable (fun p => |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
      - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p|) ρ :=
    ((integrable_ind (.iUnion hS)).sub
      (integrable_finsetSum _ fun i _ => integrable_ind (hS i))).abs
  refine ⟨fun p => clampUnit (∑ i ∈ Finset.range N, ψ i p), continuous_clampUnit.measurable.comp
      hsm,
    fun p => clampUnit_mem _, fun a => continuous_clampUnit.comp
      (continuous_finsetSum _ fun i _ => h3 i a), ?_⟩
  calc ∫ p, |(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p - clampUnit (∑ i ∈ Finset.range N, ψ i p)| ∂ρ
      ≤ ∫ p, (|(⋃ i, S i).indicator (fun _ => (1 : ℝ)) p
          - ∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p|
          + ∑ i ∈ Finset.range N, |(S i).indicator (fun _ => (1 : ℝ)) p - ψ i p|) ∂ρ := by
        refine integral_mono_of_nonneg (.of_forall fun p => abs_nonneg _)
          (hi2.add (integrable_finsetSum _ fun i _ => hi1 i)) (.of_forall fun p => ?_)
        refine (abs_sub_le _ (∑ i ∈ Finset.range N, (S i).indicator (fun _ => (1 : ℝ)) p) _).trans
          (add_le_add le_rfl ((abs_sub_clamp_le (sum_ind_mem hd N p) _).trans ?_))
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ε / 2 + ∑ _i ∈ Finset.range N, ε / 2 / (N + 1) := by
        rw [integral_add hi2 (integrable_finsetSum _ fun i _ => hi1 i),
          integral_finsetSum _ fun i _ => hi1 i]
        exact add_le_add hN (Finset.sum_le_sum fun i _ => h4 i)
    _ ≤ ε := by
        have h5 : (N : ℝ) * (ε / 2 / (N + 1)) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith

theorem sliceSet_of_measurableSet {S : Set (α × E)} (hS : MeasurableSet S) : SliceSet ρ S := by
  induction S, hS using MeasurableSpace.induction_on_inter
    (h_eq := generateFrom_prod.symm) (h_inter := isPiSystem_prod) with
  | empty => exact sliceSet_empty
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    exact sliceSet_prod hA hB
  | compl t _ ih => exact sliceSet_compl ih
  | iUnion f hd hm ih => exact sliceSet_iUnion hd hm ih

/-- A jointly measurable function with values in `[-1, 1]` is a limit in the mean of jointly
measurable functions with values in `[-1, 1]` that are continuous in the second variable. -/
theorem exists_slice_approx {M : α × E → ℝ} (hM : Measurable M) (hb : ∀ p, |M p| ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ : α × E → ℝ, Measurable ψ ∧ (∀ p, |ψ p| ≤ 1) ∧
      (∀ a, Continuous fun v => ψ (a, v)) ∧ ∫ p, |M p - ψ p| ∂ρ ≤ ε := by
  have hMi : Integrable M ρ := Integrable.of_bound hM.aestronglyMeasurable 1 (.of_forall hb)
  obtain ⟨g, hg, ⟨hgm, hgc, hgi⟩⟩ := (memLp_one_iff_integrable.2 hMi).induction_dense
    ENNReal.one_ne_top
    (fun g : α × E → ℝ => Measurable g ∧ (∀ a, Continuous fun v => g (a, v)) ∧ Integrable g ρ)
    (fun c S hS _ δ hδ => by
      obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ δ := by
        rcases eq_or_ne δ ∞ with rfl | hδt
        · exact ⟨1, one_pos, le_top⟩
        · exact ⟨δ.toReal, ENNReal.toReal_pos hδ hδt, (ENNReal.ofReal_toReal hδt).le⟩
      obtain ⟨ψ, h1, h2, h3, h4⟩ := sliceSet_of_measurableSet (ρ := ρ) hS (η / (|c| + 1))
        (by positivity)
      have hψi : Integrable ψ ρ := integrable_of_mem h1 h2
      refine ⟨fun p => c * ψ p, ?_, h1.const_mul c, fun a => continuous_const.mul (h3 a),
        hψi.const_mul c⟩
      have h5 : Integrable (fun p => c * ψ p - S.indicator (fun _ => c) p) ρ :=
        (hψi.const_mul c).sub ((integrable_const c).indicator hS)
      have h7 : eLpNorm ((fun p => c * ψ p) - S.indicator fun _ => c) 1 ρ
          = ∫⁻ p, ‖c * ψ p - S.indicator (fun _ => c) p‖ₑ ∂ρ :=
        eLpNorm_one_eq_lintegral_enorm h5.aestronglyMeasurable
      rw [h7]
      refine le_trans (le_of_eq (ofReal_integral_norm_eq_lintegral_enorm h5).symm)
        (le_trans (ENNReal.ofReal_le_ofReal ?_) hη)
      calc ∫ p, ‖c * ψ p - S.indicator (fun _ => c) p‖ ∂ρ
          = |c| * ∫ p, |S.indicator (fun _ => (1 : ℝ)) p - ψ p| ∂ρ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun p => ?_)
            have h6 : S.indicator (fun _ => c) p = c * S.indicator (fun _ => (1 : ℝ)) p := by
              by_cases hp : p ∈ S <;> simp [hp]
            simp only [h6, Real.norm_eq_abs]
            rw [← mul_sub, abs_mul, abs_sub_comm]
        _ ≤ |c| * (η / (|c| + 1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg c)
        _ ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [abs_nonneg c])
    (fun f g hf hg => ⟨hf.1.add hg.1, fun a => (hf.2.1 a).add (hg.2.1 a), hf.2.2.add hg.2.2⟩)
    (ENNReal.ofReal_pos.2 hε).ne'
  have hle : ∫ p, |M p - g p| ∂ρ ≤ ε := by
    have h5 : Integrable (fun p => M p - g p) ρ := hMi.sub hgi
    have h7 : eLpNorm (M - g) 1 ρ = ∫⁻ p, ‖M p - g p‖ₑ ∂ρ :=
      eLpNorm_one_eq_lintegral_enorm h5.aestronglyMeasurable
    rw [h7] at hg
    refine (ENNReal.ofReal_le_ofReal_iff hε.le).1 (le_trans (le_of_eq ?_) hg)
    exact ofReal_integral_norm_eq_lintegral_enorm h5
  refine ⟨fun p => max (-1) (min 1 (g p)), measurable_const.max (measurable_const.min hgm),
    fun p => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun a => continuous_const.max (continuous_const.min (hgc a)), le_trans ?_ hle⟩
  refine integral_mono_of_nonneg (.of_forall fun p => abs_nonneg _) (hMi.sub hgi).abs
    (.of_forall fun p => ?_)
  have h6 := abs_le.1 (hb p)
  have h7 : M p = max (-1) (min 1 (M p)) := by rw [min_eq_right h6.2, max_eq_right h6.1]
  change |M p - max (-1) (min 1 (g p))| ≤ |M p - g p|
  conv_lhs => rw [h7]
  exact abs_cut_sub_le (-1) (M p) (g p)

/-- The same for a random law `κ`. -/
theorem exists_slice_approx_kernel (P : Measure α) [IsFiniteMeasure P] (κ : Kernel α E)
    [IsMarkovKernel κ] {M : α → E → ℝ} (hM : Measurable fun p : α × E => M p.1 p.2)
    (hb : ∀ a v, |M a v| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : α → E → ℝ, (Measurable fun p : α × E => ψ p.1 p.2) ∧ (∀ a v, |ψ a v| ≤ 1) ∧
      (∀ a, Continuous (ψ a)) ∧ ∫ a, ∫ v, |M a v - ψ a v| ∂κ a ∂P ≤ ε := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_slice_approx (ρ := P ⊗ₘ κ) hM (fun p => hb p.1 p.2) hε
  refine ⟨fun a v => ψ (a, v), h1, fun a v => h2 (a, v), h3, ?_⟩
  rwa [Measure.integral_compProd] at h4
  refine Integrable.of_bound (continuous_abs.measurable.comp (hM.sub h1)).aestronglyMeasurable 2
    (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (by linarith [hb p.1 p.2, h2 p])

end Slice

/-! ## The fields of `IsSpinSystem` -/

section Tanh

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ}

/-- The field `meas` of `IsSpinSystem`. -/
theorem measurable_tanh_field (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun p : (Ω₀ × Γ) × E => Real.tanh (Y p.2 p.1.2) :=
  measurable_tanh.comp (hY.comp (f := fun p : (Ω₀ × Γ) × E => (p.2, p.1.2))
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- The field `ball` of `IsSpinSystem`. -/
theorem tiltKernel_ball [SFinite γ] (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) :
    ∀ᵐ p ∂Q.prod γ, ∀ᵐ v ∂tiltKernel G a Y ha.meas hY p, ‖v‖ ≤ 1 := by
  have hω : ∀ᵐ p ∂Q.prod γ, ∀ᵐ v ∂G p.1, ‖v‖ ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hball
  filter_upwards [hω] with p hp
  have hac : tiltKernel G a Y ha.meas hY p ≪ G p.1 := by
    rw [tiltKernel_apply, tiltMeasure]
    split_ifs
    · exact withDensity_absolutelyContinuous _ _
    · exact Measure.AbsolutelyContinuous.rfl
  exact hac.ae_le hp

/-- The field `approx` of `IsSpinSystem`: the means `tanh Y(v)` are limits in the mean of functions
that are continuous in the vector. -/
theorem tanh_approx [BorelSpace E] (h : IsGaussField β γ Y) (ha : IsTiltWeight a) (ε : ℝ)
    (hε : 0 < ε) : ∃ ψ : Ω₀ × Γ → E → ℝ, (Measurable fun p : (Ω₀ × Γ) × E => ψ p.1 p.2) ∧
      (∀ p v, |ψ p v| ≤ 1) ∧ (∀ p, Continuous (ψ p)) ∧
      ∫ p, ∫ v, |Real.tanh (Y v p.2) - ψ p v| ∂tiltKernel G a Y ha.meas h.meas p ∂(Q.prod γ)
        ≤ ε := by
  have := h.prob
  have := isMarkovKernel_tiltKernel G ha h.meas
  exact exists_slice_approx_kernel (Q.prod γ) (tiltKernel G a Y ha.meas h.meas)
    (M := fun p v => Real.tanh (Y v p.2)) (measurable_tanh_field h.meas)
    (fun p v => abs_tanh_le_one _) hε

end Tanh

end KacSpinGlass.Limit
