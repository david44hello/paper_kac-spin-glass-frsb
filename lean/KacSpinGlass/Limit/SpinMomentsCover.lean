-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsCore
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# From fixed levels to random levels, and from finite blocks to the whole array

* `integral_eq_zero_of_levels`: if `|E F (X - c r)| ≤ δ E F` for all tests `F` that force `Y` to be
  close to the fixed level `r`, then `E F (X - c(Y)) = 0`.
* `integral_gram_mul_eq_zero`: if `E F W = 0` for all tests `F`, then `E Φ(gram v) W = 0` for all
  bounded measurable functions `Φ` of the whole overlap array.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
variable {P : Measure α} {κ : Kernel α E} [IsMarkovKernel κ]
variable {n : ℕ} {F : α × (ℕ → E) → ℝ}

/-! ## Operations on tests -/

lemma IsTest.abs_le (hF : IsTest P κ n F) : ∃ B, ∀ p, |F p| ≤ B := by
  obtain ⟨B, hB⟩ := hF.bdd
  exact ⟨B, fun p => by rw [abs_of_nonneg (hF.nonneg p)]; exact hB p⟩

lemma IsTest.integrable [IsProbabilityMeasure P] (hF : IsTest P κ n F) :
    Integrable F (sampleLaw P κ) := by
  obtain ⟨B, hB⟩ := hF.abs_le
  exact integrable_of_bdd hF.meas hB

lemma IsTest.integrable_mul [IsProbabilityMeasure P] (hF : IsTest P κ n F)
    {W : α × (ℕ → E) → ℝ} (hW : Measurable W) {C : ℝ} (hC : ∀ p, |W p| ≤ C) :
    Integrable (fun p => F p * W p) (sampleLaw P κ) := by
  obtain ⟨B, hB⟩ := hF.abs_le
  refine integrable_of_bdd (hF.meas.mul hW) (B := B * C) fun p => ?_
  rw [abs_mul]
  exact mul_le_mul (hB p) (hC p) (abs_nonneg _) ((abs_nonneg _).trans (hB p))

open Classical in
/-- The test `F` on the event `Y ∈ A`. -/
noncomputable def onEvent (Y : α × (ℕ → E) → ℝ) (A : Set ℝ) (F : α × (ℕ → E) → ℝ)
    (p : α × (ℕ → E)) : ℝ := if Y p ∈ A then F p else 0

omit [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
lemma onEvent_ne_zero {Y : α × (ℕ → E) → ℝ} {A : Set ℝ} {p : α × (ℕ → E)}
    (h : onEvent Y A F p ≠ 0) : Y p ∈ A ∧ F p ≠ 0 := by
  unfold onEvent at h
  split_ifs at h with hA
  · exact ⟨hA, h⟩
  · exact absurd rfl h

omit [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
lemma onEvent_add_compl (Y : α × (ℕ → E) → ℝ) (A : Set ℝ) (p : α × (ℕ → E)) :
    onEvent Y A F p + onEvent Y Aᶜ F p = F p := by
  by_cases h : Y p ∈ A <;> simp [onEvent, h]

lemma IsTest.onEvent (hF : IsTest P κ n F) {Y : α × (ℕ → E) → ℝ} (hY : Measurable Y)
    (hYarr : IsArr P κ Y) (hYdep : ∀ a v w, (∀ m < n, v m = w m) → Y (a, v) = Y (a, w))
    {A : Set ℝ} (hA : MeasurableSet A) : IsTest P κ n (onEvent Y A F) := by
  classical
  obtain ⟨B, hB⟩ := hF.bdd
  refine ⟨?_, fun p => ?_, ⟨B, fun p => ?_⟩, ?_, fun a v w h => ?_⟩
  · exact Measurable.ite (hY hA) hF.meas measurable_const
  · unfold Limit.onEvent; split_ifs
    · exact hF.nonneg p
    · exact le_rfl
  · unfold Limit.onEvent; split_ifs
    · exact hB p
    · exact (hF.nonneg p).trans (hB p)
  · refine ((hYarr.prodMk hF.arr).comp
      (u := fun q : ℝ × ℝ => if q.1 ∈ A then q.2 else 0)
      (Measurable.ite (measurable_fst hA) measurable_snd measurable_const)).congr
        (ae_of_all _ fun p => ?_)
    simp only [Limit.onEvent]
  · simp only [Limit.onEvent, hYdep a v w h, hF.dep a v w h]

/-! ## Random levels -/

section Levels

variable [IsProbabilityMeasure P]

/-- The property that is spread over a compact set of levels. -/
def LevelBound (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ)
    (X Y F₀ : α × (ℕ → E) → ℝ) (c : ℝ → ℝ) (δ : ℝ) (A : Set ℝ) : Prop :=
  ∃ A', A ⊆ A' ∧ MeasurableSet A' ∧ ∀ F, IsTest P κ n F → (∀ p, F p ≠ 0 → F₀ p ≠ 0) →
    (∀ p, F p ≠ 0 → Y p ∈ A') →
      |∫ p, F p * (X p - c (Y p)) ∂sampleLaw P κ| ≤ δ * ∫ p, F p ∂sampleLaw P κ

variable {X Y F₀ : α × (ℕ → E) → ℝ} {c : ℝ → ℝ} {δ : ℝ}

omit [IsProbabilityMeasure P] in
lemma levelBound_empty : LevelBound P κ n X Y F₀ c δ ∅ := by
  refine ⟨∅, le_rfl, MeasurableSet.empty, fun F _ _ h => ?_⟩
  have h0 : ∀ p, F p = 0 := fun p => by
    by_contra hp
    exact h p hp
  simp [h0]

lemma levelBound_union (hY : Measurable Y) (hYarr : IsArr P κ Y)
    (hYdep : ∀ a v w, (∀ m < n, v m = w m) → Y (a, v) = Y (a, w))
    (hW : Measurable fun p => X p - c (Y p)) {C : ℝ} (hC : ∀ p, |X p - c (Y p)| ≤ C)
    {A A₂ : Set ℝ} (h : LevelBound P κ n X Y F₀ c δ A) (h₂ : LevelBound P κ n X Y F₀ c δ A₂) :
    LevelBound P κ n X Y F₀ c δ (A ∪ A₂) := by
  obtain ⟨A', hA, hm, h⟩ := h
  obtain ⟨A₂', hA₂, hm₂, h₂⟩ := h₂
  refine ⟨A' ∪ A₂', Set.union_subset_union hA hA₂, hm.union hm₂, fun F hF hF₀ hFY => ?_⟩
  have t1 := hF.onEvent hY hYarr hYdep hm
  have t2 := hF.onEvent hY hYarr hYdep hm.compl
  have b1 := h _ t1 (fun p hp => hF₀ p (onEvent_ne_zero hp).2) fun p hp => (onEvent_ne_zero hp).1
  have b2 := h₂ _ t2 (fun p hp => hF₀ p (onEvent_ne_zero hp).2) fun p hp =>
    (hFY p (onEvent_ne_zero hp).2).resolve_left (onEvent_ne_zero hp).1
  have e1 : ∫ p, F p * (X p - c (Y p)) ∂sampleLaw P κ
      = ∫ p, onEvent Y A' F p * (X p - c (Y p)) ∂sampleLaw P κ
        + ∫ p, onEvent Y A'ᶜ F p * (X p - c (Y p)) ∂sampleLaw P κ := by
    rw [← integral_add (t1.integrable_mul hW hC) (t2.integrable_mul hW hC)]
    simp only [← add_mul, onEvent_add_compl]
  have e2 : ∫ p, F p ∂sampleLaw P κ = ∫ p, onEvent Y A' F p ∂sampleLaw P κ
      + ∫ p, onEvent Y A'ᶜ F p ∂sampleLaw P κ := by
    rw [← integral_add t1.integrable t2.integrable]
    simp only [onEvent_add_compl]
  rw [e1, e2, mul_add]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- One level: the bound with the constant `c r` gives the bound with `c (Y)`. -/
lemma levelBound_nhds (hX : Measurable X) (hY : Measurable Y) (hc : Continuous c) {C : ℝ}
    (hXC : ∀ p, |X p| ≤ C) (hcC : ∀ y, |c y| ≤ C) (hδ : 0 < δ) {r : ℝ}
    (H : ∃ ρ : ℝ, 0 < ρ ∧ ∀ F, IsTest P κ n F → (∀ p, F p ≠ 0 → F₀ p ≠ 0) →
      (∀ p, F p ≠ 0 → |Y p - r| < ρ) →
        |∫ p, F p * (X p - c r) ∂sampleLaw P κ| ≤ δ * ∫ p, F p ∂sampleLaw P κ) :
    ∃ A ∈ 𝓝 r, LevelBound P κ n X Y F₀ c (2 * δ) A := by
  obtain ⟨ρ, hρ, H⟩ := H
  obtain ⟨ρ', hρ', hcr⟩ := Metric.continuous_iff.1 hc r δ hδ
  refine ⟨Metric.ball r (min ρ ρ'), Metric.ball_mem_nhds r (lt_min hρ hρ'), _, le_rfl,
    Metric.isOpen_ball.measurableSet, fun F hF hF₀ hFY => ?_⟩
  have h1 := H F hF hF₀ fun p hp => by
    have := Metric.mem_ball.1 (hFY p hp)
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_left _ _)
  have hcY : Measurable fun p => c r - c (Y p) := measurable_const.sub (hc.measurable.comp hY)
  have i1 := hF.integrable_mul (hX.sub measurable_const) (W := fun p => X p - c r) (C := C + C)
    fun p => (abs_sub _ _).trans (add_le_add (hXC p) (hcC r))
  have i2 := hF.integrable_mul hcY (C := C + C)
    fun p => (abs_sub _ _).trans (add_le_add (hcC r) (hcC _))
  have h2 : |∫ p, F p * (c r - c (Y p)) ∂sampleLaw P κ| ≤ δ * ∫ p, F p ∂sampleLaw P κ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hF.integrable.const_mul δ) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.nonneg p), mul_comm δ]
    by_cases hp : F p = 0
    · simp [hp]
    · have h3 := hcr (Y p) ((Metric.mem_ball.1 (hFY p hp)).trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_sub_comm] at h3
      exact mul_le_mul_of_nonneg_left h3.le (hF.nonneg p)
  have e : ∫ p, F p * (X p - c (Y p)) ∂sampleLaw P κ = ∫ p, F p * (X p - c r) ∂sampleLaw P κ
      + ∫ p, F p * (c r - c (Y p)) ∂sampleLaw P κ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    ring
  rw [e, two_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- From fixed levels to random levels. -/
theorem integral_eq_zero_of_levels (hX : Measurable X) (hY : Measurable Y)
    (hYarr : IsArr P κ Y) (hYdep : ∀ a v w, (∀ m < n, v m = w m) → Y (a, v) = Y (a, w))
    (hc : Continuous c) {C : ℝ} (hXC : ∀ p, |X p| ≤ C) (hcC : ∀ y, |c y| ≤ C) {K : Set ℝ}
    (hK : IsCompact K) (hF₀ : IsTest P κ n F₀) (hF₀Y : ∀ p, F₀ p ≠ 0 → Y p ∈ K)
    (H : ∀ r ∈ K, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ F, IsTest P κ n F →
      (∀ p, F p ≠ 0 → F₀ p ≠ 0) → (∀ p, F p ≠ 0 → |Y p - r| < ρ) →
        |∫ p, F p * (X p - c r) ∂sampleLaw P κ| ≤ δ * ∫ p, F p ∂sampleLaw P κ) :
    ∫ p, F₀ p * (X p - c (Y p)) ∂sampleLaw P κ = 0 := by
  have hW : Measurable fun p => X p - c (Y p) := hX.sub (hc.measurable.comp hY)
  have hWC : ∀ p, |X p - c (Y p)| ≤ C + C := fun p =>
    (abs_sub _ _).trans (add_le_add (hXC p) (hcC _))
  have key : ∀ δ : ℝ, 0 < δ → |∫ p, F₀ p * (X p - c (Y p)) ∂sampleLaw P κ|
      ≤ 2 * δ * ∫ p, F₀ p ∂sampleLaw P κ := fun δ hδ => by
    obtain ⟨A', hKA, -, h⟩ := hK.induction_on (p := LevelBound P κ n X Y F₀ c (2 * δ))
      levelBound_empty (fun A A₂ hAA ⟨A', hA, h⟩ => ⟨A', hAA.trans hA, h⟩)
      (fun A A₂ h h₂ => levelBound_union hY hYarr hYdep hW hWC h h₂) fun r hr => by
        obtain ⟨A, hA, h⟩ := levelBound_nhds hX hY hc hXC hcC hδ (H r hr δ hδ)
        exact ⟨A, mem_nhdsWithin_of_mem_nhds hA, h⟩
    exact h F₀ hF₀ (fun _ hp => hp) fun p hp => hKA (hF₀Y p hp)
  have hlim : Tendsto (fun δ : ℝ => 2 * δ * ∫ p, F₀ p ∂sampleLaw P κ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => 2 * δ * ∫ p, F₀ p ∂sampleLaw P κ) (𝓝 0)
        (𝓝 (2 * 0 * ∫ p, F₀ p ∂sampleLaw P κ)) :=
      (Continuous.mul (by fun_prop) continuous_const).tendsto _
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)
  exact abs_nonpos_iff.1 h0

end Levels

/-! ## The whole array -/

section Whole

/-- The events of finite blocks. -/
def blockSets : Set (Set Arr) :=
  {A | ∃ (n : ℕ) (B : Set (Fin n → Fin n → ℝ)), MeasurableSet B ∧ block n ⁻¹' B = A}

lemma measurable_block (n : ℕ) : Measurable (block n) := by unfold block; fun_prop

/-- An event of the block of the labels `< n` is an event of every larger block. -/
lemma exists_block_lift {n m : ℕ} (hnm : n ≤ m) {B : Set (Fin n → Fin n → ℝ)}
    (hB : MeasurableSet B) :
    ∃ B' : Set (Fin m → Fin m → ℝ), MeasurableSet B' ∧ block m ⁻¹' B' = block n ⁻¹' B :=
  ⟨(fun x i j => x (Fin.castLE hnm i) (Fin.castLE hnm j)) ⁻¹' B,
    (by fun_prop : Measurable fun (x : Fin m → Fin m → ℝ) (i j : Fin n) =>
      x (Fin.castLE hnm i) (Fin.castLE hnm j)) hB, rfl⟩

lemma isPiSystem_blockSets : IsPiSystem blockSets := by
  rintro _ ⟨n, B, hB, rfl⟩ _ ⟨m, B', hB', rfl⟩ -
  obtain ⟨C, hC, h⟩ := exists_block_lift (le_max_left n m) hB
  obtain ⟨C', hC', h'⟩ := exists_block_lift (le_max_right n m) hB'
  exact ⟨max n m, C ∩ C', hC.inter hC', by rw [Set.preimage_inter, h, h']⟩

lemma generateFrom_blockSets :
    (MeasurableSpace.pi : MeasurableSpace Arr) = MeasurableSpace.generateFrom blockSets := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    rintro _ ⟨s, hs, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨max i j + 1,
      (fun x => x ⟨i, by omega⟩ ⟨j, by omega⟩) ⁻¹' s, ?_, rfl⟩
    exact (by fun_prop : Measurable fun x : Fin (max i j + 1) → Fin (max i j + 1) → ℝ =>
      x ⟨i, by omega⟩ ⟨j, by omega⟩) hs
  · rintro _ ⟨n, B, hB, rfl⟩
    exact measurable_block n hB

lemma measurable_gram_snd [SecondCountableTopology E] [BorelSpace E] :
    Measurable fun p : α × (ℕ → E) => gram p.2 := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases hij : i = j
  · simp [gram, hij]
  · simp only [gram, hij, ite_false]; fun_prop

/-- The indicator of an event of a finite block is a test. -/
lemma isTest_block [SecondCountableTopology E] [BorelSpace E] {B : Set (Fin n → Fin n → ℝ)}
    (hB : MeasurableSet B) :
    IsTest P κ n (((fun p : α × (ℕ → E) => gram p.2) ⁻¹' (block n ⁻¹' B)).indicator
      fun _ => 1) := by
  classical
  have hA' : MeasurableSet (block n ⁻¹' B) := measurable_block n hB
  refine ⟨measurable_const.indicator (measurable_gram_snd hA'),
    fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p,
    ⟨1, fun p => Set.indicator_le_self' (fun _ _ => zero_le_one) p⟩,
    isArr_gram (g := (block n ⁻¹' B).indicator fun _ => 1) (measurable_const.indicator hA'), ?_⟩
  intro a v w h
  have : block n (gram v) = block n (gram w) := by
    funext i j
    simp [block, gram, h i i.2, h j j.2]
  simp only [Set.indicator_apply, Set.mem_preimage, this]

variable [IsProbabilityMeasure P] [SecondCountableTopology E] [BorelSpace E]

omit [IsProbabilityMeasure P] in
lemma setIntegral_gram_eq_zero {W : α × (ℕ → E) → ℝ} (hW : Integrable W (sampleLaw P κ)) {n₀ : ℕ}
    (H : ∀ n, n₀ ≤ n → ∀ F, IsTest P κ n F → ∫ p, F p * W p ∂sampleLaw P κ = 0)
    {A : Set Arr} (hA : MeasurableSet A) :
    ∫ p in (fun p : α × (ℕ → E) => gram p.2) ⁻¹' A, W p ∂sampleLaw P κ = 0 := by
  have hbl : ∀ n, n₀ ≤ n → ∀ B : Set (Fin n → Fin n → ℝ), MeasurableSet B →
      ∫ p in (fun p : α × (ℕ → E) => gram p.2) ⁻¹' (block n ⁻¹' B), W p ∂sampleLaw P κ = 0 :=
    fun n hn B hB => by
      rw [← integral_indicator (measurable_gram_snd (measurable_block n hB)),
        ← H n hn _ (isTest_block hB)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ (fun p : α × (ℕ → E) => gram p.2) ⁻¹' (block n ⁻¹' B)
      · simp only [Set.indicator_of_mem hp, one_mul]
      · simp only [Set.indicator_of_notMem hp, zero_mul]
  have huniv : ∫ p, W p ∂sampleLaw P κ = 0 := by
    simpa using hbl n₀ le_rfl Set.univ MeasurableSet.univ
  induction A, hA using MeasurableSpace.induction_on_inter generateFrom_blockSets
    isPiSystem_blockSets with
  | empty => simp
  | basic t ht =>
    obtain ⟨n, B, hB, rfl⟩ := ht
    obtain ⟨B', hB', h⟩ := exists_block_lift (le_max_left n n₀) hB
    rw [← h]
    exact hbl (max n n₀) (le_max_right _ _) B' hB'
  | compl t ht ih =>
    have := integral_add_compl (measurable_gram_snd (α := α) (E := E) ht) hW
    rw [ih, huniv, zero_add] at this
    exact this
  | iUnion f hd hm ih =>
    rw [Set.preimage_iUnion, integral_iUnion (fun i => measurable_gram_snd (hm i))
      (fun i j hij => (hd hij).preimage _) hW.integrableOn]
    simp [ih]

/-- The σ-algebra of the overlap array. -/
@[implicit_reducible]
noncomputable def gramAlg (α E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    MeasurableSpace (α × (ℕ → E)) :=
  MeasurableSpace.comap (fun p => gram p.2) MeasurableSpace.pi

/-- From tests to all bounded measurable functions of the overlap array. -/
theorem integral_gram_mul_eq_zero {W : α × (ℕ → E) → ℝ} (hW : Measurable W) {C : ℝ}
    (hC : ∀ p, |W p| ≤ C) (n₀ : ℕ)
    (H : ∀ n, n₀ ≤ n → ∀ F, IsTest P κ n F → ∫ p, F p * W p ∂sampleLaw P κ = 0)
    {Φ : Arr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B) :
    ∫ p, Φ (gram p.2) * W p ∂sampleLaw P κ = 0 := by
  obtain ⟨B, hB⟩ := hB
  have hg : Measurable fun p : α × (ℕ → E) => gram p.2 := measurable_gram_snd
  have hWi : Integrable W (sampleLaw P κ) := integrable_of_bdd hW hC
  have hle : gramAlg α E ≤ Prod.instMeasurableSpace := hg.comap_le
  have h0 : (fun _ => (0 : ℝ)) =ᵐ[sampleLaw P κ] (sampleLaw P κ)[W | gramAlg α E] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hWi (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => ?_) aestronglyMeasurable_const
    obtain ⟨A, hA, rfl⟩ := hs
    rw [setIntegral_gram_eq_zero hWi H hA]
    simp
  have hΦm' : Measurable[gramAlg α E] fun p : α × (ℕ → E) => Φ (gram p.2) :=
    fun s hs => ⟨Φ ⁻¹' s, hΦ hs, rfl⟩
  have hΦm : StronglyMeasurable[gramAlg α E] fun p : α × (ℕ → E) => Φ (gram p.2) :=
    hΦm'.stronglyMeasurable
  have hi : Integrable (fun p : α × (ℕ → E) => Φ (gram p.2) * W p) (sampleLaw P κ) :=
    integrable_of_bdd ((hΦ.comp hg).mul hW) (B := B * C) fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hC p) (abs_nonneg _) ((abs_nonneg _).trans (hB (gram p.2)))
  rw [← integral_condExp hle]
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := sampleLaw P κ) hΦm hi hWi
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, h0] with p h1 h0
  refine h1.trans ?_
  simp [← h0]

end Whole

end KacSpinGlass.Limit
