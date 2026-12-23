-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsCore
public import KacSpinGlass.Limit.TypedDefs

/-!
# Two temperatures: pieces of the probability space

* `tmom_abs_integral_le_of_cover`: an estimate `|∫_A f| ≤ C P(A)` for all measurable subsets `A` of
  countably many events that cover the space gives `|∫ f| ≤ C`.
* `tmom_near_sq`, `tmom_near_abs`: on an event on which the overlap of the labels `i`, `n` of one
  type is close to `Q`, their magnetizations are close to each other in mean.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Countable covers -/

section Cover

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}

/-- Disjoint measurable pieces of a countable cover. -/
theorem tmom_exists_pieces {T : Type*} [Countable T] {g : T → Set 𝒳}
    (hg : ∀ x, MeasurableSet (g x)) : ∃ c : T → Set 𝒳, (∀ x, MeasurableSet (c x)) ∧
      (∀ x, c x ⊆ g x) ∧ Pairwise (Function.onFun Disjoint c) ∧ ∀ R, (∃ x, R ∈ g x) →
        ∃ x, R ∈ c x := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat T
  refine ⟨fun x => g x \ ⋃ y, ⋃ _ : e y < e x, g y, fun x => (hg x).diff
    (MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => hg y),
    fun x => Set.sdiff_subset, fun x y hxy => ?_, fun R hR => ?_⟩
  · refine Set.disjoint_left.2 fun R hx hy => ?_
    rcases lt_or_gt_of_ne (he.ne hxy) with h | h
    · exact hy.2 (Set.mem_iUnion₂.2 ⟨x, h, hx.1⟩)
    · exact hx.2 (Set.mem_iUnion₂.2 ⟨y, h, hy.1⟩)
  · have h : ∃ n, ∃ x, e x = n ∧ R ∈ g x := by
      obtain ⟨x, hx⟩ := hR
      exact ⟨e x, x, rfl, hx⟩
    obtain ⟨x, hx, hxR⟩ := Nat.find_spec h
    refine ⟨x, hxR, fun hR' => ?_⟩
    obtain ⟨y, hy, hyR⟩ := Set.mem_iUnion₂.1 hR'
    exact Nat.find_min h (hx ▸ hy) ⟨y, rfl, hyR⟩

theorem tmom_integral_nonpos_of_pieces {T : Type*} [Countable T] {s : T → Set Ω}
    (hs : ∀ x, MeasurableSet (s x)) (hd : Pairwise (Function.onFun Disjoint s))
    (hcov : ∀ᵐ ω ∂P, ∃ x, ω ∈ s x) {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ x, ∫ ω in s x, f ω ∂P ≤ 0) : ∫ ω, f ω ∂P ≤ 0 := by
  have h1 := hasSum_integral_iUnion hs hd (hf.integrableOn (s := ⋃ x, s x))
  have h2 : ∫ ω in ⋃ x, s x, f ω ∂P = ∫ ω, f ω ∂P := by
    rw [Measure.restrict_eq_self_of_ae_mem (hcov.mono fun ω hω => Set.mem_iUnion.2 hω)]
  rw [h2] at h1
  exact hasSum_le h h1 hasSum_zero

/-- **An estimate on the pieces of a countable cover.** -/
theorem tmom_abs_integral_le_of_cover [IsProbabilityMeasure P] {T : Type*} [Countable T]
    {X : Ω → 𝒳} (hX : Measurable X) {g : T → Set 𝒳} (hg : ∀ x, MeasurableSet (g x))
    (hcov : ∀ᵐ ω ∂P, ∃ x, X ω ∈ g x) {f : Ω → ℝ} (hf : Integrable f P) {C : ℝ}
    (h : ∀ x, ∀ A ⊆ g x, MeasurableSet A →
      |∫ ω in X ⁻¹' A, f ω ∂P| ≤ C * P.real (X ⁻¹' A)) : |∫ ω, f ω ∂P| ≤ C := by
  obtain ⟨c, hc, hcg, hcd, hcc⟩ := tmom_exists_pieces hg
  have key : ∀ ε : ℝ, |ε| = 1 → ε * ∫ ω, f ω ∂P - C ≤ 0 := by
    intro ε hε
    have h1 := tmom_integral_nonpos_of_pieces (P := P) (s := fun x => X ⁻¹' c x)
      (fun x => hX (hc x)) (fun x y hxy => (hcd hxy).preimage X)
      (hcov.mono fun ω hω => hcc _ hω) ((hf.const_mul ε).sub (integrable_const C)) fun x => by
        simp only [Pi.sub_apply]
        rw [integral_sub (hf.const_mul ε).integrableOn (integrable_const C).integrableOn,
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm _ C]
        have h2 := h x (c x) (hcg x) (hc x)
        have h3 := le_abs_self (ε * ∫ ω in X ⁻¹' c x, f ω ∂P)
        rw [abs_mul, hε, one_mul] at h3
        linarith
    simp only [Pi.sub_apply] at h1
    rw [integral_sub (hf.const_mul ε) (integrable_const C), integral_const_mul,
      integral_const] at h1
    simpa using h1
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [key (-1) (by simp)]
  · linarith [key 1 (by simp)]

end Cover

/-! ## Near labels have near magnetizations -/

section Near

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Ω → Arr} {m : Ω → ℕ → ℝ} {Q : ℝ}

open Classical in
/-- The indicator of the event `S ∈ A`. -/
noncomputable def pieceInd (S : Ω → Arr) (A : Set Arr) (ω : Ω) : ℝ := if S ω ∈ A then 1 else 0

omit [MeasurableSpace Ω] in
theorem pieceInd_nonneg (A : Set Arr) (ω : Ω) : 0 ≤ pieceInd S A ω := by
  unfold pieceInd
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
theorem pieceInd_abs_le (A : Set Arr) (ω : Ω) : |pieceInd S A ω| ≤ 1 := by
  unfold pieceInd
  split_ifs <;> simp

theorem measurable_pieceInd (hS : Measurable S) {A : Set Arr} (hA : MeasurableSet A) :
    Measurable (pieceInd S A) := by
  classical
  exact Measurable.ite (hS hA) measurable_const measurable_const

omit [IsProbabilityMeasure P] in
theorem integral_pieceInd_mul (hS : Measurable S) {A : Set Arr} (hA : MeasurableSet A)
    (f : Ω → ℝ) : ∫ ω, pieceInd S A ω * f ω ∂P = ∫ ω in S ⁻¹' A, f ω ∂P := by
  classical
  rw [← integral_indicator (hS hA)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [pieceInd, Set.indicator, Set.mem_preimage]
  split_ifs <;> simp

omit [IsProbabilityMeasure P] in
theorem integral_pieceInd (hS : Measurable S) {A : Set Arr} (hA : MeasurableSet A) :
    ∫ ω, pieceInd S A ω ∂P = P.real (S ⁻¹' A) := by
  have h := integral_pieceInd_mul (P := P) hS hA fun _ => 1
  simpa using h

/-- What is known of the magnetizations `m ω n` of the labels of one type with the array `S`. -/
structure OneTypeMag (P : Measure Ω) (S : Ω → Arr) (m : Ω → ℕ → ℝ) (Q : ℝ) : Prop where
  measS : Measurable S
  meas : ∀ n, Measurable fun ω => m ω n
  bound : ∀ ω n, |m ω n| ≤ 1
  boundS : ∀ᵐ ω ∂P, ∀ i j, |S ω i j| ≤ 1
  site : ∀ A : Set Arr, MeasurableSet A → ∀ i j, i ≠ j →
    ∫ ω, pieceInd S A ω * (m ω i * m ω j) ∂P = ∫ ω, pieceInd S A ω * S ω i j ∂P
  square : ∀ A : Set Arr, MeasurableSet A → ∀ i,
    ∫ ω, pieceInd S A ω * m ω i ^ 2 ∂P = ∫ ω, pieceInd S A ω * Q ∂P

theorem tmom_integrable_piece (hS : Measurable S) {A : Set Arr} (hA : MeasurableSet A) {W : Ω → ℝ}
    (hW : Measurable W) {C : ℝ} (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    Integrable (fun ω => pieceInd S A ω * W ω) P := by
  refine Integrable.of_bound ((measurable_pieceInd hS hA).mul hW).aestronglyMeasurable C ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pieceInd_abs_le A ω)).trans hω

omit [IsProbabilityMeasure P] in
theorem tmom_integral_combine {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) :
    ∫ ω, (f₁ ω + f₂ ω - 2 * f₃ ω) ∂P = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P - 2 * ∫ ω, f₃ ω ∂P := by
  have h4 : Integrable (fun ω => f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_sub h4 (h₃.const_mul 2), integral_add h₁ h₂, integral_const_mul]

theorem tmom_near_sq (h : OneTypeMag P S m Q) {A : Set Arr} (hA : MeasurableSet A) {i n : ℕ}
    (hin : i ≠ n) {ε : ℝ} (hε : ∀ R ∈ A, Q - ε < R i n) :
    ∫ ω, pieceInd S A ω * (m ω i - m ω n) ^ 2 ∂P ≤ 2 * ε * ∫ ω, pieceInd S A ω ∂P := by
  have hb2 (n : ℕ) : ∀ᵐ ω ∂P, |m ω n ^ 2| ≤ 1 := ae_of_all _ fun ω => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h.bound ω n)
  have hb3 : ∀ᵐ ω ∂P, |m ω i * m ω n| ≤ 1 := ae_of_all _ fun ω => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound ω i)).trans (h.bound ω n)
  have i1 := tmom_integrable_piece h.measS hA ((h.meas i).pow_const 2) (hb2 i)
  have i2 := tmom_integrable_piece h.measS hA ((h.meas n).pow_const 2) (hb2 n)
  have i3 : Integrable (fun ω => pieceInd S A ω * (m ω i * m ω n)) P :=
    tmom_integrable_piece h.measS hA ((h.meas i).mul (h.meas n)) hb3
  have hSm : Measurable fun ω => S ω i n :=
    (measurable_pi_apply n).comp ((measurable_pi_apply i).comp h.measS)
  have i4 := tmom_integrable_piece h.measS hA hSm (h.boundS.mono fun ω hω => hω i n)
  have i5 := tmom_integrable_piece (P := P) h.measS hA (W := fun _ => Q) measurable_const
    (ae_of_all _ fun _ => le_rfl)
  have e1 : ∫ ω, pieceInd S A ω * (m ω i - m ω n) ^ 2 ∂P =
      ∫ ω, pieceInd S A ω * (2 * Q - 2 * S ω i n) ∂P := by
    have h1 : ∀ ω, pieceInd S A ω * (m ω i - m ω n) ^ 2 =
        pieceInd S A ω * m ω i ^ 2 + pieceInd S A ω * m ω n ^ 2 -
          2 * (pieceInd S A ω * (m ω i * m ω n)) := fun ω => by ring
    have h2 : ∀ ω, pieceInd S A ω * (2 * Q - 2 * S ω i n) =
        pieceInd S A ω * Q + pieceInd S A ω * Q - 2 * (pieceInd S A ω * S ω i n) :=
      fun ω => by ring
    simp_rw [h1, h2]
    rw [tmom_integral_combine i1 i2 i3, tmom_integral_combine i5 i5 i4,
      h.square A hA i, h.square A hA n, h.site A hA i n hin]
  rw [e1, ← integral_const_mul]
  have i6 := tmom_integrable_piece (P := P) h.measS hA (W := fun _ => 1) (C := 1) measurable_const
    (ae_of_all _ fun _ => by simp)
  simp only [mul_one] at i6
  refine integral_mono ?_ (i6.const_mul _) fun ω => ?_
  · refine ((i5.const_mul 2).sub (i4.const_mul 2)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  · simp only [pieceInd]
    split_ifs with hω
    · linarith [hε _ hω]
    · simp

theorem tmom_near_abs (h : OneTypeMag P S m Q) {A : Set Arr} (hA : MeasurableSet A) {i n : ℕ}
    (hin : i ≠ n) {s : ℝ} (hs : 0 < s) (hε : ∀ R ∈ A, Q - s ^ 2 / 2 < R i n) :
    ∫ ω, pieceInd S A ω * |m ω i - m ω n| ∂P ≤ s * ∫ ω, pieceInd S A ω ∂P := by
  have h1 := tmom_near_sq h hA hin hε
  have hm : Measurable fun ω => m ω i - m ω n := (h.meas i).sub (h.meas n)
  have hb (ω : Ω) : |m ω i - m ω n| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [h.bound ω i, h.bound ω n])
  have i1 := tmom_integrable_piece (P := P) h.measS hA (C := 2)
    (continuous_abs.measurable.comp hm) (ae_of_all _ fun ω => by simpa using hb ω)
  have i2 := tmom_integrable_piece (P := P) h.measS hA (C := 2 ^ 2) (hm.pow_const 2)
    (ae_of_all _ fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
  have i6 := tmom_integrable_piece (P := P) h.measS hA (W := fun _ => 1) (C := 1) measurable_const
    (ae_of_all _ fun _ => by simp)
  simp only [mul_one] at i6
  have h2 : ∫ ω, pieceInd S A ω * |m ω i - m ω n| ∂P ≤
      ∫ ω, (2 * s)⁻¹ * (pieceInd S A ω * (m ω i - m ω n) ^ 2) + s / 2 * pieceInd S A ω ∂P := by
    refine integral_mono i1 ((i2.const_mul _).add (i6.const_mul _)) fun ω => ?_
    have h3 : |m ω i - m ω n| ≤ (2 * s)⁻¹ * (m ω i - m ω n) ^ 2 + s / 2 := by
      rw [← sq_abs (m ω i - m ω n)]
      have h4 : (2 * s)⁻¹ * |m ω i - m ω n| ^ 2 + s / 2 - |m ω i - m ω n| =
          (2 * s)⁻¹ * (|m ω i - m ω n| - s) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ (2 * s)⁻¹ * (|m ω i - m ω n| - s) ^ 2 := by positivity
      linarith
    have h6 := mul_le_mul_of_nonneg_left h3 (pieceInd_nonneg (S := S) A ω)
    refine h6.trans (le_of_eq ?_)
    ring
  rw [integral_add (i2.const_mul _) (i6.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h7 : (2 * s)⁻¹ * ∫ ω, pieceInd S A ω * (m ω i - m ω n) ^ 2 ∂P ≤
      (2 * s)⁻¹ * (2 * (s ^ 2 / 2) * ∫ ω, pieceInd S A ω ∂P) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h8 : (2 * s)⁻¹ * (2 * (s ^ 2 / 2) * ∫ ω, pieceInd S A ω ∂P) =
      s / 2 * ∫ ω, pieceInd S A ω ∂P := by
    field_simp
  linarith

end Near

end KacSpinGlass.Limit
