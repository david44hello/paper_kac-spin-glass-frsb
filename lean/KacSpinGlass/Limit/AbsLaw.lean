-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# An ultrametric array is determined by the law of one new overlap

`IsRowArray K ρ P U`: the random array `U` is symmetric, ultrametric, has diagonal `K`, entries in
`[0, K]`, and given the labels `< n`, the overlap of a new label `n` with an old label `i` has the
law `(ρ + ∑_{j ≠ i} δ_{U i j}) / n`. Two such arrays with the same `K` and `ρ` have the same law.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

/-- See the header. The row rule is stated for the tails `{U i n > t}`. -/
structure IsRowArray {Ω : Type*} [MeasurableSpace Ω] (K : ℝ) (ρ : Measure ℝ) (P : Measure Ω)
    (U : Ω → Arr) : Prop where
  meas : Measurable U
  symm : ∀ ω i j, U ω i j = U ω j i
  diag : ∀ ω i, U ω i i = K
  mem : ∀ᵐ ω ∂P, ∀ i j, U ω i j ∈ Icc 0 K
  ultra : ∀ᵐ ω ∂P, ∀ i j k, min (U ω i j) (U ω i k) ≤ U ω j k
  row : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∀ (Φ : (Fin n → Fin n → ℝ) → ℝ), Measurable Φ →
    (∃ B, ∀ x, |Φ x| ≤ B) → ∀ t : ℝ,
      n * ∫ ω, Φ (block n (U ω)) * (Ioi t).indicator 1 (U ω i n) ∂P
        = ∫ ω, Φ (block n (U ω)) * (ρ.real (Ioi t)
            + ∑ j ∈ (Finset.range n).erase i, (Ioi t).indicator 1 (U ω i j)) ∂P

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {K : ℝ} {ρ : Measure ℝ}
  {P : Measure Ω} {P' : Measure Ω'} {U : Ω → Arr} {U' : Ω' → Arr}

private theorem measurable_block_aux (n : ℕ) : Measurable (block n) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply (j : ℕ)).comp (measurable_pi_apply (i : ℕ))

private theorem measurable_newRow_aux (n : ℕ) (hU : Measurable U) :
    Measurable (fun ω => fun i : Fin n => U ω i n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_apply n).comp
    (measurable_pi_apply (i : ℕ))).comp hU

/-- Reconstruct the next symmetric block from the old block and the new row. -/
private def attachRow (n : ℕ) (K : ℝ)
    (p : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun i j =>
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then p.1 ⟨i, hi⟩ ⟨j, hj⟩ else p.2 ⟨i, hi⟩
    else
      if hj : (j : ℕ) < n then p.2 ⟨j, hj⟩ else K

private theorem measurable_attachRow (n : ℕ) (K : ℝ) :
    Measurable (attachRow n K) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  dsimp only [attachRow]
  split_ifs with hi hj hj
  · exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp
      ((measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp measurable_fst)
  · exact (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp measurable_snd
  · exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp measurable_snd
  · exact measurable_const

private theorem IsRowArray.block_succ_eq_attachRow (hU : IsRowArray K ρ P U)
    (n : ℕ) (ω : Ω) :
    block (n + 1) (U ω) =
      attachRow n K (block n (U ω), fun i : Fin n => U ω i n) := by
  funext i j
  dsimp only [block, attachRow]
  split_ifs with hi hj hj
  · rfl
  · have hjn : (j : ℕ) = n :=
      le_antisymm (Nat.le_of_lt_succ j.isLt) (le_of_not_gt hj)
    exact congrArg (fun k : ℕ => U ω i k) hjn
  · have hin : (i : ℕ) = n :=
      le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi)
    calc
      U ω i j = U ω j i := hU.symm ω i j
      _ = U ω j n := congrArg (fun k : ℕ => U ω j k) hin
  · have hin : (i : ℕ) = n :=
      le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi)
    have hjn : (j : ℕ) = n :=
      le_antisymm (Nat.le_of_lt_succ j.isLt) (le_of_not_gt hj)
    rw [hin, hjn]
    exact hU.diag ω n

/-- The old-block factor occurring in the joint-tail reduction. -/
private noncomputable def rowGate (n : ℕ) (m : Fin n) (t : Fin n → ℝ) :
    (Fin n → Fin n → ℝ) → ℝ :=
  ({R : Fin n → Fin n → ℝ | ∀ i, i ≠ m → t i < R i m}).indicator
    (fun _ => (1 : ℝ))

private theorem measurable_rowGate (n : ℕ) (m : Fin n) (t : Fin n → ℝ) :
    Measurable (rowGate n m t) := by
  unfold rowGate
  refine measurable_const.indicator ?_
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt measurable_const
    ((measurable_pi_apply m).comp (measurable_pi_apply i))

private theorem abs_rowGate_le_one (n : ℕ) (m : Fin n) (t : Fin n → ℝ)
    (R : Fin n → Fin n → ℝ) :
    |rowGate n m t R| ≤ 1 := by
  classical
  simp only [rowGate, Set.indicator_apply, Set.mem_setOf_eq]
  split <;> simp

/-- Ultrametricity reduces a joint tail to the largest threshold and an old-block event. -/
private theorem rowArray_joint_tail_iff (R : Arr)
    (hs : ∀ i j, R i j = R j i)
    (hu : ∀ i j k, min (R i j) (R i k) ≤ R j k)
    {n : ℕ} (t : Fin n → ℝ) (m : Fin n) (hm : ∀ i, t i ≤ t m) :
    (∀ i : Fin n, t i < R i n) ↔
      t m < R m n ∧ ∀ i : Fin n, i ≠ m → t i < R i m := by
  constructor
  · intro h
    refine ⟨h m, fun i _ => ?_⟩
    have hi : t i < R n i := by
      rw [hs n i]
      exact h i
    have hm' : t i < R n m := by
      rw [hs n m]
      exact lt_of_le_of_lt (hm i) (h m)
    exact lt_of_lt_of_le (lt_min hi hm') (hu n i m)
  · rintro ⟨h, hg⟩ i
    by_cases him : i = m
    · subst i
      exact h
    · have hi : t i < R m i := by
        rw [hs m i]
        exact hg i him
      exact lt_of_lt_of_le
        (lt_min hi (lt_of_le_of_lt (hm i) h)) (hu m i n)

private theorem IsRowArray.joint_tail_indicator (hU : IsRowArray K ρ P U)
    {n : ℕ} (m : Fin n) (t : Fin n → ℝ) (hm : ∀ i, t i ≤ t m) :
    (fun ω =>
      ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
        (fun _ => (1 : ℝ)) (fun i => U ω i n)) =ᵐ[P]
      (fun ω =>
        rowGate n m t (block n (U ω)) *
          (Ioi (t m)).indicator 1 (U ω m n)) := by
  classical
  filter_upwards [hU.ultra] with ω hu
  have ht := rowArray_joint_tail_iff (U ω) (hU.symm ω) hu t m hm
  simp only [rowGate, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioi,
    Pi.one_apply, block]
  by_cases hmax : t m < U ω m n
  · by_cases hgate : ∀ i : Fin n, i ≠ m → t i < U ω i m
    · have hall : ∀ i : Fin n, t i < U ω i n := ht.mpr ⟨hmax, hgate⟩
      rw [if_pos hall, if_pos hgate, if_pos hmax, mul_one]
    · have hall : ¬ ∀ i : Fin n, t i < U ω i n := by
        intro h
        exact hgate (ht.mp h).2
      rw [if_neg hall, if_neg hgate, if_pos hmax, zero_mul]
  · have hall : ¬ ∀ i : Fin n, t i < U ω i n := by
      intro h
      exact hmax (h m)
    rw [if_neg hall, if_neg hmax, mul_zero]

/-- The joint-tail expectation is determined by the law of the old block. -/
private theorem IsRowArray.joint_tail_rule (hU : IsRowArray K ρ P U)
    {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (t : Fin n → ℝ)
    (hm : ∀ i, t i ≤ t m)
    (Φ : (Fin n → Fin n → ℝ) → ℝ) (hΦ : Measurable Φ)
    (hΦb : ∃ B, ∀ R, |Φ R| ≤ B) :
    n * ∫ ω, Φ (block n (U ω)) *
        ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
          (fun _ => (1 : ℝ)) (fun i => U ω i n) ∂P
      = ∫ ω, (Φ (block n (U ω)) * rowGate n m t (block n (U ω))) *
          (ρ.real (Ioi (t m)) +
            ∑ j ∈ (Finset.range n).erase (m : ℕ),
              (Ioi (t m)).indicator 1 (U ω m j)) ∂P := by
  obtain ⟨B, hB⟩ := hΦb
  have hbound : ∃ B, ∀ R, |Φ R * rowGate n m t R| ≤ B := by
    refine ⟨B, ?_⟩
    intro R
    calc
      |Φ R * rowGate n m t R| = |Φ R| * |rowGate n m t R| := abs_mul _ _
      _ ≤ |Φ R| * 1 :=
        mul_le_mul_of_nonneg_left (abs_rowGate_le_one n m t R) (abs_nonneg _)
      _ = |Φ R| := mul_one _
      _ ≤ B := hB R
  have hInt :
      (∫ ω, Φ (block n (U ω)) *
        ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
          (fun _ => (1 : ℝ)) (fun i => U ω i n) ∂P)
        = ∫ ω, (Φ (block n (U ω)) * rowGate n m t (block n (U ω))) *
            (Ioi (t m)).indicator 1 (U ω m n) ∂P := by
    apply integral_congr_ae
    filter_upwards [hU.joint_tail_indicator m t hm] with ω hω
    rw [hω]
    exact (mul_assoc _ _ _).symm
  rw [hInt]
  exact hU.row n hn (m : ℕ) m.isLt
    (fun R => Φ R * rowGate n m t R)
    (hΦ.mul (measurable_rowGate n m t)) hbound (t m)

/-- Extend the second index of a block row by zero. Only indices below `n` will be used. -/
private def oldRowEntry (n : ℕ) (m : Fin n)
    (R : Fin n → Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then R m ⟨j, hj⟩ else 0

private theorem measurable_oldRowEntry (n : ℕ) (m : Fin n) (j : ℕ) :
    Measurable (fun R => oldRowEntry n m R j) := by
  dsimp only [oldRowEntry]
  split_ifs with hj
  · exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp (measurable_pi_apply m)
  · exact measurable_const

/-- The right-hand side of the joint-tail rule, as a function of the old block alone. -/
private noncomputable def rowRuleRhs (ρ : Measure ℝ) (n : ℕ)
    (m : Fin n) (t : Fin n → ℝ) (Φ : (Fin n → Fin n → ℝ) → ℝ)
    (R : Fin n → Fin n → ℝ) : ℝ :=
  (Φ R * rowGate n m t R) *
    (ρ.real (Ioi (t m)) +
      ∑ j ∈ (Finset.range n).erase (m : ℕ),
        (Ioi (t m)).indicator 1 (oldRowEntry n m R j))

private theorem measurable_rowRuleRhs (ρ : Measure ℝ) (n : ℕ)
    (m : Fin n) (t : Fin n → ℝ) (Φ : (Fin n → Fin n → ℝ) → ℝ)
    (hΦ : Measurable Φ) :
    Measurable (rowRuleRhs ρ n m t Φ) := by
  unfold rowRuleRhs
  refine (hΦ.mul (measurable_rowGate n m t)).mul ?_
  refine measurable_const.add ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator
    (measurableSet_Ioi : MeasurableSet (Ioi (t m)))).comp
      (measurable_oldRowEntry n m j)

private theorem rowRuleRhs_block (ρ : Measure ℝ) (n : ℕ)
    (m : Fin n) (t : Fin n → ℝ) (Φ : (Fin n → Fin n → ℝ) → ℝ)
    (R : Arr) :
    rowRuleRhs ρ n m t Φ (block n R) =
      (Φ (block n R) * rowGate n m t (block n R)) *
        (ρ.real (Ioi (t m)) +
          ∑ j ∈ (Finset.range n).erase (m : ℕ),
            (Ioi (t m)).indicator 1 (R m j)) := by
  have hsum :
      (∑ j ∈ (Finset.range n).erase (m : ℕ),
        (Ioi (t m)).indicator (1 : ℝ → ℝ) (oldRowEntry n m (block n R) j)) =
      ∑ j ∈ (Finset.range n).erase (m : ℕ),
        (Ioi (t m)).indicator (1 : ℝ → ℝ) (R m j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjn : j < n :=
      Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    simp only [oldRowEntry, dif_pos hjn, block]
  dsimp only [rowRuleRhs]
  rw [hsum]

private theorem integral_block_eq_of_map_eq
    (hU : Measurable U) (hU' : Measurable U') (n : ℕ)
    (hblock : P.map (fun ω => block n (U ω)) =
      P'.map (fun ω => block n (U' ω)))
    (F : (Fin n → Fin n → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω, F (block n (U ω)) ∂P) =
      ∫ ω, F (block n (U' ω)) ∂P' := by
  have hB := (measurable_block_aux n).comp hU
  have hB' := (measurable_block_aux n).comp hU'
  calc
    (∫ ω, F (block n (U ω)) ∂P) =
        ∫ R, F R ∂P.map (fun ω => block n (U ω)) :=
      (integral_map hB.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ R, F R ∂P'.map (fun ω => block n (U' ω)) := by
      rw [hblock]
    _ = ∫ ω, F (block n (U' ω)) ∂P' :=
      integral_map hB'.aemeasurable hF.aestronglyMeasurable

/-- Equal old-block laws imply equal mixed joint-tail expectations. -/
private theorem rowArray_joint_tail_integral_eq
    (hU : IsRowArray K ρ P U) (hU' : IsRowArray K ρ P' U')
    (n : ℕ) (hn : 1 ≤ n) (m : Fin n) (t : Fin n → ℝ)
    (hm : ∀ i, t i ≤ t m)
    (hblock : P.map (fun ω => block n (U ω)) =
      P'.map (fun ω => block n (U' ω)))
    (Φ : (Fin n → Fin n → ℝ) → ℝ) (hΦ : Measurable Φ)
    (hΦb : ∃ B, ∀ R, |Φ R| ≤ B) :
    (∫ ω, Φ (block n (U ω)) *
      ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
        (fun _ => (1 : ℝ)) (fun i => U ω i n) ∂P) =
    ∫ ω, Φ (block n (U' ω)) *
      ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
        (fun _ => (1 : ℝ)) (fun i => U' ω i n) ∂P' := by
  have hleft :
      (n : ℝ) * (∫ ω, Φ (block n (U ω)) *
        ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
          (fun _ => (1 : ℝ)) (fun i => U ω i n) ∂P) =
      ∫ ω, rowRuleRhs ρ n m t Φ (block n (U ω)) ∂P := by
    simpa only [rowRuleRhs_block] using
      hU.joint_tail_rule hn m t hm Φ hΦ hΦb
  have hright :
      (n : ℝ) * (∫ ω, Φ (block n (U' ω)) *
        ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
          (fun _ => (1 : ℝ)) (fun i => U' ω i n) ∂P') =
      ∫ ω, rowRuleRhs ρ n m t Φ (block n (U' ω)) ∂P' := by
    simpa only [rowRuleRhs_block] using
      hU'.joint_tail_rule hn m t hm Φ hΦ hΦb
  have hmiddle :
      (∫ ω, rowRuleRhs ρ n m t Φ (block n (U ω)) ∂P) =
      ∫ ω, rowRuleRhs ρ n m t Φ (block n (U' ω)) ∂P' :=
    integral_block_eq_of_map_eq hU.meas hU'.meas n hblock
      (rowRuleRhs ρ n m t Φ) (measurable_rowRuleRhs ρ n m t Φ hΦ)
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hnpos)
  apply mul_left_cancel₀ hn0
  exact hleft.trans (hmiddle.trans hright.symm)

/-- The Borel measurable space on the reals is generated by upper rays. -/
private theorem real_Ioi_generate_aux :
    MeasurableSpace.generateFrom (Set.range (fun a : ℝ => Ioi a)) =
      (inferInstance : MeasurableSpace ℝ) := by
  exact (borel_eq_generateFrom_Ioi ℝ).symm

open MeasurableSpace in
/-- Rectangles with upper orthants in the finite real factor generate the product σ-algebra. -/
private theorem finite_row_rectangles_generate_aux
    (X : Type*) [MeasurableSpace X] (n : ℕ) :
    MeasurableSpace.generateFrom
      {s : Set (X × (Fin n → ℝ)) |
        ∃ A : Set X, MeasurableSet A ∧
          ∃ t : Fin n → ℝ, s = A ×ˢ {r : Fin n → ℝ | ∀ i, t i < r i}} =
      (inferInstance : MeasurableSpace (X × (Fin n → ℝ))) := by
  classical
  let D : Set (Set ℝ) := Set.range (fun a : ℝ => Ioi a)
  have hDgen : MeasurableSpace.generateFrom D =
      (inferInstance : MeasurableSpace ℝ) := by
    exact real_Ioi_generate_aux
  have hDspan : IsCountablySpanning D := by
    refine ⟨(fun k : ℕ => Ioi (-(k : ℝ))), ?_, ?_⟩
    · intro k
      exact ⟨-(k : ℝ), rfl⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt (-x)
      refine ⟨k, ?_⟩
      linarith
  let E : Set (Set (Fin n → ℝ)) :=
    Set.pi Set.univ '' (Set.pi Set.univ (fun _ : Fin n => D))
  have hEgen : MeasurableSpace.generateFrom E =
      (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    generateFrom_eq_pi (fun _ : Fin n => hDgen) (fun _ : Fin n => hDspan)
  have hEspan : IsCountablySpanning E :=
    IsCountablySpanning.pi (fun _ : Fin n => hDspan)
  have hE : E =
      {s : Set (Fin n → ℝ) |
        ∃ t : Fin n → ℝ, s = {r : Fin n → ℝ | ∀ i, t i < r i}} := by
    ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : ∀ i : Fin n, ∃ a : ℝ, Ioi a = v i :=
        fun i => hv i (Set.mem_univ i)
      choose t ht using hv'
      refine ⟨t, ?_⟩
      ext r
      simp only [Set.mem_univ_pi, Set.mem_setOf_eq]
      apply forall_congr'
      intro i
      rw [← ht i]
      rfl
    · rintro ⟨t, rfl⟩
      refine ⟨(fun i => Ioi (t i)), ?_, ?_⟩
      · intro i _
        exact ⟨t i, rfl⟩
      · ext r
        simp only [Set.mem_univ_pi, Set.mem_Ioi, Set.mem_setOf_eq]
  have hrect :
      Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} E =
        {s : Set (X × (Fin n → ℝ)) |
          ∃ A : Set X, MeasurableSet A ∧
            ∃ t : Fin n → ℝ, s = A ×ˢ {r : Fin n → ℝ | ∀ i, t i < r i}} := by
    rw [hE]
    ext s
    constructor
    · rintro ⟨A, hA, T, ⟨t, rfl⟩, rfl⟩
      exact ⟨A, hA, t, rfl⟩
    · rintro ⟨A, hA, t, rfl⟩
      exact ⟨A, hA, _, ⟨t, rfl⟩, rfl⟩
  rw [← hrect]
  exact generateFrom_eq_prod generateFrom_measurableSet hEgen
    isCountablySpanning_measurableSet hEspan

/-- A product of two pulled-back indicators integrates to the real measure of a rectangle. -/
private theorem integral_prod_indicators_aux
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g)
    {A : Set X} {T : Set Y} (hA : MeasurableSet A) (hT : MeasurableSet T) :
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) (f ω) *
      T.indicator (fun _ => (1 : ℝ)) (g ω) ∂P) =
      P.real ((fun ω => (f ω, g ω)) ⁻¹' (A ×ˢ T)) := by
  classical
  calc
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) (f ω) *
        T.indicator (fun _ => (1 : ℝ)) (g ω) ∂P) =
        ∫ ω, ((fun ω => (f ω, g ω)) ⁻¹' (A ×ˢ T)).indicator
          (fun _ => (1 : ℝ)) ω ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      by_cases hωA : f ω ∈ A <;> by_cases hωT : g ω ∈ T <;>
        simp [Set.indicator_apply, hωA, hωT]
    _ = P.real ((fun ω => (f ω, g ω)) ⁻¹' (A ×ˢ T)) := by
      exact integral_indicator_one (μ := P)
        ((hA.prod hT).preimage (hf.prodMk hg))

/-- Measure uniqueness for an old block paired with a finite real row. -/
private theorem block_row_map_eq_of_joint_tails
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (n : ℕ)
    {B : Ω → (Fin n → Fin n → ℝ)} {V : Ω → (Fin n → ℝ)}
    {B' : Ω' → (Fin n → Fin n → ℝ)} {V' : Ω' → (Fin n → ℝ)}
    (hB : Measurable B) (hV : Measurable V)
    (hB' : Measurable B') (hV' : Measurable V')
    (htail : ∀ (Φ : (Fin n → Fin n → ℝ) → ℝ), Measurable Φ →
      (∃ C, ∀ R, |Φ R| ≤ C) → ∀ t : Fin n → ℝ,
        (∫ ω, Φ (B ω) *
          ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
            (fun _ => (1 : ℝ)) (V ω) ∂P) =
        ∫ ω, Φ (B' ω) *
          ({r : Fin n → ℝ | ∀ i, t i < r i}).indicator
            (fun _ => (1 : ℝ)) (V' ω) ∂P') :
    P.map (fun ω => (B ω, V ω)) =
      P'.map (fun ω => (B' ω, V' ω)) := by
  classical
  let C : Set (Set ((Fin n → Fin n → ℝ) × (Fin n → ℝ))) :=
    {s | ∃ A : Set (Fin n → Fin n → ℝ), MeasurableSet A ∧
      ∃ t : Fin n → ℝ, s = A ×ˢ {r : Fin n → ℝ | ∀ i, t i < r i}}
  have hgen :
      MeasurableSpace.generateFrom C =
        (inferInstance : MeasurableSpace
          ((Fin n → Fin n → ℝ) × (Fin n → ℝ))) :=
    finite_row_rectangles_generate_aux (Fin n → Fin n → ℝ) n
  have hC : IsPiSystem C := by
    rintro s ⟨A, hA, t, rfl⟩ q ⟨D, hD, u, rfl⟩ _
    refine ⟨A ∩ D, hA.inter hD, (fun i => max (t i) (u i)), ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, max_lt_iff]
    constructor
    · rintro ⟨⟨hpA, hpt⟩, ⟨hpD, hpu⟩⟩
      exact ⟨⟨hpA, hpD⟩, fun i => ⟨hpt i, hpu i⟩⟩
    · rintro ⟨⟨hpA, hpD⟩, hptu⟩
      exact ⟨⟨hpA, fun i => (hptu i).1⟩,
        ⟨hpD, fun i => (hptu i).2⟩⟩
  have hf : Measurable (fun ω => (B ω, V ω)) := hB.prodMk hV
  have hf' : Measurable (fun ω => (B' ω, V' ω)) := hB'.prodMk hV'
  letI : IsFiniteMeasure (P.map (fun ω => (B ω, V ω))) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp⟩
  refine ext_of_generate_finite C hgen.symm hC ?_ ?_
  · rintro s ⟨A, hA, t, rfl⟩
    have hT : MeasurableSet {r : Fin n → ℝ | ∀ i, t i < r i} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply i)
    have hΦ : Measurable (A.indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator hA
    have hΦb : ∃ C, ∀ R, |A.indicator (fun _ => (1 : ℝ)) R| ≤ C := by
      refine ⟨1, ?_⟩
      intro R
      simp only [Set.indicator_apply]
      split <;> simp
    have ht := htail (A.indicator (fun _ => (1 : ℝ))) hΦ hΦb t
    rw [integral_prod_indicators_aux (P := P) hB hV hA hT,
      integral_prod_indicators_aux (P := P') hB' hV' hA hT] at ht
    rw [Measure.map_apply hf (hA.prod hT),
      Measure.map_apply hf' (hA.prod hT)]
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp ht
  · rw [Measure.map_apply hf MeasurableSet.univ,
      Measure.map_apply hf' MeasurableSet.univ]
    simp

private theorem block_zero_const (R : Arr) :
    block 0 R = fun _ _ => (0 : ℝ) := by
  funext i
  exact Fin.elim0 i

private theorem IsRowArray.block_one_const (hU : IsRowArray K ρ P U) (ω : Ω) :
    block 1 (U ω) = fun _ _ => K := by
  funext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  exact hU.diag ω i

/--
Identify the joint law of the old block and the new row using joint tails, then push it
forward through `attachRow`.
-/
private theorem rowArray_succ_block_map_eq
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hU : IsRowArray K ρ P U) (hU' : IsRowArray K ρ P' U')
    (n : ℕ) (hn : 1 ≤ n)
    (hblock : P.map (fun ω => block n (U ω)) =
      P'.map (fun ω => block n (U' ω))) :
    P.map (fun ω => block (n + 1) (U ω)) =
      P'.map (fun ω => block (n + 1) (U' ω)) := by
  have hB := (measurable_block_aux n).comp hU.meas
  have hB' := (measurable_block_aux n).comp hU'.meas
  have hV := measurable_newRow_aux n hU.meas
  have hV' := measurable_newRow_aux n hU'.meas
  have hp : Measurable (fun ω : Ω =>
      (block n (U ω), fun i : Fin n => U ω i n)) :=
    hB.prodMk hV
  have hp' : Measurable (fun ω : Ω' =>
      (block n (U' ω), fun i : Fin n => U' ω i n)) :=
    hB'.prodMk hV'
  have hpair :
      P.map (fun ω => (block n (U ω), fun i : Fin n => U ω i n)) =
      P'.map (fun ω => (block n (U' ω), fun i : Fin n => U' ω i n)) := by
    apply block_row_map_eq_of_joint_tails n hB hV hB' hV'
    intro Φ hΦ hΦb t
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    obtain ⟨m, _, hm⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) t hne
    exact rowArray_joint_tail_integral_eq hU hU' n hn m t
      (fun i => hm i (Finset.mem_univ i)) hblock Φ hΦ hΦb
  calc
    P.map (fun ω => block (n + 1) (U ω)) =
        (P.map (fun ω =>
          (block n (U ω), fun i : Fin n => U ω i n))).map (attachRow n K) := by
      rw [Measure.map_map (measurable_attachRow n K) hp]
      congr 1
      funext ω
      exact hU.block_succ_eq_attachRow n ω
    _ = (P'.map (fun ω =>
          (block n (U' ω), fun i : Fin n => U' ω i n))).map (attachRow n K) := by
      rw [hpair]
    _ = P'.map (fun ω => block (n + 1) (U' ω)) := by
      rw [Measure.map_map (measurable_attachRow n K) hp']
      congr 1
      funext ω
      exact (hU'.block_succ_eq_attachRow n ω).symm

private theorem rowArray_block_map_eq
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hU : IsRowArray K ρ P U) (hU' : IsRowArray K ρ P' U') (n : ℕ) :
    P.map (fun ω => block n (U ω)) =
      P'.map (fun ω => block n (U' ω)) := by
  induction n with
  | zero =>
      simp_rw [block_zero_const]
      simp [Measure.map_const]
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        change P.map (fun ω => block 1 (U ω)) =
          P'.map (fun ω => block 1 (U' ω))
        simp_rw [hU.block_one_const, hU'.block_one_const]
        simp [Measure.map_const]
      · exact rowArray_succ_block_map_eq hU hU' n (Nat.pos_of_ne_zero hn) ih

/-- Restrict a finite square block to an initial square. -/
private def restrictBlock_aux (n k : ℕ) (h : n ≤ k)
    (R : Fin k → Fin k → ℝ) : Fin n → Fin n → ℝ :=
  fun i j =>
    R ⟨i, lt_of_lt_of_le i.isLt h⟩ ⟨j, lt_of_lt_of_le j.isLt h⟩

private theorem measurable_restrictBlock_aux (n k : ℕ) (h : n ≤ k) :
    Measurable (restrictBlock_aux n k h) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply
    (⟨j, lt_of_lt_of_le j.isLt h⟩ : Fin k)).comp
      (measurable_pi_apply (⟨i, lt_of_lt_of_le i.isLt h⟩ : Fin k))

/-- Remaining measure-extension step: finite square blocks determine the array law. -/
private theorem array_map_eq_of_block_map_eq
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hU : Measurable U) (hU' : Measurable U')
    (hblock : ∀ n : ℕ,
      P.map (fun ω => block n (U ω)) =
        P'.map (fun ω => block n (U' ω))) :
    P.map U = P'.map U' := by
  let C : Set (Set Arr) :=
    {s | ∃ (n : ℕ) (A : Set (Fin n → Fin n → ℝ)),
      MeasurableSet A ∧ s = (block n) ⁻¹' A}
  have hgen :
      MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace Arr) := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨n, A, hA, rfl⟩
      exact hA.preimage (measurable_block_aux n)
    · have hid : @Measurable Arr Arr (MeasurableSpace.generateFrom C)
          (inferInstance : MeasurableSpace Arr) (fun R => R) := by
        letI : MeasurableSpace Arr := MeasurableSpace.generateFrom C
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        intro A hA
        let n : ℕ := max i j + 1
        have hi : i < n := Nat.lt_succ_of_le (le_max_left i j)
        have hj : j < n := Nat.lt_succ_of_le (le_max_right i j)
        have hA' : MeasurableSet
            ((fun R : Fin n → Fin n → ℝ =>
              R ⟨i, hi⟩ ⟨j, hj⟩) ⁻¹' A) :=
          hA.preimage
            ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp
              (measurable_pi_apply (⟨i, hi⟩ : Fin n)))
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨n,
          (fun R : Fin n → Fin n → ℝ => R ⟨i, hi⟩ ⟨j, hj⟩) ⁻¹' A,
          hA', rfl⟩
      intro s hs
      exact hid hs
  have hC : IsPiSystem C := by
    rintro s ⟨n, A, hA, rfl⟩ t ⟨m, B, hB, rfl⟩ _
    refine ⟨max n m,
      (restrictBlock_aux n (max n m) (le_max_left n m) ⁻¹' A) ∩
        (restrictBlock_aux m (max n m) (le_max_right n m) ⁻¹' B),
      (hA.preimage
        (measurable_restrictBlock_aux n (max n m) (le_max_left n m))).inter
          (hB.preimage
            (measurable_restrictBlock_aux m (max n m) (le_max_right n m))),
      ?_⟩
    rfl
  letI : IsFiniteMeasure (P.map U) := ⟨by
    rw [Measure.map_apply hU MeasurableSet.univ]
    simp⟩
  refine ext_of_generate_finite C hgen.symm hC ?_ ?_
  · rintro s ⟨n, A, hA, rfl⟩
    rw [Measure.map_apply hU (hA.preimage (measurable_block_aux n)),
      Measure.map_apply hU' (hA.preimage (measurable_block_aux n))]
    have h := congrArg (fun μ : Measure (Fin n → Fin n → ℝ) => μ A) (hblock n)
    calc
      P (U ⁻¹' block n ⁻¹' A) =
          (P.map (fun ω => block n (U ω))) A :=
        (Measure.map_apply ((measurable_block_aux n).comp hU) hA).symm
      _ = (P'.map (fun ω => block n (U' ω))) A := h
      _ = P' (U' ⁻¹' block n ⁻¹' A) :=
        Measure.map_apply ((measurable_block_aux n).comp hU') hA
  · rw [Measure.map_apply hU MeasurableSet.univ,
      Measure.map_apply hU' MeasurableSet.univ]
    simp

/-- The array is determined by its row rule. -/
theorem IsRowArray.map_eq [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hU : IsRowArray K ρ P U) (hU' : IsRowArray K ρ P' U') :
    P.map U = P'.map U' := by
  exact array_map_eq_of_block_map_eq hU.meas hU'.meas
    (fun n => rowArray_block_map_eq hU hU' n)

end KacSpinGlass.Limit
