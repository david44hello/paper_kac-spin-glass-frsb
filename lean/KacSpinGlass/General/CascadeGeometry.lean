-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.CascadeKernel

/-!
# Theorem C.1, Steps 3 and 4 for all labels, and the geometry of every row

`IdentityArray` collects the hypotheses of Theorem C.1, without Proposition C.2.
* `IdentityArray.ae_triple`: the sign rule and ultrametricity for all triples of labels, on one set
  of probability one. They come from two old replicas and are carried to other labels by
  exchangeability;
* `IdentityArray.ae_rowGeometry`: for every `n`, almost every block of the labels `< n` and the
  conditional law of the new row satisfy `RowGeometry`, the input of Step 5.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit

/-- The setting of Theorem C.1: an exchangeable array on a probability space that satisfies the
overlap identities (6.17), as integrals against functions of the old block, for the normalised
scalar family `C`, which is continuous in `θ`. -/
structure IdentityArray {Ω : Type*} [MeasurableSpace Ω] (K : ℝ) (ρ : Measure ℝ) (C : ℝ → ℝ → ℝ)
    (P : Measure Ω) (T : Ω → Arr) : Prop where
  pos : 0 < K
  rho_mem : ∀ᵐ t ∂ρ, t ∈ Icc 0 K
  family : ScalarFamily K C
  theta : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0)
  array : IsExchArray K P T
  identity : ∀ θ : ℝ, 0 < θ → ∀ n : ℕ, 1 ≤ n → ∀ i j : Fin n, ∀ Φ : (Fin n → Fin n → ℝ) → ℝ,
    Measurable Φ → (∃ B, ∀ x, |Φ x| ≤ B) →
    n * ∫ ω, Φ (block n (T ω)) * (T ω i n * oddExt (C θ) (T ω j n)) ∂P
      = ∫ ω, Φ (block n (T ω)) * ((∑ l : Fin n, T ω i l * oddExt (C θ) (T ω j l))
          - (SignType.sign (T ω i j) : ℝ) * scalarK K (tailInt ρ K) ρ (C θ) |T ω i j|) ∂P

/-! ## Measurable sets -/

section Sets

variable {Y : Type*} [MeasurableSpace Y] {a b c : Y → ℝ}

theorem sign_eq_mul_iff (r s t : ℝ) : SignType.sign r = SignType.sign s * SignType.sign t ↔
    (SignType.sign r : ℝ) = (SignType.sign s : ℝ) * (SignType.sign t : ℝ) := by
  rcases lt_trichotomy r 0 with hr | hr | hr <;> rcases lt_trichotomy s 0 with hs | hs | hs <;>
    rcases lt_trichotomy t 0 with ht | ht | ht <;> simp [hr, hs, ht] <;> norm_num

theorem measurableSet_sign_rule (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {y | a y ≠ 0 →
      SignType.sign (c y) = SignType.sign (a y) * SignType.sign (b y)} := by
  have h1 : MeasurableSet {y | (SignType.sign (c y) : ℝ)
      = (SignType.sign (a y) : ℝ) * (SignType.sign (b y) : ℝ)} :=
    measurableSet_eq_fun (measurable_coe_sign.comp hc)
      ((measurable_coe_sign.comp ha).mul (measurable_coe_sign.comp hb))
  have h2 : MeasurableSet {y | a y = 0} := measurableSet_eq_fun ha measurable_const
  convert! h2.union h1 using 1
  ext y
  simp only [mem_ofPred_eq, mem_union, sign_eq_mul_iff]
  tauto

theorem measurableSet_ultra (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {y | Ultra (a y) (b y) (c y)} :=
  (measurableSet_le (hb.min hc) ha).inter
    ((measurableSet_le (ha.min hc) hb).inter (measurableSet_le (ha.min hb) hc))

theorem measurableSet_forall {ι : Type*} [Countable ι] {p : ι → Y → Prop}
    (h : ∀ i, MeasurableSet {y | p i y}) : MeasurableSet {y | ∀ i, p i y} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

end Sets

/-! ## Relabelling -/

section Relabel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Arr} {K : ℝ}

/-- An almost sure property of the array holds after every permutation of the labels. -/
theorem ae_perm (hT : IsExchArray K P T) {p : Arr → Prop} (hp : MeasurableSet {R | p R})
    (h : ∀ᵐ ω ∂P, p (T ω)) (s : Equiv.Perm ℕ) : ∀ᵐ ω ∂P, p fun i j => T ω (s i) (s j) := by
  have hm : Measurable fun ω i j => T ω (s i) (s j) := by
    have := hT.meas
    fun_prop
  have h1 := (ae_map_iff hT.meas.aemeasurable hp).2 h
  rw [← hT.exch s] at h1
  exact ae_of_ae_map hm.aemeasurable h1

theorem exists_perm_triple {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ s : Equiv.Perm ℕ, s 0 = i ∧ s 1 = j ∧ s 2 = k := by
  set a := Equiv.swap 0 i with ha
  have ha0 : a 0 = i := Equiv.swap_apply_left _ _
  set b := Equiv.swap (a 1) j with hb
  have hb0 : b (a 0) = i := by
    rw [ha0]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hij
    rw [← ha0] at h
    exact absurd (a.injective h) (by norm_num)
  have hb1 : b (a 1) = j := Equiv.swap_apply_left _ _
  refine ⟨(a.trans b).trans (Equiv.swap (b (a 2)) k), ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply, hb0]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hik
    rw [← hb0] at h
    exact absurd (a.injective (b.injective h)) (by norm_num)
  · simp only [Equiv.trans_apply, hb1]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hjk
    rw [← hb1] at h
    exact absurd (a.injective (b.injective h)) (by norm_num)
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

end Relabel

/-! ## The properties of one triple, and what they give for all labels -/

/-- The sign rule and Step 4 for three labels, in terms of `r = R i j`, `x = R i k`, `y = R j k`. -/
def TripleRule (r x y : ℝ) : Prop :=
  (r ≠ 0 → SignType.sign y = SignType.sign r * SignType.sign x) ∧
    (r ≠ 0 → |x| ≠ |y| → |r| ≤ min |x| |y|)

theorem measurableSet_tripleRule {Y : Type*} [MeasurableSpace Y] {a b c : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {y | TripleRule (a y) (b y) (c y)} := by
  have ha' := continuous_abs.measurable.comp ha
  have hb' := continuous_abs.measurable.comp hb
  have hc' := continuous_abs.measurable.comp hc
  have h1 : MeasurableSet {y | a y = 0} := measurableSet_eq_fun ha measurable_const
  have h2 : MeasurableSet {y | |b y| = |c y|} := measurableSet_eq_fun hb' hc'
  have h3 : MeasurableSet {y | |a y| ≤ min |b y| |c y|} := measurableSet_le ha' (hb'.min hc')
  have h4 : {y | a y ≠ 0 → |b y| ≠ |c y| → |a y| ≤ min |b y| |c y|}
      = {y | a y = 0} ∪ ({y | |b y| = |c y|} ∪ {y | |a y| ≤ min |b y| |c y|}) := by
    ext y
    simp only [mem_ofPred_eq, mem_union]
    tauto
  have h5 : MeasurableSet {y | a y ≠ 0 → |b y| ≠ |c y| → |a y| ≤ min |b y| |c y|} := by
    rw [h4]
    exact h1.union (h2.union h3)
  exact (measurableSet_sign_rule ha hb hc).inter h5

/-- An array with the sign rule and Step 4 for all triples of distinct labels. -/
structure GoodArray (K : ℝ) (R : Arr) : Prop where
  symm : ∀ i j, R i j = R j i
  diag : ∀ i, R i i = K
  abs_le : ∀ i j, |R i j| ≤ K
  triple : ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → TripleRule (R i j) (R i k) (R j k)

namespace GoodArray

variable {K : ℝ} {R : Arr}

theorem min_le (h : GoodArray K R) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    min |R i j| |R i k| ≤ |R j k| := by
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have h0 : R i j ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt hlt.1)
  have h1 := (h.triple i j k hij hik hjk).2 h0 hlt.2.ne'
  exact absurd (h1.trans (min_le_right _ _)) (not_le.2 hlt.1)

/-- Ultrametricity for all triples of labels, also with coincidences. -/
theorem ultra (h : GoodArray K R) (i j l : ℕ) : Ultra |R i j| |R i l| |R j l| := by
  have hle := h.abs_le
  have hd : ∀ a, |R a a| = K := fun a => by
    rw [h.diag, abs_of_nonneg]
    exact (abs_nonneg _).trans (hle a a)
  rcases eq_or_ne i j with rfl | hij
  · rw [hd]
    exact ⟨by simpa using hle i l, min_le_right _ _, min_le_right _ _⟩
  rcases eq_or_ne i l with rfl | hil
  · rw [hd, h.symm j i]
    exact ⟨min_le_right _ _, by simpa using hle i j, min_le_left _ _⟩
  rcases eq_or_ne j l with rfl | hjl
  · rw [hd]
    exact ⟨min_le_left _ _, min_le_left _ _, by simpa using hle i j⟩
  refine ⟨?_, ?_, h.min_le hij hil hjl⟩
  · have h1 := h.min_le hil.symm hjl.symm hij
    rwa [h.symm l i, h.symm l j] at h1
  · have h1 := h.min_le hij.symm hjl hil
    rwa [h.symm j i] at h1

/-- The sign rule for all triples of labels, also with coincidences. -/
theorem sign (h : GoodArray K R) (hK : 0 < K) (i j l : ℕ) (h0 : R i j ≠ 0) :
    SignType.sign (R j l) = SignType.sign (R i j) * SignType.sign (R i l) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [h.diag, sign_pos hK, one_mul]
  rcases eq_or_ne i l with rfl | hil
  · rw [h.diag, sign_pos hK, mul_one, h.symm]
  rcases eq_or_ne j l with rfl | hjl
  · rw [h.diag, sign_pos hK]
    rcases lt_or_gt_of_ne h0 with h1 | h1 <;> simp [h1]
  exact (h.triple i j l hij hil hjl).1 h0

end GoodArray

namespace IdentityArray

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
  {C : ℝ → ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Arr}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] in
theorem abs_le_one (h : IdentityArray K ρ C P T) (θ : ℝ) (hθ : 0 < θ) (t : ℝ) (ht : t ∈ Icc 0 K) :
    |C θ t| ≤ 1 := by
  rw [abs_of_nonneg (h.family.nonneg θ hθ t ht)]
  exact h.family.le_one hθ ht

/-- The conditional law of the new row, with the identities for all `θ > 0`. -/
theorem exists_row (h : IdentityArray K ρ C P T) (n : ℕ) (hn : 1 ≤ n) :
    ∃ κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧ IsRowLaw n P T κ ∧
      ∀ᵐ x ∂blockLaw n P T, ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C θ) :=
  exists_rowLaw h.pos h.rho_mem h.family.cont h.abs_le_one h.theta h.array n
    fun θ hθ => h.identity θ hθ n hn

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] in
theorem ae_block_symm (h : IdentityArray K ρ C P T) (n : ℕ) :
    ∀ᵐ x ∂blockLaw n P T, (∀ i j, x i j = x j i) ∧ ∀ i, x i i = K := by
  refine (ae_map_iff (measurable_blockOf h.array.meas n).aemeasurable ?_).2
    (Eventually.of_forall fun ω => ⟨fun i j => h.array.symm ω i j, fun i => h.array.diag ω i⟩)
  exact MeasurableSet.inter
    (measurableSet_forall fun i => measurableSet_forall fun j =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop))
    (measurableSet_forall fun i => measurableSet_eq_fun (by fun_prop) measurable_const)

/-- The sign rule for two old replicas: it needs only the symmetry and the diagonal. -/
theorem sign_rule_two {x : Fin 2 → Fin 2 → ℝ} (hK : 0 < K) (hs : ∀ i j, x i j = x j i)
    (hd : ∀ i, x i i = K) (i j l : Fin 2) (h0 : x i j ≠ 0) :
    SignType.sign (x j l) = SignType.sign (x i j) * SignType.sign (x i l) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [hd, sign_pos hK, one_mul]
  rcases eq_or_ne i l with rfl | hil
  · rw [hd, sign_pos hK, mul_one, hs]
  have hjl : j = l := by omega
  subst hjl
  rw [hd, sign_pos hK]
  rcases lt_or_gt_of_ne h0 with h1 | h1 <;> simp [h1]

/-- **Steps 3 and 4** for the labels `0, 1, 2`. -/
theorem ae_triple_zero (h : IdentityArray K ρ C P T) :
    ∀ᵐ ω ∂P, TripleRule (T ω 0 1) (T ω 0 2) (T ω 1 2) := by
  obtain ⟨κ, hκm, hκ, hid⟩ := h.exists_row 2 (by norm_num)
  refine hκ.ae_of_ae_ae h.array.meas (p := fun y => TripleRule (y.1 0 1) (y.2 0) (y.2 1))
    (measurableSet_tripleRule (by fun_prop) (by fun_prop) (by fun_prop)) ?_
  filter_upwards [hid, h.ae_block_symm 2, ae_block_abs_le h.array 2, hκ.ae_abs_le h.array]
    with x hx hs hle hnew
  by_cases h0 : x 0 1 = 0
  · exact Eventually.of_forall fun z => ⟨fun h1 => absurd h0 h1, fun h1 => absurd h0 h1⟩
  have h3 := step3_row h.pos h.rho_mem h.family hs.1 hs.2 hle
    (sign_rule_two h.pos hs.1 hs.2) hnew hx
  have h4 := step4_row h.pos h.rho_mem h.family hs.1 hs.2 (hle 0 1) h0 hnew
    (h3.mono fun z hz => hz 0 1 h0) hx
  filter_upwards [h3, h4] with z hz3 hz4
  exact ⟨fun _ => hz3 0 1 h0, fun _ => hz4⟩

/-- **Steps 3 and 4** for all triples of labels. -/
theorem ae_triple (h : IdentityArray K ρ C P T) :
    ∀ᵐ ω ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → TripleRule (T ω i j) (T ω i k) (T ω j k) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
  by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · obtain ⟨s, h0, h1, h2⟩ := exists_perm_triple hd.1 hd.2.1 hd.2.2
    have h3 := ae_perm h.array (p := fun R => TripleRule (R 0 1) (R 0 2) (R 1 2))
      (measurableSet_tripleRule (by fun_prop) (by fun_prop) (by fun_prop)) h.ae_triple_zero s
    simp only [h0, h1, h2] at h3
    exact h3.mono fun ω hω _ _ _ => hω
  · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd

theorem ae_good (h : IdentityArray K ρ C P T) : ∀ᵐ ω ∂P, GoodArray K (T ω) := by
  filter_upwards [h.ae_triple, h.array.bound] with ω h1 h2
  exact ⟨h.array.symm ω, h.array.diag ω, h2, h1⟩

/-- The sign rule and ultrametricity of the old block. -/
theorem ae_block_good (h : IdentityArray K ρ C P T) (n : ℕ) :
    ∀ᵐ x ∂blockLaw n P T, (∀ i j l, x i j ≠ 0 →
      SignType.sign (x j l) = SignType.sign (x i j) * SignType.sign (x i l)) ∧
        ∀ i j l, Ultra |x i j| |x i l| |x j l| := by
  refine (ae_map_iff (measurable_blockOf h.array.meas n).aemeasurable ?_).2
    (h.ae_good.mono fun ω hω => ⟨fun i j l => hω.sign h.pos i j l, fun i j l => hω.ultra i j l⟩)
  exact MeasurableSet.inter
    (measurableSet_forall fun i => measurableSet_forall fun j => measurableSet_forall fun l =>
      measurableSet_sign_rule (by fun_prop) (by fun_prop) (by fun_prop))
    (measurableSet_forall fun i => measurableSet_forall fun j => measurableSet_forall fun l =>
      measurableSet_ultra (by fun_prop) (by fun_prop) (by fun_prop))

/-- The sign rule and ultrametricity of the new row, under the conditional law. -/
theorem ae_row_good (h : IdentityArray K ρ C P T) {n : ℕ}
    {κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ] (hκ : IsRowLaw n P T κ) :
    ∀ᵐ x ∂blockLaw n P T, ∀ᵐ z ∂κ x, (∀ i j, x i j ≠ 0 →
      SignType.sign (z j) = SignType.sign (x i j) * SignType.sign (z i)) ∧
        ∀ i j, Ultra |x i j| |z i| |z j| := by
  refine hκ.ae_ae h.array.meas (p := fun y => (∀ i j, y.1 i j ≠ 0 →
      SignType.sign (y.2 j) = SignType.sign (y.1 i j) * SignType.sign (y.2 i)) ∧
        ∀ i j, Ultra |y.1 i j| |y.2 i| |y.2 j|) ?_
    (h.ae_good.mono fun ω hω => ⟨fun i j => hω.sign h.pos i j n, fun i j => hω.ultra i j n⟩)
  exact MeasurableSet.inter
    (measurableSet_forall fun i => measurableSet_forall fun j =>
      measurableSet_sign_rule (by fun_prop) (by fun_prop) (by fun_prop))
    (measurableSet_forall fun i => measurableSet_forall fun j =>
      measurableSet_ultra (by fun_prop) (by fun_prop) (by fun_prop))

/-- **The geometry of the new row** for almost every block. -/
theorem ae_rowGeometry (h : IdentityArray K ρ C P T) {n : ℕ}
    {κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ] (hκ : IsRowLaw n P T κ) :
    ∀ᵐ x ∂blockLaw n P T, RowGeometry K ρ x (κ x) := by
  filter_upwards [h.ae_block_symm n, ae_block_abs_le h.array n, hκ.ae_abs_le h.array,
    h.ae_block_good n, h.ae_row_good hκ] with x h1 h2 h3 h4 h5
  exact ⟨h1.1, h1.2, h2, h.rho_mem, h3, h4.1, h5.mono fun z hz => hz.1, h4.2,
    h5.mono fun z hz => hz.2⟩

end IdentityArray

end KacSpinGlass.General
