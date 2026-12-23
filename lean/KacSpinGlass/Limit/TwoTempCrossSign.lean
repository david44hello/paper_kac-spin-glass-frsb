-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebra

/-!
# Two temperatures: the rule for the cross overlaps with signs, and two families of labels

`TwoTemp.signed_rule` is `TwoTemp.cross_rule` for references with an overlap of any sign.
`TwoTemp.exists_families`: if the overlap `X` of the first labels of the two types is not `0`, then
for every window `[lo, hi)` there are arbitrarily many labels of both types, and signs for them, so
that all signed overlaps within a type are in `[lo, hi)` and all signed overlaps `U` between the
types are at least `lo`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## The rule as a measurable set -/

/-- The rule for `r = X₁₂`, `x = X₁ⱼ`, `y = X₂ⱼ`, `x' = U₁ⱼ`, `y' = U₂ⱼ`. -/
def ruleSet : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {v | v.1 ≤ 0} ∪ {v | v.2.1 = 0} ∪
    (({v | 0 < v.2.1 * v.2.2.1} ∩ {v | 0 < v.2.1 * v.2.2.2.1}) ∩
      ({v | 0 < v.2.2.1 * v.2.2.2.2} ∩
        ({v | v.2.2.2.1 = v.2.2.2.2} ∪ {v | min |v.2.2.2.1| |v.2.2.2.2| = v.1})))

theorem measurableSet_ruleSet : MeasurableSet ruleSet := by
  have h1 : Measurable fun v : ℝ × ℝ × ℝ × ℝ × ℝ => v.1 := by fun_prop
  have h2 : Measurable fun v : ℝ × ℝ × ℝ × ℝ × ℝ => v.2.1 := by fun_prop
  have h3 : Measurable fun v : ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.1 := by fun_prop
  have h4 : Measurable fun v : ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.2 := by fun_prop
  have h5 : Measurable fun v : ℝ × ℝ × ℝ × ℝ × ℝ => min |v.2.2.2.1| |v.2.2.2.2| := by
    have : Continuous fun v : ℝ × ℝ × ℝ × ℝ × ℝ => min |v.2.2.2.1| |v.2.2.2.2| := by fun_prop
    exact this.measurable
  exact ((measurableSet_le h1 measurable_const).union
    (measurableSet_eq_fun h2 measurable_const)).union
    (((measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_lt measurable_const (by fun_prop))).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_eq_fun h3 h4).union (measurableSet_eq_fun h5 h1))))

theorem mem_ruleSet {r x y x' y' : ℝ} : (r, x, y, x', y') ∈ ruleSet ↔
    (r ≤ 0 ∨ x = 0) ∨ (0 < x * y ∧ 0 < x * x') ∧ 0 < y * y' ∧ (x' = y' ∨ min |x'| |y'| = r) :=
  Iff.rfl

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

theorem TwoTemp.measurable_X (h : TwoTemp β μ Q c₁ P X U M) (l l' : TLabel) :
    Measurable fun s => X s l l' :=
  (measurable_pi_apply l').comp ((measurable_pi_apply l).comp h.measX)

theorem TwoTemp.measurable_U (h : TwoTemp β μ Q c₁ P X U M) (l l' : TLabel) :
    Measurable fun s => U s l l' :=
  (measurable_pi_apply l').comp ((measurable_pi_apply l).comp h.measU)

theorem TwoTemp.measurable_M (h : TwoTemp β μ Q c₁ P X U M) (l : TLabel) :
    Measurable fun s => M s l :=
  (measurable_pi_apply l).comp h.measM

/-- The rule for references with an overlap of any sign. -/
theorem TwoTemp.signed_rule (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    (hμ : ∀ a, IsProbabilityMeasure (μ a)) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
    (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, ∀ (a : Bool) (i₁ i₂ j : ℕ), i₁ ≠ i₂ → X s (a, i₁) (a, i₂) ≠ 0 →
      X s (a, i₁) (!a, j) ≠ 0 →
      0 < X s (a, i₁) (a, i₂) * X s (a, i₁) (!a, j) * X s (a, i₂) (!a, j) ∧
      0 < X s (a, i₁) (!a, j) * U s (a, i₁) (!a, j) ∧
      0 < X s (a, i₂) (!a, j) * U s (a, i₂) (!a, j) ∧
      (|U s (a, i₁) (!a, j)| = |U s (a, i₂) (!a, j)| ∨
        min |U s (a, i₁) (!a, j)| |U s (a, i₂) (!a, j)| = |X s (a, i₁) (a, i₂)|) := by
  have hrule := h.cross_rule hβ hQ hμ hsupp hμQ
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun i₁ => ae_all_iff.2 fun i₂ => ae_all_iff.2 fun j =>
      ?_
  by_cases hij : i₁ = i₂
  · exact Eventually.of_forall fun s h => absurd hij h
  let ev : (TArr × TArr) × (TLabel → ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ := fun z =>
    (z.1.1 (a, i₁) (a, i₂), z.1.1 (a, i₁) (!a, j), z.1.1 (a, i₂) (!a, j),
      z.1.2 (a, i₁) (!a, j), z.1.2 (a, i₂) (!a, j))
  have hev : Measurable ev := by fun_prop
  let F : S → (TArr × TArr) × (TLabel → ℝ) := fun s => ((X s, U s), M s)
  have hF : Measurable F := (h.measX.prodMk h.measU).prodMk h.measM
  have h1 : ∀ᵐ s ∂P, ev (F s) ∈ ruleSet := by
    filter_upwards [hrule] with s hs
    refine mem_ruleSet.2 ?_
    by_cases hr : X s (a, i₁) (a, i₂) ≤ 0
    · exact Or.inl (Or.inl hr)
    by_cases hx : X s (a, i₁) (!a, j) = 0
    · exact Or.inl (Or.inr hx)
    obtain ⟨h1, h2, h3, h4⟩ := hs a i₁ i₂ j hij (not_le.1 hr) hx
    exact Or.inr ⟨⟨h1, h2⟩, h3, or_iff_not_imp_left.2 h4⟩
  let e : TLabel → ℝ := fun l => if l = (a, i₂) then -1 else 1
  let F' : S → (TArr × TArr) × (TLabel → ℝ) := fun s =>
    ((fun l l' => e l * e l' * X s l l', fun l l' => e l * e l' * U s l l'), fun l => e l * M s l)
  have hF' : Measurable F' := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · exact Measurable.of_eval fun l => Measurable.of_eval fun l' =>
        (h.measurable_X l l').const_mul _
    · exact Measurable.of_eval fun l => Measurable.of_eval fun l' =>
        (h.measurable_U l l').const_mul _
    · exact Measurable.of_eval fun l => (h.measurable_M l).const_mul _
  have h2 : ∀ᵐ s ∂P, ev (F' s) ∈ ruleSet := by
    have hs : MeasurableSet {z | ev z ∈ ruleSet} := hev measurableSet_ruleSet
    have h3 := (ae_map_iff hF.aemeasurable hs).2 h1
    rw [← show P.map F' = P.map F from h.flip (a, i₂) e fun l => rfl] at h3
    exact (ae_map_iff hF'.aemeasurable hs).1 h3
  have he1 : e (a, i₁) = 1 := by simp [e, hij]
  have he2 : e (a, i₂) = -1 := by simp [e]
  have he3 : e (!a, j) = 1 := by simp [e]
  filter_upwards [h1, h2] with s hs hs' _ hr hx
  simp only [ev, F, F', he1, he2, he3, mem_ruleSet] at hs hs'
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rcases hs' with (h3 | h3) | ⟨⟨h3, h4⟩, h5, h6⟩
    · linarith
    · exact absurd (by linarith) hx
    · refine ⟨?_, by linarith, by linarith, ?_⟩
      · have := mul_pos (neg_pos.2 hneg) h3
        linarith
      · have h7 : |(-1 : ℝ) * 1 * U s (a, i₂) (!a, j)| = |U s (a, i₂) (!a, j)| := by
          rw [mul_one, neg_one_mul, abs_neg]
        rcases h6 with h6 | h6
        · left
          rw [← h7, ← h6]
          simp
        · right
          rw [h7, one_mul, one_mul, one_mul] at h6
          rw [h6, abs_of_neg hneg]
          ring
  · rcases hs with (h3 | h3) | ⟨⟨h3, h4⟩, h5, h6⟩
    · linarith
    · exact absurd h3 hx
    · refine ⟨?_, h4, h5, ?_⟩
      · have := mul_pos hpos h3
        linarith
      · rcases h6 with h6 | h6
        · exact Or.inl (congrArg _ h6)
        · exact Or.inr (by rw [h6, abs_of_pos hpos])

/-! ## Two families of labels -/

/-- The sign of a number as a Boolean. -/
noncomputable def signBit (r : ℝ) : Bool := by
  classical exact decide (0 < r)

theorem spin_signBit_mul_pos {r : ℝ} (hr : r ≠ 0) : 0 < spin (signBit r) * r := by
  classical
  rcases lt_or_gt_of_ne hr with h | h
  · simp [signBit, spin, not_lt.2 h.le, h]
  · simp [signBit, spin, h]

theorem abs_spin_mul_spin_mul (e e' : Bool) (r : ℝ) : |spin e * spin e' * r| = |r| := by
  cases e <;> cases e' <;> simp [spin]

/-- The conditions on the labels `(a, t a i)` with the signs `e a i`. -/
def FamilyCond {κ : Type*} (lo hi : ℝ) (t : Bool → κ → ℕ) (e : Bool → κ → Bool)
    (R : TArr × TArr) : Prop :=
  (∀ a i j, i ≠ j → spin (e a i) * spin (e a j) * R.1 (a, t a i) (a, t a j) ∈ Ico lo hi) ∧
    ∀ i j, lo ≤ spin (e false i) * spin (e true j) * R.2 (false, t false i) (true, t true j)

theorem measurableSet_familyCond {κ : Type*} [Finite κ] (lo hi : ℝ) (t : Bool → κ → ℕ)
    (e : Bool → κ → Bool) : MeasurableSet {R : TArr × TArr | FamilyCond lo hi t e R} := by
  have h : {R : TArr × TArr | FamilyCond lo hi t e R} =
      (⋂ a, ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
        {R | spin (e a i) * spin (e a j) * R.1 (a, t a i) (a, t a j) ∈ Ico lo hi}) ∩
      ⋂ i, ⋂ j,
        {R | lo ≤ spin (e false i) * spin (e true j) * R.2 (false, t false i) (true, t true j)} :=
            by
    ext R
    simp only [FamilyCond, mem_inter_iff, mem_iInter]
    rfl
  have := Finite.to_countable (α := κ)
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    have hm : Measurable fun R : TArr × TArr =>
        spin (e a i) * spin (e a j) * R.1 (a, t a i) (a, t a j) := by fun_prop
    exact hm measurableSet_Ico
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_le measurable_const (by fun_prop)

/-- Consistent signs as a positive product. -/
theorem mul_pos_of_sign {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : z ≠ 0 ∧ SignType.sign z = SignType.sign x * SignType.sign y) : 0 < z * (x * y) := by
  rw [← sign_mul] at h
  rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with h1 | h1
  · rw [sign_neg h1, sign_eq_neg_one_iff] at h
    exact mul_pos_of_neg_of_neg h.2 h1
  · rw [sign_pos h1, sign_eq_one_iff] at h
    exact mul_pos h.2 h1

/-- The second of two numbers is not small if the first one is not and the rule holds. -/
theorem le_abs_of_rule {x' y' r lo : ℝ} (hx : lo ≤ |x'|) (hr : lo ≤ |r|)
    (h : |x'| = |y'| ∨ min |x'| |y'| = |r|) : lo ≤ |y'| := by
  rcases h with h | h
  · exact h ▸ hx
  · exact hr.trans (h ▸ min_le_right _ _)

/-- A window that starts below the largest support point has positive mass. -/
theorem measure_Ico_pos {ρ : Measure ℝ} {q lo hi : ℝ} (hsupp : ρ.support = Icc 0 q)
    (hp : 0 ≤ lo) (hpp : lo < hi) (hq : lo < q) : 0 < ρ (Ico lo hi) := by
  have h1 : lo < min hi q := lt_min hpp hq
  have h2 : (lo + min hi q) / 2 ∈ ρ.support := by
    rw [hsupp]
    constructor <;> linarith [min_le_right hi q]
  have h3 := (Measure.mem_support_iff_forall _).1 h2 (Ioo lo hi)
    (Ioo_mem_nhds (by linarith) (by linarith [min_le_left hi q]))
  exact h3.trans_le (measure_mono Ioo_subset_Ico_self)

section Families

variable (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
  (hμ : ∀ a, IsProbabilityMeasure (μ a)) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
  (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a))

include h hβ hQ hμ hsupp hμQ

omit hβ in
/-- Near every label there are infinitely many labels of the same type. -/
theorem TwoTemp.exists_near_zero {lo hi : ℝ} (hp : 0 ≤ lo) (hpp : lo < hi) (hhi : hi ≤ 1)
    (hlt : ∀ a, lo < Q a) : ∀ᵐ s ∂P, ∀ a, ∃ L : Set ℕ, L.Infinite ∧ 0 ∉ L ∧
      (∀ i ∈ L, |X s (a, 0) (a, i)| ∈ Ico lo hi) ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → |X s (a, i) (a, j)| ∈ Ico lo hi := by
  have := h.prob
  refine ae_all_iff.2 fun a => ?_
  have := hμ a
  exact HasCascadeLaw.exists_near (h.exchArr a) (h.cascade a)
    ((hμQ a).mono fun t ht => ⟨ht.1, ht.2.trans (hQ a).2.le⟩) hp hpp hhi
    (measure_Ico_pos (hsupp a) hp hpp (hlt a)) 0

/-- If the overlap `X` of the first labels is not `0`, then the overlap `U` is not `0`. -/
theorem TwoTemp.U_ne_zero :
    ∀ᵐ s ∂P, X s (false, 0) (true, 0) ≠ 0 → U s (false, 0) (true, 0) ≠ 0 := by
  have hq : 0 < min (Q false) (Q true) := lt_min (hQ false).1 (hQ true).1
  have hq1 : min (Q false) (Q true) ≤ 1 := (min_le_left _ _).trans (hQ false).2.le
  have hlt : ∀ a, min (Q false) (Q true) / 2 < Q a := fun a => by
    cases a
    · linarith [min_le_left (Q false) (Q true)]
    · linarith [min_le_right (Q false) (Q true)]
  filter_upwards [h.exists_near_zero hQ hμ hsupp hμQ (half_pos hq).le (half_lt_self hq) hq1 hlt,
    h.signed_rule hβ hQ hμ hsupp hμQ] with s hL hrule hx hU
  obtain ⟨L, hinf, h0, hL1, -⟩ := hL false
  obtain ⟨i, hiL⟩ := hinf.nonempty
  have h1 : X s (false, 0) (false, i) ≠ 0 := fun h2 => by
    have := (hL1 i hiL).1
    rw [h2, abs_zero] at this
    linarith
  have h2 := (hrule false 0 i 0 (fun h3 => h0 (h3 ▸ hiL)) h1 hx).2.1
  simp only [Bool.not_false, hU, mul_zero, lt_self_iff_false] at h2

/-- **Two families of labels** with signs: all signed overlaps within a type are in the window, and
all signed overlaps between the types are at least `lo`. -/
theorem TwoTemp.exists_families {lo hi : ℝ} (hp : 0 < lo) (hpp : lo < hi) (hhi : hi ≤ 1)
    (hlt : ∀ a, lo < Q a) {κ : Type*} (ι : κ ↪ ℕ) :
    ∀ᵐ s ∂P, X s (false, 0) (true, 0) ≠ 0 → lo ≤ |U s (false, 0) (true, 0)| →
      ∃ (t : Bool → κ → ℕ) (e : Bool → κ → Bool), (∀ a, Function.Injective (t a)) ∧
        FamilyCond lo hi t e (X s, U s) := by
  filter_upwards [h.exists_near_zero hQ hμ hsupp hμQ hp.le hpp hhi hlt,
    h.signed_rule hβ hQ hμ hsupp hμQ, (h.cascade false).sign, (h.cascade true).sign]
    with s hL hrule hsf hst hx hU
  have hsign : ∀ a, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → X s (a, i) (a, j) ≠ 0 →
      X s (a, i) (a, k) ≠ 0 →
        0 < X s (a, j) (a, k) * (X s (a, i) (a, j) * X s (a, i) (a, k)) := by
    intro a i j k h1 h2 h3 h4 h5
    cases a
    · exact mul_pos_of_sign h4 h5 (hsf i j k h1 h2 h3 h4 h5)
    · exact mul_pos_of_sign h4 h5 (hst i j k h1 h2 h3 h4 h5)
  choose L hinf h0 hL1 hL2 using hL
  let t : Bool → κ → ℕ := fun a i => (hinf a).natEmbedding _ (ι i)
  have htL : ∀ a i, t a i ∈ L a := fun a i => ((hinf a).natEmbedding _ (ι i)).2
  have htinj : ∀ a, Function.Injective (t a) := fun a i j hij =>
    ι.injective (((hinf a).natEmbedding _).injective (Subtype.ext hij))
  have ht0 : ∀ a i, 0 ≠ t a i := fun a i h1 => h0 a (h1 ▸ htL a i)
  have hr : ∀ a i, X s (a, 0) (a, t a i) ≠ 0 := fun a i h1 => by
    have := (hL1 a _ (htL a i)).1
    rw [h1, abs_zero] at this
    linarith
  set x := X s (false, 0) (true, 0) with hxdef
  let e : Bool → κ → Bool := fun a i =>
    signBit (X s (a, 0) (a, t a i) * if a then x else 1)
  have hx' : ∀ a : Bool, (if a then x else 1) ≠ 0 := fun a => by
    cases a
    · simp
    · simpa using hx
  have he : ∀ a i, 0 < spin (e a i) * (X s (a, 0) (a, t a i) * if a then x else 1) := fun a i =>
    spin_signBit_mul_pos (mul_ne_zero (hr a i) (hx' a))
  refine ⟨t, e, htinj, fun a i j hij => ?_, fun i j => ?_⟩
  · -- within a type
    have h1 := hL2 a _ (htL a i) _ (htL a j) fun h2 => hij (htinj a h2)
    have h2 := hsign a 0 (t a i) (t a j) (ht0 a i) (ht0 a j) (fun h2 => hij (htinj a h2)) (hr a i)
      (hr a j)
    have h3 : 0 < spin (e a i) * spin (e a j) * X s (a, t a i) (a, t a j) := by
      have h4 := mul_pos (mul_pos (he a i) (he a j)) h2
      have h5 : 0 ≤ (X s (a, 0) (a, t a i) * X s (a, 0) (a, t a j) * if a then x else 1) ^ 2 :=
        sq_nonneg _
      refine pos_of_mul_pos_left (b := (X s (a, 0) (a, t a i) * X s (a, 0) (a, t a j) *
        if a then x else 1) ^ 2) ?_ h5
      calc 0 < _ := h4
        _ = _ := by ring
    rw [← abs_of_pos h3, abs_spin_mul_spin_mul]
    exact h1
  · -- between the types
    obtain ⟨a1, -, a3, a4⟩ := hrule false 0 (t false i) 0 (ht0 _ _) (hr _ _) hx
    simp only [Bool.not_false] at a1 a3 a4
    have hy : X s (true, 0) (false, t false i) ≠ 0 := by
      rw [h.symmX]
      exact left_ne_zero_of_mul a3.ne'
    obtain ⟨b1, -, b3, b4⟩ := hrule true 0 (t true j) (t false i) (ht0 _ _) (hr _ _) hy
    simp only [Bool.not_true] at b1 b3 b4
    have c1 := le_abs_of_rule hU (hL1 false _ (htL false i)).1 a4
    rw [h.symmU] at c1
    have c2 := le_abs_of_rule c1 (hL1 true _ (htL true j)).1 b4
    rw [h.symmX s (true, 0) (false, t false i)] at b1
    have h3 : 0 < spin (e false i) * spin (e true j) * U s (true, t true j) (false, t false i) := by
      have h4 := mul_pos (mul_pos (mul_pos (mul_pos (he false i) (he true j)) a1) b1) b3
      simp only [if_true, Bool.false_eq_true, if_false, mul_one, ← hxdef] at h4
      refine pos_of_mul_pos_left (b := (X s (false, 0) (false, t false i) *
        X s (true, 0) (true, t true j) * x * X s (false, t false i) (true, 0) *
          X s (true, t true j) (false, t false i)) ^ 2) ?_ (sq_nonneg _)
      calc 0 < _ := h4
        _ = _ := by ring
    change lo ≤ spin (e false i) * spin (e true j) * U s (false, t false i) (true, t true j)
    rw [h.symmU, ← abs_of_pos h3, abs_spin_mul_spin_mul]
    exact c2

end Families

end KacSpinGlass.Limit
