-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebraBasic

/-!
# Two temperatures: a label that separates a tie

If many labels have small mutual overlaps, then a given label has a small overlap with one of them,
because the array is positive semidefinite. So for a label `i₁` and a label `j` with overlap `x ≠ 0`
there is a further label `i` of the type of `i₁` whose overlap with `i₁` is small but not `0`, and
whose overlap with `j` is smaller than `|x|`. The relation `PairRule` for the pairs `(i₁, i)` and
`(i₂, i)` then gives the entries of the second array for `i₁, j` and `i₂, j`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## Positive semidefinite arrays -/

/-- A sign with `sgnOne x * x = |x|`. -/
noncomputable def sgnOne (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sgnOne_mul (x : ℝ) : sgnOne x * x = |x| := by
  unfold sgnOne
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

theorem abs_sgnOne (x : ℝ) : |sgnOne x| = 1 := by
  unfold sgnOne
  split_ifs <;> simp

/-- The quadratic form for the label `l₀` and a set of other labels. -/
theorem IsTKer.form_le {R : TArr} (h : IsTKer R) (hs : ∀ l l', R l l' = R l' l)
    (hd : ∀ l, R l l = 1) {t : Finset TLabel} {l₀ : TLabel} (hl₀ : l₀ ∉ t) (c : TLabel → ℝ) :
    0 ≤ 1 + 2 * ∑ l ∈ t, c l * R l₀ l + ∑ l ∈ t, ∑ l' ∈ t, c l * c l' * R l l' := by
  have h1 := h (insert l₀ t) fun l => if l = l₀ then 1 else c l
  have hne : ∀ l ∈ t, l ≠ l₀ := fun l hl h0 => hl₀ (h0 ▸ hl)
  simp only [Finset.sum_insert hl₀, ite_true, hd, one_mul] at h1
  have e1 : ∑ l ∈ t, (if l = l₀ then 1 else c l) * R l₀ l = ∑ l ∈ t, c l * R l₀ l :=
    Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (hne l hl)]
  have e2 : ∀ l ∈ t, ((if l = l₀ then 1 else c l) * 1 * R l l₀
      + ∑ l' ∈ t, (if l = l₀ then 1 else c l) * (if l' = l₀ then 1 else c l') * R l l')
      = c l * R l₀ l + ∑ l' ∈ t, c l * c l' * R l l' := fun l hl => by
    rw [ite_eq_right (hne l hl), mul_one, hs l l₀]
    congr 1
    exact Finset.sum_congr rfl fun l' hl' => by rw [ite_eq_right (hne l' hl')]
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib] at h1
  linarith

/-- If `N` labels have mutual overlaps at most `q`, and all of them have overlap at least `ξ` with
`l₀`, then `N ξ² ≤ 1 + N q`. -/
theorem IsTKer.card_mul_sq_le {R : TArr} (h : IsTKer R) (hs : ∀ l l', R l l' = R l' l)
    (hd : ∀ l, R l l = 1) {t : Finset TLabel} {l₀ : TLabel} (hl₀ : l₀ ∉ t) {q ξ : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 ≤ q) (hq : ∀ l ∈ t, ∀ l' ∈ t, l ≠ l' → |R l l'| ≤ q) (hx : ∀ l ∈ t, ξ ≤ |R l₀ l|) :
    (t.card : ℝ) * ξ ^ 2 ≤ 1 + t.card * q := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  set N : ℝ := (t.card : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast hne.card_pos
  set τ : ℝ := 1 / (N * ξ) with hτ
  have hτ0 : 0 < τ := by positivity
  have h1 := h.form_le hs hd hl₀ fun l => -(τ * sgnOne (R l₀ l))
  have e1 : ∑ l ∈ t, -(τ * sgnOne (R l₀ l)) * R l₀ l ≤ -(τ * (N * ξ)) := by
    have h2 : ∀ l ∈ t, -(τ * sgnOne (R l₀ l)) * R l₀ l ≤ -(τ * ξ) := fun l hl => by
      rw [neg_mul, mul_assoc, sgnOne_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hx l hl) hτ0.le)
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  have e2 : ∑ l ∈ t, ∑ l' ∈ t, -(τ * sgnOne (R l₀ l)) * -(τ * sgnOne (R l₀ l')) * R l l'
      ≤ τ ^ 2 * (N + N * (N * q)) := by
    have h2 : ∀ l ∈ t, ∀ l' ∈ t,
        -(τ * sgnOne (R l₀ l)) * -(τ * sgnOne (R l₀ l')) * R l l'
          ≤ τ ^ 2 * ((if l = l' then 1 else 0) + q) := fun l hl l' hl' => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_mul, abs_mul, abs_sgnOne, abs_sgnOne,
        abs_of_pos hτ0, mul_one, ← sq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
      by_cases hll : l = l'
      · rw [hll, hd, abs_one, ite_eq_left rfl]
        linarith
      · rw [ite_eq_right hll, zero_add]
        exact hq l hl l' hl' hll
    refine (Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' => h2 l hl l' hl').trans
      (le_of_eq ?_)
    have h3 : ∀ l ∈ t, ∑ l' ∈ t, τ ^ 2 * ((if l = l' then 1 else 0) + q)
        = τ ^ 2 * (1 + N * q) := fun l hl => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hl,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    ring
  have h4 : τ * (N * ξ) = 1 := by rw [hτ]; field_simp
  have h5 : 1 ≤ τ ^ 2 * (N + N * (N * q)) := by linarith
  have h6 : (N * ξ) ^ 2 ≤ N + N * (N * q) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (N * ξ))
    have h8 : (N * ξ) ^ 2 * (τ ^ 2 * (N + N * (N * q)))
        = (τ * (N * ξ)) ^ 2 * (N + N * (N * q)) := by ring
    rw [h8, h4, mul_one, one_pow, one_mul] at h7
    exact h7
  have h9 : N * (N * ξ ^ 2) ≤ N * (1 + N * q) := by linarith [h6, sq (N * ξ)]
  exact le_of_mul_le_mul_left h9 hN0

/-- Among infinitely many labels with small mutual overlaps one has a small overlap with `l₀`. -/
theorem IsTKer.exists_lt {R : TArr} (h : IsTKer R) (hs : ∀ l l', R l l' = R l' l)
    (hd : ∀ l, R l l = 1) {a : Bool} {L : Set ℕ} (hL : L.Infinite) {l₀ : TLabel} (hl₀ : l₀.1 ≠ a)
    {q ξ : ℝ} (hξ : 0 < ξ) (hq0 : 0 ≤ q) (hqξ : q ≤ ξ ^ 2 / 2)
    (hq : ∀ i ∈ L, ∀ i' ∈ L, i ≠ i' → |R (a, i) (a, i')| ≤ q) : ∃ i ∈ L, |R l₀ (a, i)| < ξ := by
  by_contra hcon
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ξ ^ 2)
  obtain ⟨t, htL, htN⟩ := hL.exists_subset_card_eq N
  let e : ℕ ↪ TLabel := ⟨fun i => (a, i), fun i i' hi => congrArg Prod.snd hi⟩
  have hmem : ∀ l ∈ t.map e, ∃ i ∈ L, l = (a, i) := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨i, htL hi, rfl⟩
  have key := h.card_mul_sq_le hs hd (t := t.map e) (l₀ := l₀) (q := q) (ξ := ξ)
    (fun h0 => by
      obtain ⟨i, _, hi⟩ := hmem _ h0
      exact hl₀ (congrArg Prod.fst hi)) hξ hq0
    (fun l hl l' hl' hll => by
      obtain ⟨i, hi, rfl⟩ := hmem _ hl
      obtain ⟨i', hi', rfl⟩ := hmem _ hl'
      exact hq i hi i' hi' fun h0 => hll (by rw [h0]))
    (fun l hl => by
      obtain ⟨i, hi, rfl⟩ := hmem _ hl
      exact not_lt.1 fun h0 => hcon ⟨i, hi, h0⟩)
  rw [Finset.card_map, htN] at key
  have h1 : 2 < N * ξ ^ 2 := (div_lt_iff₀ (by positivity)).1 hN
  have h2 : (N : ℝ) * q ≤ N * (ξ ^ 2 / 2) := mul_le_mul_of_nonneg_left hqξ (Nat.cast_nonneg _)
  linarith

/-! ## The rule for two labels -/

/-- The rule for the overlaps `x, y` of a label with two labels of the other type with overlap `r`,
without the signs. -/
def PairRule (K r x y x' : ℝ) : Prop :=
  |r| * |x| ≤ K * |y| ∧ |r| * |y| ≤ K * |x| ∧ (|x| ≠ |y| → x' * min |x| |y| = |r| * x)

/-- A label with small, nonzero overlaps with `i₁, i₂`. -/
theorem TwoTemp.exists_separating (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    (hμ : ∀ a, IsProbabilityMeasure (μ a)) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
    (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, ∀ (a : Bool) (i₁ i₂ j : ℕ), i₁ ≠ i₂ → X s (a, i₁) (a, i₂) ≠ 0 → ∀ ξ : ℝ, 0 < ξ →
      ∃ i, i ≠ i₁ ∧ i ≠ i₂ ∧ X s (a, i₁) (a, i) ≠ 0 ∧
        |X s (a, i₂) (a, i)| = |X s (a, i₁) (a, i)| ∧ |X s (a, i) (!a, j)| < ξ := by
  have := h.prob
  have h1 : ∀ᵐ s ∂P, ∀ (a : Bool) (n i₀ : ℕ), 1 / ((n : ℝ) + 1) ≤ Q a → ∃ L : Set ℕ, L.Infinite ∧
      i₀ ∉ L ∧ (∀ i ∈ L, |X s (a, i₀) (a, i)| ∈ Ico (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) ∧
      ∀ i ∈ L, ∀ i' ∈ L, i ≠ i' →
        |X s (a, i) (a, i')| ∈ Ico (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun n => ae_all_iff.2 fun i₀ =>
      ae_all_iff.2 fun hn => ?_
    have := hμ a
    have hpq : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact (h.cascade a).exists_near (h.exchArr a)
      ((hμQ a).mono fun t ht => ⟨ht.1, ht.2.trans (hQ a).2.le⟩) (by positivity) hpq
      (hn.trans (hQ a).2.le) (mass_interval (hsupp a) (by positivity) hpq hn) i₀
  filter_upwards [h1, h.kerX, ae_all_iff.2 fun a => (h.cascade a).ultra]
    with s hs hker hu a i₁ i₂ j hij hr ξ hξ
  have hr0 : 0 < |X s (a, i₁) (a, i₂)| := abs_pos.2 hr
  have hm : 0 < min (min (Q a) |X s (a, i₁) (a, i₂)|) (ξ ^ 2 / 2) :=
    lt_min (lt_min (hQ a).1 hr0) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  have hn1 : 1 / ((n : ℝ) + 1) < Q a := hn.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hn2 : 1 / ((n : ℝ) + 1) < |X s (a, i₁) (a, i₂)| :=
    hn.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hn3 : 1 / ((n : ℝ) + 1) < ξ ^ 2 / 2 := hn.trans_le (min_le_right _ _)
  obtain ⟨L, hL, hi₁, hLi, hLL⟩ := hs a n i₁ hn1.le
  obtain ⟨i, hi, hix⟩ := hker.exists_lt (h.symmX s) (h.diagX s) hL (l₀ := (!a, j)) (a := a)
    (not_ne_type a) hξ (by positivity) hn3.le fun i hi i' hi' hii => (hLL i hi i' hi' hii).2.le
  have hne1 : i ≠ i₁ := fun h0 => hi₁ (h0 ▸ hi)
  have hne2 : i ≠ i₂ := fun h0 => by
    have h2 := (hLi i hi).2
    rw [h0] at h2
    exact absurd h2 (not_lt.2 hn2.le)
  have hsm := hLi i hi
  have hlt : |X s (a, i₁) (a, i)| < |X s (a, i₁) (a, i₂)| := hsm.2.trans hn2
  have hpos : 0 < |X s (a, i₁) (a, i)| := lt_of_lt_of_le (by positivity) hsm.1
  refine ⟨i, hne1, hne2, abs_pos.1 hpos, ?_, by rwa [h.symmX s]⟩
  have hu1 := hu a i₁ i₂ i hij hne1.symm hne2.symm
  have hu2 := hu a i₂ i₁ i hij.symm hne2.symm hne1.symm
  simp only [sameType] at hu1 hu2
  rw [h.symmX s (a, i₂) (a, i₁)] at hu2
  rw [min_eq_right hlt.le] at hu1
  refine le_antisymm ?_ hu1
  rcases min_le_iff.1 hu2 with h3 | h3
  · exact absurd h3 (not_le.2 hlt)
  · exact h3

/-- The rule for a tie: if the overlaps with `i₁` and `i₂` agree, so do the entries of the second
array, and they have the same sign. -/
theorem tie_rule {K r x z x' y' : ℝ} (hK : 0 < K) (hr : r ≠ 0) (hx : x ≠ 0) {r' : ℝ}
    (hrr : |r'| = |r|) (hz : |z| < |x|) (h1 : PairRule K r x z x') (h2 : PairRule K r' x z y') :
    0 < x * x' ∧ x' = y' := by
  have hx0 := abs_pos.2 hx
  have hr0 := abs_pos.2 hr
  have hz0 : 0 < |z| := (mul_pos_iff_of_pos_left hK).1 ((mul_pos hr0 hx0).trans_le h1.1)
  have e1 := h1.2.2 hz.ne'
  have e2 := h2.2.2 hz.ne'
  rw [min_eq_right hz.le] at e1 e2
  rw [hrr, ← e1] at e2
  refine ⟨?_, (mul_right_cancel₀ hz0.ne' e2).symm⟩
  have h3 : x * x' * |z| = |r| * x ^ 2 := by rw [mul_assoc, e1]; ring
  have h4 : 0 < x * x' * |z| := by rw [h3]; positivity
  exact (mul_pos_iff_of_pos_right hz0).1 h4

end KacSpinGlass.Limit
