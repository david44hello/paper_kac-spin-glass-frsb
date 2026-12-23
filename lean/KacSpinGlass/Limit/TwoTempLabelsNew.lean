-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs

/-!
# Labels that open a new class of an ultrametric array

Two labels are equivalent at the level `t` if their overlap is at least `t`. For `p ≤ q` a label `r`
is *new* if it is equivalent to the reference `i₀` at the level `p` and to no earlier label at the
level `q`: it is the first label of its class at the level `q`, inside the class of `i₀` at the
level `p`. The counting inequalities of these labels are proved here, for one fixed array.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory Set

/-- A symmetric ultrametric array with diagonal `1`. -/
structure IsUltraArr (R : Arr) : Prop where
  symm : ∀ i j, R i j = R j i
  diag : ∀ i, R i i = 1
  ultra : ∀ i j k, min (R i j) (R i k) ≤ R j k

/-- The label `r` is the first one of its class at the level `q`, in the class of `i₀` at the
level `p`. -/
def IsNewLabel (p q : ℝ) (i₀ r : ℕ) (R : Arr) : Prop := p ≤ R i₀ r ∧ ∀ j < r, R j r < q

/-- The indicator of `[t, ∞)`. -/
noncomputable def geInd (t x : ℝ) : ℝ := (Ici t).indicator 1 x

/-- The indicator of the event that `r` is new. -/
noncomputable def newInd (p q : ℝ) (i₀ r : ℕ) (R : Arr) : ℝ :=
  {R | IsNewLabel p q i₀ r R}.indicator 1 R

variable {p q t x : ℝ} {i₀ r n i j k : ℕ} {R : Arr}

theorem geInd_of_le (h : t ≤ x) : geInd t x = 1 := indicator_of_mem (mem_Ici.2 h) _

theorem geInd_of_lt (h : x < t) : geInd t x = 0 :=
  indicator_of_notMem (fun h' => absurd (mem_Ici.1 h') (not_le.2 h)) _

theorem geInd_nonneg (t x : ℝ) : 0 ≤ geInd t x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem geInd_le_one (t x : ℝ) : geInd t x ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) _

theorem newInd_of (h : IsNewLabel p q i₀ r R) : newInd p q i₀ r R = 1 :=
  indicator_of_mem (s := {R | IsNewLabel p q i₀ r R}) h _

theorem newInd_of_not (h : ¬IsNewLabel p q i₀ r R) : newInd p q i₀ r R = 0 :=
  indicator_of_notMem (s := {R | IsNewLabel p q i₀ r R}) h _

theorem newInd_nonneg (p q : ℝ) (i₀ r : ℕ) (R : Arr) : 0 ≤ newInd p q i₀ r R :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem newInd_le_one (p q : ℝ) (i₀ r : ℕ) (R : Arr) : newInd p q i₀ r R ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) _

theorem IsUltraArr.trans (hR : IsUltraArr R) (h₁ : t ≤ R i j) (h₂ : t ≤ R i k) : t ≤ R j k :=
  (le_min h₁ h₂).trans (hR.ultra i j k)

/-- Every label in the class of `i₀` is equivalent at the level `q` to a new label. -/
theorem IsUltraArr.exists_new (hR : IsUltraArr R) (hpq : p ≤ q) (hq : q ≤ 1) (hj : p ≤ R i₀ j) :
    ∃ r ≤ j, IsNewLabel p q i₀ r R ∧ q ≤ R r j := by
  classical
  have hex : ∃ r, q ≤ R r j := ⟨j, by rw [hR.diag]; exact hq⟩
  have hr := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex (by rw [hR.diag]; exact hq), ⟨?_, ?_⟩, hr⟩
  · refine hR.trans (i := j) ?_ ?_
    · rwa [hR.symm]
    · rw [hR.symm]
      exact hpq.trans hr
  · intro i hi
    refine not_le.1 fun h => Nat.find_min hex hi ?_
    refine hR.trans (i := Nat.find hex) ?_ hr
    rwa [hR.symm]

/-- Two different new labels are not equivalent at the level `q`. -/
theorem IsNewLabel.eq_of_le (hR : IsUltraArr R) (h₁ : IsNewLabel p q i₀ i R)
    (h₂ : IsNewLabel p q i₀ j R) (hi : q ≤ R i k) (hj : q ≤ R j k) : i = j := by
  have hij : q ≤ R i j :=
    hR.trans (i := k) (by rwa [hR.symm]) (by rwa [hR.symm])
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (not_le.2 (h₂.2 i h))
  · exact h
  · rw [hR.symm] at hij
    exact absurd hij (not_le.2 (h₁.2 j h))

/-- A label is in at most one of the classes of the new labels, and then in the class of `i₀`. -/
theorem IsUltraArr.sum_new_le (hR : IsUltraArr R) (hpq : p ≤ q) (n j : ℕ) :
    ∑ r ∈ Finset.range n, newInd p q i₀ r R * geInd q (R r j) ≤ geInd p (R i₀ j) := by
  by_cases hex : ∃ r ∈ Finset.range n, IsNewLabel p q i₀ r R ∧ q ≤ R r j
  · obtain ⟨r, hr, hnew, hrj⟩ := hex
    rw [Finset.sum_eq_single_of_mem r hr, newInd_of hnew, geInd_of_le hrj, one_mul, geInd_of_le]
    · refine hR.trans (i := r) ?_ (hpq.trans hrj)
      rw [hR.symm]
      exact hnew.1
    · intro i _ hir
      by_cases hi : IsNewLabel p q i₀ i R
      · rw [geInd_of_lt (not_le.1 fun h => hir (hi.eq_of_le hR hnew h hrj)), mul_zero]
      · rw [newInd_of_not hi, zero_mul]
  · refine (Finset.sum_eq_zero fun r hr => ?_).trans_le (geInd_nonneg _ _)
    by_cases hnew : IsNewLabel p q i₀ r R
    · rw [geInd_of_lt (not_le.1 fun h => hex ⟨r, hr, hnew, h⟩), mul_zero]
    · rw [newInd_of_not hnew, zero_mul]

/-- There is a new label among the first `n` if `i₀` is among them. -/
theorem IsUltraArr.one_le_sum_new (hR : IsUltraArr R) (hpq : p ≤ q) (hq : q ≤ 1) (hi : i₀ < n) :
    1 ≤ ∑ r ∈ Finset.range n, newInd p q i₀ r R := by
  obtain ⟨r, hr, hnew, -⟩ := hR.exists_new (i₀ := i₀) (j := i₀) hpq hq
    (by rw [hR.diag]; exact hpq.trans hq)
  rw [← newInd_of hnew]
  exact Finset.single_le_sum (f := fun r => newInd p q i₀ r R) (fun r _ => newInd_nonneg _ _ _ _ _)
    (Finset.mem_range.2 (hr.trans_lt hi))

/-- The label `n` is new if it is in the class of `i₀` and in no class of an earlier new label. -/
theorem IsUltraArr.le_newInd (hR : IsUltraArr R) (hpq : p ≤ q) (hq : q ≤ 1) (n : ℕ) :
    geInd p (R i₀ n) - ∑ r ∈ Finset.range n, newInd p q i₀ r R * geInd q (R r n)
      ≤ newInd p q i₀ n R := by
  have hsum : ∀ r ∈ Finset.range n, 0 ≤ newInd p q i₀ r R * geInd q (R r n) :=
    fun r _ => mul_nonneg (newInd_nonneg _ _ _ _ _) (geInd_nonneg _ _)
  rcases lt_or_ge (R i₀ n) p with h | h
  · rw [geInd_of_lt h, zero_sub]
    exact (neg_nonpos.2 (Finset.sum_nonneg hsum)).trans (newInd_nonneg _ _ _ _ _)
  obtain ⟨r, hr, hnew, hrn⟩ := hR.exists_new hpq hq h
  rcases hr.lt_or_eq with hlt | rfl
  · have h1 := Finset.single_le_sum hsum (Finset.mem_range.2 hlt)
    rw [newInd_of hnew, geInd_of_le hrn, one_mul] at h1
    linarith [geInd_le_one p (R i₀ n), newInd_nonneg p q i₀ n R]
  · rw [newInd_of hnew]
    linarith [geInd_le_one p (R i₀ r), Finset.sum_nonneg hsum]

theorem IsUltraArr.sum_erase (hR : IsUltraArr R) (ht : t ≤ 1) (hi : i < n) :
    ∑ j ∈ (Finset.range n).erase i, geInd t (R i j)
      = (∑ j ∈ Finset.range n, geInd t (R i j)) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi), geInd_of_le (by rw [hR.diag]; exact ht)]
  ring

/-- The classes of the new labels are disjoint subsets of the class of `i₀`. -/
theorem IsUltraArr.sum_card_le (hR : IsUltraArr R) (hpq : p ≤ q) (n : ℕ) :
    ∑ r ∈ Finset.range n, newInd p q i₀ r R * ∑ j ∈ Finset.range n, geInd q (R r j)
      ≤ ∑ j ∈ Finset.range n, geInd p (R i₀ j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hR.sum_new_le hpq n j

/-- **The counting inequality.** `a` and `b` are the masses of `[p, ∞)` and `[q, ∞)`. -/
theorem IsUltraArr.count (hR : IsUltraArr R) (hpq : p ≤ q) (hq : q ≤ 1) (hi : i₀ < n) {a b : ℝ}
    (hb : b ≤ 1) :
    a - b ≤ (a + ∑ j ∈ (Finset.range n).erase i₀, geInd p (R i₀ j)) -
      ∑ r ∈ Finset.range n, newInd p q i₀ r R *
        (b + ∑ j ∈ (Finset.range n).erase r, geInd q (R r j)) := by
  have h1 : ∑ r ∈ Finset.range n, newInd p q i₀ r R *
        (b + ∑ j ∈ (Finset.range n).erase r, geInd q (R r j))
      = ∑ r ∈ Finset.range n, newInd p q i₀ r R * ∑ j ∈ Finset.range n, geInd q (R r j)
        - (1 - b) * ∑ r ∈ Finset.range n, newInd p q i₀ r R := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hR.sum_erase hq (Finset.mem_range.1 hr)]
    ring
  rw [h1, hR.sum_erase (hpq.trans hq) hi]
  have h2 := hR.sum_card_le (i₀ := i₀) hpq n
  have h3 := mul_le_mul_of_nonneg_left (hR.one_le_sum_new hpq hq hi) (sub_nonneg.2 hb)
  linarith

/-- The new labels after `i₀` have overlaps in `[p, q)` with `i₀`. -/
theorem IsNewLabel.mem (h : IsNewLabel p q i₀ i R) (hi : i₀ < i) :
    R i₀ i ∈ Ico p q := ⟨h.1, h.2 i₀ hi⟩

/-- Two new labels have an overlap in `[p, q)`. -/
theorem IsUltraArr.new_pair_mem (hR : IsUltraArr R) (hi : IsNewLabel p q i₀ i R)
    (hj : IsNewLabel p q i₀ j R) (hij : i ≠ j) : R i j ∈ Ico p q := by
  refine ⟨hR.trans hi.1 hj.1, ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h
  · rw [hR.symm]
    exact hi.2 j h

end KacSpinGlass.Limit
