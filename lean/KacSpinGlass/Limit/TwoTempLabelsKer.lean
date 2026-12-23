-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedDefs

/-!
# A label is almost orthogonal to most of many almost orthogonal labels

For a positive semidefinite array with diagonal `1` and `N` labels with mutual overlaps at most
`1 / N`, the squares of the overlaps of a further label with them have a sum of at most `2`. So
among infinitely many labels with small mutual overlaps there is one with small overlaps with two
given labels.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open Set

variable {R : TArr} {G : Finset TLabel} {l l₁ l₂ : TLabel} {δ ε : ℝ}

/-- The quadratic form of the overlaps with a further label. -/
theorem sum_form_le (hd : ∀ i, R i i = 1) (hδ : 0 ≤ δ)
    (hG : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → |R i j| ≤ δ) (hN : G.card * δ ≤ 1) (a : TLabel → ℝ) :
    ∑ i ∈ G, ∑ j ∈ G, a i * a j * R i j ≤ 2 * ∑ i ∈ G, a i ^ 2 := by
  classical
  have hterm : ∀ i ∈ G, ∀ j ∈ G, a i * a j * R i j
      ≤ (if i = j then a i ^ 2 else 0) + (δ / 2 * a i ^ 2 + δ / 2 * a j ^ 2) := by
    intro i hi j hj
    split_ifs with hij
    · subst hij
      rw [hd]
      nlinarith [mul_nonneg hδ (sq_nonneg (a i))]
    · have h1 : a i * a j * R i j ≤ |a i| * |a j| * δ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hG i hi j hj hij) (by positivity)
      nlinarith [mul_nonneg hδ (sq_nonneg (|a i| - |a j|)), sq_abs (a i), sq_abs (a j)]
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj).trans ?_
  have h2 : ∑ i ∈ G, ∑ j ∈ G,
      ((if i = j then a i ^ 2 else 0) + (δ / 2 * a i ^ 2 + δ / 2 * a j ^ 2))
        = (1 + G.card * δ) * ∑ i ∈ G, a i ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi =>
      (Finset.sum_ite_eq G i fun _ => a i ^ 2).trans (ite_eq_left hi)]
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The squares of the overlaps of a further label have a sum of at most `2`. -/
theorem sum_sq_overlap_le (hs : ∀ i j, R i j = R j i) (hd : ∀ i, R i i = 1) (hk : IsTKer R)
    (hl : l ∉ G) (hδ : 0 ≤ δ) (hG : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → |R i j| ≤ δ)
    (hN : G.card * δ ≤ 1) : ∑ i ∈ G, R l i ^ 2 ≤ 2 := by
  classical
  let c : TLabel → ℝ := fun i => if i = l then 1 else -(1 / 2) * R l i
  have hcl : c l = 1 := ite_eq_left rfl
  have hc : ∀ i ∈ G, c i = -(1 / 2) * R l i := fun i hi =>
    ite_eq_right fun h : i = l => hl (h ▸ hi)
  have key := hk (insert l G) c
  simp only [Finset.sum_insert hl, Finset.sum_add_distrib, hcl, hd] at key
  have h1 : ∑ j ∈ G, 1 * c j * R l j = -(1 / 2) * ∑ i ∈ G, R l i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hc j hj]; ring
  have h2 : ∑ i ∈ G, c i * 1 * R i l = -(1 / 2) * ∑ i ∈ G, R l i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hc j hj, hs j l]; ring
  have h3 : ∑ i ∈ G, ∑ j ∈ G, c i * c j * R i j
      = 1 / 4 * ∑ i ∈ G, ∑ j ∈ G, R l i * R l j * R i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [hc i hi, hc j hj]; ring
  rw [h1, h2, h3] at key
  linarith [sum_form_le hd hδ hG hN fun i => R l i]

/-- Among infinitely many labels of type `b` with mutual overlaps below `1 / (k + 1)` there is one
with overlaps below `ε` with two given labels, if `4 < (k + 1) ε²`. -/
theorem exists_label_small (hs : ∀ i j, R i j = R j i) (hd : ∀ i, R i i = 1) (hk : IsTKer R)
    (b : Bool) {k : ℕ} {L : Set ℕ} (hL : L.Infinite)
    (hLk : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → |R (b, i) (b, j)| < 1 / ((k : ℝ) + 1))
    (hε : 0 < ε) (hkε : 4 < ((k : ℝ) + 1) * ε ^ 2) (l₁ l₂ : TLabel) :
    ∃ i : ℕ, (b, i) ≠ l₁ ∧ (b, i) ≠ l₂ ∧ |R l₁ (b, i)| < ε ∧ |R l₂ (b, i)| < ε := by
  obtain ⟨F, hF, hcard⟩ :=
    (hL.sdiff (toFinite {l₁.2, l₂.2})).exists_subset_card_eq (k + 1)
  have hne : ∀ i ∈ F, (b, i) ≠ l₁ ∧ (b, i) ≠ l₂ := fun i hi =>
    ⟨fun h => (hF hi).2 (by simp [← h]), fun h => (hF hi).2 (by simp [← h])⟩
  let f : ℕ ↪ TLabel := ⟨fun i => (b, i), fun i j h => congrArg Prod.snd h⟩
  have hsum : ∀ l : TLabel, (∀ i ∈ F, (b, i) ≠ l) → ∑ i ∈ F, R l (b, i) ^ 2 ≤ 2 := by
    intro l hl
    have h := sum_sq_overlap_le (l := l) (G := F.map f) (δ := 1 / ((k : ℝ) + 1)) hs hd hk ?_
      (by positivity) ?_ ?_
    · rwa [Finset.sum_map] at h
    · rw [Finset.mem_map]
      rintro ⟨i, hi, h⟩
      exact hl i hi h
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
      exact (hLk i (hF hi).1 j (hF hj).1 fun h => hxy (by rw [h])).le
    · rw [Finset.card_map, hcard]
      push_cast
      rw [mul_one_div_cancel (by positivity)]
  by_contra hcon
  have hbig : ∀ i ∈ F, ε ^ 2 ≤ R l₁ (b, i) ^ 2 + R l₂ (b, i) ^ 2 := by
    intro i hi
    by_contra hlt
    rw [not_le] at hlt
    refine hcon ⟨i, (hne i hi).1, (hne i hi).2, abs_lt_of_sq_lt_sq ?_ hε.le,
      abs_lt_of_sq_lt_sq ?_ hε.le⟩
    · linarith [sq_nonneg (R l₂ (b, i))]
    · linarith [sq_nonneg (R l₁ (b, i))]
  have h := Finset.sum_le_sum hbig
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_add_distrib] at h
  push_cast at h
  linarith [hsum l₁ fun i hi => (hne i hi).1, hsum l₂ fun i hi => (hne i hi).2]

end KacSpinGlass.Limit
