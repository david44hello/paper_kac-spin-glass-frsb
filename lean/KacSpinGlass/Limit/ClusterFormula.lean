-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import Mathlib.Tactic

/-!
# The sampling formula: the two recursions in the number of labels

* `samplingFormula_join`: one more label in an old block of size `m` multiplies the formula of `n`
  labels by `(m - a) / n`.
* `samplingFormula_single`: one more label in a block of its own multiplies the formula of `n`
  labels in `k` blocks by `k a / n`.
* `partition_restriction_surjective`, `exists_partition_restriction`: the partition of the first
  `n` labels in the two cases.
-/

@[expose] public section

namespace KacSpinGlass.Limit

theorem partition_restriction_surjective {n k : ℕ}
    (c : Fin (n + 1) → Fin k) (hc : Function.Surjective c)
    (i : Fin n) (hi : c i.castSucc = c (Fin.last n)) :
    Function.Surjective (fun j : Fin n => c j.castSucc) := by
  intro j
  obtain ⟨x, rfl⟩ := hc j
  refine Fin.lastCases ?_ (fun l => ?_) x
  · exact ⟨i, hi⟩
  · exact ⟨l, rfl⟩

private theorem card_filter_fin_castSucc {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun i : Fin n => p i.castSucc).card +
      (if p (Fin.last n) then 1 else 0) := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc]

/-- Adding a label to an existing block multiplies the formula by `(size - a) / n`. -/
theorem samplingFormula_join (a : ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (c : Fin (n + 1) → Fin k) (i : Fin n)
    (hi : c i.castSucc = c (Fin.last n)) :
    (n : ℝ) * samplingFormula a c =
      (((Finset.univ.filter
          fun j : Fin n => c j.castSucc = c i.castSucc).card : ℝ) - a) *
        samplingFormula a (fun j : Fin n => c j.castSucc) := by
  classical
  let d : Fin n → Fin k := fun j => c j.castSucc
  let b : Fin k := c (Fin.last n)
  let m : Fin k → ℕ := fun j => (Finset.univ.filter fun l : Fin n => d l = j).card
  let W : ℕ → ℝ := fun r =>
    ∏ t ∈ Finset.range (r - 1), ((t : ℝ) + 1 - a)
  have hm : 1 ≤ m b := by
    change 1 ≤
      (Finset.univ.filter fun j : Fin n => c j.castSucc = c (Fin.last n)).card
    exact Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcount (j : Fin k) :
      (Finset.univ.filter fun l : Fin (n + 1) => c l = j).card =
        m j + (if j = b then 1 else 0) := by
    simpa only [m, d, b, eq_comm] using
      (card_filter_fin_castSucc (fun l : Fin (n + 1) => c l = j))
  have hW {r : ℕ} (hr : 1 ≤ r) :
      W (r + 1) = W r * ((r : ℝ) - a) := by
    have hr' : r - 1 + 1 = r := by omega
    have hrCast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
      exact_mod_cast hr'
    dsimp only [W]
    have hrec :=
      Finset.prod_range_succ (fun t : ℕ => (t : ℝ) + 1 - a) (r - 1)
    simpa only [Nat.add_sub_cancel, hr', hrCast] using hrec
  have hweights (j : Fin k) :
      W ((Finset.univ.filter fun l : Fin (n + 1) => c l = j).card) =
        W (m j) * (if j = b then ((m b : ℝ) - a) else 1) := by
    rw [hcount j]
    by_cases hj : j = b
    · subst j
      simp only [ite_true]
      exact hW hm
    · simp only [hj, ite_false, Nat.add_zero, mul_one]
  have hprod :
      (∏ j : Fin k,
        W ((Finset.univ.filter fun l : Fin (n + 1) => c l = j).card)) =
        (∏ j : Fin k, W (m j)) * ((m b : ℝ) - a) := by
    simp_rw [hweights]
    rw [Finset.prod_mul_distrib]
    simp
  have hnf :
      (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hns : n - 1 + 1 = n := by omega
    have hnat : n.factorial = n * (n - 1).factorial := by
      simpa only [hns] using (Nat.factorial_succ (n - 1))
    exact_mod_cast hnat
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from by omega)
  have hf0 : ((n - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (n - 1))
  have hci :
      (Finset.univ.filter
        fun j : Fin n => c j.castSucc = c i.castSucc).card = m b := by
    simp only [m, d, b, hi]
  rw [hci]
  change
    (n : ℝ) *
        (a ^ (k - 1) * ((k - 1).factorial : ℝ) /
            (((n + 1) - 1).factorial : ℝ) *
          ∏ j : Fin k,
            W ((Finset.univ.filter fun l : Fin (n + 1) => c l = j).card)) =
      ((m b : ℝ) - a) *
        (a ^ (k - 1) * ((k - 1).factorial : ℝ) /
            ((n - 1).factorial : ℝ) *
          ∏ j : Fin k, W (m j))
  rw [hprod]
  simp only [Nat.add_sub_cancel]
  rw [hnf]
  field_simp [hn0, hf0]

/-- If the last label is alone in its block, the blocks of the other labels are numbered by
`Fin k`, and every block is used. -/
theorem exists_partition_restriction {n k : ℕ} (c : Fin (n + 1) → Fin (k + 1))
    (hc : Function.Surjective c) (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n)) :
    ∃ d : Fin n → Fin k, Function.Surjective d ∧
      ∀ i, (c (Fin.last n)).succAbove (d i) = c i.castSucc := by
  choose d hd using fun i : Fin n => Fin.exists_succAbove_eq (hs i)
  refine ⟨d, fun j => ?_, hd⟩
  obtain ⟨x, hx⟩ := hc ((c (Fin.last n)).succAbove j)
  induction x using Fin.lastCases with
  | last => exact (Fin.succAbove_ne _ _ hx.symm).elim
  | cast l => exact ⟨l, Fin.succAbove_right_injective ((hd l).trans hx)⟩

/-- The blocks have `n` labels together. -/
theorem sum_card_blocks {n k : ℕ} (d : Fin n → Fin k) :
    ∑ j : Fin k, ((Finset.univ.filter fun l => d l = j).card : ℝ) = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin k))) (f := d) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- The size of the block of the last label, if it is alone there. -/
private theorem card_block_last {n k : ℕ} (c : Fin (n + 1) → Fin (k + 1))
    (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n)) :
    (Finset.univ.filter fun l => c l = c (Fin.last n)).card = 1 := by
  rw [card_filter_fin_castSucc]
  simp [hs]

/-- The sizes of the other blocks do not change. -/
private theorem card_block_succAbove {n k : ℕ} (c : Fin (n + 1) → Fin (k + 1)) (d : Fin n → Fin k)
    (hd : ∀ i, (c (Fin.last n)).succAbove (d i) = c i.castSucc) (j : Fin k) :
    (Finset.univ.filter fun l => c l = (c (Fin.last n)).succAbove j).card
      = (Finset.univ.filter fun l => d l = j).card := by
  rw [card_filter_fin_castSucc, ite_eq_right (Fin.succAbove_ne _ _).symm, add_zero]
  simp only [← hd, Fin.succAbove_right_inj]

/-- A label in a block of its own multiplies the formula by `k a / n`. -/
theorem samplingFormula_single (a : ℝ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (c : Fin (n + 1) → Fin (k + 1)) (d : Fin n → Fin k)
    (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n))
    (hd : ∀ i, (c (Fin.last n)).succAbove (d i) = c i.castSucc) :
    (n : ℝ) * samplingFormula a c = k * a * samplingFormula a d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold samplingFormula
  rw [Fin.prod_univ_succAbove _ (c (Fin.last _)), card_block_last c hs]
  simp only [card_block_succAbove c d hd, Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero,
    Finset.prod_empty, one_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end KacSpinGlass.Limit
