-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapResponse

/-!
# Pointwise and averaged bounds for the Gaussian response
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}
    (a : (S → Bool) → ι → ℝ) (D : (S → Bool) → (S → Bool) → ℝ)

omit [Fintype S] [DecidableEq S] in
private theorem mix_abs (x y u v : S → Bool) :
    |mixed D x y u v| ≤ (|D x u| + |D x v|) + (|D y u| + |D y v|) :=
  (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))

theorem response_bound {C : ℝ} (hb : ∀ x y, |D x y| ≤ C) (s : Tuple S k) :
    |response a D s| ≤ k * ((k : ℝ) + 1) * (4 * C) * mass a s := by
  have h : |response a D s| ≤ ∑ _i : Fin k, ∑ τ : S → Bool, ∑ _j : Fin (k+1), ∑ ν : S → Bool,
      mass a (Fin.cons ν (Fin.cons τ s) : Tuple S (k+2)) * (4 * C) := by
    unfold response
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [abs_mul, abs_of_nonneg (mass_nn _ _)]
    apply mul_le_mul_of_nonneg_left _ (mass_nn _ _)
    refine (mix_abs D _ _ _ _).trans ?_
    exact (add_le_add (add_le_add (hb _ _) (hb _ _)) (add_le_add (hb _ _) (hb _ _))).trans_eq
      (by ring)
  refine h.trans_eq ?_
  simp only [← Finset.sum_mul, mass_cons, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
  ring

private theorem marginal (hD : ∀ x, D x x = 0) (i j : Fin k) :
    ∑ s : Tuple S k, mass a s * |D (s i) (s j)| ≤ pair a (fun x y => |D x y|) := by
  by_cases h : i = j
  · subst j
    simp only [hD, abs_zero, mul_zero, Finset.sum_const_zero]
    rw [← mass_pair a _ (show (0 : Fin 2) ≠ 1 by decide)]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (abs_nonneg _)
  exact le_of_eq (mass_pair a (fun x y => |D x y|) h)

private theorem mixed_mean (hD : ∀ x, D x x = 0) (i j u v : Fin k) :
    ∑ s : Tuple S k, mass a s * |mixed D (s i) (s j) (s u) (s v)| ≤
      4 * pair a (fun x y => |D x y|) := by
  refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (mix_abs D _ _ _ _)
    (mass_nn a s)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [marginal a D hD i u, marginal a D hD i v,
    marginal a D hD j u, marginal a D hD j v]

theorem response_sum (hD : ∀ x, D x x = 0) (k : ℕ) :
    ∑ s : Tuple S k, |response a D s| ≤
      k * ((k : ℝ) + 1) * (4 * pair a (fun x y => |D x y|)) := by
  let F := fun (i : Fin k) (j : Fin (k+1)) (s : Tuple S (k+2)) =>
    mass a s * |mixed D (s i.succ.succ) (s (Fin.succ 0)) (s j.succ) (s 0)|
  have h (s : Tuple S k) :
      |response a D s| ≤ ∑ i : Fin k, ∑ j : Fin (k+1),
        ∑ τ : S → Bool, ∑ ν : S → Bool, F i j (Fin.cons ν (Fin.cons τ s)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (k+1))))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    simp only [F, Fin.cons_zero, Fin.cons_succ, abs_mul, abs_of_nonneg (mass_nn _ _), le_refl]
  refine (Finset.sum_le_sum fun s _ => h s).trans ?_
  rw [Finset.sum_comm]
  have h' (i : Fin k) (j : Fin (k+1)) :
      (∑ s : Tuple S k, ∑ τ : S → Bool, ∑ ν : S → Bool, F i j (Fin.cons ν (Fin.cons τ s))) ≤
        4 * pair a (fun x y => |D x y|) := by
    rw [sum_cons (fun w => ∑ ν, F i j (Fin.cons ν w)), sum_cons (F i j)]
    exact mixed_mean a D hD _ _ _ _
  have ha (i : Fin k) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h' i j)
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
  rw [mul_assoc (k : ℝ)]
  exact (le_of_eq (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))).trans hb

end KacSpinGlass.Spatial
