-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.BlockPartition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Block comparison of quadratic forms

On a rectangle of blocks we replace the coupling matrix by its average.
Applying the stochastic contraction directly to the block-constant field
is equivalent to the weighted Schur estimate for the matrix of block means.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Block

private theorem rectangle {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W D : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1)
    (hD : ∀ i j k l, |W i j - W k l| ≤ D i j) :
    ∑ i, ∑ j, W i j * u i * v j ≤
      ∑ i, ∑ j, (W i j * ((∑ k, u k) / m) * ((∑ l, v l) / n) + D i j) := by
  let A := (∑ k, ∑ l, W k l) / ((m : ℝ) * n)
  have hmn : 0 < (m : ℝ) * n := by positivity
  have havg (i j) : |W i j - A| ≤ D i j := by
    have hx : W i j - A =
        (∑ k, ∑ l, (W i j - W k l)) / ((m : ℝ) * n) := by
      simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hx, abs_div, abs_of_pos hmn, div_le_iff₀ hmn]
    calc
      _ ≤ ∑ k : Fin m, ∑ l : Fin n, D i j := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => hD i j k l)
      _ = _ := by simp; ring
  have herr (i j) : W i j * u i * v j ≤ A * u i * v j + D i j := by
    have h : |(W i j - A) * u i * v j| ≤ D i j := by
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hv j)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hu i)).trans (havg i j))
    linarith only [(abs_le.mp h).2]
  calc
    _ ≤ ∑ i, ∑ j, (A * u i * v j + D i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => herr i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold A
      field_simp

variable {B : Type} [Fintype B] {d L ρ : ℕ} [NeZero L] {n : B → ℕ}
    (e : (Σ b, Fin (n b)) ≃ Torus d L)

theorem sum_sites (f : Torus d L → ℝ) :
    ∑ x, f x = ∑ b, ∑ i : Fin (n b), f (e ⟨b, i⟩) := by
  rw [← e.sum_comp f, Fintype.sum_sigma]

theorem sum_pairs (f : Torus d L → Torus d L → ℝ) :
    ∑ x, ∑ y, f x y = ∑ b, ∑ c, ∑ i : Fin (n b), ∑ j : Fin (n c), f (e ⟨b, i⟩) (e ⟨c, j⟩) := by
  rw [sum_sites e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
  exact Finset.sum_congr rfl fun i _ => sum_sites e _

theorem sum_rows (J : Torus d L → ℝ) (x : Torus d L) :
    ∑ y, J (x - y) = ∑ z, J z := (Equiv.subLeft x).sum_comp J

theorem contraction (J : Torus d L → ℝ) (hJ : IsCouplingProfile J) (u : Torus d L → ℝ) :
    ∑ x, ∑ y, J (x - y) * u x * u y ≤ ∑ x, u x ^ 2 := by
  have hrow : ∑ x, ∑ y, J (x - y) * u x ^ 2 = ∑ x, u x ^ 2 := by
    simp_rw [← Finset.sum_mul, sum_rows, hJ.2.2, one_mul]
  have hcol : ∑ x, ∑ y, J (x - y) * u y ^ 2 = ∑ y, u y ^ 2 := by
    rw [Finset.sum_comm]
    have hsymm (x y) : J (x - y) = J (y - x) := by
      rw [← neg_sub, hJ.2.1]
    simpa only [hsymm] using hrow
  calc
    _ ≤ ∑ x, ∑ y, (J (x - y) * u x ^ 2 + J (x - y) * u y ^ 2) / 2 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      nlinarith only [mul_nonneg (hJ.1 (x - y)) (sq_nonneg (u x - u y))]
    _ = _ := by simp only [← Finset.sum_div, Finset.sum_add_distrib, hrow, hcol]; ring

theorem quadratic (hn : ∀ b, 0 < n b) (hnear : Near n e ρ) (J : Torus d L → ℝ)
    (hJ : IsCouplingProfile J) (q : Torus d L → ℝ) (hq : ∀ x, |q x| ≤ 1) :
    ∑ x, ∑ y, J (x - y) * q x * q y ≤
      (∑ b, (∑ i : Fin (n b), q (e ⟨b, i⟩)) ^ 2 / (n b : ℝ)) +
      (Fintype.card (Torus d L) : ℝ) * omegaTorus J ρ := by
  let avg := fun b => (∑ i : Fin (n b), q (e ⟨b, i⟩)) / n b
  let u : Torus d L → ℝ := fun x => avg (e.symm x).1
  have hu (b : B) (i : Fin (n b)) : u (e ⟨b, i⟩) =
      (∑ k : Fin (n b), q (e ⟨b, k⟩)) / (n b : ℝ) := by
    exact congrArg (fun p => avg (Sigma.fst p)) (e.symm_apply_apply ⟨b, i⟩)
  have hsq : ∑ x, u x ^ 2 = ∑ b, (∑ i : Fin (n b), q (e ⟨b, i⟩)) ^ 2 / (n b : ℝ) := by
    rw [sum_sites e]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hb := hn b
    field_simp
  calc
    _ ≤ ∑ x, ∑ y, (J (x - y) * u x * u y + oscTorus J ρ (x - y)) := by
      rw [sum_pairs e, sum_pairs e]
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      simp only [hu]
      refine rectangle (hn b) (hn c) (fun i j => J (e ⟨b, i⟩ - e ⟨c, j⟩))
        (fun i j => oscTorus J ρ (e ⟨b, i⟩ - e ⟨c, j⟩))
        (fun i => q (e ⟨b, i⟩)) (fun j => q (e ⟨c, j⟩))
        (fun _ => hq _) (fun _ => hq _) ?_
      intro i j k l
      obtain ⟨z, hz, he⟩ := hnear b c i k j l
      rw [abs_sub_comm, he]
      exact Finset.le_sup' (fun z => |J (e ⟨b, i⟩ - e ⟨c, j⟩ + reduceMod d L z) -
        J (e ⟨b, i⟩ - e ⟨c, j⟩)|) hz
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, sum_rows (oscTorus J ρ), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, omegaTorus]
      exact add_le_add_left ((contraction J hJ u).trans_eq hsq) _

end Block
end KacSpinGlass
