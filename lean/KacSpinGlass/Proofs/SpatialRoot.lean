-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Spatial
public import Mathlib.Analysis.Matrix.Order

/-!
# The positive convolution square root

Uniqueness makes the square root invariant under simultaneous translation
of both indices. No strict positivity of the spectrum is needed.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open Matrix
open scoped MatrixOrder

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
private theorem circulant_form (J : Λ → ℝ) (v : Λ → ℝ) :
    star v ⬝ᵥ (Matrix.of (fun x y => J (x-y)) *ᵥ v) =
      ∑ x, ∑ y, J (x-y) * v x * v y := by
  simp only [dotProduct, mulVec, of_apply, Pi.star_apply, star_trivial, Finset.mul_sum,
    mul_comm, mul_left_comm]

theorem root_exists (J : Λ → ℝ) (he : ∀ x, J (-x) = J x) (hp : IsPosSemidefKernel J) :
    ∃ B, IsSpatialRoot J B := by
  let A : Matrix Λ Λ ℝ := Matrix.of fun x y => J (x-y)
  have hn : A.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext x y
      simpa [A] using he (x-y)
    · unfold A
      rw [circulant_form]
      exact hp v
  let T := CFC.sqrt A
  have ht : T.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hs : T * T = A := CFC.sqrt_mul_sqrt_self A hn.nonneg
  have shift (a : Λ) : T = T.submatrix (Equiv.addRight a) (Equiv.addRight a) := by
    refine CFC.sqrt_unique ?_ (ht.submatrix _).nonneg
    ext x y
    have h := congrArg (fun U : Matrix Λ Λ ℝ => U (x+a) (y+a)) hs
    simp only [mul_apply, A, of_apply, add_sub_add_right_eq_sub] at h
    simp only [mul_apply, submatrix_apply, Equiv.coe_addRight, A, of_apply]
    exact (Equiv.sum_comp (Equiv.addRight a) (fun z => T (x+a) z * T z (y+a))).trans h
  let B := fun x => T x 0
  have hB (x y : Λ) : B (x-y) = T x y := by
    simpa [B, sub_eq_add_neg] using (congrArg (fun U : Matrix Λ Λ ℝ => U x y) (shift (-y))).symm
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    have hx := hB 0 x
    rw [zero_sub] at hx
    rw [hx]
    simpa [B] using ht.isHermitian.apply x 0
  · intro v
    rw [← circulant_form]
    have hT : Matrix.of (fun x y => B (x-y)) = T := by ext; apply hB
    rw [hT]
    exact (posSemidef_iff_dotProduct_mulVec.mp ht).2 v
  · intro x y
    simp only [hB]
    exact congrArg (fun U : Matrix Λ Λ ℝ => U x y) hs

end KacSpinGlass.Spatial
