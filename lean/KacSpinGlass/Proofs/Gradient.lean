-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Gradient
public import KacSpinGlass.Proofs.GradientSupport
public import KacSpinGlass.Proofs.Interpolation

/-!
# Pressure comparison for a variation of the kernel

The tangent direction `D` is arbitrary. We charge the first-order remainder
in the sum of absolute values and the displacement of the nonnegative
coefficients in squared Hellinger distance. No division by an individual
coupling occurs, even at a zero of the initial kernel.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

private theorem grad_support (J H : Λ → ℝ) (hJ : IsCouplingProfile J) (hH : IsCouplingProfile H)
    (β : ℝ) :
    (∑ x, ∑ y, β ^ 2 / 4 * (H (x-y) - J (x-y) -
      (Real.sqrt (H (x-y)) - Real.sqrt (J (x-y))) ^ 2) * bondResponse J β x y) ≤
      freeEnergy (kacCoeff H β) - freeEnergy (kacCoeff J β) := by
  let W := fun x y => β ^ 2 / 4 * (H (x-y) - J (x-y) -
    (Real.sqrt (H (x-y)) - Real.sqrt (J (x-y))) ^ 2)
  have h := Response.support (kacCoeff J β) (kacCoeff H β)
  have he : Response.covTest (kacCoeff J β) (kacCoeff H β - kacCoeff J β) =
      fun σ τ => ∑ x, ∑ y, W x y * Response.test x y σ τ :=
    funext fun σ => funext fun τ => Response.kac_response J H hJ hH β σ τ
  rw [he, Response.linear_pair _ W] at h
  exact h

private theorem grad_point (j h d s β r : ℝ) (hr : 0 ≤ r ∧ r ≤ 2) :
    β ^ 2 / 4 * s * (d * r) ≤
      β ^ 2 / 4 * (h - j - (Real.sqrt h - Real.sqrt j) ^ 2) * r +
        β ^ 2 / 2 * (|h - j - s * d| + (Real.sqrt h - Real.sqrt j) ^ 2) := by
  let cost := |h - j - s * d| + (Real.sqrt h - Real.sqrt j) ^ 2
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have he : (s * d - (h - j) + (Real.sqrt h - Real.sqrt j) ^ 2) * r ≤ cost * 2 :=
    mul_le_mul (by unfold cost; linarith only [neg_le_abs (h - j - s * d)]) hr.2 hr.1 hcost
  unfold cost at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg β)]

/-- The finite pressure-to-gradient comparison using only the SK pressure upper bound. -/
theorem theorem_1_1_b_comparison_proof (J H D : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hH : IsCouplingProfile H) (hpsd : IsPosSemidefKernel H)
    (β P s : ℝ) (hG : GuerraBound β P) :
    β ^ 2 / 4 * s * gradForm J D β ≤ P - kacPressure J β +
      β ^ 2 / 2 * ((∑ z, |H z - J z - s * D z|) +
        ∑ z, (Real.sqrt (H z) - Real.sqrt (J z)) ^ 2) := by
  let cost := fun z => |H z - J z - s * D z| + (Real.sqrt (H z) - Real.sqrt (J z)) ^ 2
  let N : ℝ := Fintype.card Λ
  have hN : 0 < N := by unfold N; positivity
  have hcost : (∑ x, ∑ y, β ^ 2 / 2 * cost (x-y)) = N * (β ^ 2 / 2 * ∑ z, cost z) := by
    simp only [← Finset.mul_sum, upperComparison_rowSum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N]
    ring
  have ht : β ^ 2 / 4 * s * (∑ x, ∑ y, D (x-y) * bondResponse J β x y) ≤
      (freeEnergy (kacCoeff H β) - freeEnergy (kacCoeff J β)) +
        N * (β ^ 2 / 2 * ∑ z, cost z) := by
    rw [← hcost]
    refine le_trans ?_ (add_le_add (grad_support J H hJ hH β) le_rfl)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      grad_point _ _ _ _ _ _ (Response.pair_range J β x y)
  have hp := prop_2_2_of_interp eq_11_gaussian_interpolation_proof H hH hpsd β P hG
  have hupper : freeEnergy (kacCoeff H β) ≤ N * P := by
    exact (inv_mul_le_iff₀ hN).mp (hp.1.trans hp.2)
  rw [← Finset.sum_add_distrib]
  change β ^ 2 / 4 * s * (N⁻¹ * _) ≤ P - N⁻¹ * freeEnergy (kacCoeff J β) +
    β ^ 2 / 2 * (∑ z, cost z)
  field_simp
  linarith only [ht, hupper]
end KacSpinGlass
