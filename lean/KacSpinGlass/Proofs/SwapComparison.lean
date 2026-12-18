-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapPath
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An averaged covariance comparison for bounded replica tests

The bound involves the expected absolute covariance change under the
initial Gibbs measure. The uniform covariance bound enters only in the
constant, through the two-replica density estimate.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory Interpolation

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}

noncomputable def expectation (a : (S → Bool) → ι → ℝ) (f : Tuple S k → ℝ) : ℝ :=
  ∑ s, mass a s * f s

noncomputable def responseConst (k : ℕ) (C : ℝ) : ℝ :=
  k * ((k : ℝ) + 1) * 4 * Real.exp (24*C)

theorem comparison (a b : (S → Bool) → ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x y, |delta a b x y| ≤ C) (hD : ∀ x, delta a b x x = 0)
    (f : Tuple S k → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |expectation a f - expectation b f| ≤
      responseConst k C * pair b (fun x y => |delta a b x y|) := by
  let p := fun t => expectation (path a b t) f
  let q := fun t => ∑ s, response (path a b t) (delta a b) s * f s
  have hc : Continuous p :=
    continuous_finsetSum _ fun s _ => (path_cont a b s).mul continuous_const
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p (q t) t :=
    fun _ ht => HasDerivAt.fun_sum (u := Finset.univ)
      fun s _ => (path_deriv a b s ht).mul_const (f s)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope p q zero_lt_one hc.continuousOn hd
  have hp : q t = expectation a f - expectation b f := by
    simpa only [p, expectation, path_one, path_zero, sub_zero, div_one] using he
  rw [← hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun s _ => ?_)).trans ((response_sum (path a b t) _ hD k).trans ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf s)
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pair_bound a b hC hb ⟨ht.1.le, ht.2.le⟩)
        (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ (k : ℝ) * (k+1))).trans_eq
      (by unfold responseConst; ring)

end KacSpinGlass.Spatial
