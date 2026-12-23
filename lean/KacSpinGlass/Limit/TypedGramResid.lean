-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DovbyshSudakov
public import KacSpinGlass.Limit.TypedDefs

/-!
# Overlaps as inner products for arrays with a partial exchangeability

`X` is a random positive semidefinite array with diagonal `1`, and `i ≠ j` are two labels that are
no references. If along a subsequence `φ` of the steps the reference `r (φ m)` may be exchanged with
the label `j` without a change of the law of `X`, then `X i j` is almost surely the inner product of
the vectors of `i` and `j` (`typed_inner_vecOf_ae`).

The mean square of the residual of `(i, j)` before such a step is at most the loss of the mean
residual diagonal of `i` in this step, and these losses tend to `0`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {X : S → Arr}
  (hX : Measurable X) (hgood : ∀ᵐ s ∂P, IsKer (X s) ∧ ∀ i, X s i i = 1)

include hX hgood

theorem typed_integrable_resid (r : ℕ → ℕ) (n i j : ℕ) :
    Integrable (fun s => resid (X s) r n i j) P := by
  refine Integrable.of_bound ((measurable_resid r n i j).comp hX).aestronglyMeasurable 1 ?_
  filter_upwards [hgood] with s hs
  exact abs_resid_le hs.1 hs.2 r n i j

theorem typed_integrable_resid_sq (r : ℕ → ℕ) (n i j : ℕ) :
    Integrable (fun s => resid (X s) r n i j ^ 2) P := by
  refine Integrable.of_bound
    (((measurable_resid r n i j).comp hX).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [hgood] with s hs
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_resid_le hs.1 hs.2 r n i j)

omit [IsProbabilityMeasure P] hgood in
/-- The label `j` in place of the reference `r n`. -/
theorem typed_integral_swap {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) (n : ℕ)
    (hσ : P.map (fun s a b => X s (Equiv.swap j (r n) a) (Equiv.swap j (r n) b)) = P.map X) :
    ∫ s, resid (X s) r (n + 1) i i ∂P
      = ∫ s, resid (X s) (Function.update r n j) (n + 1) i i ∂P := by
  have hm : Measurable fun s a b => X s (Equiv.swap j (r n) a) (Equiv.swap j (r n) b) := by
    fun_prop
  have h0 := integral_map (μ := P) hX.aemeasurable (f := fun R => resid R r (n + 1) i i)
    (measurable_resid r (n + 1) i i).aestronglyMeasurable
  have h1 := integral_map (μ := P) hm.aemeasurable (f := fun R => resid R r (n + 1) i i)
    (measurable_resid r (n + 1) i i).aestronglyMeasurable
  rw [hσ] at h1
  rw [← h0, h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  have h2 : Equiv.swap j (r n) i = i := Equiv.swap_apply_of_ne_of_ne hij (hi n).symm
  rw [resid_relabel, h2]
  refine congrFun (congrFun (resid_congr (X s) fun m hm => ?_) i) i
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h3 | rfl
  · rw [show Equiv.swap j (r n) (r m) = r m from
      Equiv.swap_apply_of_ne_of_ne (hj m) (hr.ne h3.ne)]
    simp [h3.ne]
  · simp

/-- The mean square of a residual is at most the loss of the mean diagonal in the next step, if the
next reference may be exchanged with the second label. -/
theorem typed_integral_resid_sq_le {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) (n : ℕ)
    (hσ : P.map (fun s a b => X s (Equiv.swap j (r n) a) (Equiv.swap j (r n) b)) = P.map X) :
    ∫ s, resid (X s) r n i j ^ 2 ∂P
      ≤ ∫ s, resid (X s) r n i i ∂P - ∫ s, resid (X s) r (n + 1) i i ∂P := by
  have hstep : ∀ R, resid R (Function.update r n j) (n + 1) i i = elim (resid R r n) j i i := by
    intro R
    rw [resid, resid_congr R (r' := r) fun m hm => by simp [hm.ne]]
    simp
  have i1 := typed_integrable_resid hX hgood r n i i
  have i2 := typed_integrable_resid hX hgood (Function.update r n j) (n + 1) i i
  rw [typed_integral_swap hX hr hij hi hj n hσ, ← integral_sub i1 i2]
  refine integral_mono_ae (typed_integrable_resid_sq hX hgood r n i j) (i1.sub i2) ?_
  filter_upwards [hgood] with s hs
  rw [hstep]
  exact (hs.1.resid r n).sq_le_loss ((resid_diag_le hs.1 r n j).trans (hs.2 j).le) i

/-- The losses of the mean residual diagonal tend to `0`. -/
theorem typed_tendsto_loss (r : ℕ → ℕ) (i : ℕ) :
    Tendsto (fun n => ∫ s, resid (X s) r n i i ∂P - ∫ s, resid (X s) r (n + 1) i i ∂P) atTop
      (𝓝 0) := by
  let a : ℕ → ℝ := fun n => ∫ s, resid (X s) r n i i ∂P
  have ha : Antitone a := antitone_nat_of_succ_le fun n => by
    refine integral_mono_ae (typed_integrable_resid hX hgood r (n + 1) i i)
      (typed_integrable_resid hX hgood r n i i) ?_
    filter_upwards [hgood] with s hs
    exact (hs.1.resid r n).elim_diag_le (r n) i
  have ha0 : BddBelow (Set.range a) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    refine integral_nonneg_of_ae ?_
    filter_upwards [hgood] with s hs
    exact (hs.1.resid r n).diag_nonneg i⟩
  have h1 := tendsto_atTop_ciInf ha ha0
  simpa using h1.sub (h1.comp (tendsto_add_atTop_nat 1))

/-- The mean squares of the residuals converge to the mean square of the defect. -/
theorem typed_tendsto_defect (r : ℕ → ℕ) (i j : ℕ) :
    Tendsto (fun n => ∫ s, resid (X s) r n i j ^ 2 ∂P) atTop
      (𝓝 (∫ s, (X s i j - ⟪vecOf (X s) r i, vecOf (X s) r j⟫) ^ 2 ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (((measurable_resid r n i j).comp hX).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [hgood] with s hs
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_resid_le hs.1 hs.2 r n i j)
  · filter_upwards [hgood] with s hs
    exact (tendsto_resid hs.1 hs.2 r i j).pow 2

theorem typed_integrable_defect (r : ℕ → ℕ) (i j : ℕ) :
    Integrable (fun s => (X s i j - ⟪vecOf (X s) r i, vecOf (X s) r j⟫) ^ 2) P := by
  have hm : Measurable fun s => X s i j - ⟪vecOf (X s) r i, vecOf (X s) r j⟫ :=
    (by fun_prop : Measurable fun s => X s i j).sub
      (((measurable_vecOf r i).comp hX).inner ((measurable_vecOf r j).comp hX))
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [hgood] with s hs
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (le_of_tendsto (tendsto_resid hs.1 hs.2 r i j).abs
    (Eventually.of_forall fun n => abs_resid_le hs.1 hs.2 r n i j))

/-- **The overlap of two labels is the inner product of their vectors**, if along a subsequence of
the steps the reference may be exchanged with the second label. -/
theorem typed_inner_vecOf_ae {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hσ : ∀ m, P.map (fun s a b =>
      X s (Equiv.swap j (r (φ m)) a) (Equiv.swap j (r (φ m)) b)) = P.map X) :
    ∀ᵐ s ∂P, X s i j = ⟪vecOf (X s) r i, vecOf (X s) r j⟫ := by
  have h1 := (typed_tendsto_defect hX hgood r i j).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun m => ∫ s, resid (X s) r (φ m) i j ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun s => sq_nonneg _)
      (fun m => typed_integral_resid_sq_le hX hgood hr hij hi hj (φ m) (hσ m))
      ((typed_tendsto_loss hX hgood r i).comp hφ.tendsto_atTop)
  have h3 := tendsto_nhds_unique h1 h2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _)
    (typed_integrable_defect hX hgood r i j)).1 h3] with s hs
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hs)

end KacSpinGlass.Limit
