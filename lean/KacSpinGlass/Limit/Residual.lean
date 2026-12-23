-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DeFinetti
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Eliminating reference labels from a positive semidefinite array

`elim M k` is the array of the residuals after the projection onto the vector of the label `k`:
`M i j - M i k M j k / M k k`. `resid R r n` eliminates the labels `r 0, …, r (n-1)` one after the
other, and `coord R r n i` is the coordinate of the label `i` in the direction of the step `n`, so
that `∑_{m < n} coord m i · coord m j = R i j - resid R r n i j`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open Finset

/-! ## Positive semidefinite arrays -/

/-- The bilinear form of an array on finitely supported sequences. -/
noncomputable def kform (M : Arr) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ fun j => M i j

@[simp] theorem kform_single (M : Arr) (i j : ℕ) :
    kform M (Finsupp.single i 1) (Finsupp.single j 1) = M i j := by
  simp [kform]

/-- A symmetric positive semidefinite array. -/
structure IsKer (M : Arr) : Prop where
  symm : ∀ i j, M i j = M j i
  psd : ∀ c, 0 ≤ kform M c c

/-- The residuals after the projection onto the label `k`. -/
noncomputable def elim (M : Arr) (k : ℕ) : Arr := fun i j => M i j - M i k * M j k / M k k

theorem kform_elim (M : Arr) (k : ℕ) (c d : ℕ →₀ ℝ) :
    kform (elim M k) c d = kform M c d
      - kform M c (Finsupp.single k 1) * kform M d (Finsupp.single k 1) / M k k := by
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := (kform M).flip (Finsupp.single k 1)
  have h : kform (elim M k) = kform M - (M k k)⁻¹ • f.smulRight f := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring (Finsupp.lhom_ext' fun j =>
      LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, kform_single, f, LinearMap.flip_apply,
      smul_eq_mul, elim]
    ring
  rw [h]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, f,
    LinearMap.flip_apply, smul_eq_mul]
  ring

namespace IsKer

variable {M : Arr} (h : IsKer M)
include h

theorem kform_comm (c d : ℕ →₀ ℝ) : kform M c d = kform M d c := by
  have h1 : kform M = (kform M).flip := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring (Finsupp.lhom_ext' fun j =>
      LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.flip_apply, kform_single]
    exact h.symm i j
  conv_lhs => rw [h1]
  rfl

theorem diag_nonneg (i : ℕ) : 0 ≤ M i i := by
  simpa using h.psd (Finsupp.single i 1)

theorem kform_shift (c : ℕ →₀ ℝ) (k : ℕ) (t : ℝ) :
    kform M (c + t • Finsupp.single k 1) (c + t • Finsupp.single k 1)
      = kform M c c + 2 * t * kform M c (Finsupp.single k 1) + t ^ 2 * M k k := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    kform_single, h.kform_comm (Finsupp.single k 1) c]
  ring

theorem eq_zero_of_diag {k : ℕ} (hk : M k k = 0) (i : ℕ) : M i k = 0 := by
  by_contra h0
  have h1 := h.psd (Finsupp.single i 1 + (-(M i i + 1) / (2 * M i k)) • Finsupp.single k 1)
  rw [h.kform_shift, kform_single, kform_single, hk] at h1
  have h2 : 2 * (-(M i i + 1) / (2 * M i k)) * M i k = -(M i i + 1) := by field_simp
  rw [h2] at h1
  linarith

theorem elim (k : ℕ) : IsKer (elim M k) where
  symm i j := by rw [Limit.elim, Limit.elim, h.symm i j, mul_comm (M i k)]
  psd c := by
    rw [kform_elim]
    rcases (h.diag_nonneg k).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, sub_zero]
      exact h.psd c
    · have h1 := h.psd (c + (-(kform M c (Finsupp.single k 1)) / M k k) • Finsupp.single k 1)
      rw [h.kform_shift] at h1
      have h2 : kform M c c + 2 * (-(kform M c (Finsupp.single k 1)) / M k k)
            * kform M c (Finsupp.single k 1)
            + (-(kform M c (Finsupp.single k 1)) / M k k) ^ 2 * M k k
          = kform M c c
            - kform M c (Finsupp.single k 1) * kform M c (Finsupp.single k 1) / M k k := by
        field_simp
        ring
      rwa [h2] at h1

theorem sq_le (i j : ℕ) : M i j ^ 2 ≤ M i i * M j j := by
  rcases (h.diag_nonneg j).eq_or_lt with h0 | h0
  · rw [h.eq_zero_of_diag h0.symm i, ← h0]
    simp
  · have h1 := (h.elim j).diag_nonneg i
    rw [Limit.elim, sub_nonneg, div_le_iff₀ h0] at h1
    rwa [sq]

theorem elim_diag_le (k i : ℕ) : Limit.elim M k i i ≤ M i i := by
  have h1 : 0 ≤ M i k * M i k / M k k := div_nonneg (mul_self_nonneg _) (h.diag_nonneg k)
  rw [Limit.elim]
  linarith

/-- The square of a residual is at most the loss of the diagonal when the other label is
eliminated. -/
theorem sq_le_loss {j : ℕ} (hj : M j j ≤ 1) (i : ℕ) :
    M i j ^ 2 ≤ M i i - Limit.elim M j i i := by
  rw [Limit.elim, sub_sub_cancel]
  rcases (h.diag_nonneg j).eq_or_lt with h0 | h0
  · rw [h.eq_zero_of_diag h0.symm i]
    simp
  · rw [le_div_iff₀ h0, sq]
    exact mul_le_of_le_one_right (mul_self_nonneg _) hj

end IsKer

/-! ## Elimination of a sequence of labels -/

/-- The residuals after the elimination of the labels `r 0, …, r (n-1)`. -/
noncomputable def resid (R : Arr) (r : ℕ → ℕ) : ℕ → Arr
  | 0 => R
  | n + 1 => elim (resid R r n) (r n)

/-- The coordinate of the label `i` in the direction of the step `n`. -/
noncomputable def coord (R : Arr) (r : ℕ → ℕ) (n i : ℕ) : ℝ :=
  resid R r n i (r n) / √(resid R r n (r n) (r n))

theorem IsKer.resid {R : Arr} (h : IsKer R) (r : ℕ → ℕ) : ∀ n, IsKer (resid R r n)
  | 0 => h
  | n + 1 => (IsKer.resid h r n).elim (r n)

theorem resid_diag_le {R : Arr} (h : IsKer R) (r : ℕ → ℕ) (n i : ℕ) :
    resid R r n i i ≤ R i i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ((h.resid r n).elim_diag_le (r n) i).trans ih

theorem abs_resid_le {R : Arr} (h : IsKer R) (h1 : ∀ i, R i i = 1) (r : ℕ → ℕ) (n i j : ℕ) :
    |resid R r n i j| ≤ 1 := by
  have h2 := (h.resid r n).sq_le i j
  have h3 := resid_diag_le h r n i
  have h4 := resid_diag_le h r n j
  rw [h1] at h3 h4
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  nlinarith [(h.resid r n).diag_nonneg i, (h.resid r n).diag_nonneg j]

theorem resid_congr (R : Arr) {r r' : ℕ → ℕ} {n : ℕ} (h : ∀ m < n, r m = r' m) :
    resid R r n = resid R r' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resid, resid, ih fun m hm => h m (by omega), h n (by omega)]

theorem resid_relabel (R : Arr) (s r : ℕ → ℕ) (n i j : ℕ) :
    resid (fun i j => R (s i) (s j)) r n i j = resid R (fun m => s (r m)) n (s i) (s j) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [resid, elim, ih]

theorem coord_relabel (R : Arr) (s r : ℕ → ℕ) (n i : ℕ) :
    coord (fun i j => R (s i) (s j)) r n i = coord R (fun m => s (r m)) n (s i) := by
  simp only [coord, resid_relabel]

theorem measurable_resid (r : ℕ → ℕ) (n i j : ℕ) : Measurable fun R : Arr => resid R r n i j := by
  induction n generalizing i j with
  | zero => simp only [resid]; fun_prop
  | succ n ih =>
    simp only [resid, elim]
    exact (ih i j).sub (((ih i (r n)).mul (ih j (r n))).div (ih (r n) (r n)))

theorem measurable_coord (r : ℕ → ℕ) (n i : ℕ) : Measurable fun R : Arr => coord R r n i :=
  (measurable_resid r n i (r n)).div (measurable_resid r n (r n) (r n)).sqrt

theorem sum_coord {R : Arr} (h : IsKer R) (r : ℕ → ℕ) (n i j : ℕ) :
    ∑ m ∈ range n, coord R r m i * coord R r m j = R i j - resid R r n i j := by
  induction n with
  | zero => simp [resid]
  | succ n ih =>
    rw [sum_range_succ, ih, resid, elim, coord, coord, div_mul_div_comm,
      Real.mul_self_sqrt ((h.resid r n).diag_nonneg (r n))]
    ring

/-- The sum of the squares of the coordinates is at most the diagonal. -/
theorem sum_coord_sq_le {R : Arr} (h : IsKer R) (r : ℕ → ℕ) (n i : ℕ) :
    ∑ m ∈ range n, coord R r m i ^ 2 ≤ R i i := by
  have h1 := sum_coord h r n i i
  simp only [← sq] at h1
  linarith [(h.resid r n).diag_nonneg i]

end KacSpinGlass.Limit
