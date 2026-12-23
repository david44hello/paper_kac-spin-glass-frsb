-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Two families of even homogeneous functions of degree one

`ratioFun K u` and `crossFun K u`, `u ≥ 0`, are continuous, even and positively homogeneous of
degree one on the plane, and Lipschitz in the parameter `u` (`IsHomFamily`). Here `u = 1 / r`.
The function `ratioFun` vanishes exactly if `x, y` do not have opposite signs and
`r |x| ≤ K |y|`, `r |y| ≤ K |x|`. If the smaller absolute value is `r` and the larger one is at
most `K`, then `crossFun K u (x, y) = (x - y) x`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory Filter Topology Set

/-- A family of continuous even homogeneous functions of degree one, Lipschitz in the parameter. -/
structure IsHomFamily (f : ℝ → ℝ × ℝ → ℝ) : Prop where
  meas : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2
  cont : ∀ u, 0 ≤ u → Continuous (f u)
  even : ∀ u v, f u (-v) = f u v
  hom : ∀ u c : ℝ, 0 ≤ c → ∀ v, f u (c • v) = c * f u v
  lip : ∃ L, 0 ≤ L ∧ ∀ u u' x y, 0 ≤ u → 0 ≤ u' →
    |f u (x, y) - f u' (x, y)| ≤ L * |u - u'| * (|x| + |y|)
  bound : ∃ C, 0 ≤ C ∧ ∀ u x y, 0 ≤ u → |f u (x, y)| ≤ C * (|x| + |y|)

/-! ## The ratio -/

/-- This function is `0` iff `x y ≥ 0` and `|x| ≤ K u |y|`, `|y| ≤ K u |x|`. -/
noncomputable def ratioFun (K u : ℝ) (v : ℝ × ℝ) : ℝ :=
  (|v.1| + |v.2| - |v.1 + v.2|) + max (|v.1| - K * u * |v.2|) 0 + max (|v.2| - K * u * |v.1|) 0

theorem ratioFun_lip {K : ℝ} (hK : 0 ≤ K) (u u' x y : ℝ) :
    |ratioFun K u (x, y) - ratioFun K u' (x, y)| ≤ K * |u - u'| * (|x| + |y|) := by
  have h1 : ∀ s t : ℝ, |max (|s| - K * u * |t|) 0 - max (|s| - K * u' * |t|) 0|
      ≤ K * |u - u'| * |t| := fun s t => by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    have h2 : |s| - K * u * |t| - (|s| - K * u' * |t|) = -(K * (u - u') * |t|) := by ring
    rw [h2, abs_neg, abs_mul, abs_mul, abs_abs, abs_of_nonneg hK]
  have h3 : ratioFun K u (x, y) - ratioFun K u' (x, y)
      = (max (|x| - K * u * |y|) 0 - max (|x| - K * u' * |y|) 0)
        + (max (|y| - K * u * |x|) 0 - max (|y| - K * u' * |x|) 0) := by
    unfold ratioFun
    ring
  rw [h3]
  refine (abs_add_le _ _).trans ((add_le_add (h1 x y) (h1 y x)).trans (le_of_eq (by ring)))

theorem ratioFun_bound {K : ℝ} (hK : 0 ≤ K) {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    |ratioFun K u (x, y)| ≤ 2 * (|x| + |y|) := by
  have h0 := abs_add_le x y
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have h1 : ∀ s t : ℝ, 0 ≤ max (|s| - K * u * |t|) 0 ∧ max (|s| - K * u * |t|) 0 ≤ |s| :=
    fun s t => ⟨le_max_right _ _, max_le (by
      have : 0 ≤ K * u * |t| := by positivity
      linarith) (abs_nonneg s)⟩
  unfold ratioFun
  simp only []
  have hxy := abs_nonneg (x + y)
  rw [abs_of_nonneg (by linarith [(h1 x y).1, (h1 y x).1])]
  linarith [(h1 x y).2, (h1 y x).2]

theorem isHomFamily_ratioFun {K : ℝ} (hK : 0 ≤ K) : IsHomFamily (ratioFun K) where
  meas := by
    unfold ratioFun
    fun_prop
  cont u _ := by
    unfold ratioFun
    fun_prop
  even u v := by
    unfold ratioFun
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg, ← neg_add]
  hom u c hc v := by
    unfold ratioFun
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, abs_mul, abs_of_nonneg hc]
    have h1 : ∀ s t : ℝ, max (c * |s| - K * u * (c * |t|)) 0
        = c * max (|s| - K * u * |t|) 0 := fun s t => by
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
      congr 1
      ring
    rw [h1, h1]
    ring
  lip := ⟨K, hK, fun u u' x y _ _ => ratioFun_lip hK u u' x y⟩
  bound := ⟨2, by norm_num, fun u x y hu => ratioFun_bound hK hu x y⟩

/-- What the zeros of `ratioFun` are. -/
theorem of_ratioFun_eq_zero {K u x y : ℝ} (h : ratioFun K u (x, y) = 0) :
    0 ≤ x * y ∧ |x| ≤ K * u * |y| ∧ |y| ≤ K * u * |x| := by
  unfold ratioFun at h
  simp only [] at h
  have h0 := abs_add_le x y
  have h1 := le_max_right (|x| - K * u * |y|) 0
  have h2 := le_max_right (|y| - K * u * |x|) 0
  have h3 := le_max_left (|x| - K * u * |y|) 0
  have h4 := le_max_left (|y| - K * u * |x|) 0
  refine ⟨?_, by linarith, by linarith⟩
  have h5 : |x + y| = |x| + |y| := by linarith
  have h6 := congrArg (· ^ 2) h5
  simp only [sq_abs, add_sq] at h6
  have h7 : 2 * x * y = 2 * |x| * |y| := by linarith
  have h8 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  linarith

theorem ratioFun_eq_zero {K u x y : ℝ} (h0 : 0 ≤ x * y) (h1 : |x| ≤ K * u * |y|)
    (h2 : |y| ≤ K * u * |x|) : ratioFun K u (x, y) = 0 := by
  unfold ratioFun
  simp only []
  have h3 : |x + y| = |x| + |y| := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), add_sq, sq_abs, sq_abs, sq_abs, add_sq,
      mul_assoc 2 |x|, ← abs_mul, abs_of_nonneg h0]
    ring
  rw [h3, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-! ## The cross term -/

/-- The function `(x - y) x / max (min (|x|, |y|) u, max (|x|, |y|) / K)`. -/
noncomputable def crossFun (K u : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 - v.2) * v.1 / max (min |v.1| |v.2| * u) (max |v.1| |v.2| / K)

theorem crossFun_num_le (x y : ℝ) : |(x - y) * x| ≤ 2 * max |x| |y| ^ 2 := by
  have h1 := le_max_left |x| |y|
  have h2 := le_max_right |x| |y|
  have h3 : |x - y| ≤ 2 * max |x| |y| := (abs_sub _ _).trans (by linarith)
  rw [abs_mul]
  calc |x - y| * |x| ≤ (2 * max |x| |y|) * max |x| |y| :=
        mul_le_mul h3 h1 (abs_nonneg _) ((abs_nonneg _).trans h3)
    _ = 2 * max |x| |y| ^ 2 := by ring

theorem max_abs_pos {x y : ℝ} (h : (x, y) ≠ 0) : 0 < max |x| |y| := by
  by_contra h0
  have h1 : |x| ≤ 0 := (le_max_left _ _).trans (not_lt.1 h0)
  have h2 : |y| ≤ 0 := (le_max_right _ _).trans (not_lt.1 h0)
  exact h (Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))

theorem max_abs_le (x y : ℝ) : max |x| |y| ≤ |x| + |y| :=
  max_le (by linarith [abs_nonneg y]) (by linarith [abs_nonneg x])

theorem crossFun_bound {K : ℝ} (hK : 0 < K) (u x y : ℝ) :
    |crossFun K u (x, y)| ≤ 2 * K * (|x| + |y|) := by
  by_cases h0 : (x, y) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    simp [crossFun]
  have hM := max_abs_pos h0
  have he : 0 < max |x| |y| / K := div_pos hM hK
  have hd : max |x| |y| / K ≤ max (min |x| |y| * u) (max |x| |y| / K) := le_max_right _ _
  unfold crossFun
  simp only []
  rw [abs_div, abs_of_pos (he.trans_le hd), div_le_iff₀ (he.trans_le hd)]
  calc |(x - y) * x| ≤ 2 * max |x| |y| ^ 2 := crossFun_num_le x y
    _ = 2 * K * max |x| |y| * (max |x| |y| / K) := by field_simp
    _ ≤ 2 * K * (|x| + |y|) * max (min |x| |y| * u) (max |x| |y| / K) := by
        have h1 := max_abs_le x y
        gcongr

theorem crossFun_lip {K : ℝ} (hK : 0 < K) (u u' x y : ℝ) :
    |crossFun K u (x, y) - crossFun K u' (x, y)| ≤ 2 * K ^ 2 * |u - u'| * (|x| + |y|) := by
  by_cases h0 : (x, y) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    simp [crossFun]
  have hM := max_abs_pos h0
  have hm : 0 ≤ min |x| |y| := le_min (abs_nonneg _) (abs_nonneg _)
  have hmle : min |x| |y| ≤ |x| + |y| := (min_le_left _ _).trans (by linarith [abs_nonneg y])
  unfold crossFun
  simp only []
  set e : ℝ → ℝ := fun t => max (min |x| |y| * t) (max |x| |y| / K) with he
  have hd : 0 < max |x| |y| / K := div_pos hM hK
  have hel : ∀ t, max |x| |y| / K ≤ e t := fun t => le_max_right _ _
  have hep : ∀ t, 0 < e t := fun t => hd.trans_le (hel t)
  have hee : |e u' - e u| ≤ min |x| |y| * |u - u'| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hm, abs_sub_comm]
  change |(x - y) * x / e u - (x - y) * x / e u'| ≤ _
  rw [div_sub_div _ _ (hep u).ne' (hep u').ne', abs_div, abs_of_pos (mul_pos (hep u) (hep u')),
    div_le_iff₀ (mul_pos (hep u) (hep u'))]
  have h1 : (x - y) * x * e u' - e u * ((x - y) * x) = (x - y) * x * (e u' - e u) := by ring
  rw [h1, abs_mul]
  calc |(x - y) * x| * |e u' - e u|
      ≤ (2 * max |x| |y| ^ 2) * ((|x| + |y|) * |u - u'|) :=
        mul_le_mul (crossFun_num_le x y)
          (hee.trans (mul_le_mul_of_nonneg_right hmle (abs_nonneg _))) (abs_nonneg _)
          (by positivity)
    _ = 2 * K ^ 2 * |u - u'| * (|x| + |y|) * (max |x| |y| / K * (max |x| |y| / K)) := by
        field_simp
    _ ≤ 2 * K ^ 2 * |u - u'| * (|x| + |y|) * (e u * e u') := by
        have h2 := mul_le_mul (hel u) (hel u') hd.le (hep u).le
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem continuous_crossFun {K : ℝ} (hK : 0 < K) (u : ℝ) : Continuous (crossFun K u) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv
    have h0 : crossFun K u 0 = 0 := by simp [crossFun]
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (a := fun w : ℝ × ℝ => 2 * K * (|w.1| + |w.2|)) (fun w => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact crossFun_bound hK u w.1 w.2
    · have h1 : Continuous fun w : ℝ × ℝ => 2 * K * (|w.1| + |w.2|) := by fun_prop
      simpa using h1.tendsto 0
  · have hM := max_abs_pos (x := v.1) (y := v.2) hv
    unfold crossFun
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact ((div_pos hM hK).trans_le (le_max_right _ _)).ne'

theorem isHomFamily_crossFun {K : ℝ} (hK : 0 < K) : IsHomFamily (crossFun K) where
  meas := by
    unfold crossFun
    fun_prop
  cont u _ := continuous_crossFun hK u
  even u v := by
    unfold crossFun
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
    congr 1
    ring
  hom u c hc v := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [crossFun]
    unfold crossFun
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc]
    rw [← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le, mul_assoc c, mul_div_assoc c,
      ← mul_max_of_nonneg _ _ hc.le]
    have h1 : (c * v.1 - c * v.2) * (c * v.1) = c * (c * ((v.1 - v.2) * v.1)) := by ring
    rw [h1, mul_div_mul_left _ _ hc.ne', mul_div_assoc]
  lip := ⟨2 * K ^ 2, by positivity, fun u u' x y _ _ => crossFun_lip hK u u' x y⟩
  bound := ⟨2 * K, by positivity, fun u x y _ => crossFun_bound hK u x y⟩

end KacSpinGlass.Limit
