-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SpatialTaylor
public import KacSpinGlass.Proofs.FiniteAlgebra

/-!
# Hellinger cost of a symmetric displacement across zeros

At low values of a nonnegative profile, clip the adjacent first differences
at the Glaeser scale. Their clipped difference agrees with the second
difference there. Summation by parts then charges only a third difference.
At high values use the quadratic bound for the square roots.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

noncomputable def blend (a b c : ℝ) : ℝ := (2 * a + b + c) / 4

theorem blend_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ blend a b c := by unfold blend; positivity

noncomputable def clip (D x : ℝ) : ℝ := max (-D) (min x D)

private theorem clip_eq {D x : ℝ} (hx : |x| ≤ D) : clip D x = x := by
  rw [clip, min_eq_left (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

private theorem clip_bound {D : ℝ} (hD : 0 ≤ D) (x : ℝ) : |clip D x| ≤ D := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hD |>.trans hD) (min_le_right _ _)⟩

private theorem clip_mono (D x y : ℝ) :
    0 ≤ (clip D x - clip D y) * (x-y) := by
  have hm : Monotone (clip D) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
  exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)

/-- Dimensionless mesh conditions. The target rate is `δ`. -/
structure Mesh (δ t : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  step : 0 < t
  small : t ≤ δ ^ 2
  square : t ^ 2 ≤ δ ^ 5

variable {f : ℝ → ℝ} {M δ t : ℝ}

private theorem high (hf : Line f M) (hs : Mesh δ t) (ha : (δ ^ 2) ^ 2 ≤ f 0) :
    (Real.sqrt (blend (f 0) (f t) (f (-t))) - Real.sqrt (f 0)) ^ 2 ≤
      M ^ 2 * (δ * t ^ 2) := by
  have hδ := hs.pos
  have ht := hs.step
  have hM := zero_lt_one.trans_le hf.one
  have h := hf.bound_second ht
  simp only [second, zero_add, zero_sub] at h
  have he : |blend (f 0) (f t) (f (-t)) - f 0| ≤ t ^ 2 * M := by
    unfold blend
    apply abs_le.mpr
    have := abs_le.mp h
    constructor <;> linarith [show 0 ≤ t ^ 2 * M by positivity]
  apply (lemma_3_1_sqrt_bounds_proof.1 _ _ ((by positivity : 0 < (δ ^ 2) ^ 2).trans_le ha)
    (blend_pos (hf.nn _) (hf.nn _) (hf.nn _))).trans
  rw [div_le_iff₀ ((by positivity : 0 < (δ ^ 2) ^ 2).trans_le ha)]
  calc
    _ ≤ (t ^ 2 * M) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he _
    _ = M ^ 2 * t ^ 2 * t ^ 2 := by ring
    _ ≤ M ^ 2 * t ^ 2 * δ ^ 5 := mul_le_mul_of_nonneg_left hs.square (by positivity)
    _ = M ^ 2 * (δ * t ^ 2) * (δ ^ 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem clipped (hf : Line f M) (hs : Mesh δ t) :
    let D := 3 * M * δ ^ 2 * t
    let b := δ * t ^ 2
    b * (Real.sqrt (blend (f 0) (f t) (f (-t))) - Real.sqrt (f 0)) ^ 2 ≤
      (M ^ 2 + 1) * b ^ 2 +
      (clip D (f t - f 0) - clip D (f 0 - f (-t))) * second f t 0 := by
  intro D b
  have hb := mul_pos hs.pos (pow_pos hs.step 2)
  change 0 < b at hb
  rcases le_total (f 0) ((δ ^ 2) ^ 2) with hl | hl
  · obtain ⟨hx, hy⟩ := hf.small hs.step hs.small hl
    rw [clip_eq hx, clip_eq hy]
    have he : f t - f 0 - (f 0 - f (-t)) = second f t 0 := by simp [second]; ring
    rw [he]
    have he' : blend (f 0) (f t) (f (-t)) - f 0 = second f t 0 / 4 := by
      simp [blend, second]; ring
    have h := lemma_3_1_sqrt_bounds_proof.2 _ _ (hf.nn 0)
      (blend_pos (hf.nn 0) (hf.nn t) (hf.nn (-t)))
    rw [he', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
    nlinarith only [sq_nonneg (b - |second f t 0|), sq_abs (second f t 0),
      sq_nonneg b, sq_nonneg (second f t 0), mul_nonneg (sq_nonneg M) (sq_nonneg b)]
  · have he : second f t 0 = f t - f 0 - (f 0 - f (-t)) := by simp [second]; ring
    rw [he]
    apply (mul_le_mul_of_nonneg_left (high hf hs hl) hb.le).trans
    refine le_add_of_le_of_nonneg ?_ (clip_mono _ _ _)
    change b * (M ^ 2 * b) ≤ _
    nlinarith [sq_nonneg b]

theorem hell_point (hf : Line f M) (hs : Mesh δ t) :
    let D := 3 * M * δ ^ 2 * t
    let b := δ * t ^ 2
    b * (Real.sqrt (blend (f 0) (f t) (f (-t))) - Real.sqrt (f 0)) ^ 2 ≤
      (10 * M ^ 2 + 1) * b ^ 2 +
      (clip D (f t - f 0) * second f t t - clip D (f 0 - f (-t)) * second f t 0) := by
  intro D b
  have hδ := hs.pos
  have ht := hs.step
  have hM := zero_lt_one.trans_le hf.one
  have hx := hf.near ht 0
  have hy := hf.near ht t
  rw [abs_zero] at hx
  rw [abs_of_pos ht] at hy
  have hu : |second f t 0 - second f t t| ≤ 3 * M * t ^ 3 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hx, abs_le.mp hy]
  have hb : clip D (f t - f 0) * (second f t 0 - second f t t) ≤ 9 * M ^ 2 * b ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (clip_bound (show 0 ≤ D by unfold D; positivity) _) hu
      (abs_nonneg _) (by unfold D; positivity)).trans (le_of_eq (by unfold D b; ring))
  have hc := clipped hf hs
  dsimp only at hc
  unfold D b at *
  linarith only [hc, hb]

/-- Centered differences at the long and short meshes approximate the same derivative. -/
theorem remainder_point (hf : Line f M) (hs : Mesh δ t) {R : ℝ} (hR : 0 < R)
    (hw : R⁻¹ ≤ t) :
    |blend (f 0) (f t) (f (-t)) - f 0 -
      t ^ 2 / 4 * (R ^ 2 * second f R⁻¹ 0)| ≤ M * (δ * t ^ 2) := by
  have ht := hs.step
  have hM := zero_lt_one.trans_le hf.one
  have hx := hf.near ht 0
  have hy := hf.near (inv_pos.mpr hR) 0
  rw [abs_zero, add_zero] at hx hy
  have hy' : |R ^ 2 * second f R⁻¹ 0 - deriv (deriv f) 0| ≤ M * t := by
    have h := mul_le_mul_of_nonneg_left hy (sq_nonneg R)
    rw [← abs_of_nonneg (sq_nonneg R), ← abs_mul, mul_sub, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hR.ne', one_pow, one_mul, abs_of_nonneg (sq_nonneg R),
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw hM.le)
  have he : blend (f 0) (f t) (f (-t)) - f 0 = second f t 0 / 4 := by
    simp [blend, second]; ring
  rw [he]
  have hu : t ≤ δ := hs.small.trans (by nlinarith [hs.pos, hs.le])
  have h := mul_le_mul_of_nonneg_left hy' (sq_nonneg t)
  have h' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ M * t ^ 2)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hx, abs_le.mp
    (show |t ^ 2 * (R ^ 2 * second f R⁻¹ 0 - deriv (deriv f) 0)| ≤ t ^ 2 * (M * t) by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]; exact h), h', show 0 ≤ M*t^3 by positivity]

end KacSpinGlass.Spatial
