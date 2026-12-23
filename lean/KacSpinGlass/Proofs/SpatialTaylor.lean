-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.PressureRate

/-!
# Uniform one-dimensional estimates on lines through the interaction profile

Applying the mean value theorem twice evaluates each centered difference as
an intermediate second derivative times the squared mesh.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open scoped ContDiff

/-- Uniform curvature and third-order control on a line. -/
structure Line (f : ℝ → ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  smooth : ContDiff ℝ 2 f
  nn : ∀ x, 0 ≤ f x
  bound : ∀ x, |deriv (deriv f) x| ≤ M
  lip : ∀ x y, |deriv (deriv f) x - deriv (deriv f) y| ≤ M * |x-y|

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}

private theorem line_deriv (v x : Fin d → ℝ) (h : ContDiff ℝ ∞ K) :
    deriv (fun t : ℝ => K (x + t • v)) = fun t => fderiv ℝ K (x + t • v) v := by
  funext t
  have hv : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hv).deriv

theorem lines (hK : Admissible d K rK) (v : Fin d → ℝ) (hv : ‖v‖ ≤ 1) :
    ∃ M : ℝ, ∀ x : Fin d → ℝ, Line (fun t : ℝ => K (x + t • v)) M := by
  let D := fun x => fderiv ℝ K x v
  let D₂ := fun x => fderiv ℝ D x v
  have hD : ContDiff ℝ ∞ D :=
    (hK.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hD₂ : ContDiff ℝ ∞ D₂ :=
    (hD.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcomp : HasCompactSupport K :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) rK) fun x hx => by
      by_contra hne
      exact hx (by simpa [Metric.mem_closedBall] using hK.support x hne)
  have hs : HasCompactSupport D₂ := (hcomp.fderiv_apply ℝ v).fderiv_apply ℝ v
  obtain ⟨C, hc⟩ := hs.isCompact.exists_bound_of_continuousOn hD₂.continuous.continuousOn
  obtain ⟨P, hp⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hD₂ (by simp)
  let M := max (max 1 C) (P : ℝ)
  have hm : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨M, fun x => ?_⟩
  have he : deriv (deriv (fun t : ℝ => K (x + t • v))) =
      fun t => D₂ (x + t • v) := by
    rw [line_deriv v x hK.smooth]
    exact line_deriv v x hD
  refine ⟨hm, (hK.smooth.of_le (by simp)).comp (g := K)
      (f := fun t : ℝ => x + t • v) (by fun_prop), fun _ => hK.nonneg _, ?_, ?_⟩
  · rw [he]
    intro t
    rw [← Real.norm_eq_abs]
    by_cases hx : D₂ (x + t • v) = 0
    · simp only [hx, norm_zero]; linarith
    exact (hc _ (subset_tsupport D₂ hx)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · rw [he]
    intro t u
    have h := hp.dist_le_mul (x + t • v) (x + u • v)
    rw [Real.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul (le_max_right _ _) (mul_le_of_le_one_right (abs_nonneg _) hv)
      (by positivity) (by linarith))

variable {f : ℝ → ℝ} {M t : ℝ}

theorem Line.diff (hf : Line f M) : Differentiable ℝ f :=
  hf.smooth.differentiable (by norm_num)

theorem Line.diff' (hf : Line f M) : Differentiable ℝ (deriv f) := by
  have h : ContDiff ℝ (1+1) f := by rw [one_add_one_eq_two]; exact hf.smooth
  exact (contDiff_succ_iff_deriv.mp h).2.2.differentiable one_ne_zero

noncomputable def second (f : ℝ → ℝ) (t x : ℝ) : ℝ := f (x+t) + f (x-t) - 2 * f x

theorem Line.second_eq (hf : Line f M) (ht : 0 < t) (x : ℝ) :
    ∃ z, |z-x| ≤ t ∧ second f t x = t ^ 2 * deriv (deriv f) z := by
  let g := fun u => f (u+t) - f u
  have hg (u) : HasDerivAt g (deriv f (u+t) - deriv f u) u := by
    exact ((hf.diff (u+t)).hasDerivAt.comp_of_eq u ((hasDerivAt_id' u).add_const t)
      rfl |>.sub (hf.diff u).hasDerivAt) |>.congr_deriv (by simp)
  obtain ⟨u, hu, h⟩ := exists_hasDerivAt_eq_slope g _ (show x-t < x by linarith)
    (continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt).continuousOn (fun u _ => hg u)
  obtain ⟨z, hz, h'⟩ := exists_deriv_eq_slope (deriv f) (show u < u+t by linarith)
    hf.diff'.continuous.continuousOn hf.diff'.differentiableOn
  rw [show x-(x-t) = t by ring, eq_div_iff ht.ne'] at h
  rw [show u+t-u = t by ring, eq_div_iff ht.ne'] at h'
  simp only [g, sub_add_cancel] at h
  refine ⟨z, abs_le.mpr ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩, ?_⟩
  unfold second
  linear_combination -h - t * h'

theorem Line.near (hf : Line f M) (ht : 0 < t) (x : ℝ) :
    |second f t x - t ^ 2 * deriv (deriv f) 0| ≤ t ^ 2 * (M * (t + |x|)) := by
  obtain ⟨z, hz, h⟩ := hf.second_eq ht x
  rw [h, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hM : 0 ≤ M := zero_le_one.trans hf.one
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (hf.lip z 0).trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le z x 0).trans (add_le_add hz (by simp))) hM)

theorem Line.bound_second (hf : Line f M) (ht : 0 < t) :
    |second f t 0| ≤ t ^ 2 * M := by
  obtain ⟨z, _, h⟩ := hf.second_eq ht 0
  rw [h, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf.bound _) (sq_nonneg _)

theorem Line.small (hf : Line f M) {b : ℝ} (ht : 0 < t) (htb : t ≤ b) (hl : f 0 ≤ b ^ 2) :
    |f t - f 0| ≤ 3 * M * b * t ∧ |f 0 - f (-t)| ≤ 3 * M * b * t := by
  have hM := hf.one
  have hb := ht.trans_le htb
  have hd : |deriv f 0| ≤ 2 * M * b := by
    have h := lemma_3_1_glaeser_proof f hf.smooth hf.nn M (by linarith) hf.bound 0
    have hm : 2 * M ≤ (2 * M) ^ 2 := by nlinarith
    have hs := h.trans ((mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2*M)).trans
      (mul_le_mul_of_nonneg_right hm (sq_nonneg b)))
    rw [← mul_pow] at hs
    exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  have step (x y : ℝ) (hx : -t ≤ x) (hy : y ≤ t) (he : y-x = t) :
      |f y - f x| ≤ 3*M*b*t := by
    obtain ⟨z, hz, h⟩ := exists_deriv_eq_slope f (show x < y by linarith)
      hf.diff.continuous.continuousOn hf.diff.differentiableOn
    rw [he, eq_div_iff ht.ne'] at h
    rw [← h, abs_mul, abs_of_pos ht]
    apply mul_le_mul_of_nonneg_right _ ht.le
    have h' : |deriv f z - deriv f 0| ≤ M * b := by
      rcases le_total 0 z with hz0 | hz0
      · exact (abs_le.mpr (Analysis_lip_bounds _ hf.diff' _ hf.bound hz0)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hz.2]) (by linarith))
      rw [abs_sub_comm]
      exact (abs_le.mpr (Analysis_lip_bounds _ hf.diff' _ hf.bound hz0)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hz.1]) (by linarith))
    linarith [abs_sub_abs_le_abs_sub (deriv f z) (deriv f 0)]
  exact ⟨step 0 t (by linarith) le_rfl (by ring), step (-t) 0 le_rfl ht.le (by ring)⟩

end KacSpinGlass.Spatial
