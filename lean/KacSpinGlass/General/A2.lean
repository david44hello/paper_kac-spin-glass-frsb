-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.A3

/-!
# Proposition C.2, Step 2: symmetry and the shift

`integral_sinh_eq`: `E[D(B) u(t, B_t) sinh(θ B_K)] = exp(θ²K/2) E[D(W) u(t, W_t)]` with
`W_s = θ s + B_s`. Symmetry of the law, `φ` even and `u` odd turn `sinh` into `exp`; then the
Cameron-Martin shift. The file also gives the integrability and the continuity in `t`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {K C : ℝ} {φ u : Icc (0 : ℝ) K → ℝ → ℝ} {ρ : Measure (Icc (0 : ℝ) K)}
  {μ : Measure (PathC K)}

/-- Two-sided bound for a density along a shifted path. -/
theorem dens_bounds [IsProbabilityMeasure ρ] {ψ ψ' : Icc (0 : ℝ) K → ℝ → ℝ} {b : ℝ}
    (e t : Icc (0 : ℝ) K) (w v : PathC K)
    (h1 : |ψ e (w e + v e) - ψ' e (v e)| ≤ |w e|)
    (h2 : ∀ s, |ψ s (w s + v s) - ψ' s (v s)| ≤ |w s| + b)
    (i1 : Integrable (fun s => ψ s (w s + v s)) ρ) (i2 : Integrable (fun s => ψ' s (v s)) ρ) :
    dens ρ e ψ' v * Real.exp (-(pathN ρ e t w + b)) ≤ dens ρ e ψ (w + v) ∧
      dens ρ e ψ (w + v) ≤ dens ρ e ψ' v * Real.exp (pathN ρ e t w + b) := by
  have h := abs_le.1 (abs_log_dens_sub_le e t w v h1 h2 i1 i2)
  unfold dens
  rw [← Real.exp_add, ← Real.exp_add]
  simp only [ContinuousMap.add_apply]
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith [h.1, h.2]

theorem dens_phi_le [IsProbabilityMeasure ρ] (h : TailPotential K C φ u) (e t : Icc (0 : ℝ) K)
    (w v : PathC K) : dens ρ e φ (w + v) ≤ dens ρ e φ v * Real.exp (pathN ρ e t w) := by
  have h1 := (dens_bounds (ρ := ρ) (ψ := φ) (ψ' := φ) (b := 0) e t w v
    ((h.lipschitz e _ _).trans (le_of_eq (by congr 1; ring)))
    (fun s => (h.lipschitz s _ _).trans (le_of_eq (by rw [add_zero]; congr 1; ring)))
    (integrable_cont (h.cont_along (by fun_prop)))
    (integrable_cont (h.cont_along (by fun_prop)))).2
  rwa [add_zero] at h1

theorem dens_pos (e : Icc (0 : ℝ) K) (ψ : Icc (0 : ℝ) K → ℝ → ℝ) (w : PathC K) :
    0 < dens ρ e ψ w := Real.exp_pos _

theorem abs_le_pathN (e t : Icc (0 : ℝ) K) (w : PathC K) :
    |w t| ≤ pathN ρ e t w ∧ |w e| ≤ pathN ρ e t w := by
  have h1 : 0 ≤ ∫ s, |w s| ∂ρ := integral_nonneg fun _ => abs_nonneg _
  have h2 := abs_nonneg (w t)
  have h3 := abs_nonneg (w e)
  unfold pathN
  constructor <;> linarith

/-- The density along a shifted path is integrable, also with an exponential weight at `e`. -/
theorem integrable_dens_mul_exp [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ)
    (h : TailPotential K C φ u) (e : Icc (0 : ℝ) K) (v : PathC K) (c : ℝ) :
    Integrable (fun w => dens ρ e φ (w + v) * Real.exp (c * w e)) μ := by
  have hm : Measurable fun w : PathC K => dens ρ e φ (w + v) * Real.exp (c * w e) :=
    ((measurable_dens h.cont_phi.measurable).comp (by fun_prop)).mul
      (Continuous.measurable (by fun_prop))
  refine ((exp_pathN_moment (ρ := ρ) hμ (c := 1 + |c|) (by positivity) e e).1.const_mul
    (dens ρ e φ v)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (dens_pos _ _ _) (Real.exp_pos _))]
  have h1 := dens_phi_le (ρ := ρ) h e e w v
  have h2 : Real.exp (c * w e) ≤ Real.exp (|c| * pathN ρ e e w) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_pathN e e w).2 (abs_nonneg _)
  calc _ ≤ dens ρ e φ v * Real.exp (pathN ρ e e w) * Real.exp (|c| * pathN ρ e e w) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (dens_pos _ _ _).le (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem integrable_dens [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ)
    (h : TailPotential K C φ u) (e : Icc (0 : ℝ) K) (v : PathC K) :
    Integrable (fun w => dens ρ e φ (w + v)) μ := by
  simpa using integrable_dens_mul_exp (ρ := ρ) hμ h e v 0

/-- `t ↦ ∫ G(w) f(t, w_t + v_t) μ(dw)` is continuous on `[0, K]`. -/
theorem continuous_integral_mul {f : Icc (0 : ℝ) K → ℝ → ℝ} {M : ℝ}
    (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2) (hM : ∀ s x, |f s x| ≤ M)
    {G : PathC K → ℝ} (hG : Integrable G μ) (v : PathC K) :
    Continuous fun t => ∫ w, G w * f t (w t + v t) ∂μ := by
  refine continuous_of_dominated (bound := fun w => ‖G w‖ * M) (fun t => ?_)
    (fun t => Eventually.of_forall fun w => ?_) (hG.norm.mul_const M)
    (Eventually.of_forall fun w => ?_)
  · refine hG.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
    exact hf.comp (continuous_const.prodMk (by fun_prop))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM t _) (norm_nonneg _)
  · exact continuous_const.mul (hf.comp (continuous_id.prodMk (by fun_prop)))

/-- **Step 2.** -/
theorem integral_sinh_eq [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ)
    (h : TailPotential K C φ u) {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (t : Icc (0 : ℝ) K)
    (θ : ℝ) :
    ∫ w, dens ρ e φ w * u t (w t) * Real.sinh (θ * w e) ∂μ
      = Real.exp (θ ^ 2 * K / 2) * ∫ w, dens ρ e φ (w + linPath K θ) * u t (w t + θ * t) ∂μ := by
  set F : PathC K → ℝ := fun w => dens ρ e φ w * u t (w t) with hF
  have hut : Measurable (u t) := (h.cont_u.comp (continuous_const.prodMk continuous_id)).measurable
  have hFm : Measurable F := (measurable_dens h.cont_phi.measurable).mul
    (hut.comp (Continuous.measurable (by fun_prop)))
  have hFint : ∀ c : ℝ, Integrable (fun w => F w * Real.exp (c * w e)) μ := by
    intro c
    refine (integrable_dens_mul_exp (ρ := ρ) hμ h e 0 c).mono' (hFm.mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [add_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, hF, abs_mul,
      abs_of_pos (dens_pos _ _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_of_le_one_right (dens_pos _ _ _).le (h.abs_u_le _ _)
  have hneg : ∫ w, F w * Real.exp (-θ * w e) ∂μ = -∫ w, F w * Real.exp (θ * w e) ∂μ := by
    have hm : Measurable fun w : PathC K => F w * Real.exp (-θ * w e) :=
      hFm.mul (Continuous.measurable (by fun_prop))
    conv_lhs => rw [← hμ.neg_inv]
    rw [integral_map (Continuous.aemeasurable (by fun_prop)) hm.aestronglyMeasurable,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have h1 : dens ρ e φ (-w) = dens ρ e φ w := by
      unfold dens
      simp only [ContinuousMap.neg_apply, h.even]
    simp only [hF, h1, ContinuousMap.neg_apply, h.odd]
    ring_nf
  have hsinh : ∫ w, F w * Real.sinh (θ * w e) ∂μ = ∫ w, F w * Real.exp (θ * w e) ∂μ := by
    have h1 : ∀ w : PathC K, F w * Real.sinh (θ * w e)
        = 1 / 2 * (F w * Real.exp (θ * w e) - F w * Real.exp (-θ * w e)) := fun w => by
      rw [Real.sinh_eq, neg_mul]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_sub (hFint θ) (hFint (-θ)), hneg]
    ring
  have hpath : ∀ w : PathC K, w + θ • minPath K (e : ℝ).toNNReal = w + linPath K θ := by
    intro w
    ext s
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, minPath, linPath,
      ContinuousMap.coe_mk, Real.coe_toNNReal _ e.2.1, smul_eq_mul]
    rw [he, min_eq_right s.2.2]
  have hsh := hμ.shift e θ F hFm
  rw [hsinh, ← integral_const_mul]
  calc ∫ w, F w * Real.exp (θ * w e) ∂μ
      = ∫ w, Real.exp (θ ^ 2 * K / 2) * (Real.exp (θ * w e - θ ^ 2 * e / 2) * F w) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [← mul_assoc, ← Real.exp_add, he, mul_comm]
        ring_nf
    _ = _ := by
        rw [integral_const_mul, hsh, integral_const_mul]
        simp_rw [hpath]
        rfl

end KacSpinGlass.General
