-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B2
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of path functionals in a fixed direction

`wW s e v = exp (φ(e, v_e) - ∫_s φ(q, v_q) ρ(dq))` for a path `v`. `hasDerivAt_integral_wW` is the
derivative of `c ↦ ∫ wW(p(w) + c m) f((p(w) + c m)_e) μ(dw)`. It serves (6.10) with
`m = min(r, ·)`, and Lemma 6.3 with `m = 1`, where `c` is the starting point of the path.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-- `f` is `C¹` and `f`, `f'` grow at most exponentially: the condition (6.13). -/
structure TestFun (f f' : ℝ → ℝ) : Prop where
  deriv : ∀ x, HasDerivAt f (f' x) x
  cont : Continuous f'
  bound : ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ x, |f x| ≤ M * Real.exp (c * |x|) ∧
    |f' x| ≤ M * Real.exp (c * |x|)

theorem TestFun.cont_self {f f' : ℝ → ℝ} (hf : TestFun f f') : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (hf.deriv x).continuousAt

theorem TestFun.one : TestFun (fun _ => 1) fun _ => 0 :=
  ⟨fun x => hasDerivAt_const x 1, continuous_const, 1, 0, zero_le_one, le_rfl, fun x => by simp⟩

theorem TestFun.sinh (θ : ℝ) :
    TestFun (fun x => Real.sinh (θ * x)) fun x => θ * Real.cosh (θ * x) := by
  refine ⟨fun x => ?_, by fun_prop, 1 + |θ|, |θ|, by positivity, abs_nonneg _, fun x => ?_⟩
  · have h := ((hasDerivAt_id x).const_mul θ).sinh
    simp only [id, mul_one] at h
    rwa [mul_comm] at h
  · have h1 : Real.cosh (θ * x) ≤ Real.exp (|θ| * |x|) := by
      rw [← abs_mul, ← Real.cosh_abs, Real.cosh_eq]
      have h2 : Real.exp (-|θ * x|) ≤ Real.exp |θ * x| :=
        Real.exp_le_exp.2 (by linarith [abs_nonneg (θ * x)])
      linarith
    have h3 := Real.cosh_pos (θ * x)
    have h4 : |Real.sinh (θ * x)| ≤ Real.cosh (θ * x) := by
      rw [abs_le]
      constructor <;> linarith [Real.cosh_add_sinh (θ * x), Real.cosh_sub_sinh (θ * x),
        Real.exp_pos (θ * x), Real.exp_pos (-(θ * x))]
    have h5 := Real.exp_pos (|θ| * |x|)
    constructor
    · nlinarith [abs_nonneg θ]
    · rw [abs_mul, abs_of_pos h3]
      nlinarith [abs_nonneg θ, mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)]

/-- `exp (φ(e, v_e) - ∫_s φ(q, v_q) ρ(dq))`. -/
noncomputable def wW (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (s : Set (Icc (0 : ℝ) K))
    (e : Icc (0 : ℝ) K) (v : PathC K) : ℝ :=
  Real.exp (φ e (v e) - ∫ q in s, φ q (v q) ∂rhoT K ρ)

/-- The logarithmic derivative of `wW` in the direction `m`:
`u(e, v_e) m_e - ∫_s u(q, v_q) m_q ρ(dq)`. -/
noncomputable def dirU (K : ℝ) (ρ : Measure ℝ) (u : ℝ → ℝ → ℝ) (s : Set (Icc (0 : ℝ) K))
    (e : Icc (0 : ℝ) K) (m v : PathC K) : ℝ :=
  u e (v e) * m e - ∫ q in s, u q (v q) * m q ∂rhoT K ρ

/-- Fubini for a path integral with a bounded integrand. -/
theorem integral_mul_setIntegral {ρ' : Measure (Icc (0 : ℝ) K)} [IsFiniteMeasure ρ'] [SFinite μ]
    {G : PathC K → ℝ} (hG : Integrable G μ) {H : PathC K → Icc (0 : ℝ) K → ℝ}
    (hH : Measurable fun p : PathC K × Icc (0 : ℝ) K => H p.1 p.2) {N : ℝ} (hN : ∀ w q, |H w q| ≤ N)
    (s : Set (Icc (0 : ℝ) K)) :
    ∫ w, G w * ∫ q in s, H w q ∂ρ' ∂μ = ∫ q in s, ∫ w, G w * H w q ∂μ ∂ρ' := by
  have hi : Integrable (fun p : PathC K × Icc (0 : ℝ) K => G p.1 * H p.1 p.2)
      (μ.prod (ρ'.restrict s)) := by
    have h1 : Integrable (fun p : PathC K × Icc (0 : ℝ) K => |N| * (G p.1 * 1))
        (μ.prod (ρ'.restrict s)) := (hG.mul_prod (integrable_const 1)).const_mul |N|
    refine h1.mono (hG.aestronglyMeasurable.comp_fst.mul hH.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, mul_one, Real.norm_eq_abs |N|, abs_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (hN _ _).trans (le_abs_self N)
  simp_rw [← integral_const_mul]
  exact integral_integral_swap (f := fun w q => G w * H w q) hi

section

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hK hsupp sol

theorem wW_facts (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) :
    Measurable (wW K ρ φ s e) ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ v, |wW K ρ φ s e v| ≤ Real.exp (A + 2 * ‖v‖) :=
        by
  have hρ' := isProbabilityMeasure_comap hsupp
  have cφ := sol.tailPotential.cont_phi
  obtain ⟨Cφ, hCφ0, hCφ⟩ := sol.exists_phi_bound hK.le
  constructor
  · have h1 : Measurable fun v : PathC K => φ e (v e) :=
      cφ.measurable.comp (measurable_const.prodMk (Continuous.measurable (by fun_prop)))
    exact (h1.sub (measurable_pathInt (ρ := (rhoT K ρ).restrict s) (ψ := fun q x => φ q x)
      cφ.measurable)).exp
  · refine ⟨2 * Cφ, by positivity, fun v => ?_⟩
    have h0 : ∀ q : Icc (0 : ℝ) K, |φ q (v q)| ≤ Cφ + ‖v‖ := fun q => by
      have h1 := v.norm_coe_le_norm q
      rw [Real.norm_eq_abs] at h1
      exact (hCφ q q.2 _).trans (by linarith)
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := s)
      (measure_lt_top _ _) (f := fun q : Icc (0 : ℝ) K => φ q (v q)) (C := Cφ + ‖v‖) fun q _ => h0 q
    rw [Real.norm_eq_abs] at h1
    have h2 := h1.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
    unfold wW
    rw [Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 h2).1, (abs_le.1 (h0 e)).2]

omit hK in
theorem dirU_facts (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) (m : PathC K) :
    Measurable (dirU K ρ u s e m) ∧ ∀ v, |dirU K ρ u s e m v| ≤ 2 * ‖m‖ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have cu := sol.tailPotential.cont_u
  constructor
  · have h1 : Measurable fun v : PathC K => u e (v e) :=
      cu.measurable.comp (measurable_const.prodMk (Continuous.measurable (by fun_prop)))
    have h2 : Measurable fun p : Icc (0 : ℝ) K × ℝ => u p.1 p.2 * m p.1 :=
      cu.measurable.mul (Continuous.measurable (by fun_prop))
    exact (h1.mul_const _).sub (measurable_pathInt (ρ := (rhoT K ρ).restrict s)
      (ψ := fun q x => u q x * m q) h2)
  · intro v
    have h0 : ∀ q : Icc (0 : ℝ) K, |u q (v q) * m q| ≤ ‖m‖ := fun q => by
      have h1 := m.norm_coe_le_norm q
      rw [Real.norm_eq_abs] at h1
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sol.abs_u_lt q q.2 _).le).trans h1
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := s)
      (measure_lt_top _ _) (f := fun q : Icc (0 : ℝ) K => u q (v q) * m q) (C := ‖m‖) fun q _ => h0
          q
    rw [Real.norm_eq_abs] at h1
    have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one)
    unfold dirU
    linarith [abs_sub (u e (v e) * m e) (∫ q in s, u q (v q) * m q ∂rhoT K ρ), h0 e]

omit hK in
/-- The derivative along `c ↦ p + c m` for a fixed path. -/
theorem hasDerivAt_wW (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) (p m : PathC K) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (c : ℝ) :
    HasDerivAt (fun c : ℝ => wW K ρ φ s e (p + c • m) * f ((p + c • m) e))
      (wW K ρ φ s e (p + c • m) * (f' ((p + c • m) e) * m e
        + f ((p + c • m) e) * dirU K ρ u s e m (p + c • m))) c := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have cφ := sol.tailPotential.cont_phi
  have cu := sol.tailPotential.cont_u
  have hline : ∀ (q : Icc (0 : ℝ) K) (c : ℝ), HasDerivAt (fun c : ℝ => (p + c • m) q) (m q) c := by
    intro q c
    have h := ((hasDerivAt_id c).mul_const (m q)).const_add (p q)
    simpa using h
  have hφ : ∀ (q : Icc (0 : ℝ) K) (c : ℝ), HasDerivAt (fun c : ℝ => φ q ((p + c • m) q))
      (u q ((p + c • m) q) * m q) c := fun q c =>
    (sol.deriv_phi q q.2 _).comp c (hline q c)
  have hv : ∀ v : PathC K, Continuous fun q : Icc (0 : ℝ) K => φ q (v q) := fun v =>
    cφ.comp (continuous_id.prodMk v.continuous)
  have hvu : ∀ v : PathC K, Continuous fun q : Icc (0 : ℝ) K => u q (v q) * m q := fun v =>
    (cu.comp (continuous_id.prodMk v.continuous)).mul m.continuous
  have hint : HasDerivAt (fun c : ℝ => ∫ q in s, φ q ((p + c • m) q) ∂rhoT K ρ)
      (∫ q in s, u q ((p + c • m) q) * m q ∂rhoT K ρ) c := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (rhoT K ρ).restrict s)
      (F := fun (c : ℝ) (q : Icc (0 : ℝ) K) => φ q ((p + c • m) q))
      (F' := fun (c : ℝ) (q : Icc (0 : ℝ) K) => u q ((p + c • m) q) * m q)
      (bound := fun _ => ‖m‖) univ_mem
      (Eventually.of_forall fun c => (hv _).aestronglyMeasurable)
      (integrable_cont (hv _)).integrableOn (hvu _).aestronglyMeasurable
      (Eventually.of_forall fun q c _ => ?_) (integrable_const _)
      (Eventually.of_forall fun q c _ => hφ q c)).2
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sol.abs_u_lt q q.2 _).le).trans
      (m.norm_coe_le_norm q)
  have h1 := ((hφ e c).sub hint).exp
  have h2 : HasDerivAt (fun c : ℝ => f ((p + c • m) e)) (f' ((p + c • m) e) * m e) c :=
    (hf.deriv _).comp c (hline e c)
  refine (h1.mul h2).congr_deriv ?_
  simp only [wW, dirU, Pi.sub_apply]
  ring

/-- `v ↦ wW(v) (f'(v_e) m_e + f(v_e) dirU(v))` and `v ↦ wW(v) f(v_e)` have exponential growth,
uniformly along a bounded piece of the line. -/
theorem wW_growth (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) (m : PathC K) {f f' : ℝ → ℝ}
    (hf : TestFun f f') : ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ v,
      |wW K ρ φ s e v * f (v e)| ≤ M * Real.exp (c * ‖v‖) ∧
      |wW K ρ φ s e v * (f' (v e) * m e + f (v e) * dirU K ρ u s e m v)|
        ≤ M * Real.exp (c * ‖v‖) := by
  obtain ⟨-, A, hA0, hA⟩ := wW_facts hK hsupp sol s e
  obtain ⟨-, hU⟩ := dirU_facts hsupp sol s e m
  obtain ⟨M, c, hM, hc, hb⟩ := hf.bound
  refine ⟨Real.exp A * (M * (1 + 3 * ‖m‖)), 2 + c, by positivity, by positivity, fun v => ?_⟩
  have hve := v.norm_coe_le_norm e
  have hme := m.norm_coe_le_norm e
  rw [Real.norm_eq_abs] at hve hme
  have h1 : Real.exp (c * |v e|) ≤ Real.exp (c * ‖v‖) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hve hc)
  have hf1 := (hb (v e)).1.trans (mul_le_mul_of_nonneg_left h1 hM)
  have hf2 := (hb (v e)).2.trans (mul_le_mul_of_nonneg_left h1 hM)
  have hE : Real.exp A * (M * (1 + 3 * ‖m‖)) * Real.exp ((2 + c) * ‖v‖)
      = Real.exp (A + 2 * ‖v‖) * (M * Real.exp (c * ‖v‖) * (1 + 3 * ‖m‖)) := by
    rw [add_mul, Real.exp_add, Real.exp_add]; ring
  have hP : 0 ≤ M * Real.exp (c * ‖v‖) := by positivity
  have hm0 := norm_nonneg m
  rw [hE, abs_mul, abs_mul]
  constructor
  · refine mul_le_mul (hA v) (hf1.trans ?_) (abs_nonneg _) (Real.exp_pos _).le
    nlinarith
  · refine mul_le_mul (hA v) ?_ (abs_nonneg _) (Real.exp_pos _).le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul hf2 hme (abs_nonneg _) hP
    have h3 := mul_le_mul hf1 (hU v) (abs_nonneg _) hP
    nlinarith

variable (hμ : PathLaw K μ)
include hμ

/-- **The derivative of the integral along `p(w) + c m`.** -/
theorem hasDerivAt_integral_wW (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) (m : PathC K)
    {p : PathC K → PathC K} (hp : Measurable p) (hpb : ∀ w, ‖p w‖ ≤ 2 * ‖w‖) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (c : ℝ) :
    HasDerivAt (fun c : ℝ => ∫ w, wW K ρ φ s e (p w + c • m) * f ((p w + c • m) e) ∂μ)
      (∫ w, wW K ρ φ s e (p w + c • m) * (f' ((p w + c • m) e) * m e
        + f ((p w + c • m) e) * dirU K ρ u s e m (p w + c • m)) ∂μ) c := by
  obtain ⟨hWm, -⟩ := wW_facts hK hsupp sol s e
  obtain ⟨hUm, -⟩ := dirU_facts hsupp sol s e m
  obtain ⟨M, k, hM, hk, hb⟩ := wW_growth hK hsupp sol s e m hf
  have hsh : ∀ c : ℝ, Measurable fun w => p w + c • m := fun c => hp.add_const _
  have hev : Measurable fun v : PathC K => v e := Continuous.measurable (by fun_prop)
  have hG1 : Measurable fun v : PathC K => wW K ρ φ s e v * f (v e) :=
    hWm.mul (hf.cont_self.measurable.comp hev)
  have hG2 : Measurable fun v : PathC K => wW K ρ φ s e v * (f' (v e) * m e
      + f (v e) * dirU K ρ u s e m v) :=
    hWm.mul (((hf.cont.measurable.comp hev).mul_const _).add
      ((hf.cont_self.measurable.comp hev).mul hUm))
  set B := M * Real.exp (k * ((|c| + 1) * ‖m‖)) with hB
  have hbd : ∀ c' ∈ Metric.ball c 1, ∀ w, M * Real.exp (k * ‖p w + c' • m‖)
      ≤ B * Real.exp (2 * k * ‖w‖) := by
    intro c' hc' w
    rw [Metric.mem_ball, Real.dist_eq] at hc'
    have h1 : |c'| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub c' c]
    have h2 : ‖p w + c' • m‖ ≤ 2 * ‖w‖ + (|c| + 1) * ‖m‖ := by
      refine (norm_add_le _ _).trans (add_le_add (hpb w) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [hB, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
    nlinarith [mul_le_mul_of_nonneg_left h2 hk]
  have hc0 : c ∈ Metric.ball c 1 := Metric.mem_ball_self one_pos
  have hBi : Integrable (fun w : PathC K => B * Real.exp (2 * k * ‖w‖)) μ :=
    (hμ.exp_norm _).const_mul B
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (c : ℝ) w => wW K ρ φ s e (p w + c • m) * f ((p w + c • m) e))
    (F' := fun (c : ℝ) w => wW K ρ φ s e (p w + c • m) * (f' ((p w + c • m) e) * m e
        + f ((p w + c • m) e) * dirU K ρ u s e m (p w + c • m)))
    (bound := fun w => B * Real.exp (2 * k * ‖w‖)) (Metric.ball_mem_nhds c one_pos)
    (Eventually.of_forall fun c => (hG1.comp (hsh c)).aestronglyMeasurable)
    (hBi.mono' (hG1.comp (hsh c)).aestronglyMeasurable (Eventually.of_forall fun w =>
      (hb _).1.trans (hbd c hc0 w)))
    (hG2.comp (hsh c)).aestronglyMeasurable
    (Eventually.of_forall fun w c' hc' => (hb _).2.trans (hbd c' hc' w)) hBi
    (Eventually.of_forall fun w c' _ => hasDerivAt_wW hsupp sol s e (p w) m hf c')).2

end

end KacSpinGlass.General
