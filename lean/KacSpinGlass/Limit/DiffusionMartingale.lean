-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DiffusionExponent

/-!
# The Parisi diffusion: the exponential martingale of its density

Let `w` be a Brownian path on `[0, K]`, `y = ξ + w` with a start `ξ` that depends on the path up to
the time `s`, and let `Γ` be a function of the path up to `s`. Then for `s ≤ s'` and every `c`

  `E[exp (tiltE c s s' y) Γ] = E[exp (a(s) φ(s, y_s)) Γ]`    (`integral_exp_tiltE`).

This says that under the density of the diffusion the process `y_q - ∫_s^q a(p) u(p, y_p) dp` has
the exponential moments of a Brownian motion.

**The proof on paper.** Put `M(q) = E[exp (tiltE c s q y) Γ]`. For one step `q ≤ q'`, `h = q' - q`,
* `exp (tiltE c s q' y)` may be replaced by `exp (midE c s q q' y)`: this costs at most
  `((a(q') + q') - (a(q) + q)) * E[stepOsc c h y · Z]` with an integrable `Z`;
* in `E[exp (midE c s q q' y) Γ]` the increment `w_{q'} - w_q` is independent of the rest, and
  `gauss_step` gives `M(q)` up to `((a(q') + q') - (a(q) + q)) * h * const`.
Both errors are `(increment of a(q) + q) * o(1)`, so `eq_of_steps` gives `M(s') = M(s)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### The path `ξ + w` -/

/-- The path `q ↦ ξ(w) + w_q`. -/
def yOf (ξ : PathC K → ℝ) (w : PathC K) : PathC K := ContinuousMap.const _ (ξ w) + w

@[simp] theorem yOf_apply (ξ : PathC K → ℝ) (w : PathC K) (q : Icc (0 : ℝ) K) :
    yOf ξ w q = ξ w + w q := rfl

theorem measurable_yOf {ξ : PathC K → ℝ} (hξ : Measurable ξ) : Measurable (yOf ξ) := by
  have h : Continuous fun a : ℝ => (ContinuousMap.const (Icc (0 : ℝ) K) a : PathC K) :=
    ContinuousMap.continuous_const'
  exact (h.measurable.comp hξ).add measurable_id

theorem norm_yOf_le {ξ : PathC K → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ w, |ξ w| ≤ A + ‖w‖)
    (w : PathC K) : ‖yOf ξ w‖ ≤ A + 2 * ‖w‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
  rw [Real.norm_eq_abs, yOf_apply]
  exact (abs_add_le _ _).trans (by linarith [hA w, abs_path_le w q])

theorem stop_yOf {q : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : ∀ w, ξ (stop q w) = ξ w)
    (w : PathC K) : stop q (yOf ξ (stop q w)) = stop q (yOf ξ w) := by
  ext p
  simp only [stop_apply, yOf_apply, hξ, min_eq_left (min_le_right p q)]

/-- A functional of exponential growth stays so along `ξ + w`. -/
theorem expGrowth_comp_yOf {t : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : StartAt t ξ)
    {F : PathC K → ℝ} (hF : ExpGrowth F) : ExpGrowth fun w => F (yOf ξ w) := by
  obtain ⟨A, hA0, hA⟩ := hξ.bound
  obtain ⟨hm, M, c, hM, hc, hb⟩ := hF
  refine ⟨hm.comp (measurable_yOf hξ.meas), M * Real.exp (c * A), c * 2, by positivity,
    by positivity, fun w => (hb _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
  nlinarith [mul_le_mul_of_nonneg_left (norm_yOf_le hA0 hA w) hc]

/-- A functional of linear growth has exponential growth. -/
theorem expGrowth_of_linear {F : PathC K → ℝ} (hF : Measurable F) {A c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, |F w| ≤ A + c * ‖w‖) : ExpGrowth F := by
  have h1 : ExpGrowth fun w : PathC K => Real.exp (A + c * ‖w‖) :=
    ExpGrowth.exp_of_le (Continuous.measurable (by fun_prop)) hc fun _ => le_rfl
  refine h1.of_abs_le hF fun w => ?_
  rw [Real.abs_exp]
  linarith [h w, Real.add_one_le_exp (A + c * ‖w‖)]

theorem expGrowth_exp_norm (A : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ExpGrowth fun w : PathC K => Real.exp (A + c * ‖w‖) :=
  ExpGrowth.exp_of_le (Continuous.measurable (by fun_prop)) hc fun _ => le_rfl

theorem abs_exp_sub_exp_le {T M N : ℝ} (hT : |T| ≤ N) (hM : |M| ≤ N) :
    |Real.exp T - Real.exp M| ≤ |T - M| * Real.exp (3 * N) := by
  have h1 : Real.exp T - Real.exp M = Real.exp M * (Real.exp (T - M) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (3 * N) = Real.exp N * Real.exp (2 * N) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : |T - M| ≤ 2 * N := (abs_sub _ _).trans (by linarith)
  rw [h1, abs_mul, Real.abs_exp, h2]
  calc _ ≤ Real.exp N * (|T - M| * Real.exp (2 * N)) := by
        refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self M).trans hM))
          ((abs_exp_sub_one_le_mul _).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (abs_nonneg _)
    _ = _ := by ring

/-! ### The oscillation term -/

section Osc

variable [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
include sol

omit [IsProbabilityMeasure ρ] in
theorem stepOsc_nonneg (c h : ℝ) (y : PathC K) : 0 ≤ stepOsc sol c h y :=
  add_nonneg (osc_nonneg _ _) (mul_nonneg (abs_nonneg _)
    (add_nonneg (abs_nonneg _) (osc_nonneg _ _)))

omit [IsProbabilityMeasure ρ] in
theorem measurable_stepOsc (c h : ℝ) : Measurable (stepOsc sol c h) :=
  ((measurable_osc h).comp (continuous_phiPath sol).measurable).add
    ((((measurable_osc h).comp (continuous_uPath sol).measurable).const_add _).const_mul _)

omit [IsProbabilityMeasure ρ] in
theorem stepOsc_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c h : ℝ)
    (y : PathC K) : stepOsc sol c h y ≤ (2 * C + |c| * (|h| + 2)) + 2 * ‖y‖ := by
  have h1 := (osc_le h (phiPath sol y)).trans
    (mul_le_mul_of_nonneg_left (norm_phiPath_le sol hC0 hC y) zero_le_two)
  have h2 : osc h (uPath sol y) ≤ 2 := by
    refine (osc_le h _).trans ?_
    have h3 : ‖uPath sol y‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).2 fun q => abs_uPath_le sol y q
    linarith
  have h4 : |c| * (|h| + osc h (uPath sol y)) ≤ |c| * (|h| + 2) := by gcongr
  unfold stepOsc
  linarith

omit [IsProbabilityMeasure ρ] in
theorem tendsto_stepOsc (c : ℝ) (y : PathC K) :
    Tendsto (fun h => stepOsc sol c h y) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun h : ℝ => |h|) (𝓝 0) (𝓝 0) := by
    simpa using continuous_abs.tendsto (0 : ℝ)
  simpa [stepOsc] using (tendsto_osc (phiPath sol y)).add
    ((h1.add (tendsto_osc (uPath sol y))).const_mul |c|)

omit [IsProbabilityMeasure ρ] in
/-- `E[stepOsc c h (ξ + w) Z] → 0` for `h → 0`. -/
theorem tendsto_integral_stepOsc (hK : 0 ≤ K) (hμ : PathLaw K μ) (c : ℝ) {t : Icc (0 : ℝ) K}
    {ξ Z : PathC K → ℝ} (hξ : StartAt t ξ) (hZ : ExpGrowth Z) :
    Tendsto (fun h => ∫ w, stepOsc sol c h (yOf ξ w) * Z w ∂μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK
  have hG : ExpGrowth fun y : PathC K => (2 * C + |c| * (1 + 2)) + 2 * ‖y‖ :=
    expGrowth_of_linear (Continuous.measurable (by fun_prop)) zero_le_two fun w =>
      (abs_of_nonneg (by positivity)).le
  have h1 : Tendsto (fun h => ∫ w, stepOsc sol c h (yOf ξ w) * Z w ∂μ) (𝓝 0)
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => ((2 * C + |c| * (1 + 2)) + 2 * ‖yOf ξ w‖) * |Z w|)
      (Eventually.of_forall fun h => (((measurable_stepOsc sol c h).comp
        (measurable_yOf hξ.meas)).mul hZ.1).aestronglyMeasurable) ?_
      (((expGrowth_comp_yOf hξ hG).mul hZ.abs).integrable hμ) (Eventually.of_forall fun w => ?_)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stepOsc_nonneg sol _ _ _)]
      refine mul_le_mul_of_nonneg_right ((stepOsc_le sol hC0 hC c h _).trans ?_) (abs_nonneg _)
      gcongr
    · simpa using (tendsto_stepOsc sol c (yOf ξ w)).mul_const (Z w)
  simpa using h1

end Osc

/-! ### One step -/

section Step

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hK hsupp sol

omit hK in
theorem measurable_tiltE (c : ℝ) (s q : Icc (0 : ℝ) K) : Measurable (tiltE ρ φ u c s q) := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have h1 : Measurable fun y : PathC K => phiPath sol y q :=
    ((by fun_prop : Continuous fun v : PathC K => v q).comp (continuous_phiPath sol)).measurable
  exact (h1.const_mul _).add (measurable_pastE sol inferInstance c s q)

omit hK in
theorem measurable_midE (c : ℝ) (s q q' : Icc (0 : ℝ) K) : Measurable (midE ρ φ u c s q q') := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have h1 : Measurable fun y : PathC K => phiPath sol y q' :=
    ((by fun_prop : Continuous fun v : PathC K => v q').comp (continuous_phiPath sol)).measurable
  have h2 : Measurable fun y : PathC K => uPath sol y q :=
    ((by fun_prop : Continuous fun v : PathC K => v q).comp (continuous_uPath sol)).measurable
  have h3 : Measurable fun y : PathC K => c * (y q' - y q) := Continuous.measurable (by fun_prop)
  exact ((measurable_pastE sol inferInstance c s q).add
    (((h1.const_mul _).add h3).sub_const _)).add ((h2.const_mul _).const_mul _).neg

theorem expGrowth_exp_tiltE (c : ℝ) {s q : Icc (0 : ℝ) K} (hs : s ≤ q) :
    ExpGrowth fun y => Real.exp (tiltE ρ φ u c s q y) := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  exact ExpGrowth.exp_of_le (measurable_tiltE hsupp sol c s q) (by positivity) fun y =>
    (le_abs_self _).trans (abs_tiltE_le sol hsupp hC0 hC c hs y)

theorem expGrowth_exp_midE (c : ℝ) {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q) (hq : q ≤ q') :
    ExpGrowth fun y => Real.exp (midE ρ φ u c s q q' y) := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  exact ExpGrowth.exp_of_le (measurable_midE hsupp sol c s q q') (by positivity) fun y =>
    (le_abs_self _).trans (abs_midE_le sol hsupp hC0 hC c hs hq y)

variable (hμ : PathLaw K μ)
include hμ

/-- **First part of the step:** the mass and the drift of the step may be frozen. -/
theorem step_freeze {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c : ℝ)
    {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q) (hq : q ≤ q') {ξ Γ : PathC K → ℝ} (hξ : StartAt s ξ)
    (hΓ : ExpGrowth Γ) :
    |∫ w, Real.exp (tiltE ρ φ u c s q' (yOf ξ w)) * Γ w ∂μ
        - ∫ w, Real.exp (midE ρ φ u c s q q' (yOf ξ w)) * Γ w ∂μ|
      ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * ∫ w, stepOsc sol c ((q' : ℝ) - q) (yOf ξ w)
          * (Real.exp (3 * (linC K C c + (2 + 4 * |c|) * ‖yOf ξ w‖)) * |Γ w|) ∂μ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hE1 := (expGrowth_comp_yOf hξ (expGrowth_exp_tiltE hK hsupp sol c (hs.trans hq))).mul hΓ
  have hE2 := (expGrowth_comp_yOf hξ (expGrowth_exp_midE hK hsupp sol c hs hq)).mul hΓ
  have hG1 : ExpGrowth (stepOsc sol c ((q' : ℝ) - q)) :=
    expGrowth_of_linear (measurable_stepOsc sol c _) zero_le_two fun y => by
      rw [abs_of_nonneg (stepOsc_nonneg sol _ _ _)]
      exact stepOsc_le sol hC0 hC c _ y
  have hG2 : ExpGrowth fun y : PathC K =>
      Real.exp (3 * (linC K C c + (2 + 4 * |c|) * ‖y‖)) :=
    ExpGrowth.exp_of_le (Continuous.measurable (by fun_prop)) (A := 3 * linC K C c)
      (c := 3 * (2 + 4 * |c|)) (by positivity) fun y => le_of_eq (by ring)
  rw [← integral_sub (hE1.integrable hμ) (hE2.integrable hμ), ← integral_const_mul]
  refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le
    ((((expGrowth_comp_yOf hξ hG1).mul
    ((expGrowth_comp_yOf hξ hG2).mul hΓ.abs)).integrable hμ).const_mul _)
    (Eventually.of_forall fun w => ?_))
  set y := yOf ξ w
  have h1 := abs_exp_sub_exp_le (abs_tiltE_le sol hsupp hC0 hC c (hs.trans hq) y)
    (abs_midE_le sol hsupp hC0 hC c hs hq y)
  have h2 := abs_tiltE_sub_midE_le sol inferInstance c hs hq y
  rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  calc _ ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * stepOsc sol c ((q' : ℝ) - q) y
        * Real.exp (3 * (linC K C c + (2 + 4 * |c|) * ‖y‖)) * |Γ w| := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by ring

/-- The frozen exponent after the increment of the step has been integrated out. -/
theorem integral_exp_midE (c : ℝ) {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q) (hq : q ≤ q')
    {ξ Γ : PathC K → ℝ} (hξ : StartAt s ξ) (hΓ : ExpGrowth Γ) (hΓs : ∀ w, Γ (stop s w) = Γ w) :
    let I : PathC K → ℝ := fun w => Real.exp (pastE ρ φ u c s q (yOf ξ w)) * Γ w
      * ((∫ g, Real.exp (distFun ρ q * φ q' (yOf ξ w q + √((q' : ℝ) - q) * g)
          + c * (√((q' : ℝ) - q) * g) - c ^ 2 * ((q' : ℝ) - q) / 2) ∂gaussianReal 0 1)
        * Real.exp (-(c * ((q' : ℝ) - q) * (distFun ρ q * u q (yOf ξ w q)))))
    Integrable I μ ∧ ∫ w, Real.exp (midE ρ φ u c s q q' (yOf ξ w)) * Γ w ∂μ = ∫ w, I w ∂μ := by
  intro I
  have hρ' := isProbabilityMeasure_comap hsupp
  have hξq := (hξ.mono hs).past
  have hΓq := past_mono hs hΓs
  set F : PathC K → ℝ → ℝ := fun v δ => Real.exp (pastE ρ φ u c s q (yOf ξ v)) * Γ v
    * (Real.exp (distFun ρ q * φ q' (yOf ξ v q + δ) + c * δ - c ^ 2 * ((q' : ℝ) - q) / 2)
      * Real.exp (-(c * ((q' : ℝ) - q) * (distFun ρ q * u q (yOf ξ v q))))) with hF
  have hpast : ∀ w, pastE ρ φ u c s q (yOf ξ (stop q w)) = pastE ρ φ u c s q (yOf ξ w) := by
    intro w
    rw [← pastE_stop c hs, stop_yOf hξq, pastE_stop c hs]
  have hyq : ∀ w, yOf ξ (stop q w) q = yOf ξ w q := fun w => by
    simp only [yOf_apply, hξq, stop_apply, min_self]
  have hFw : ∀ w, F (stop q w) (w q' - w q) = Real.exp (midE ρ φ u c s q q' (yOf ξ w)) * Γ w := by
    intro w
    have h1 : yOf ξ w q + (w q' - w q) = yOf ξ w q' := by simp only [yOf_apply]; ring
    have h2 : w q' - w q = yOf ξ w q' - yOf ξ w q := by simp only [yOf_apply]; ring
    simp only [hF, hpast, hyq, hΓq, h1, midE, Real.exp_add]
    rw [h2]; ring
  have hyqm : Measurable fun p : PathC K × ℝ => yOf ξ p.1 q :=
    (Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v q)).comp
      ((measurable_yOf hξ.meas).comp measurable_fst)
  have hFm : Measurable fun p : PathC K × ℝ => F p.1 p.2 := by
    have h1 : Measurable fun p : PathC K × ℝ => φ q' (yOf ξ p.1 q + p.2) :=
      sol.tailPotential.cont_phi.measurable.comp
        (measurable_const.prodMk (hyqm.add measurable_snd))
    have h2 : Measurable fun p : PathC K × ℝ => u q (yOf ξ p.1 q) :=
      sol.tailPotential.cont_u.measurable.comp (measurable_const.prodMk hyqm)
    have h3 : Measurable fun p : PathC K × ℝ => pastE ρ φ u c s q (yOf ξ p.1) :=
      (measurable_pastE sol inferInstance c s q).comp
        ((measurable_yOf hξ.meas).comp measurable_fst)
    exact (h3.exp.mul (hΓ.1.comp measurable_fst)).mul
      ((((h1.const_mul _).add (measurable_snd.const_mul c)).sub_const _).exp.mul
        ((h2.const_mul _).const_mul _).neg.exp)
  have hE := (expGrowth_comp_yOf hξ (expGrowth_exp_midE hK hsupp sol c hs hq)).mul hΓ
  obtain ⟨h3, h4⟩ := hμ.integral_incr hq hFm
    ((hE.integrable hμ).congr (Eventually.of_forall fun w => (hFw w).symm))
  have hI : ∀ w, ∫ g, F (stop q w) (√((q' : ℝ) - q) * g) ∂gaussianReal 0 1 = I w := by
    intro w
    simp only [hF, hpast, hyq, hΓq, I]
    rw [integral_const_mul, integral_mul_const]
  simp only [hI] at h3 h4
  exact ⟨h3, by rw [← h4]; exact integral_congr_ae (Eventually.of_forall fun w => (hFw w).symm)⟩

/-- **Second part of the step:** the Gaussian increment. -/
theorem step_gauss {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c : ℝ)
    {CG : ℝ} (hCG0 : 0 ≤ CG) (hCG : ∀ q q' : ℝ, 0 ≤ q → q ≤ q' → q' ≤ K → ∀ y : ℝ,
      |(∫ g, Real.exp (distFun ρ q * φ q' (y + √(q' - q) * g) + c * (√(q' - q) * g)
          - c ^ 2 * (q' - q) / 2) ∂gaussianReal 0 1)
          * Real.exp (-(c * (q' - q) * (distFun ρ q * u q y))) - Real.exp (distFun ρ q * φ q y)|
        ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * ((q' - q) * (CG * Real.exp |y|)))
    {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q) (hq : q ≤ q') {ξ Γ : PathC K → ℝ} (hξ : StartAt s ξ)
    (hΓ : ExpGrowth Γ) (hΓs : ∀ w, Γ (stop s w) = Γ w) :
    |∫ w, Real.exp (midE ρ φ u c s q q' (yOf ξ w)) * Γ w ∂μ
        - ∫ w, Real.exp (tiltE ρ φ u c s q (yOf ξ w)) * Γ w ∂μ|
      ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * (((q' : ℝ) - q) * ∫ w,
          CG * Real.exp (linC K C c + (3 + 4 * |c|) * ‖yOf ξ w‖) * |Γ w| ∂μ) := by
  have hE1 := (expGrowth_comp_yOf hξ (expGrowth_exp_tiltE hK hsupp sol c hs)).mul hΓ
  have hG2 : ExpGrowth fun y : PathC K =>
      CG * Real.exp (linC K C c + (3 + 4 * |c|) * ‖y‖) :=
    (ExpGrowth.const CG).mul (expGrowth_exp_norm _ (by positivity))
  obtain ⟨hI, hIe⟩ := integral_exp_midE hK hsupp sol hμ c hs hq hξ hΓ hΓs
  rw [hIe, ← integral_sub hI (hE1.integrable hμ), ← integral_const_mul, ← integral_const_mul]
  refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le
    ((((expGrowth_comp_yOf hξ hG2).mul hΓ.abs).integrable hμ).const_mul _ |>.const_mul _)
    (Eventually.of_forall fun w => ?_))
  have h1 := hCG q q' q.2.1 hq q'.2.2 (yOf ξ w q)
  set y := yOf ξ w
  set D := (distFun ρ q' + q') - (distFun ρ q + q)
  set J := (∫ g, Real.exp (distFun ρ q * φ q' (y q + √((q' : ℝ) - q) * g)
    + c * (√((q' : ℝ) - q) * g) - c ^ 2 * ((q' : ℝ) - q) / 2) ∂gaussianReal 0 1)
      * Real.exp (-(c * ((q' : ℝ) - q) * (distFun ρ q * u q (y q))))
  have hD : 0 ≤ D := sub_nonneg.2 (add_le_add (distFun_mono hq) hq)
  have hh : (0 : ℝ) ≤ q' - q := sub_nonneg.2 hq
  have h2 : Real.exp (pastE ρ φ u c s q y) * Γ w * J - Real.exp (tiltE ρ φ u c s q y) * Γ w
      = Real.exp (pastE ρ φ u c s q y) * Γ w * (J - Real.exp (distFun ρ q * φ q (y q))) := by
    rw [tiltE, Real.exp_add]; ring
  have h3 : Real.exp (pastE ρ φ u c s q y) * Real.exp |y q|
      ≤ Real.exp (linC K C c + (3 + 4 * |c|) * ‖y‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := (le_abs_self _).trans (abs_pastE_le sol hsupp hC0 hC c hs y)
    have h5 := abs_path_le y q
    have h6 : 0 ≤ |c| * ‖y‖ := by positivity
    have h7 : 0 ≤ |c| * K := by positivity
    have h8 : 0 ≤ c ^ 2 * K := by positivity
    have h9 := norm_nonneg y
    unfold linC
    nlinarith
  rw [h2, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
  calc _ ≤ Real.exp (pastE ρ φ u c s q y) * |Γ w|
          * (D * (((q' : ℝ) - q) * (CG * Real.exp |y q|))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = D * (((q' : ℝ) - q)
          * (CG * (Real.exp (pastE ρ φ u c s q y) * Real.exp |y q|) * |Γ w|)) := by ring
    _ ≤ _ := by gcongr

omit hK hμ [IsProbabilityMeasure ρ] hsupp sol in
theorem tiltE_self (c : ℝ) (s : Icc (0 : ℝ) K) (y : PathC K) :
    tiltE ρ φ u c s s y = distFun ρ s * φ s (y s) := by
  simp [tiltE, pastE, driftI]

/-- **The exponential martingale of the diffusion.** -/
theorem integral_exp_tiltE (c : ℝ) {s s' : Icc (0 : ℝ) K} (hs : s ≤ s') {ξ Γ : PathC K → ℝ}
    (hξ : StartAt s ξ) (hΓ : ExpGrowth Γ) (hΓs : ∀ w, Γ (stop s w) = Γ w) :
    ∫ w, Real.exp (tiltE ρ φ u c s s' (yOf ξ w)) * Γ w ∂μ
      = ∫ w, Real.exp (distFun ρ s * φ s (yOf ξ w s)) * Γ w ∂μ := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  obtain ⟨CG, hCG0, hCG⟩ := gauss_step hK sol c
  set Z : PathC K → ℝ := fun w =>
    Real.exp (3 * (linC K C c + (2 + 4 * |c|) * ‖yOf ξ w‖)) * |Γ w| with hZ
  have hZG : ExpGrowth Z := (expGrowth_comp_yOf hξ (F := fun y =>
    Real.exp (3 * (linC K C c + (2 + 4 * |c|) * ‖y‖))) (ExpGrowth.exp_of_le
      (Continuous.measurable (by fun_prop)) (A := 3 * linC K C c) (c := 3 * (2 + 4 * |c|))
      (by positivity) fun y => le_of_eq (by ring))).mul hΓ.abs
  set Z2 : ℝ := ∫ w, CG * Real.exp (linC K C c + (3 + 4 * |c|) * ‖yOf ξ w‖) * |Γ w| ∂μ
  set ω : ℝ → ℝ := fun h => ∫ w, stepOsc sol c h (yOf ξ w) * Z w ∂μ + h * Z2 with hω
  have hωlim : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_integral_stepOsc sol hK.le hμ c hξ hZG).add
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const Z2)
    simp only [zero_mul, add_zero, id_eq] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  set M : Icc (0 : ℝ) K → ℝ := fun q => ∫ w, Real.exp (tiltE ρ φ u c s q (yOf ξ w)) * Γ w ∂μ
    with hM
  have hstep : ∀ q q' : Icc (0 : ℝ) K, s ≤ q → q ≤ q' →
      |M q' - M q| ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * ω ((q' : ℝ) - q) := by
    intro q q' hsq hqq
    have h1 := step_freeze hK hsupp sol hμ hC0 hC c hsq hqq hξ hΓ
    have h2 := step_gauss hK hsupp sol hμ hC0 hC c hCG0 hCG hsq hqq hξ hΓ hΓs
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← mul_add]
  have hfin := eq_of_steps (M := fun q => M (projIcc 0 K hK.le q)) (a := fun q => distFun ρ q + q)
    (s := s) (e := s') hs hωlim fun q q' h1 h2 h3 => by
      have hq : q ∈ Icc 0 K := ⟨s.2.1.trans h1, (h2.trans h3).trans s'.2.2⟩
      have hq' : q' ∈ Icc 0 K := ⟨hq.1.trans h2, h3.trans s'.2.2⟩
      have h4 := hstep ⟨q, hq⟩ ⟨q', hq'⟩ h1 h2
      rwa [projIcc_of_mem hK.le hq, projIcc_of_mem hK.le hq']
  simp only [projIcc_val] at hfin
  exact hfin.trans (integral_congr_ae (Eventually.of_forall fun w => by
    simp only [tiltE_self]))

end Step

end KacSpinGlass.Limit
