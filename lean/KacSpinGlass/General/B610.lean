-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.WeightDeriv

/-!
# (6.10): integration by parts under the density `D`

For `f` of class `C¹` with `|f| + |f'| ≤ M exp(c|x|)` and `r ∈ [0, K]`:

  `E[D B_r f(B_K)] = r (E[D f'(B_K)] + C_f(K)) - ∫ min(r, t) C_f(t) ρ(dt)`.

Proof: the derivative at `c = 0` of the Cameron-Martin shift
`E[exp(c B_r - c² r / 2) F(B)] = E[F(B + c min(r, ·))]`, with `F(w) = D(w) f(w_K)`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

theorem dens_eq_wW (e : Icc (0 : ℝ) K) (w : PathC K) :
    dens (rhoT K ρ) e (fun s x => φ s x) w = wW K ρ φ univ e w := by
  unfold dens wW
  rw [setIntegral_univ]

section Path

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hK hsupp sol

/-- `w ↦ D(w) g(w_e)` is integrable for `g` of exponential growth. -/
theorem integrable_dens_mul {f f' : ℝ → ℝ} (hf : TestFun f f') {e : Icc (0 : ℝ) K}
    (he : (e : ℝ) = K) :
    ExpGrowth (fun w : PathC K => dens (rhoT K ρ) e (fun s x => φ s x) w * f (w e)) ∧
    ExpGrowth (fun w : PathC K => dens (rhoT K ρ) e (fun s x => φ s x) w * f' (w e)) := by
  obtain ⟨M, c, hM, hc, hb⟩ := hf.bound
  have hD := expGrowth_dens hK hsupp sol he
  have hev : Measurable fun v : PathC K => v e := Continuous.measurable (by fun_prop)
  have hx : ∀ w : PathC K, M * Real.exp (c * |w e|) ≤ M * Real.exp (c * ‖w‖) := fun w => by
    have h1 := w.norm_coe_le_norm e
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hc)) hM
  exact ⟨hD.mul ⟨hf.cont_self.measurable.comp hev, M, c, hM, hc, fun w => (hb _).1.trans (hx w)⟩,
    hD.mul ⟨hf.cont.measurable.comp hev, M, c, hM, hc, fun w => (hb _).2.trans (hx w)⟩⟩

variable (hμ : PathLaw K μ)
include hμ

/-- **(6.10) on the path space.** -/
theorem ibp_path {f f' : ℝ → ℝ} (hf : TestFun f f') {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K)
    (r : Icc (0 : ℝ) K) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (w r * f (w e)) ∂μ
      = r * (∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * f' (w e) ∂μ
          + ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u e (w e) * f (w e) ∂μ)
        - ∫ t : Icc (0 : ℝ) K, min (r : ℝ) t
            * ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u t (w t) * f (w e) ∂μ ∂rhoT K ρ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hμp := hμ.wiener.prob
  have cu := sol.tailPotential.cont_u
  set m : PathC K := minPath K (r : ℝ).toNNReal with hm
  have hmq : ∀ q : Icc (0 : ℝ) K, m q = min (r : ℝ) q := fun q => by
    simp only [hm, minPath, ContinuousMap.coe_mk, Real.coe_toNNReal _ r.2.1]
  have hme : m e = r := by rw [hmq, he, min_eq_left r.2.2]
  obtain ⟨hF1, hF2⟩ := integrable_dens_mul hK hsupp sol hf he
  set F : PathC K → ℝ := fun w => dens (rhoT K ρ) e (fun s x => φ s x) w * f (w e) with hF
  -- the derivative of the shifted side
  have hR := hasDerivAt_integral_wW hK hsupp sol hμ univ e m (p := id) measurable_id
    (fun w => by simp only [id]; linarith [norm_nonneg w]) hf 0
  simp only [id, zero_smul, add_zero] at hR
  -- the derivative of the tilted side
  have hL : HasDerivAt (fun c : ℝ => ∫ w, Real.exp (c * w r - c ^ 2 * r / 2) * F w ∂μ)
      (∫ w, w r * F w ∂μ) 0 := by
    have hrm : Measurable fun w : PathC K => w r := Continuous.measurable (by fun_prop)
    have hdom : Integrable (fun w : PathC K => (‖w‖ + K) * Real.exp ‖w‖ * |F w|) μ := by
      refine ExpGrowth.integrable (ExpGrowth.mul (ExpGrowth.mul ?_ ?_) hF1.abs) hμ
      · refine ExpGrowth.add ?_ (ExpGrowth.const K)
        refine (ExpGrowth.exp_of_le (F := fun w : PathC K => ‖w‖) measurable_norm (A := 0) (c := 1)
          zero_le_one fun w => by simp).of_abs_le measurable_norm fun w => ?_
        rw [Real.abs_exp, abs_of_nonneg (norm_nonneg _)]
        linarith [Real.add_one_le_exp ‖w‖]
      · exact ExpGrowth.exp_of_le measurable_norm (A := 0) (c := 1) zero_le_one fun w => by simp
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
      (F := fun (c : ℝ) (w : PathC K) => Real.exp (c * w r - c ^ 2 * r / 2) * F w)
      (F' := fun (c : ℝ) (w : PathC K) => (w r - c * r) * Real.exp (c * w r - c ^ 2 * r / 2) * F w)
      (bound := fun w => (‖w‖ + K) * Real.exp ‖w‖ * |F w|) (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun c => ((((hrm.const_mul c).sub_const _).exp).mul
        hF1.1).aestronglyMeasurable) (by simpa using hF1.integrable hμ)
      ((((hrm.sub_const _).mul ((hrm.const_mul 0).sub_const _).exp)).mul hF1.1).aestronglyMeasurable
      (Eventually.of_forall fun w c hc => ?_) hdom
      (Eventually.of_forall fun w c _ => ?_)).2
    · simpa using h
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
      have h1 := w.norm_coe_le_norm r
      rw [Real.norm_eq_abs] at h1
      have h2 : |c * w r| ≤ ‖w‖ := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc.le).trans h1
      have h3 : |c * r| ≤ K := by
        rw [abs_mul, abs_of_nonneg r.2.1]
        exact (mul_le_of_le_one_left r.2.1 hc.le).trans r.2.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h3)) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (by positivity)
      have h4 : 0 ≤ c ^ 2 * r / 2 := by have := r.2.1; positivity
      linarith [(abs_le.1 h2).2]
    · have h1 : HasDerivAt (fun c : ℝ => c * w r - c ^ 2 * r / 2) (w r - c * r) c := by
        have h2 := ((hasDerivAt_id c).mul_const (w r)).sub
          ((((hasDerivAt_id c).pow 2).mul_const (r : ℝ)).div_const 2)
        refine h2.congr_deriv ?_
        simp only [id]
        ring
      refine (h1.exp.mul_const (F w)).congr_deriv ?_
      ring
  -- the two sides agree
  have hsame : (fun c : ℝ => ∫ w, Real.exp (c * w r - c ^ 2 * r / 2) * F w ∂μ)
      = fun c : ℝ => ∫ w, wW K ρ φ univ e (w + c • m) * f ((w + c • m) e) ∂μ := by
    funext c
    rw [hμ.wiener.shift r c F hF1.1]
    simp only [hF, dens_eq_wW, hm]
  rw [hsame] at hL
  have hkey := hL.unique hR
  -- identify the derivative
  have hue : ExpGrowth fun w : PathC K => u e (w e) := ExpGrowth.of_bounded
    (cu.measurable.comp (measurable_const.prodMk (Continuous.measurable (by fun_prop)))) (M := 1)
    fun w => (sol.abs_u_lt e e.2 _).le
  have hHm : Measurable fun p : PathC K × Icc (0 : ℝ) K => u p.2 (p.1 p.2) * m p.2 := by
    have h1 : Measurable fun p : PathC K × Icc (0 : ℝ) K => (p.2, p.1 p.2) :=
      measurable_snd.prodMk (Continuous.measurable (by fun_prop))
    exact (cu.measurable.comp h1).mul (Continuous.measurable (by fun_prop))
  have hfub := integral_mul_setIntegral (ρ' := rhoT K ρ) (hF1.integrable hμ)
    (H := fun w q => u q (w q) * m q) hHm (N := ‖m‖) (fun w q => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sol.abs_u_lt q q.2 _).le).trans
        (by simpa only [Real.norm_eq_abs] using m.norm_coe_le_norm q)) univ
  rw [setIntegral_univ] at hfub
  have hI1 := (hF2.integrable hμ).const_mul (r : ℝ)
  have hI2 := ((hF1.mul hue).integrable hμ).const_mul (r : ℝ)
  have hI3 : Integrable (fun w => F w * ∫ q in univ, u q (w q) * m q ∂rhoT K ρ) μ := by
    refine ExpGrowth.integrable (hF1.mul (ExpGrowth.of_bounded ?_ (M := ‖m‖) fun w => ?_)) hμ
    · exact measurable_pathInt (ρ := (rhoT K ρ).restrict univ) (ψ := fun q x => u q x * m q)
        (cu.measurable.mul (Continuous.measurable (by fun_prop)))
    · have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := univ)
        (measure_lt_top _ _) (f := fun q : Icc (0 : ℝ) K => u q (w q) * m q) (C := ‖m‖) fun q _ =>
            by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (sol.abs_u_lt q q.2 _).le).trans
            (m.norm_coe_le_norm q)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one)
  calc ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (w r * f (w e)) ∂μ
      = ∫ w, w r * F w ∂μ := integral_congr_ae (Eventually.of_forall fun w => by
        simp only [hF]; ring)
    _ = ∫ w, (r * (dens (rhoT K ρ) e (fun s x => φ s x) w * f' (w e)) + r * (F w * u e (w e))
          - F w * ∫ q in univ, u q (w q) * m q ∂rhoT K ρ) ∂μ := by
        rw [hkey]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hF, dens_eq_wW, dirU, hme]
        ring
    _ = r * ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * f' (w e) ∂μ
          + r * ∫ w, F w * u e (w e) ∂μ
          - ∫ q, ∫ w, F w * (u q (w q) * m q) ∂μ ∂rhoT K ρ := by
        have e1 := integral_sub (hI1.add hI2) hI3
        have e2 := integral_add hI1 hI2
        simp only [Pi.add_apply] at e1
        rw [e1, e2, integral_const_mul, integral_const_mul, hfub]
    _ = _ := by
        rw [mul_add]
        congr 2
        · congr 1
          exact integral_congr_ae (Eventually.of_forall fun w => by simp only [hF]; ring)
        · funext q
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [hF, hmq]
          ring

end Path

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- An expectation with the density `D` along `B` is an integral over the path space. -/
theorem integral_pathDensity (hK : 0 ≤ K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (r : Icc (0 : ℝ) K) :
    ∫ ω, pathDensity K ρ φ (driftPath B 0 ω) * g (driftPath B 0 ω r) (driftPath B 0 ω K) ∂P
      = ∫ w, dens (rhoT K ρ) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) w
          * g (w r) (w ⟨K, hK, le_rfl⟩) ∂P.map W := by
  have := isProbabilityMeasure_comap hsupp
  have hm : Measurable fun w : PathC K => dens (rhoT K ρ) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) w
      * g (w r) (w ⟨K, hK, le_rfl⟩) :=
    (measurable_dens sol.tailPotential.cont_phi.measurable).mul (Continuous.measurable
      (hg.comp ((by fun_prop : Continuous fun w : PathC K => w r).prodMk (by fun_prop))))
  rw [integral_map hWm hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  have hp : ∀ s : Icc (0 : ℝ) K, driftPath B 0 ω s = W ω s := fun s => by
    rw [hω s, driftPath, zero_mul, zero_add]
  have hpK : driftPath B 0 ω K = W ω ⟨K, hK, le_rfl⟩ := hp ⟨K, hK, le_rfl⟩
  have hD : pathDensity K ρ φ (driftPath B 0 ω)
      = dens (rhoT K ρ) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) (W ω) := by
    unfold pathDensity dens
    rw [integral_eq_subtype hsupp, hpK]
    simp_rw [hp]
  rw [hD, hp r, hpK]

/-- **(6.10).** `B` is a Brownian motion, `E[D(B) ·]` is the expectation under the law of `X`, and
`scalarC … f t = E[D(B) u(t, B_t) f(B_K)]`. In particular
`scalarC … f K = E[D(B) tanh(B_K) f(B_K)]`, see `ParisiSolution.u_terminal`. -/
theorem ibp_610 (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {f f' : ℝ → ℝ}
    (hf : TestFun f f') {r : ℝ} (hr : r ∈ Icc 0 K) :
    ∫ ω, pathDensity K ρ φ (driftPath B 0 ω) * (driftPath B 0 ω r * f (driftPath B 0 ω K)) ∂P
      = r * (∫ ω, pathDensity K ρ φ (driftPath B 0 ω) * f' (driftPath B 0 ω K) ∂P
          + scalarC K ρ φ u P B f K)
        - ∫ t, min r t * scalarC K ρ φ u P B f t ∂ρ := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  have hfc := hf.cont_self
  have hfc' := hf.cont
  have h1 := integral_pathDensity hK.le hsupp sol hWm hW (g := fun x y => x * f y) (by fun_prop)
    ⟨r, hr⟩
  have h2 := integral_pathDensity hK.le hsupp sol hWm hW (g := fun _ y => f' y) (by fun_prop)
    ⟨r, hr⟩
  have h3 := scalarC_eq hK.le hsupp sol hWm hW hfc ⟨K, hK.le, le_rfl⟩
  have h4 : ∫ t, min r t * scalarC K ρ φ u P B f t ∂ρ = ∫ t : Icc (0 : ℝ) K, min r t
      * ∫ w, dens (rhoT K ρ) ⟨K, hK.le, le_rfl⟩ (fun s x => φ s x) w * u t (w t)
        * f (w ⟨K, hK.le, le_rfl⟩) ∂P.map W ∂rhoT K ρ := by
    rw [integral_eq_subtype hsupp]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [scalarC_eq hK.le hsupp sol hWm hW hfc t]
  have h5 := ibp_path hK hsupp sol hμ hf (e := ⟨K, hK.le, le_rfl⟩) rfl ⟨r, hr⟩
  rw [h1, h2, h3, h4]
  exact h5

end Main

end KacSpinGlass.General
