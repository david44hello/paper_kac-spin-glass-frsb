-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B610
public import KacSpinGlass.General.Lemma63
public import KacSpinGlass.General.B4Row

/-!
# (6.16): the scalar pair law `p_r` and its two expectations

`pairLaw … r e` is the joint law of `(X¹_K, X²_K)` for two paths of the diffusion that agree up to
the time `r` and are conditionally independent afterwards, written with the path density `D`.
* `integral_pairLaw`: conditional independence, `∫ g(x₁) f(x₂) dp_r = E_Q[ĝ(w_r) f̂(w_r)]`, where
  `f̂ = trH f` is the conditional expectation of `f(w_K)` given `w_r`;
* `trH_u`: `E_Q[tanh w_K | w_r = x] = u(r, x)`; `trH_id`: `E_Q[w_K | w_r = x] = x + A(r) u(r, x)`;
* `pairLaw_tanh`: `∫ tanh(x₁) f(x₂) dp_r = C_f(r)`;
* `pairLaw_field`: `∫ x₁ f(x₂) dp_r - r ∫ f'(x₂) dp_r = (𝒦 C_f)(r)`, which is (6.16).
`signedPairLaw` is the extension to `r < 0` by the reflection of `x₂`; there `f` is odd.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### The shift in the direction `(· - r)⁺` -/

/-- The Cameron-Martin shift in the direction `min(s, ·) - min(r, ·)`, for `r ≤ s`. -/
theorem PathLaw.shift_two (hμ : PathLaw K μ) {r s : Icc (0 : ℝ) K} (hrs : r ≤ s) (c : ℝ)
    {G : PathC K → ℝ} (hG : Measurable G) :
    ∫ w, Real.exp (c * (w s - w r) - c ^ 2 * ((s : ℝ) - r) / 2) * G w ∂μ
      = ∫ w, G (w + c • (minPath K (s : ℝ).toNNReal - minPath K (r : ℝ).toNNReal)) ∂μ := by
  set ms := minPath K (s : ℝ).toNNReal with hms
  set mr := minPath K (r : ℝ).toNNReal with hmr
  have hrs' : (r : ℝ) ≤ s := hrs
  have hmsr : ms r = r := by
    simp only [hms, minPath, ContinuousMap.coe_mk, Real.coe_toNNReal _ s.2.1]
    exact min_eq_right hrs'
  have hrm : Measurable fun w : PathC K => w r := Continuous.measurable (by fun_prop)
  set F : PathC K → ℝ := fun w => Real.exp (-c * w r + c ^ 2 * r / 2) * G w with hF
  have hFm : Measurable F := ((hrm.const_mul _).add_const _).exp.mul hG
  have h1 := hμ.wiener.shift s c F hFm
  have h2 := hμ.wiener.shift r (-c) (fun w => G (w + c • ms)) (hG.comp (measurable_add_const _))
  calc _ = ∫ w, Real.exp (c * w s - c ^ 2 * s / 2) * F w ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hF]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ = _ := h1
    _ = ∫ w, Real.exp (-c * w r - (-c) ^ 2 * r / 2) * G (w + c • ms) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hF, ← hms, ContinuousMap.add_apply, ContinuousMap.smul_apply, hmsr, smul_eq_mul]
        congr 2
        ring
    _ = _ := h2
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        congr 1
        rw [smul_sub, neg_smul]
        abel

/-- The derivative at `c = 0` of an exponential tilt by a functional of linear growth. -/
theorem hasDerivAt_tilt (hμ : PathLaw K μ) {F l : PathC K → ℝ} (hF : ExpGrowth F)
    (hl : Measurable l) (hlb : ∀ w, |l w| ≤ 2 * ‖w‖) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (fun c : ℝ => ∫ w, Real.exp (c * l w - c ^ 2 * v / 2) * F w ∂μ)
      (∫ w, l w * F w ∂μ) 0 := by
  have hdom : Integrable (fun w : PathC K => (2 * ‖w‖ + v) * Real.exp (2 * ‖w‖) * |F w|) μ := by
    have h0 : ExpGrowth fun w : PathC K => Real.exp (2 * ‖w‖) :=
      ExpGrowth.exp_of_le (measurable_norm.const_mul 2) (A := 0) (c := 2) zero_le_two
        fun w => by simp
    refine ExpGrowth.integrable (((ExpGrowth.add ?_ (ExpGrowth.const v)).mul h0).mul hF.abs) hμ
    refine h0.of_abs_le (measurable_norm.const_mul 2) fun w => ?_
    rw [Real.abs_exp, abs_of_nonneg (by positivity)]
    linarith [Real.add_one_le_exp (2 * ‖w‖)]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (c : ℝ) (w : PathC K) => Real.exp (c * l w - c ^ 2 * v / 2) * F w)
    (F' := fun (c : ℝ) (w : PathC K) => (l w - c * v) * Real.exp (c * l w - c ^ 2 * v / 2) * F w)
    (bound := fun w => (2 * ‖w‖ + v) * Real.exp (2 * ‖w‖) * |F w|)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun c => ((((hl.const_mul c).sub_const _).exp).mul
      hF.1).aestronglyMeasurable) (by simpa using hF.integrable hμ)
    ((((hl.sub_const _).mul ((hl.const_mul 0).sub_const _).exp)).mul hF.1).aestronglyMeasurable
    (Eventually.of_forall fun w c hc => ?_) hdom
    (Eventually.of_forall fun w c _ => ?_)).2
  · simpa using h
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
    have h2 : |c * l w| ≤ 2 * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.le).trans (hlb w)
    have h3 : |c * v| ≤ v := by
      rw [abs_mul, abs_of_nonneg hv]
      exact mul_le_of_le_one_left hv hc.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add (hlb w) h3)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    have h4 : 0 ≤ c ^ 2 * v / 2 := by positivity
    linarith [(abs_le.1 h2).2]
  · have h1 : HasDerivAt (fun c : ℝ => c * l w - c ^ 2 * v / 2) (l w - c * v) c := by
      have h2 := ((hasDerivAt_id c).mul_const (l w)).sub
        ((((hasDerivAt_id c).pow 2).mul_const v).div_const 2)
      refine h2.congr_deriv ?_
      simp only [id]
      ring
    refine (h1.exp.mul_const (F w)).congr_deriv ?_
    ring

section

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol hμ

/-- The derivative of the integral along `p(w) + c m`, with a weight `Γ`. -/
theorem hasDerivAt_integral_wW_weight (s : Set (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K) (m : PathC K)
    {p : PathC K → PathC K} (hp : Measurable p) {A : ℝ} (hpb : ∀ w, ‖p w‖ ≤ A + 2 * ‖w‖)
    {Γ : PathC K → ℝ} (hΓ : ExpGrowth Γ) (c : ℝ) :
    HasDerivAt (fun c : ℝ => ∫ w, wW K ρ φ s e (p w + c • m) * Γ w ∂μ)
      (∫ w, wW K ρ φ s e (p w + c • m) * dirU K ρ u s e m (p w + c • m) * Γ w ∂μ) c := by
  obtain ⟨hWm, -⟩ := wW_facts hK hsupp sol s e
  obtain ⟨hUm, -⟩ := dirU_facts hsupp sol s e m
  obtain ⟨M, k, hM, hk, hb⟩ := wW_growth hK hsupp sol s e m TestFun.one
  simp only [mul_one, one_mul, zero_mul, zero_add] at hb
  have hsh : ∀ c : ℝ, Measurable fun w => p w + c • m := fun c => hp.add_const _
  set B := M * Real.exp (k * (A + (|c| + 1) * ‖m‖)) with hB
  have hbd : ∀ c' ∈ Metric.ball c 1, ∀ w, M * Real.exp (k * ‖p w + c' • m‖)
      ≤ B * Real.exp (2 * k * ‖w‖) := by
    intro c' hc' w
    rw [Metric.mem_ball, Real.dist_eq] at hc'
    have h1 : |c'| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub c' c]
    have h2 : ‖p w + c' • m‖ ≤ (A + 2 * ‖w‖) + (|c| + 1) * ‖m‖ := by
      refine (norm_add_le _ _).trans (add_le_add (hpb w) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [hB, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
    nlinarith [mul_le_mul_of_nonneg_left h2 hk]
  have hc0 : c ∈ Metric.ball c 1 := Metric.mem_ball_self one_pos
  have hBi : Integrable (fun w : PathC K => B * Real.exp (2 * k * ‖w‖) * |Γ w|) μ := by
    refine ExpGrowth.integrable (((ExpGrowth.const B).mul ?_).mul hΓ.abs) hμ
    exact ExpGrowth.exp_of_le (measurable_norm.const_mul _) (A := 0) (c := 2 * k) (by positivity)
      fun w => by simp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (c : ℝ) w => wW K ρ φ s e (p w + c • m) * Γ w)
    (F' := fun (c : ℝ) w => wW K ρ φ s e (p w + c • m) * dirU K ρ u s e m (p w + c • m) * Γ w)
    (bound := fun w => B * Real.exp (2 * k * ‖w‖) * |Γ w|) (Metric.ball_mem_nhds c one_pos)
    (Eventually.of_forall fun c => ((hWm.comp (hsh c)).mul hΓ.1).aestronglyMeasurable)
    (hBi.mono' ((hWm.comp (hsh c)).mul hΓ.1).aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb _).1.trans (hbd c hc0 w)) (abs_nonneg _)))
    (((hWm.comp (hsh c)).mul (hUm.comp (hsh c))).mul hΓ.1).aestronglyMeasurable
    (Eventually.of_forall fun w c' hc' => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb _).2.trans (hbd c' hc' w)) (abs_nonneg _)) hBi
    (Eventually.of_forall fun w c' _ => by
      have h := (hasDerivAt_wW hsupp sol s e (p w) m TestFun.one c').mul_const (Γ w)
      simpa only [mul_one, one_mul, zero_mul, zero_add] using h)).2

/-- **The field under the weight:** `E[weight (w_K - w_r) Γ] = A(r) E[weight u(r, y_r) Γ]`. This is
`E[X_K | path up to r] = X_r + A(r) u(r, X_r)`. -/
theorem futW_field {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {ξ Γ : PathC K → ℝ} (hξ : StartAt r ξ)
    (hΓ : ExpGrowth Γ) (hΓr : ∀ w, Γ (stop r w) = Γ w) :
    ∫ w, futW K ρ φ r e ξ w * ((w e - w r) * Γ w) ∂μ
      = tailInt ρ K r * ∫ w, futW K ρ φ r e ξ w * (u r (ξ w + w r) * Γ w) ∂μ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hμp := hμ.wiener.prob
  have cu := sol.tailPotential.cont_u
  obtain ⟨A, hA0, hA⟩ := hξ.bound
  have hre' : (r : ℝ) ≤ e := by rw [he]; exact r.2.2
  have hre : r ≤ e := hre'
  set m : PathC K := minPath K (e : ℝ).toNNReal - minPath K (r : ℝ).toNNReal with hm
  have hmq : ∀ q : Icc (0 : ℝ) K, m q = max ((q : ℝ) - r) 0 := fun q => by
    have h1 : m q = min (e : ℝ) q - min (r : ℝ) q := by
      simp only [hm, minPath, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
        Real.coe_toNNReal _ r.2.1, Real.coe_toNNReal _ e.2.1]
    rw [h1, he, min_eq_right q.2.2]
    rcases le_total (q : ℝ) r with h | h
    · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]
  have hme : m e = K - r := by
    rw [hmq, he, max_eq_left (sub_nonneg.2 r.2.2)]
  have hfut : ExpGrowth (futW K ρ φ r e ξ) := expGrowth_futW hK hsupp sol hξ
  set G : PathC K → ℝ := fun w => futW K ρ φ r e ξ w * Γ w with hG
  have hGg : ExpGrowth G := hfut.mul hΓ
  -- the path `ξ + w`
  set p : PathC K → PathC K := fun w => ContinuousMap.const _ (ξ w) + w with hp
  have hpm : Measurable p :=
    (ContinuousMap.continuous_const'.measurable.comp hξ.meas).add measurable_id
  have hpb : ∀ w, ‖p w‖ ≤ A + 2 * ‖w‖ := fun w => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
    have h1 := w.norm_coe_le_norm q
    simp only [hp, ContinuousMap.add_apply, ContinuousMap.const_apply]
    exact (norm_add_le _ _).trans (by
      rw [Real.norm_eq_abs (ξ w)]
      linarith [hA w])
  have hstop : ∀ (w : PathC K) (c : ℝ), stop r (w + c • m) = stop r w := by
    intro w c
    ext q
    simp only [stop_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, hmq, smul_eq_mul]
    have h1 : ((min q r : Icc (0 : ℝ) K) : ℝ) - r ≤ 0 := sub_nonpos.2 (min_le_right q r)
    rw [max_eq_right h1, mul_zero, add_zero]
  have hGc : ∀ (w : PathC K) (c : ℝ),
      G (w + c • m) = wW K ρ φ (Ioc r e) e (p w + c • m) * Γ w := by
    intro w c
    have h1 : ξ (w + c • m) = ξ w := by rw [← hξ.past, hstop, hξ.past]
    have h2 : Γ (w + c • m) = Γ w := by rw [← hΓr, hstop, hΓr]
    simp only [hG, futW, wW, h1, h2, hp, ContinuousMap.add_apply, ContinuousMap.const_apply,
      add_assoc]
  -- the two derivatives at `c = 0`
  have hL := hasDerivAt_tilt hμ hGg (l := fun w => w e - w r)
    (Continuous.measurable (by fun_prop)) (fun w => abs_sub_le_norm w e r)
    (sub_nonneg.2 hre')
  have hR := hasDerivAt_integral_wW_weight hK hsupp sol hμ (Ioc r e) e m hpm hpb hΓ 0
  have hsame : (fun c : ℝ => ∫ w, Real.exp (c * (w e - w r) - c ^ 2 * ((e : ℝ) - r) / 2) * G w ∂μ)
      = fun c : ℝ => ∫ w, wW K ρ φ (Ioc r e) e (p w + c • m) * Γ w ∂μ := by
    funext c
    rw [hμ.shift_two hre c hGg.1]
    simp only [← hm, hGc]
  rw [hsame] at hL
  have hkey := hL.unique hR
  simp only [zero_smul, add_zero] at hkey
  -- `u` is a martingale under the weight
  set E0 := ∫ w, futW K ρ φ r e ξ w * (u r (ξ w + w r) * Γ w) ∂μ with hE0
  have hEe : ∫ w, futW K ρ φ r e ξ w * (u e (ξ w + w e) * Γ w) ∂μ = E0 :=
    futW_tower_u hK hsupp sol hμ he le_rfl hξ hΓ hΓr
  have hEq : ∀ q, r ≤ q → ∫ w, futW K ρ φ r e ξ w * (u q (ξ w + w q) * Γ w) ∂μ = E0 := fun q hq =>
    (futW_tower_u hK hsupp sol hμ he hq hξ hΓ (past_mono hq hΓr)).symm.trans hEe
  have hue : ExpGrowth fun w => u e (ξ w + w e) :=
    hξ.expGrowth_comp (sol.strictMono_u e.2).monotone.measurable
      ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt e e.2 x).le⟩ e
  -- Fubini for the integral over `(r, K]`
  have hHm : Measurable fun x : PathC K × Icc (0 : ℝ) K => u x.2 (ξ x.1 + x.1 x.2) * m x.2 := by
    have h1 : Measurable fun x : PathC K × Icc (0 : ℝ) K => (x.2, ξ x.1 + x.1 x.2) :=
      measurable_snd.prodMk ((hξ.meas.comp measurable_fst).add
        (Continuous.measurable (by fun_prop)))
    exact (cu.measurable.comp h1).mul (Continuous.measurable (by fun_prop))
  have hHb : ∀ (w : PathC K) (q : Icc (0 : ℝ) K), |u q (ξ w + w q) * m q| ≤ ‖m‖ := fun w q => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sol.abs_u_lt q q.2 _).le).trans
      (by simpa only [Real.norm_eq_abs] using m.norm_coe_le_norm q)
  have hfub := integral_mul_setIntegral (ρ' := rhoT K ρ) (hGg.integrable hμ)
    (H := fun w q => u q (ξ w + w q) * m q) hHm hHb (Ioc r e)
  have hin : ∫ q in Ioc r e, ∫ w, G w * (u q (ξ w + w q) * m q) ∂μ ∂rhoT K ρ
      = E0 * ∫ q in Ioc r e, m q ∂rhoT K ρ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    rw [← hEq q hq.1.le, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hG]
    ring
  have hmass : ∫ q in Ioc r e, m q ∂rhoT K ρ = ∫ t, max (t - r) 0 ∂ρ := by
    have hle : ∀ q : Icc (0 : ℝ) K, q ≤ e := fun q => by
      have h : (q : ℝ) ≤ e := by rw [he]; exact q.2.2
      exact h
    rw [integral_eq_subtype hsupp]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).trans
      (integral_congr_ae (Eventually.of_forall hmq))
    have h1 : q ≤ r := not_lt.1 fun h => hq ⟨h, hle q⟩
    have h2 : (q : ℝ) ≤ r := h1
    rw [hmq, max_eq_right (sub_nonpos.2 h2)]
  have i1 : Integrable (fun w => (K - r) * (futW K ρ φ r e ξ w * (u e (ξ w + w e) * Γ w))) μ :=
    ((hfut.mul (hue.mul hΓ)).integrable hμ).const_mul _
  have i2 : Integrable (fun w => G w * ∫ q in Ioc r e, u q (ξ w + w q) * m q ∂rhoT K ρ) μ := by
    refine ExpGrowth.integrable (hGg.mul (ExpGrowth.of_bounded
      (hHm.stronglyMeasurable.integral_prod_right'
        (ν := (rhoT K ρ).restrict (Ioc r e))).measurable (M := ‖m‖) fun w => ?_)) hμ
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc r e)
      (measure_lt_top _ _) (f := fun q : Icc (0 : ℝ) K => u q (ξ w + w q) * m q) (C := ‖m‖)
      fun q _ => by rw [Real.norm_eq_abs]; exact hHb w q
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one)
  calc ∫ w, futW K ρ φ r e ξ w * ((w e - w r) * Γ w) ∂μ
      = ∫ w, (w e - w r) * G w ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hG]; ring
    _ = ∫ w, ((K - r) * (futW K ρ φ r e ξ w * (u e (ξ w + w e) * Γ w))
          - G w * ∫ q in Ioc r e, u q (ξ w + w q) * m q ∂rhoT K ρ) ∂μ := by
        rw [hkey]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        have h1 : wW K ρ φ (Ioc r e) e (p w) = futW K ρ φ r e ξ w := rfl
        have h2 : dirU K ρ u (Ioc r e) e m (p w) = u e (ξ w + w e) * m e
            - ∫ q in Ioc r e, u q (ξ w + w q) * m q ∂rhoT K ρ := rfl
        beta_reduce
        rw [h1, h2, hme]
        simp only [hG]
        ring
    _ = (K - r) * E0 - E0 * ∫ t, max (t - r) 0 ∂ρ := by
        rw [integral_sub i1 i2, integral_const_mul, hEe, hfub, hin, hmass]
    _ = _ := by rw [tailInt_eq r.2 hsupp]; ring

/-! ### The conditional expectations of `tanh w_K` and of `w_K` -/

/-- `E_Q[u(K, w_K) | w_r = x] = u(r, x)`. -/
theorem trH_u {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    trH K ρ φ μ r e (u e) x = u r x := by
  have hμp := hμ.wiener.prob
  have h := tower_u hK hμ hsupp sol he (StartAt.point r x) (ExpGrowth.const 1) fun _ => rfl
  simp only [mul_one, sub_add_cancel, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [trH, trN, h, mul_right_comm, ← Real.exp_add]
  simp

/-- `E_Q[w_K | w_r = x] = x + A(r) u(r, x)`. -/
theorem trH_id {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    trH K ρ φ μ r e (fun y => y) x = x + tailInt ρ K r * u r x := by
  have hμp := hμ.wiener.prob
  have hξ := StartAt.point r x
  have hfut : ExpGrowth (futW K ρ φ r e fun w => x - w r) := expGrowth_futW hK hsupp sol hξ
  have h := futW_field hK hsupp sol hμ he hξ (ExpGrowth.const 1) fun _ => rfl
  have h1 := trN_one hK hsupp sol hμ (t := r) he x
  simp only [trN, mul_one] at h1
  simp only [mul_one, sub_add_cancel] at h
  rw [integral_mul_const, h1] at h
  have hd : ExpGrowth fun w : PathC K => w e - w r := by
    refine (ExpGrowth.exp_of_le (measurable_norm.const_mul 2) (A := 0) (c := 2) zero_le_two
      fun w => by simp).of_abs_le (Continuous.measurable (by fun_prop)) fun w => ?_
    rw [Real.abs_exp]
    linarith [abs_sub_le_norm w e r, Real.add_one_le_exp (2 * ‖w‖)]
  have h2 : trN K ρ φ μ r e (fun y => y) x = x * Real.exp (distFun ρ r * φ r x)
      + tailInt ρ K r * (Real.exp (distFun ρ r * φ r x) * u r x) := by
    rw [← h, ← h1, ← integral_const_mul,
      ← integral_add ((hfut.integrable hμ).const_mul x) ((hfut.mul hd).integrable hμ), trN]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    ring
  have h3 : Real.exp (distFun ρ r * φ r x) * Real.exp (-(distFun ρ r * φ r x)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [trH, h2]
  linear_combination (x + tailInt ρ K r * u r x) * h3

/-- `f̂(w_r)` has exponential growth, for every measurable `f` with that property. -/
theorem expGrowth_trH (r e : Icc (0 : ℝ) K) {f : ℝ → ℝ} (hfm : Measurable f) (hfb : ExpBound f) :
    ExpGrowth fun w : PathC K => trH K ρ φ μ r e f (w r) := by
  have hμp := hμ.wiener.prob
  have cφ := sol.tailPotential.cont_phi
  obtain ⟨hWm, A, hA0, hA⟩ := wW_facts hK hsupp sol (Ioc r e) e
  obtain ⟨M, c, hM, hc, hb⟩ := hfb
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  -- the path that starts at `x`
  set v : ℝ × PathC K → PathC K := fun p => ContinuousMap.const _ (p.1 - p.2 r) + p.2 with hv
  have hvc : Continuous v := by
    refine Continuous.add ?_ continuous_snd
    exact ContinuousMap.continuous_const'.comp (by fun_prop : Continuous fun p : ℝ × PathC K =>
      p.1 - p.2 r)
  have hvn : ∀ p, ‖v p‖ ≤ 2 * ‖p.2‖ + |p.1| := fun p => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
    have h3 := abs_sub_le_norm p.2 q r
    have h4 : v p q = p.1 + (p.2 q - p.2 r) := by
      simp only [hv, ContinuousMap.add_apply, ContinuousMap.const_apply]; ring
    rw [h4, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  have hform : trN K ρ φ μ r e f = fun x => ∫ w, wW K ρ φ (Ioc r e) e (v (x, w)) * f (v (x, w) e)
      ∂μ :=
    rfl
  have hm : Measurable (trN K ρ φ μ r e f) := by
    rw [hform]
    have h1 : Measurable fun p : ℝ × PathC K => wW K ρ φ (Ioc r e) e (v p) * f (v p e) :=
      (hWm.comp hvc.measurable).mul (hfm.comp (Continuous.measurable (by fun_prop)))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hbd : ∀ x, |trN K ρ φ μ r e f x| ≤ (Real.exp A * M * ∫ w, Real.exp ((2 + c) * 2 * ‖w‖) ∂μ)
      * Real.exp ((2 + c) * |x|) := by
    intro x
    have hi := ((hμ.exp_norm ((2 + c) * 2)).const_mul (Real.exp A * M)).mul_const
      (Real.exp ((2 + c) * |x|))
    rw [← integral_const_mul, ← integral_mul_const, hform]
    have h := norm_integral_le_of_norm_le (f := fun w : PathC K =>
      wW K ρ φ (Ioc r e) e (v (x, w)) * f (v (x, w) e)) hi (Eventually.of_forall fun w => ?_)
    · rwa [Real.norm_eq_abs] at h
    · have h1 := hvn (x, w)
      have h2 := (v (x, w)).norm_coe_le_norm e
      rw [Real.norm_eq_abs] at h2
      simp only at h1
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ Real.exp (A + 2 * ‖v (x, w)‖) * (M * Real.exp (c * ‖v (x, w)‖)) :=
            mul_le_mul (hA _) ((hb _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left h2 hc)) hM)) (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp A * M * Real.exp ((2 + c) * ‖v (x, w)‖) := by
            rw [add_mul, Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp A * M * Real.exp ((2 + c) * (2 * ‖w‖ + |x|)) := by gcongr
        _ = _ := by rw [mul_add, Real.exp_add, ← mul_assoc (2 + c)]; ring
  have hφm : Measurable (φ r) := (cφ.comp (continuous_const.prodMk continuous_id)).measurable
  have hhm : Measurable (trH K ρ φ μ r e f) := hm.mul ((hφm.const_mul _).neg.exp)
  have hhb : ExpBound (trH K ρ φ μ r e f) := by
    refine ⟨(Real.exp A * M * ∫ w, Real.exp ((2 + c) * 2 * ‖w‖) ∂μ) * Real.exp C, (2 + c) + 1,
      ?_, by positivity, fun x => ?_⟩
    · have : 0 ≤ ∫ w, Real.exp ((2 + c) * 2 * ‖w‖) ∂μ := integral_nonneg fun _ =>
        (Real.exp_pos _).le
      positivity
    have h1 : Real.exp (-(distFun ρ r * φ r x)) ≤ Real.exp C * Real.exp |x| := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
      rw [abs_mul, abs_of_nonneg (distFun_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one _)).trans (hC r r.2 x)
    rw [trH, abs_mul, Real.abs_exp]
    have h2 : Real.exp ((2 + c + 1) * |x|) = Real.exp ((2 + c) * |x|) * Real.exp |x| := by
      rw [← Real.exp_add]; ring_nf
    calc _ ≤ _ := mul_le_mul (hbd x) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hbd x))
      _ = _ := by rw [h2]; ring
  simpa only [zero_add] using (StartAt.zero r).expGrowth_comp hhm hhb r

/-- The Markov property in the form of a conditional expectation:
`E[D G f(w_K)] = E[D G f̂(w_r)]` for `G` a function of the path up to `r`. -/
theorem markov_trH {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {G : PathC K → ℝ} (hG : ExpGrowth G)
    (hGr : ∀ w, G (stop r w) = G w) {f : ℝ → ℝ} (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * G w * f (w e) ∂μ
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (G w * trH K ρ φ μ r e f (w r)) ∂μ := by
  have hhr := expGrowth_trH hK hsupp sol hμ r e hfm hfb
  have h2 := markov hK hsupp sol hμ he hG hGr hfm hfb
  have h3 := markov hK hsupp sol hμ he (hG.mul hhr)
    (ExpGrowth.past_mul (G := fun w => trH K ρ φ μ r e f (w r)) hGr fun w => by simp)
    (f := fun _ => 1) measurable_const ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp⟩
  simp only [mul_one] at h3
  rw [h2, h3]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h4 : Real.exp (-(distFun ρ r * φ r (w r))) * Real.exp (distFun ρ r * φ r (w r)) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [trN_one hK hsupp sol hμ he, trH]
  linear_combination (-(intW K ρ φ (Iic r) (fun _ => 0) w * G w * trN K ρ φ μ r e f (w r))) * h4

end

end KacSpinGlass.General
