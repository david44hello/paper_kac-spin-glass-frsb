-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ScalarInput
public import KacSpinGlass.Limit.ScalarFromHorizon
public import KacSpinGlass.Limit.ScalarFromPair

/-!
# The scalar input, from the solution of the Parisi equation

`exists_scalarInput` proves every field of `ScalarInput` from a solution of the Parisi equation on
`[0, β²]`, a Brownian motion, and three facts about the Parisi measure in density form: the strict
inequality and the equality for the radial function, and the countability of the solutions of
`E[u(β² s, X_{β² s})²] = s` in `(Q, 1)`.

* `magLaw` is the law of the magnetization `u(t, X_t)`.
* For the level `S ∈ [Q, 1]` all objects use the end point `K = β² S` and the solution
  `φ - (β² - K) / 2` of `horizonSolution`. The constant cancels in every expectation.
* All bounds that must be uniform in `q`, `S`, `r` come from the martingale property on `[0, β²]`:
  `E[D_t g(w_t)] = E[D g(w_t)] ≤ E[D G(‖w‖)]`, and the last integral does not depend on `t`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal ENNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-! ### The law of one magnetization -/

/-- The law of `u(t, X_t)`, written with the density `D_t`. -/
noncomputable def magLaw (K : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (t : Icc (0 : ℝ) K) : Measure ℝ :=
  (μ.withDensity fun w => ENNReal.ofReal (densAt K ρ φ t w)).map fun w => u t (w t)

theorem densAt_nonneg (t : Icc (0 : ℝ) K) (w : PathC K) : 0 ≤ densAt K ρ φ t w :=
  (Real.exp_pos _).le

theorem measurable_artanh' : Measurable Real.artanh := by
  unfold Real.artanh
  exact ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)).sqrt.log

/-- `|artanh z| ≤ y + 1` if `exp (-2y) ≤ 1 - |z|`. -/
theorem abs_artanh_le {y z : ℝ} (h : Real.exp (-2 * y) ≤ 1 - |z|) : |Real.artanh z| ≤ y + 1 := by
  have h0 := Real.exp_pos (-2 * y)
  have h1 := le_abs_self z
  have h2 := neg_le_abs z
  have hz1 : 0 < 1 - z := by linarith
  have hz2 : 0 < 1 + z := by linarith
  have h3 : ∀ x : ℝ, Real.exp (-2 * y) ≤ x → x ≤ 2 → -(2 * y) ≤ Real.log x ∧ Real.log x ≤ 1 := by
    intro x hx hx2
    have hx0 := h0.trans_le hx
    constructor
    · have h4 := Real.log_le_log h0 hx
      rw [Real.log_exp] at h4
      linarith
    · linarith [Real.log_le_sub_one_of_pos hx0]
  obtain ⟨a1, a2⟩ := h3 (1 - z) (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := h3 (1 + z) (by linarith) (by linarith)
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩, Real.log_div hz2.ne' hz1.ne', abs_le]
  constructor <;> linarith

/-- `(u artanh u)² ≤ exp (2|x|)` at `u = u(t, x)`. -/
theorem sq_mul_artanh_le (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) (x : ℝ) :
    (u t x * Real.artanh (u t x)) ^ 2 ≤ Real.exp (2 * |x|) := by
  have h1 := abs_artanh_le (sol.exp_le_one_sub_abs ht x)
  have h2 := (sol.abs_u_lt t ht x).le
  have h3 : |u t x * Real.artanh (u t x)| ≤ Real.exp |x| := by
    rw [abs_mul]
    calc _ ≤ 1 * (|x| + 1) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact Real.add_one_le_exp _
  have h4 : Real.exp (2 * |x|) = Real.exp |x| ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1
  rw [h4, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

section Mag

variable {μ : Measure (PathC K)} (hK : 0 < K) [IsProbabilityMeasure ρ]
  (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃)
include hK hsupp sol

omit hK [IsProbabilityMeasure ρ] hsupp in
theorem measurable_u_eval (t : Icc (0 : ℝ) K) : Measurable fun w : PathC K => u t (w t) :=
  (sol.strictMono_u t.2).monotone.measurable.comp (Continuous.measurable (by fun_prop))

theorem integral_magLaw (t : Icc (0 : ℝ) K) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂magLaw K ρ φ u μ t = ∫ w, densAt K ρ φ t w * f (u t (w t)) ∂μ := by
  rw [magLaw, integral_map (measurable_u_eval sol t).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (expGrowth_densAt hK hsupp sol t).1.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (densAt_nonneg t w), smul_eq_mul]

theorem integrable_magLaw (t : Icc (0 : ℝ) K) {f : ℝ → ℝ} (hf : Measurable f)
    (h : Integrable (fun w => densAt K ρ φ t w * f (u t (w t))) μ) :
    Integrable f (magLaw K ρ φ u μ t) := by
  rw [magLaw, integrable_map_measure hf.aestronglyMeasurable
      (measurable_u_eval sol t).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (expGrowth_densAt hK hsupp sol t).1.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (densAt_nonneg t w)]

omit hK [IsProbabilityMeasure ρ] hsupp in
theorem ae_magLaw (t : Icc (0 : ℝ) K) : ∀ᵐ z ∂magLaw K ρ φ u μ t, |z| < 1 := by
  rw [magLaw, ae_map_iff (measurable_u_eval sol t).aemeasurable
    (measurableSet_lt (by fun_prop) measurable_const)]
  exact Eventually.of_forall fun w => sol.abs_u_lt t t.2 _

variable (hμ : PathLaw K μ)
include hμ

theorem isProbabilityMeasure_magLaw (t : Icc (0 : ℝ) K) :
    IsProbabilityMeasure (magLaw K ρ φ u μ t) := by
  have h1 := integral_magLaw hK hsupp sol (μ := μ) t (f := fun _ => 1) measurable_const
  have h2 := dens_tower hK hsupp sol hμ (t := t) (e := ⟨K, hK.le, le_rfl⟩) rfl (ExpGrowth.const 1)
    fun _ => rfl
  rw [← h2] at h1
  simp only [mul_one, integral_dens hK hsupp sol hμ (e := ⟨K, hK.le, le_rfl⟩) rfl, integral_const,
    smul_eq_mul] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩

omit [IsProbabilityMeasure ρ] hK hsupp sol hμ in
theorem expGrowth_exp_norm' {c : ℝ} (hc : 0 ≤ c) :
    ExpGrowth fun w : PathC K => Real.exp (c * ‖w‖) :=
  ExpGrowth.exp_of_le (by fun_prop) (A := 0) hc fun w => by simp

/-- A bound for `E[D_t g]` that does not depend on the time `t`. -/
theorem integral_densAt_le (t e : Icc (0 : ℝ) K) (he : (e : ℝ) = K) {c : ℝ} (hc : 0 ≤ c)
    {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgm : Measurable fun w : PathC K => g (w t))
    (hg : ∀ x, g x ≤ Real.exp (c * |x|)) :
    Integrable (fun w => densAt K ρ φ t w * g (w t)) μ ∧
      ∫ w, densAt K ρ φ t w * g (w t) ∂μ
        ≤ ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * Real.exp (c * ‖w‖) ∂μ := by
  have h1 : ∀ w : PathC K, g (w t) ≤ Real.exp (c * ‖w‖) := fun w => by
    refine (hg _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))
    simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm t
  have hG : ExpGrowth fun w : PathC K => g (w t) :=
    (expGrowth_exp_norm' hc).of_abs_le hgm fun w => by
      rw [abs_of_nonneg (hg0 _), Real.abs_exp]; exact h1 w
  refine ⟨((expGrowth_densAt hK hsupp sol t).mul hG).integrable hμ, ?_⟩
  rw [← dens_tower hK hsupp sol hμ he hG fun w => by simp]
  have hD := expGrowth_dens hK hsupp sol he
  exact integral_mono ((hD.mul hG).integrable hμ)
    ((hD.mul (expGrowth_exp_norm' hc)).integrable hμ) fun w =>
      mul_le_mul_of_nonneg_left (h1 w) (Real.exp_pos _).le

end Mag

/-! ### Continuity in `θ` -/

theorem abs_sinh_le_scalar (z : ℝ) : |Real.sinh z| ≤ Real.exp |z| := by
  have h1 : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.2 (le_abs_self z)
  have h2 : Real.exp (-z) ≤ Real.exp |z| := Real.exp_le_exp.2 (neg_le_abs z)
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith [Real.exp_pos z, Real.exp_pos (-z), Real.exp_pos |z|]

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `θ ↦ C_θ(t)`, `f = sinh(θ ·)`, is continuous. -/
theorem continuous_scalarC_theta (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) :
    Continuous fun θ => scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hD := expGrowth_dens hK hsupp sol (e := e) rfl
  have hu := measurable_u_eval sol ⟨t, ht⟩
  have h1 : (fun θ => scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t) = fun θ =>
      ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u t (w ⟨t, ht⟩) * Real.sinh (θ * w e)
        ∂P.map W :=
    funext fun θ => scalarC_eq hK.le hsupp sol hWm hW (f := fun x => Real.sinh (θ * x))
      (by fun_prop) ⟨t, ht⟩
  rw [h1, continuous_iff_continuousAt]
  intro θ₀
  refine continuousAt_of_dominated (bound := fun w => dens (rhoT K ρ) e (fun s x => φ s x) w
    * Real.exp ((|θ₀| + 1) * ‖w‖)) (Eventually.of_forall fun θ => ?_) ?_
    ((hD.mul (expGrowth_exp_norm' (by positivity))).integrable hμ)
    (Eventually.of_forall fun w => Continuous.continuousAt (by fun_prop))
  · exact ((hD.1.mul hu).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds θ₀ one_pos] with θ hθ
    refine Eventually.of_forall fun w => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have h2 : |θ| ≤ |θ₀| + 1 := by linarith [abs_sub_abs_le_abs_sub θ θ₀]
    have h3 := w.norm_coe_le_norm e
    have h4 : |Real.sinh (θ * w e)| ≤ Real.exp ((|θ₀| + 1) * ‖w‖) := by
      refine (abs_sinh_le_scalar _).trans (Real.exp_le_exp.2 ?_)
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h5 : 0 ≤ dens (rhoT K ρ) e (fun s x => φ s x) w := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h5]
    exact mul_le_mul (mul_le_of_le_one_right h5 (sol.abs_u_lt t ht _).le) h4 (abs_nonneg _) h5

end Omega

/-! ### The image of the Parisi measure -/

theorem isProbabilityMeasure_covTime (β : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (covTime β μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem ae_covTime (β : ℝ) {Q S : ℝ} (hQS : Q ≤ S) {μ : Measure ℝ} (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 Q) :
    ∀ᵐ t ∂covTime β μ, t ∈ Icc 0 (β ^ 2 * S) := by
  refine (ae_map_iff (p := fun t => t ∈ Icc 0 (β ^ 2 * S)) (by fun_prop) measurableSet_Icc).2 ?_
  filter_upwards [hsupp] with t ht
  exact ⟨mul_nonneg (sq_nonneg β) ht.1,
    mul_le_mul_of_nonneg_left (ht.2.trans hQS) (sq_nonneg β)⟩

/-! ### The scalar input -/

section Main

variable {β Q : ℝ} {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The solution with the end point `β² S`. -/
noncomputable def levelPhi (β : ℝ) (φ : ℝ → ℝ → ℝ) (S t x : ℝ) : ℝ :=
  φ t x - (β ^ 2 - β ^ 2 * S) / 2

theorem levelSolution (hβ : 0 < β) (hQ : Q ∈ Ioc (0 : ℝ) 1) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 Q)
    (sol : ParisiSolution (β ^ 2) (covTime β μ) φ u V φ₃) {S : ℝ} (hS : S ∈ Icc Q 1) :
    ParisiSolution (β ^ 2 * S) (covTime β μ) (levelPhi β φ S) u V φ₃ := by
  have := isProbabilityMeasure_covTime β μ
  have hβ2 : 0 < β ^ 2 := by positivity
  exact horizonSolution hβ2 sol
    ⟨mul_pos hβ2 (hQ.1.trans_le hS.1), mul_le_of_le_one_right hβ2.le hS.2⟩ (ae_covTime β hS.1 hsupp)

/-- The pair laws at all levels `S ∈ [Q, 1]`. -/
theorem exists_levelPair (hβ : 0 < β) (hQ : Q ∈ Ioc (0 : ℝ) 1) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 Q)
    (sol : ParisiSolution (β ^ 2) (covTime β μ) φ u V φ₃) (hB : IsBrownianReal B P) :
    ∃ p : ℝ → ℝ → Measure (ℝ × ℝ), ∀ S ∈ Icc Q 1, ∀ x, |x| ≤ β ^ 2 * S →
      PairFacts (β ^ 2 * S) (covTime β μ) (levelPhi β φ S) u P B x (p S x) := by
  have := isProbabilityMeasure_covTime β μ
  have h : ∀ S, ∃ p : ℝ → Measure (ℝ × ℝ), S ∈ Icc Q 1 → ∀ x, |x| ≤ β ^ 2 * S →
      PairFacts (β ^ 2 * S) (covTime β μ) (levelPhi β φ S) u P B x (p x) := by
    intro S
    by_cases hS : S ∈ Icc Q 1
    · have hK : 0 < β ^ 2 * S := mul_pos (by positivity) (hQ.1.trans_le hS.1)
      obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
      exact ⟨_, fun _ x hx => pairFacts_signedPairLaw hB hK (ae_covTime β hS.1 hsupp)
        (levelSolution hβ hQ hsupp sol hS) hWm hW hx⟩
    · exact ⟨fun _ => 0, fun h => absurd h hS⟩
  choose p hp using h
  exact ⟨p, fun S hS => hp S hS⟩

/-- **The scalar input.** All fields of `ScalarInput` hold for the coefficients `densOne`, `densTwo`
of a solution of the Parisi equation, given the facts `hlt`, `heq`, `hcount` about the measure. -/
theorem exists_scalarInput {β Q : ℝ} (hβ : 0 < β) (hQ : Q ∈ Ioc (0 : ℝ) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 Q) {φ u V φ₃ : ℝ → ℝ → ℝ}
    (sol : ParisiSolution (β ^ 2) (covTime β μ) φ u V φ₃) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hlt : ∀ q ∈ Ico (0 : ℝ) Q, β ^ 2 * q - diffE (covTime β μ) φ P B 0 0 (β ^ 2 * q)
        (fun y => u (β ^ 2 * q) y * Real.artanh (u (β ^ 2 * q) y)) < β ^ 2 * ∫ t, t ^ 2 ∂μ)
    (heq : ∀ q ∈ Icc Q 1, β ^ 2 * q - diffE (covTime β μ) φ P B 0 0 (β ^ 2 * q)
        (fun y => u (β ^ 2 * q) y * Real.artanh (u (β ^ 2 * q) y)) = β ^ 2 * ∫ t, t ^ 2 ∂μ)
    (hcount : {s | s ∈ Ioo Q 1 ∧ densOne β (covTime β μ) φ u P B 2 s = s}.Countable) :
    ∃ nu pair C, ScalarInput β Q μ (densOne β (covTime β μ) φ u P B)
      (densTwo β (covTime β μ) φ u P B) nu pair C := by
  have hρ := isProbabilityMeasure_covTime β μ
  have hK : 0 < β ^ 2 := by positivity
  have hs₀ : ∀ᵐ t ∂covTime β μ, t ∈ Icc 0 (β ^ 2) := by
    simpa only [mul_one] using ae_covTime β hQ.2 hsupp
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  obtain ⟨p, hp⟩ := exists_levelPair hβ hQ hsupp sol hB
  set ρ := covTime β μ with hρd
  set e : Icc (0 : ℝ) (β ^ 2) := ⟨β ^ 2, hK.le, le_rfl⟩ with he
  -- the time `β² q`
  have hqI : ∀ q ∈ Icc (0 : ℝ) 1, β ^ 2 * q ∈ Icc 0 (β ^ 2) := fun q hq =>
    ⟨mul_nonneg hK.le hq.1, mul_le_of_le_one_right hK.le hq.2⟩
  set nu : ℝ → Measure ℝ := fun q =>
    magLaw (β ^ 2) ρ φ u (P.map W) (projIcc 0 (β ^ 2) hK.le (β ^ 2 * q)) with hnu
  have hnuq : ∀ q (hq : q ∈ Icc (0 : ℝ) 1),
      nu q = magLaw (β ^ 2) ρ φ u (P.map W) ⟨β ^ 2 * q, hqI q hq⟩ := fun q hq => by
    simp only [hnu, projIcc_of_mem hK.le (hqI q hq)]
  have hnuE : ∀ q ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℝ, Measurable f → ∫ z, f z ∂nu q
      = diffE ρ φ P B 0 0 (β ^ 2 * q) fun y => f (u (β ^ 2 * q) y) := by
    intro q hq f hf
    rw [hnuq q hq, integral_magLaw hK hs₀ sol _ hf]
    have hm : Measurable fun w : PathC (β ^ 2) =>
        f (u (β ^ 2 * q) (w ⟨β ^ 2 * q, hqI q hq⟩)) :=
      hf.comp (measurable_u_eval sol ⟨β ^ 2 * q, hqI q hq⟩)
    exact (diffE_zero hs₀ sol hK hB hWm hW ⟨β ^ 2 * q, hqI q hq⟩
      (g := fun y => f (u (β ^ 2 * q) y)) hm).symm
  have hart : Measurable fun z => z * Real.artanh z := measurable_id.mul measurable_artanh'
  -- the levels
  have hQ1 : ∀ S ∈ Icc Q 1, S ∈ Icc (0 : ℝ) 1 := fun S hS => ⟨hQ.1.le.trans hS.1, hS.2⟩
  have hKS : ∀ S ∈ Icc Q 1, 0 < β ^ 2 * S := fun S hS => mul_pos hK (hQ.1.trans_le hS.1)
  have hsS : ∀ S ∈ Icc Q 1, ∀ᵐ t ∂ρ, t ∈ Icc 0 (β ^ 2 * S) := fun S hS =>
    ae_covTime β hS.1 hsupp
  have hsol := fun S (hS : S ∈ Icc Q 1) => levelSolution hβ hQ hsupp sol hS
  have habs : ∀ r : ℝ, |β ^ 2 * r| = β ^ 2 * |r| := fun r => by rw [abs_mul, abs_of_pos hK]
  have hr : ∀ S r : ℝ, |r| ≤ S → |β ^ 2 * r| ≤ β ^ 2 * S := fun S r h => by
    rw [habs]; exact mul_le_mul_of_nonneg_left h hK.le
  have hlev : ∀ S ∈ Icc Q 1, ∀ r x : ℝ, 0 ≤ r → r ≤ β ^ 2 * S → ∀ g : ℝ → ℝ,
      diffE ρ (levelPhi β φ S) P B r x (β ^ 2 * S) g = diffE ρ φ P B r x (β ^ 2 * S) g :=
    fun S hS r x h0 h1 g => diffE_sub_const hs₀ sol hW h0 h1 (hqI S (hQ1 S hS)).2 x _ g
  refine ⟨nu, fun S r => p S (β ^ 2 * r), fun S θ t =>
    scalarC (β ^ 2 * S) ρ (levelPhi β φ S) u P B (fun x => Real.sinh (θ * x)) t, ?_⟩
  exact
    { beta_pos := hβ
      top_mem := hQ
      prob := inferInstance
      supp := hsupp
      nu_prob := fun q hq => by
        rw [hnuq q hq]; exact isProbabilityMeasure_magLaw hK hs₀ sol hμ _
      nu_mem := fun q hq => by rw [hnuq q hq]; exact ae_magLaw sol _
      nu_moment := fun a _ q hq => hnuE q hq (fun z => z ^ a) (by fun_prop)
      nu_artanh := by
        refine ⟨∫ w, dens (rhoT (β ^ 2) ρ) e (fun s x => φ s x) w * Real.exp (2 * ‖w‖) ∂P.map W,
          fun q hq => ?_⟩
        obtain ⟨h1, h2⟩ := integral_densAt_le hK hs₀ sol hμ ⟨β ^ 2 * q, hqI q hq⟩ e rfl zero_le_two
          (g := fun y => (u (β ^ 2 * q) y * Real.artanh (u (β ^ 2 * q) y)) ^ 2)
          (fun _ => sq_nonneg _)
          ((hart.pow_const 2).comp (measurable_u_eval sol ⟨β ^ 2 * q, hqI q hq⟩))
          (sq_mul_artanh_le sol (hqI q hq))
        rw [hnuq q hq]
        refine ⟨integrable_magLaw hK hs₀ sol _ (hart.pow_const 2) h1, ?_⟩
        rw [integral_magLaw hK hs₀ sol _ (hart.pow_const 2)]
        exact h2
      radial_lt := fun q hq => by
        rw [hnuE q ⟨hq.1, hq.2.le.trans hQ.2⟩ _ hart]; exact hlt q hq
      radial_eq := fun q hq => by rw [hnuE q (hQ1 q hq) _ hart]; exact heq q hq
      countable_fixed := by
        refine (hcount.union (Set.toFinite {Q, 1}).countable).mono ?_
        rintro S ⟨hS, h⟩
        rcases hS.1.eq_or_lt with h1 | h1
        · exact Or.inr (Or.inl h1.symm)
        rcases hS.2.eq_or_lt with h2 | h2
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      pair_prob := fun S hS r h => (hp S hS _ (hr S r h)).prob
      pair_moment := fun S hS r h a b _ => by
        have h0 : 0 ≤ β ^ 2 * |r| := mul_nonneg hK.le (abs_nonneg r)
        have h1 : β ^ 2 * |r| ≤ β ^ 2 * S := mul_le_mul_of_nonneg_left h hK.le
        have h2 : β ^ 2 * r < 0 ↔ r < 0 := by
          constructor <;> intro h3 <;> nlinarith
        have h3 := (hp S hS _ (hr S r h)).moment a b
        simp only [habs, h2, hlev S hS _ _ h0 h1] at h3
        rw [h3, densTwo]
        congr 1
        exact diffE_sub_const hs₀ sol hW le_rfl h0 (h1.trans (hqI S (hQ1 S hS)).2) 0 _ _
      pair_fst := fun S hS r h a _ => by
        rw [(hp S hS _ (hr S r h)).fst a, hlev S hS 0 0 le_rfl (hKS S hS).le]
        rfl
      pair_diag := fun S hS => by
        have h : |S| ≤ S := (abs_of_nonneg (hQ1 S hS).1).le
        exact (hp S hS _ (hr S S h)).diag rfl
      pair_exp := fun c => by
        refine ⟨∫ w, dens (rhoT (β ^ 2) ρ) e (fun s x => φ s x) w
          * Real.exp (2 * |c| * ‖w‖) ∂P.map W, fun S hS r h => ?_⟩
        obtain ⟨h1, h2⟩ := (hp S hS _ (hr S r h)).exp c
        refine ⟨h1, h2.trans ?_⟩
        rw [hlev S hS 0 0 le_rfl (hKS S hS).le]
        have h3 := (integral_densAt_le hK hs₀ sol hμ ⟨β ^ 2 * S, hqI S (hQ1 S hS)⟩ e rfl
          (c := 2 * |c|) (by positivity) (g := fun y => Real.exp (2 * c * |y|))
          (fun _ => (Real.exp_pos _).le) (Continuous.measurable (by fun_prop)) fun y =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_abs_self c) zero_le_two) (abs_nonneg y))).2
        refine le_trans (le_of_eq ?_) h3
        exact diffE_zero hs₀ sol hK hB hWm hW ⟨β ^ 2 * S, hqI S (hQ1 S hS)⟩
          (Continuous.measurable (by fun_prop))
      cross := fun S hS r h θ _ => (hp S hS _ (hr S r h)).cross θ
      crossW := fun S hS r h θ _ => by
        have h1 := (hp S hS _ (hr S r h)).crossW θ
        rw [sign_mul, sign_pos hK, one_mul, habs] at h1
        exact h1
      top_pos := fun S hS θ hθ => scalarC_top_pos' hB (hKS S hS) (hsS S hS) (hsol S hS) hθ
      family := fun S hS => scalarFamily_scalarC hB (hKS S hS) (hsS S hS) (hsol S hS)
      theoremA := fun S hS b hb => theoremAOn_normalized hB (hKS S hS) (hsS S hS) (hsol S hS) hb
      cont_theta := fun S hS t ht =>
        (continuous_scalarC_theta hB (hKS S hS) (hsS S hS) (hsol S hS) ht).continuousOn }

end Main

end KacSpinGlass.Limit
