-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BrownianTent
public import KacSpinGlass.Limit.BrownianLaw
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A Brownian motion exists

`exists_isBrownianReal`: there is a probability space with a process that is a Brownian motion in
the sense of Mathlib's `IsBrownianReal`. Mathlib v4.35.0 has the definition, but no existence proof.

On independent standard Gaussian variables `ω ⟨n, k⟩` put

`bridge u = ∑ n, ∑ k < 2 ^ n, 2 ^ (-n / 2) * tent (2 ^ n u - k) * ω ⟨n, k⟩`,

which is a Brownian bridge on `[0, 1]`, and `brownian t = (1 + t) * bridge (t / (1 + t))`, `t ≥ 0`.
* Paths: fourth moments give `|ω ⟨n, k⟩| ≤ C (4 / 3) ^ n` almost surely for all `k < 2 ^ n`, so the
  series converges uniformly (`ae_goodPath`, `continuous_bridge`).
* Law: the covariance of the bridge is the sum over the tents (`tendsto_bridgeCov`), and
  `(1 + s) (1 + t) bridgeCov (s / (1 + s)) (t / (1 + t)) = min s t`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal

/-- The index of a dyadic tent: its level `n` and its position `k`. -/
abbrev DyadicIdx : Type := (_ : ℕ) × ℕ

/-- The tents of the levels below `N`. -/
def levelIdx (N : ℕ) : Finset DyadicIdx := (range N).sigma fun n => range (2 ^ n)

/-- The normalized dyadic tent. -/
noncomputable def schauder (p : DyadicIdx) (u : ℝ) : ℝ :=
  (√2)⁻¹ ^ p.1 * tent (2 ^ p.1 * u - p.2)

/-- The part of level `n` of the series. -/
noncomputable def bridgeLevel (n : ℕ) (u : ℝ) (ω : DyadicIdx → ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ n), schauder ⟨n, k⟩ u * ω ⟨n, k⟩

/-- The Brownian bridge on `[0, 1]`. -/
noncomputable def bridge (u : ℝ) (ω : DyadicIdx → ℝ) : ℝ := ∑' n, bridgeLevel n u ω

/-- Brownian motion on the half line. -/
noncomputable def brownian (t : ℝ≥0) (ω : DyadicIdx → ℝ) : ℝ :=
  (1 + (t : ℝ)) * bridge (t / (1 + t)) ω

/-! ## Uniform convergence of the series -/

/-- The bound for the Gaussian variables that makes the series converge uniformly. -/
def GoodPath (ω : DyadicIdx → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, ∀ k ∈ range (2 ^ n), |ω ⟨n, k⟩| ≤ C * (4 / 3) ^ n

lemma schauder_nonneg (p : DyadicIdx) (u : ℝ) : 0 ≤ schauder p u :=
  mul_nonneg (by positivity) (tent_nonneg _)

lemma continuous_schauder (p : DyadicIdx) : Continuous (schauder p) :=
  continuous_const.mul (continuous_tent.comp (by fun_prop))

lemma continuous_bridgeLevel (n : ℕ) (ω : DyadicIdx → ℝ) :
    Continuous fun u => bridgeLevel n u ω :=
  continuous_finsetSum _ fun _ _ => (continuous_schauder _).mul continuous_const

lemma sum_schauder (n : ℕ) (u : ℝ) :
    ∑ k ∈ range (2 ^ n), schauder ⟨n, k⟩ u = (√2)⁻¹ ^ n * tentSum n u := by
  simp only [schauder, tentSum, mul_sum]

lemma abs_bridgeLevel_le {ω : DyadicIdx → ℝ} {C : ℝ}
    (h : ∀ n, ∀ k ∈ range (2 ^ n), |ω ⟨n, k⟩| ≤ C * (4 / 3) ^ n) (n : ℕ) (u : ℝ) :
    ‖bridgeLevel n u ω‖ ≤ C / 2 * ((√2)⁻¹ * (4 / 3)) ^ n := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 0 (by simp))
  calc ‖bridgeLevel n u ω‖
      ≤ ∑ k ∈ range (2 ^ n), ‖schauder ⟨n, k⟩ u * ω ⟨n, k⟩‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (2 ^ n), schauder ⟨n, k⟩ u * (C * (4 / 3) ^ n) := by
        refine sum_le_sum fun k hk => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (schauder_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (h n k hk) (schauder_nonneg _ _)
    _ = (√2)⁻¹ ^ n * (C * (4 / 3) ^ n) * tentSum n u := by
        rw [← sum_mul, sum_schauder]
        ring
    _ ≤ (√2)⁻¹ ^ n * (C * (4 / 3) ^ n) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (tentSum_le_half n u) (by positivity)
    _ = C / 2 * ((√2)⁻¹ * (4 / 3)) ^ n := by
        rw [mul_pow]
        ring

lemma ratio_lt_one : (√2)⁻¹ * (4 / 3) < 1 := by
  have h : (4 / 3 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [inv_mul_eq_div, div_lt_one (by positivity)]
  exact h

lemma summable_bound (C : ℝ) : Summable fun n : ℕ => C / 2 * ((√2)⁻¹ * (4 / 3)) ^ n :=
  (summable_geometric_of_lt_one (by positivity) ratio_lt_one).mul_left _

/-- On good paths the bridge is continuous. -/
lemma continuous_bridge {ω : DyadicIdx → ℝ} (hω : GoodPath ω) :
    Continuous fun u => bridge u ω := by
  obtain ⟨C, h⟩ := hω
  exact continuous_tsum (fun n => continuous_bridgeLevel n ω) (summable_bound C)
    (abs_bridgeLevel_le h)

/-- On good paths the partial sums converge. -/
lemma tendsto_bridge {ω : DyadicIdx → ℝ} (hω : GoodPath ω) (u : ℝ) :
    Tendsto (fun N => ∑ n ∈ range N, bridgeLevel n u ω) atTop (𝓝 (bridge u ω)) := by
  obtain ⟨C, h⟩ := hω
  exact (Summable.of_norm_bounded (summable_bound C)
    fun n => abs_bridgeLevel_le h n u).hasSum.tendsto_sum_nat

/-- On good paths Brownian motion is continuous. -/
lemma continuous_brownian {ω : DyadicIdx → ℝ} (hω : GoodPath ω) :
    Continuous fun t => brownian t ω := by
  have h1 : Continuous fun t : ℝ≥0 => (t : ℝ) / (1 + t) :=
    NNReal.continuous_coe.div (by fun_prop) fun t => by positivity
  exact (by fun_prop : Continuous fun t : ℝ≥0 => 1 + (t : ℝ)).mul ((continuous_bridge hω).comp h1)

/-! ## Almost all paths are good -/

/-- The weighted fourth powers of level `n`. -/
noncomputable def quartic (n : ℕ) (ω : DyadicIdx → ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ n), (81 / 256) ^ n * ω ⟨n, k⟩ ^ 4

lemma quartic_nonneg (n : ℕ) (ω : DyadicIdx → ℝ) : 0 ≤ quartic n ω :=
  sum_nonneg fun _ _ => by positivity

lemma measurable_quartic (n : ℕ) : Measurable (quartic n) :=
  Finset.measurable_sum _ fun _ _ => by fun_prop

lemma integrable_pow_four : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  exact h.congr (ae_of_all _ fun x => (by decide : Even 4).pow_abs x)

lemma integrable_coord_pow (p : DyadicIdx) :
    Integrable (fun ω : DyadicIdx → ℝ => ω p ^ 4) (stdGaussProd DyadicIdx) :=
  (measurePreserving_eval_infinitePi (fun _ : DyadicIdx => gaussianReal 0 1)
    p).integrable_comp_of_integrable integrable_pow_four

lemma integral_coord_pow (p : DyadicIdx) :
    ∫ ω, ω p ^ 4 ∂(stdGaussProd DyadicIdx) = ∫ x, x ^ 4 ∂(gaussianReal 0 1) :=
  (hasLaw_coord p).integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)

lemma integrable_quartic (n : ℕ) : Integrable (quartic n) (stdGaussProd DyadicIdx) :=
  integrable_finsetSum _ fun _ _ => (integrable_coord_pow _).const_mul _

lemma integral_quartic (n : ℕ) :
    ∫ ω, quartic n ω ∂(stdGaussProd DyadicIdx)
      = (81 / 128) ^ n * ∫ x, x ^ 4 ∂(gaussianReal 0 1) := by
  simp only [quartic]
  rw [integral_finsetSum _ fun _ _ => (integrable_coord_pow _).const_mul _]
  simp only [integral_const_mul, integral_coord_pow, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow]
  norm_num

lemma lintegral_quartic (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (quartic n ω) ∂(stdGaussProd DyadicIdx)
      = ENNReal.ofReal ((81 / 128) ^ n * ∫ x, x ^ 4 ∂(gaussianReal 0 1)) := by
  rw [← integral_quartic, ofReal_integral_eq_lintegral_ofReal (integrable_quartic n)
    (ae_of_all _ (quartic_nonneg n))]

lemma ae_tsum_quartic_lt_top :
    ∀ᵐ ω ∂(stdGaussProd DyadicIdx), ∑' n, ENNReal.ofReal (quartic n ω) < ∞ := by
  have hm (n : ℕ) : Measurable fun ω => ENNReal.ofReal (quartic n ω) :=
    (measurable_quartic n).ennreal_ofReal
  refine ae_lt_top (Measurable.tsum hm) ?_
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  simp only [lintegral_quartic]
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).tsum_ofReal_ne_top

/-- Fourth powers control the size: `x ≤ 1 + D` when `x ^ 4 ≤ D`. -/
lemma le_one_add_of_pow_four_le {x D : ℝ} (h : x ^ 4 ≤ D) : x ≤ 1 + D := by
  have h0 : 0 ≤ x ^ 4 := by positivity
  rcases le_total x 1 with h1 | h1
  · linarith
  · linarith [le_self_pow₀ h1 (by norm_num : 4 ≠ 0)]

lemma goodPath_of_quartic {ω : DyadicIdx → ℝ} {D : ℝ} (h : ∀ n, quartic n ω ≤ D) : GoodPath ω := by
  refine ⟨1 + D, fun n k hk => ?_⟩
  have h1 : (81 / 256 : ℝ) ^ n * ω ⟨n, k⟩ ^ 4 ≤ D :=
    (single_le_sum (f := fun k => (81 / 256 : ℝ) ^ n * ω ⟨n, k⟩ ^ 4)
      (fun _ _ => by positivity) hk).trans (h n)
  have h2 : (|ω ⟨n, k⟩| * (3 / 4) ^ n) ^ 4 ≤ D := by
    refine le_of_eq_of_le ?_ h1
    have h4 : |ω ⟨n, k⟩| ^ 4 = ω ⟨n, k⟩ ^ 4 := (by decide : Even 4).pow_abs _
    rw [mul_pow, h4, ← pow_mul, mul_comm n 4, pow_mul, mul_comm]
    norm_num
  have h3 := le_one_add_of_pow_four_le h2
  have h5 : |ω ⟨n, k⟩| = |ω ⟨n, k⟩| * (3 / 4) ^ n * (4 / 3) ^ n := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [h5]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- Almost all paths are good. -/
lemma ae_goodPath : ∀ᵐ ω ∂(stdGaussProd DyadicIdx), GoodPath ω := by
  filter_upwards [ae_tsum_quartic_lt_top] with ω hω
  refine goodPath_of_quartic (D := (∑' n, ENNReal.ofReal (quartic n ω)).toReal) fun n => ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hω.ne]
  exact ENNReal.le_tsum (f := fun n => ENNReal.ofReal (quartic n ω)) n

/-! ## The covariance -/

lemma sum_levelIdx (N : ℕ) (f : DyadicIdx → ℝ) :
    ∑ p ∈ levelIdx N, f p = ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), f ⟨n, k⟩ :=
  sum_sigma _ _ _

lemma sum_schauder_mul (n : ℕ) (u v : ℝ) :
    ∑ k ∈ range (2 ^ n), schauder ⟨n, k⟩ u * schauder ⟨n, k⟩ v
      = (1 / 2) ^ n * levelSum (fun x y => tent x * tent y) n u v := by
  have h2 : (√2)⁻¹ ^ n * (√2)⁻¹ ^ n = (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [levelSum, mul_sum, ← h2]
  refine sum_congr rfl fun k _ => ?_
  simp only [schauder]
  ring

/-- The change of time from the bridge to Brownian motion, ordered case. -/
lemma bridgeCov_time_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + s) * (1 + t) * bridgeCov (s / (1 + s)) (t / (1 + t)) = s := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + t := by linarith
  rw [bridgeCov_of_le (by positivity) ((div_le_div_iff₀ h1 h2).2 (by nlinarith))
    ((div_le_one h2).2 (by linarith))]
  field_simp
  ring

/-- The change of time from the bridge to Brownian motion. -/
lemma bridgeCov_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 + s) * (1 + t) * bridgeCov (s / (1 + s)) (t / (1 + t)) = min s t := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, bridgeCov_time_of_le hs h]
  · rw [min_eq_right h, bridgeCov_comm, mul_comm (1 + s), bridgeCov_time_of_le ht h]

/-- The coefficients of Brownian motion at time `t`. -/
noncomputable def brownianCoef (t : ℝ≥0) (p : DyadicIdx) : ℝ :=
  (1 + (t : ℝ)) * schauder p (t / (1 + t))

lemma tendsto_brownianCoef (s t : ℝ≥0) :
    Tendsto (fun N => ∑ p ∈ levelIdx N, brownianCoef s p * brownianCoef t p) atTop
      (𝓝 (min (s : ℝ) t)) := by
  rw [← bridgeCov_time (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)]
  refine ((tendsto_bridgeCov _ _).const_mul _).congr fun N => ?_
  rw [sum_levelIdx, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_schauder_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [brownianCoef]
  ring

lemma tendsto_brownian {ω : DyadicIdx → ℝ} (hω : GoodPath ω) (t : ℝ≥0) :
    Tendsto (fun N => ∑ p ∈ levelIdx N, brownianCoef t p * ω p) atTop (𝓝 (brownian t ω)) := by
  refine ((tendsto_bridge hω _).const_mul _).congr fun N => ?_
  rw [sum_levelIdx, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [bridgeLevel, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [brownianCoef]
  ring

/-! ## The theorem -/

/-- The process `brownian` is a Brownian motion. -/
theorem isBrownianReal_brownian : IsBrownianReal brownian (stdGaussProd DyadicIdx) where
  toIsPreBrownianReal := isPreBrownianReal_of_series
    (fun t => ae_goodPath.mono fun _ hω => tendsto_brownian hω t) tendsto_brownianCoef
  cont := ae_goodPath.mono fun _ hω => continuous_brownian hω

/-- **A Brownian motion exists.** -/
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal B P :=
  ⟨DyadicIdx → ℝ, inferInstance, stdGaussProd DyadicIdx, brownian, inferInstance,
    isBrownianReal_brownian⟩

end KacSpinGlass.Limit
