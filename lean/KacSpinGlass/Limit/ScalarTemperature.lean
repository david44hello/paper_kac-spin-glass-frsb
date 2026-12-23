-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CoefBridge

/-!
# The law of the scalar magnetization determines the inverse temperature

This is Lemma 9.3 of Aronow and Lopatto for the SK model without field. For `t = β² q` the variable
`artanh u(t, X_t)` differs from the Brownian motion `B_t` by a bounded amount (`artanh_sub_le`), so
`E cosh (l artanh |u(t, X_t)|)` grows like `exp (l² t / 2)` (`cosh_mean_bounds`), and this growth
determines `t`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

section OneTemperature

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-- The derivative of the solution is odd. -/
theorem solution_odd (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) (x : ℝ) :
    u t (-x) = -u t x := by
  have h1 : HasDerivAt (fun y => φ t (-y)) (u t (-x) * -1) x :=
    (sol.deriv_phi t ht (-x)).comp x (hasDerivAt_neg x)
  have h2 : (fun y => φ t (-y)) = φ t := funext fun y => sol.even_phi t ht y
  rw [h2] at h1
  have h3 := h1.unique (sol.deriv_phi t ht x)
  linarith

theorem solution_zero (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) :
    u t 0 = 0 := by
  have h := solution_odd sol ht 0
  rw [neg_zero] at h
  linarith

theorem solution_mem (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) (x : ℝ) :
    u t x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (sol.abs_u_lt t ht x)

theorem half_log_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh y = 1 / 2 * (Real.log (1 + y) - Real.log (1 - y)) := by
  rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩,
    Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]

/-- `x - artanh u(t, x)` is nondecreasing. -/
theorem monotone_sub_artanh (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) :
    Monotone fun x => x - 1 / 2 * (Real.log (1 + u t x) - Real.log (1 - u t x)) := by
  have hd : ∀ x, HasDerivAt (fun x => x - 1 / 2 * (Real.log (1 + u t x) - Real.log (1 - u t x)))
      (1 - 1 / 2 * (V t x / (1 + u t x) - -V t x / (1 - u t x))) x := fun x => by
    have hu := solution_mem sol ht x
    have h := sol.deriv_u t ht x
    exact (hasDerivAt_id' x).sub ((((h.const_add 1).log (by linarith [hu.1])).sub
      ((h.const_sub 1).log (by linarith [hu.2]))).const_mul (1 / 2))
  refine monotone_of_hasDerivAt_nonneg hd fun x => ?_
  have hu := solution_mem sol ht x
  have hV := sol.V_le t ht x
  have h1 : 0 < 1 + u t x := by linarith [hu.1]
  have h2 : 0 < 1 - u t x := by linarith [hu.2]
  have h3 : 1 / 2 * (V t x / (1 + u t x) - -V t x / (1 - u t x))
      = V t x / (1 - u t x ^ 2) := by
    have h4 : 1 - u t x ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  have h5 : V t x / (1 - u t x ^ 2) ≤ 1 := (div_le_one (by nlinarith)).2 hV
  show (0 : ℝ) ≤ _
  rw [h3]
  linarith

/-- For `x ≥ 0`: `x - 2K - 1 ≤ artanh u(t, x) ≤ x`. -/
theorem artanh_bounds (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) {x : ℝ}
    (hx : 0 ≤ x) : Real.artanh (u t x) ≤ x ∧ x - (2 * K + 1) ≤ Real.artanh (u t x) := by
  have hu := solution_mem sol ht x
  have hm := monotone_sub_artanh sol ht hx
  simp only [solution_zero sol ht, add_zero, sub_zero, Real.log_one, mul_zero] at hm
  rw [half_log_eq hu]
  refine ⟨by linarith, ?_⟩
  have h0 : 0 ≤ u t x := by
    have hmono : Monotone (u t) := monotone_of_hasDerivAt_nonneg (sol.deriv_u t ht) fun y =>
      (sol.V_pos t ht y).le
    simpa [solution_zero sol ht] using hmono hx
  have h1 : 0 ≤ Real.log (1 + u t x) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 - u t x) ≤ Real.log 2 + 4 * K + -2 * x := by
    have h := Real.log_le_log (by linarith [hu.2]) (sol.one_sub_u_le t ht x)
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  linarith

theorem artanh_neg_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : Real.artanh (-y) = -Real.artanh y := by
  rw [half_log_eq hy, half_log_eq ⟨by linarith [hy.2], by linarith [hy.1]⟩, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring

/-- `artanh u(t, x)` differs from `x` by at most `2K + 1`. -/
theorem artanh_sub_le (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) (x : ℝ) :
    |Real.artanh (u t x) - x| ≤ 2 * K + 1 := by
  have hK : 0 ≤ K := ht.1.trans ht.2
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := artanh_bounds sol ht hx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := artanh_bounds sol ht (neg_nonneg.2 hx)
    rw [solution_odd sol ht, artanh_neg_eq (solution_mem sol ht x)] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem cosh_le_exp_mul_cosh {l x y C : ℝ} (hl : 0 ≤ l) (h : |x - y| ≤ C) :
    Real.cosh (l * x) ≤ Real.exp (C * l) * Real.cosh (l * y) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [Real.cosh_eq, Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
  have h3 : Real.exp (l * x) ≤ Real.exp (C * l + l * y) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (-(l * x)) ≤ Real.exp (C * l + -(l * y)) := Real.exp_le_exp.2 (by nlinarith)
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem integrable_cosh_brownian (hB : IsBrownianReal B P) (s : ℝ≥0) (l : ℝ) :
    Integrable (fun ω => Real.cosh (l * B s ω)) P ∧
      ∫ ω, Real.cosh (l * B s ω) ∂P = Real.exp (l ^ 2 * s / 2) := by
  have hlaw := hB.hasLaw_eval s
  have hi : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * B s ω)) P := fun r => by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := s) r
    rw [← hlaw.map_eq] at h
    exact h.comp_aemeasurable hlaw.aemeasurable
  have hv : ∀ r : ℝ, ∫ ω, Real.exp (r * B s ω) ∂P = Real.exp (r ^ 2 * s / 2) := fun r => by
    have h := mgf_gaussianReal hlaw r
    rw [mgf] at h
    rw [h]
    congr 1
    ring
  have he : (fun ω => Real.cosh (l * B s ω))
      = fun ω => (Real.exp (l * B s ω) + Real.exp (-l * B s ω)) / 2 := by
    funext ω
    rw [Real.cosh_eq, neg_mul]
  rw [he]
  refine ⟨((hi l).add (hi (-l))).div_const 2, ?_⟩
  rw [integral_div, integral_add (hi l) (hi (-l)), hv, hv, neg_sq]
  ring

/-- `E cosh (l artanh Y)` for a random variable `Y` with the law `ν`. -/
noncomputable def coshMean (ν : Measure ℝ) (l : ℝ) : ℝ := ∫ y, Real.cosh (l * Real.artanh y) ∂ν

/-- `E cosh (l artanh |u(t, X_t)|)` lies between `exp (l² t / 2 - C l)` and
`exp (l² t / 2 + C l)`, `C = 3K + 1`. -/
theorem cosh_mean_bounds [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
    (hB : IsBrownianReal B P) {X : ℝ → ℝ → ℝ → Ω → ℝ} (hX : IsParisiFlow K ρ u P B X) {t : ℝ}
    (ht : t ∈ Icc 0 K) {l : ℝ} (hl : 0 ≤ l) :
    Real.exp (l ^ 2 * t / 2)
        ≤ Real.exp ((3 * K + 1) * l) * coshMean (P.map fun ω => |u t (X 0 0 t ω)|) l ∧
      coshMean (P.map fun ω => |u t (X 0 0 t ω)|) l
        ≤ Real.exp ((3 * K + 1) * l) * Real.exp (l ^ 2 * t / 2) := by
  have hK : 0 ≤ K := ht.1.trans ht.2
  obtain ⟨hXm, hXs⟩ := hX 0 ⟨le_rfl, hK⟩ 0
  have hum := measurable_u sol ht
  have hW : Measurable fun ω => Real.artanh (u t (X 0 0 t ω)) :=
    measurable_artanh.comp (hum.comp (hXm t))
  have hE : coshMean (P.map fun ω => |u t (X 0 0 t ω)|) l = ∫ ω, Real.cosh
      (l * Real.artanh (u t (X 0 0 t ω))) ∂P := by
    refine (integral_map (continuous_abs.measurable.comp (hum.comp (hXm t))).aemeasurable
      (Real.measurable_cosh.comp (measurable_artanh.const_mul l)).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Real.cosh (l * Real.artanh |u t (X 0 0 t ω)|) = _
    rcases abs_choice (u t (X 0 0 t ω)) with h | h
    · rw [h]
    · rw [h, artanh_neg_eq (solution_mem sol ht _), mul_neg, Real.cosh_neg]
  have hclose : ∀ᵐ ω ∂P, |Real.artanh (u t (X 0 0 t ω)) - B t.toNNReal ω| ≤ 3 * K + 1 := by
    filter_upwards [hXs, hB.eval_zero_ae_eq_zero] with ω hω h0
    have h1 := hω.2 t ht
    have h2 : ‖∫ s in (0 : ℝ)..t, distFun ρ s * u s (X 0 0 s ω)‖ ≤ 1 * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (distFun_nonneg s)]
      exact (mul_le_mul (distFun_le_one s) (sol.abs_u_lt s ⟨hs.1.le, hs.2.trans ht.2⟩ _).le
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [one_mul, sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at h2
    have h3 : X 0 0 t ω - B t.toNNReal ω = ∫ s in (0 : ℝ)..t, distFun ρ s * u s (X 0 0 s ω) := by
      rw [h1, Real.toNNReal_zero, h0]
      ring
    have h4 := artanh_sub_le sol ht (X 0 0 t ω)
    calc |Real.artanh (u t (X 0 0 t ω)) - B t.toNNReal ω|
        = |(Real.artanh (u t (X 0 0 t ω)) - X 0 0 t ω) + (X 0 0 t ω - B t.toNNReal ω)| := by
          congr 1; ring
      _ ≤ (2 * K + 1) + t := (abs_add_le _ _).trans (add_le_add h4 (h3 ▸ h2))
      _ ≤ 3 * K + 1 := by linarith [ht.2]
  obtain ⟨hi, hv⟩ := integrable_cosh_brownian hB t.toNNReal l
  rw [Real.coe_toNNReal _ ht.1] at hv
  have hup : ∀ᵐ ω ∂P, Real.cosh (l * Real.artanh (u t (X 0 0 t ω)))
      ≤ Real.exp ((3 * K + 1) * l) * Real.cosh (l * B t.toNNReal ω) :=
    hclose.mono fun ω hω => cosh_le_exp_mul_cosh hl hω
  have hlow : ∀ᵐ ω ∂P, Real.cosh (l * B t.toNNReal ω)
      ≤ Real.exp ((3 * K + 1) * l) * Real.cosh (l * Real.artanh (u t (X 0 0 t ω))) :=
    hclose.mono fun ω hω => cosh_le_exp_mul_cosh hl (by rwa [abs_sub_comm] at hω)
  have hint : Integrable (fun ω => Real.cosh (l * Real.artanh (u t (X 0 0 t ω)))) P := by
    refine (hi.const_mul (Real.exp ((3 * K + 1) * l))).mono'
      (Real.measurable_cosh.comp (hW.const_mul l)).aestronglyMeasurable (hup.mono fun ω hω => ?_)
    rwa [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  rw [hE, ← hv, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae hi (hint.const_mul _) hlow, integral_mono_ae hint (hi.const_mul _) hup⟩

end OneTemperature

/-- If `exp (l² s / 2) ≤ exp (C l) exp (l² t / 2)` for all `l > 0`, then `s ≤ t`. -/
theorem le_of_exp_growth {s t C : ℝ}
    (h : ∀ l : ℝ, 0 < l → Real.exp (l ^ 2 * s / 2) ≤ Real.exp (C * l) * Real.exp (l ^ 2 * t / 2)) :
    s ≤ t := by
  by_contra hst
  push Not at hst
  have hd : 0 < s - t := sub_pos.2 hst
  have h1 := h (2 * (|C| + 1) / (s - t)) (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp] at h1
  set l := 2 * (|C| + 1) / (s - t) with hl
  have hl0 : 0 < l := by positivity
  have h2 : l * (s - t) = 2 * (|C| + 1) := by rw [hl]; field_simp
  have h3 : l ^ 2 * s / 2 - l ^ 2 * t / 2 = l * (|C| + 1) := by
    calc l ^ 2 * s / 2 - l ^ 2 * t / 2 = l * (l * (s - t)) / 2 := by ring
      _ = l * (|C| + 1) := by rw [h2]; ring
  nlinarith [le_abs_self C]

/-- **Lemma 9.3 of Aronow and Lopatto** without field: for `q ∈ (0, 1]` the law of `|u(q, X_q)|`
determines the inverse temperature. -/
theorem lemma93_of_parisi {Ω : Bool → Type} [∀ a, MeasurableSpace (Ω a)] {β : Bool → ℝ}
    {μ : Bool → Measure ℝ} {φ u V φ₃ : Bool → ℝ → ℝ → ℝ} {P : ∀ a, Measure (Ω a)}
    {B : ∀ a, ℝ≥0 → Ω a → ℝ} {X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ} (hβ : ∀ a, 0 < β a)
    (hμ : ∀ a, IsParisiMeasure (β a) (μ a) (φ a) (u a) (V a) (φ₃ a))
    (hX : ∀ a, IsParisiDiffusionOf (β a) (μ a) (u a) (P a) (B a) (X a)) :
    ALLemma93 β u P X := by
  intro q hq hlaw
  have ht : ∀ a, β a ^ 2 * q ∈ Icc 0 (β a ^ 2) := fun a =>
    ⟨mul_nonneg (sq_nonneg _) hq.1.le, mul_le_of_le_one_right (sq_nonneg _) hq.2⟩
  have hb : ∀ a, ∀ l : ℝ, 0 < l → _ := fun a l hl => by
    have := (hμ a).prob
    have hρ : IsProbabilityMeasure (covMeasure (β a) (μ a)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    exact cosh_mean_bounds (hμ a).sol (hX a).brownian (hX a).flow (ht a) hl.le
  have key : ∀ a b, (∀ l : ℝ, 0 < l →
      coshMean ((P a).map fun ω => |u a (β a ^ 2 * q) (X a 0 0 (β a ^ 2 * q) ω)|) l
        = coshMean ((P b).map fun ω => |u b (β b ^ 2 * q) (X b 0 0 (β b ^ 2 * q) ω)|) l) →
      β a ^ 2 * q ≤ β b ^ 2 * q := fun a b hab => by
    refine le_of_exp_growth (C := (3 * β a ^ 2 + 1) + (3 * β b ^ 2 + 1)) fun l hl => ?_
    have h1 := (hb a l hl).1
    have h2 := (hb b l hl).2
    rw [hab l hl] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h1 := key false true fun l _ => by rw [hlaw]
  have h2 := key true false fun l _ => by rw [hlaw]
  have h3 : β false ^ 2 = β true ^ 2 := mul_right_cancel₀ hq.1.ne' (le_antisymm h1 h2)
  exact (pow_left_inj₀ (hβ false).le (hβ true).le two_ne_zero).1 h3

end KacSpinGlass.Limit
