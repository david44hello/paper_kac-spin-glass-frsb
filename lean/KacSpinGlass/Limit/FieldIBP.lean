-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldLimit
public import KacSpinGlass.Limit.Tilt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian integration by parts for a fixed law and fixed vectors

* `stein`: `E[x φ(x)] = E[φ'(x)]` for a standard Gaussian variable.
* `hasDerivAt_tiltZ_line`, `hasDerivAt_weight_line`: derivatives of the normalization and of the
  weights when the field moves along a line `c x + r`.
* `field_ibp`: the integration by parts formula for `Y(u) f(Y(v_j)) ∏ a(v_l) cosh Y(v_l) / Z^n`,
  for a fixed law `μ` and fixed vectors.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## One Gaussian variable -/

theorem integrable_gaussian_iff {φ : ℝ → ℝ} :
    Integrable φ (gaussianReal 0 1) ↔ Integrable fun x => gaussianPDFReal 0 1 x * φ x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]

theorem hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have h2 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine h2.congr_deriv ?_
    simp
    ring
  have h3 := h1.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  refine h3.congr_deriv ?_
  rw [gaussianPDFReal]
  ring

/-- **Gaussian integration by parts** in one variable. -/
theorem stein {φ φ' : ℝ → ℝ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (h0 : Integrable φ (gaussianReal 0 1)) (h1 : Integrable (fun x => x * φ x) (gaussianReal 0 1))
    (h2 : Integrable φ' (gaussianReal 0 1)) :
    ∫ x, x * φ x ∂gaussianReal 0 1 = ∫ x, φ' x ∂gaussianReal 0 1 := by
  rw [integrable_gaussian_iff] at h0 h1 h2
  have key := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hasDerivAt_gaussianPDFReal x).mul (hd x)) ?_ h0
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    rw [← sub_eq_zero, ← integral_sub h1 h2, ← neg_eq_zero, ← integral_neg]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) key
    ring
  · exact (h2.sub h1).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)

/-! ## The weights along a line of fields -/

theorem abs_sinh_le_exp' (y : ℝ) : |Real.sinh y| ≤ Real.exp |y| :=
  (abs_sinh_le_cosh y).trans (cosh_le_exp_abs' y)

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {a c r : E → ℝ}

theorem exp_line_le {K x x₀ c r : ℝ} (hc : |c| ≤ K) (hx : |x - x₀| ≤ 1) :
    Real.exp |c * x + r| ≤ Real.exp (K * (|x₀| + 1)) * Real.exp |r| := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
  rw [abs_mul]
  have h1 : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
  exact mul_le_mul hc h1 (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem measurable_line (ha : Measurable a) (hcm : Measurable c) (hr : Measurable r) (x : ℝ) :
    Measurable fun w => a w * Real.cosh (c w * x + r w) :=
  ha.mul (Real.measurable_cosh.comp ((hcm.mul_const x).add hr))

theorem integrable_line (ha : IsTiltWeight a) (hcm : Measurable c) (hr : Measurable r) {K : ℝ}
    (hc : ∀ᵐ w ∂μ, |c w| ≤ K) (hi : Integrable (fun w => a w * Real.exp |r w|) μ) (x : ℝ) :
    Integrable (fun w => a w * Real.cosh (c w * x + r w)) μ := by
  refine (hi.const_mul (Real.exp (K * (|x| + 1)))).mono'
    (measurable_line ha.meas hcm hr x).aestronglyMeasurable ?_
  filter_upwards [hc] with w hw
  rw [Real.norm_of_nonneg (mul_nonneg (ha.pos w).le (Real.cosh_pos _).le)]
  have h1 := (cosh_le_exp_abs' (c w * x + r w)).trans
    (exp_line_le (r := r w) hw (by simp : |x - x| ≤ 1))
  calc _ ≤ a w * (Real.exp (K * (|x| + 1)) * Real.exp |r w|) :=
        mul_le_mul_of_nonneg_left h1 (ha.pos w).le
    _ = _ := by ring

/-- The normalization with a coefficient `c` and `sinh` in place of `cosh`. -/
noncomputable def tiltD (μ : Measure E) (a y c : E → ℝ) : ℝ :=
  ∫ w, a w * (c w * Real.sinh (y w)) ∂μ

theorem mul_tiltD (μ : Measure E) (a y c : E → ℝ) (k : ℝ) :
    k * tiltD μ a y c = tiltD μ a y fun w => k * c w := by
  rw [tiltD, tiltD, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by ring)

theorem abs_tiltD_div_le (ha : IsTiltWeight a) {y : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ᵐ w ∂μ, |c w| ≤ K) : |tiltD μ a y c / tiltZ μ a y| ≤ K := by
  by_cases hi : Integrable (fun v => a v * Real.cosh (y v)) μ
  · have hle : |tiltD μ a y c| ≤ K * tiltZ μ a y := by
      rw [tiltD, tiltZ, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hi.const_mul K) ?_
      filter_upwards [hc] with w hw
      have h1 := abs_sinh_le_cosh (y w)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha.pos w)]
      calc a w * (|c w| * |Real.sinh (y w)|) ≤ a w * (K * Real.cosh (y w)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hw h1 (abs_nonneg _) hK) (ha.pos w).le
        _ = _ := by ring
    rw [abs_div, abs_of_nonneg (tiltZ_nonneg ha)]
    exact div_le_of_le_mul₀ (tiltZ_nonneg ha) hK hle
  · rw [show tiltZ μ a y = 0 from integral_undef hi, div_zero, abs_zero]
    exact hK

/-- The derivative of the normalization along a line of fields. -/
theorem hasDerivAt_tiltZ_line (ha : IsTiltWeight a) (hcm : Measurable c) (hr : Measurable r)
    {K : ℝ} (hc : ∀ᵐ w ∂μ, |c w| ≤ K) (hi : Integrable (fun w => a w * Real.exp |r w|) μ)
    (x : ℝ) : HasDerivAt (fun x => tiltZ μ a fun w => c w * x + r w)
      (tiltD μ a (fun w => c w * x + r w) c) x := by
  change HasDerivAt (fun x => ∫ w, a w * Real.cosh (c w * x + r w) ∂μ) _ x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x one_pos)
    (F' := fun x w => a w * (c w * Real.sinh (c w * x + r w)))
    (bound := fun w => K * Real.exp (K * (|x| + 1)) * (a w * Real.exp |r w|))
    (.of_forall fun x => (measurable_line ha.meas hcm hr x).aestronglyMeasurable)
    (integrable_line ha hcm hr hc hi x) ?_ ?_ (hi.const_mul _) (.of_forall fun w z _ => ?_)).2
  · exact (ha.meas.mul (hcm.mul (Real.measurable_sinh.comp
      ((hcm.mul_const x).add hr)))).aestronglyMeasurable
  · filter_upwards [hc] with w hw z hz
    have hz' : |z - x| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hz).le
    have hK : 0 ≤ K := (abs_nonneg _).trans hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha.pos w)]
    calc a w * (|c w| * |Real.sinh (c w * z + r w)|)
        ≤ a w * (K * (Real.exp (K * (|x| + 1)) * Real.exp |r w|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw ((abs_sinh_le_exp' _).trans (exp_line_le hw hz'))
            (abs_nonneg _) hK) (ha.pos w).le
      _ = _ := by ring
  · have h1 : HasDerivAt (fun z => c w * z + r w) (c w) z := by
      simpa using ((hasDerivAt_id z).const_mul (c w)).add_const (r w)
    have h2 := (h1.cosh).const_mul (a w)
    exact h2.congr_deriv (by ring)

end Line

/-- The derivative of a product of functions with logarithmic derivatives `t l`. -/
theorem hasDerivAt_prod {ι : Type*} (s : Finset ι) {b : ι → ℝ → ℝ} {t : ι → ℝ} {x : ℝ}
    (h : ∀ l ∈ s, HasDerivAt (b l) (b l x * t l) x) :
    HasDerivAt (fun x => ∏ l ∈ s, b l x) ((∏ l ∈ s, b l x) * ∑ l ∈ s, t l) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert k s hk ih =>
    have h1 := (h k (Finset.mem_insert_self k s)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
    simp only [Finset.prod_insert hk, Finset.sum_insert hk]
    exact h1.congr_deriv (by ring)

/-- The bracket of the integration by parts formula, with coefficients `s l` and `q`. -/
noncomputable def ibpTerm (n : ℕ) (f f' : ℝ → ℝ) (j : Fin n) (s y : Fin n → ℝ) (q : ℝ) : ℝ :=
  s j * f' (y j) + f (y j) * ∑ l, s l * Real.tanh (y l) - n * f (y j) * q

/-- The derivative of `f(y_j) ∏ a_l cosh(y_l) / Z^n` along a line of fields. -/
theorem hasDerivAt_weight_line {n : ℕ} {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (A C R : Fin n → ℝ) (j : Fin n) {Z : ℝ → ℝ} {Z' x : ℝ} (hZ : HasDerivAt Z Z' x)
    (hZ0 : Z x ≠ 0) :
    HasDerivAt (fun x => (∏ l, A l * Real.cosh (C l * x + R l)) / Z x ^ n * f (C j * x + R j))
      ((∏ l, A l * Real.cosh (C l * x + R l)) / Z x ^ n *
        ibpTerm n f f' j C (fun l => C l * x + R l) (Z' / Z x)) x := by
  have hl : ∀ l, HasDerivAt (fun x => C l * x + R l) (C l) x := fun l => by
    simpa using ((hasDerivAt_id x).const_mul (C l)).add_const (R l)
  have hP := hasDerivAt_prod Finset.univ (b := fun l x => A l * Real.cosh (C l * x + R l))
    (t := fun l => C l * Real.tanh (C l * x + R l)) (x := x) fun l _ => by
      refine ((hl l).cosh.const_mul (A l)).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (C l * x + R l)).ne']
  have hF : HasDerivAt (fun x => f (C j * x + R j)) (f' (C j * x + R j) * C j) x :=
    (hf _).comp x (hl j)
  have hn : n ≠ 0 := fun h0 => (h0 ▸ j).elim0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hW := (hP.div (hZ.pow (m + 1)) (pow_ne_zero _ hZ0)).mul hF
  refine hW.congr_deriv ?_
  simp only [ibpTerm, Nat.succ_eq_add_one, Nat.add_sub_cancel, Pi.pow_apply, Pi.div_apply]
  generalize (∏ l, A l * Real.cosh (C l * x + R l)) = P
  generalize (∑ l, C l * Real.tanh (C l * x + R l)) = T
  generalize C j * x + R j = y
  push_cast
  field_simp
  ring

/-! ## The bracket -/

section Bracket

variable {n : ℕ} {f f' : ℝ → ℝ} {C c : ℝ}

theorem mul_ibpTerm (j : Fin n) (s y : Fin n → ℝ) (q k : ℝ) :
    k * ibpTerm n f f' j s y q = ibpTerm n f f' j (fun l => k * s l) y (k * q) := by
  have h1 : ∑ l, k * s l * Real.tanh (y l) = k * ∑ l, s l * Real.tanh (y l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [ibpTerm, ibpTerm, h1]
  ring

theorem exp_single_le (hc : 0 ≤ c) (j : Fin n) (y : Fin n → ℝ) :
    Real.exp (c * |y j|) ≤ Real.exp (c * ∑ l, |y l|) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => |y l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hc)

theorem abs_ibpTerm_le (hc : 0 ≤ c) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C * Real.exp (c * |x|))
    (hf' : ∀ x, |f' x| ≤ C * Real.exp (c * |x|)) (j : Fin n) {s y : Fin n → ℝ} {q K : ℝ}
    (hs : ∀ l, |s l| ≤ K) (hq : |q| ≤ K) :
    |ibpTerm n f f' j s y q| ≤ K * C * (1 + 2 * n) * Real.exp (c * ∑ l, |y l|) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hq
  set X := C * Real.exp (c * ∑ l, |y l|) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : |f (y j)| ≤ X := (hf _).trans (mul_le_mul_of_nonneg_left (exp_single_le hc j y) hC)
  have h2 : |f' (y j)| ≤ X := (hf' _).trans (mul_le_mul_of_nonneg_left (exp_single_le hc j y) hC)
  have h3 : |∑ l, s l * Real.tanh (y l)| ≤ n * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |s l * Real.tanh (y l)| ≤ ∑ _l : Fin n, K := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact (mul_le_mul (hs l) (abs_tanh_le_one _) (abs_nonneg _) hK).trans_eq (mul_one K)
      _ = n * K := by simp
  have h4 : |s j * f' (y j)| ≤ K * X := by
    rw [abs_mul]; exact mul_le_mul (hs j) h2 (abs_nonneg _) hK
  have h5 : |f (y j) * ∑ l, s l * Real.tanh (y l)| ≤ X * (n * K) := by
    rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hX0
  have h6 : |n * f (y j) * q| ≤ n * X * K := by
    rw [abs_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 n.cast_nonneg) hq (abs_nonneg _)
      (mul_nonneg n.cast_nonneg hX0)
  calc |ibpTerm n f f' j s y q| ≤ K * X + X * (n * K) + n * X * K :=
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h4 h5)) h6)
    _ = _ := by rw [hX]; ring

theorem measurable_ibpTerm {Ξ : Type*} [MeasurableSpace Ξ] (hf : Measurable f)
    (hf' : Measurable f') (j : Fin n) {s y : Ξ → Fin n → ℝ} {q : Ξ → ℝ}
    (hs : ∀ l, Measurable fun x => s x l) (hy : ∀ l, Measurable fun x => y x l)
    (hq : Measurable q) : Measurable fun x => ibpTerm n f f' j (s x) (y x) (q x) :=
  (((hs j).mul (hf'.comp (hy j))).add ((hf.comp (hy j)).mul (Finset.measurable_sum _ fun l _ =>
    (hs l).mul (measurable_tanh.comp (hy l))))).sub (((hf.comp (hy j)).const_mul _).mul hq)

end Bracket

end KacSpinGlass.Limit
