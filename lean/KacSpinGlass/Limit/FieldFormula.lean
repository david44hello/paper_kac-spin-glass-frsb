-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldIBP

/-!
# The integration by parts formula for the field, with the normalization

`field_ibp`: for a fixed law `μ` on the unit ball, fixed vectors `v_1, …, v_n` of the unit ball, and
`W = ∏ a(v_l) cosh Y(v_l) / Z^n`,

`E[W Y(v_i) f(Y(v_j))] = β² E[W (⟪v_i, v_j⟫ f'(Y(v_j)) + f(Y(v_j)) ∑ ⟪v_i, v_l⟫ tanh Y(v_l)
  - n f(Y(v_j)) D / Z)]`, with `D = ∫ a(w) ⟪v_i, w⟫ sinh Y(w) μ(dw)`.

The field is replaced by the field with a new independent component `x` in the direction of `v_i`,
which does not change the joint law of the values, of `Z` and of `D`. The formula is then the
integration by parts in the variable `x`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E Γ Γ' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Γ] [MeasurableSpace Γ'] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}
  {γ' : Measure Γ'} {Y' : E → Γ' → ℝ} {μ : Measure E} [IsProbabilityMeasure μ] {a : E → ℝ}

theorem measurable_inner_left (u : E) : Measurable fun w : E => ⟪u, w⟫ :=
  (continuous_const.inner continuous_id).measurable

theorem abs_inner_le_one {u w : E} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : |⟪u, w⟫| ≤ 1 :=
  (abs_real_inner_le_norm u w).trans
    ((mul_le_mul hu hw (norm_nonneg w) zero_le_one).trans_eq (one_mul 1))

/-! ## The functionals of the field -/

theorem ae_integrable_exp_field (h : IsFieldLaw β γ Y) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1)
    (ha : IsTiltWeight a) : ∀ᵐ g ∂γ, Integrable (fun w => a w * Real.exp |Y w g|) μ := by
  have := h.prob
  obtain ⟨A, hA⟩ := ha.bdd
  have hm : Measurable fun q : E × Γ => Real.exp |Y q.1 q.2| :=
    Real.measurable_exp.comp (continuous_abs.measurable.comp h.meas)
  have hi : Integrable (fun q : E × Γ => Real.exp |Y q.1 q.2|) (μ.prod γ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun w => ?_, ?_⟩
    · simpa using h.integrable_exp_abs w 1
    · refine Integrable.of_bound
        hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (2 * Real.exp (β ^ 2 * 1 ^ 2 / 2)) ?_
      filter_upwards [hb] with w hw
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa using h.integral_exp_abs_le hw 1
  filter_upwards [hi.prod_left_ae] with g hg
  refine hg.bdd_mul (c := A) ha.meas.aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  rw [Real.norm_of_nonneg (ha.pos w).le]
  exact hA w hw

theorem integrable_cosh_of_exp (ha : IsTiltWeight a) {y : E → ℝ} (hy : Measurable y)
    (hi : Integrable (fun w => a w * Real.exp |y w|) μ) :
    Integrable (fun w => a w * Real.cosh (y w)) μ := by
  refine hi.mono' (ha.meas.mul (Real.measurable_cosh.comp hy)).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ha.pos w).le (Real.cosh_pos _).le)]
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_abs' _) (ha.pos w).le

theorem integrable_sinh_of_exp (ha : IsTiltWeight a) {y c : E → ℝ} (hy : Measurable y)
    (hcm : Measurable c) (hc : ∀ᵐ w ∂μ, |c w| ≤ 1)
    (hi : Integrable (fun w => a w * Real.exp |y w|) μ) :
    Integrable (fun w => a w * (c w * Real.sinh (y w))) μ := by
  refine hi.mono' (ha.meas.mul (hcm.mul (Real.measurable_sinh.comp hy))).aestronglyMeasurable ?_
  filter_upwards [hc] with w hw
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha.pos w)]
  refine mul_le_mul_of_nonneg_left ?_ (ha.pos w).le
  exact (mul_le_mul hw (abs_sinh_le_exp' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem measurable_field_right (h : IsFieldLaw β γ Y) (g : Γ) : Measurable fun w => Y w g :=
  h.meas.comp (measurable_id.prodMk measurable_const)

theorem measurable_tiltZ_field (h : IsFieldLaw β γ Y) (μ : Measure E) [IsProbabilityMeasure μ]
    (ha : IsTiltWeight a) : Measurable fun g => tiltZ μ a fun w => Y w g :=
  h.measurable_integral (φ := fun w y => a w * Real.cosh y)
    ((ha.meas.comp measurable_fst).mul (Real.measurable_cosh.comp measurable_snd)) μ

theorem measurable_tiltD_field (h : IsFieldLaw β γ Y) (μ : Measure E) [IsProbabilityMeasure μ]
    (ha : IsTiltWeight a) {c : E → ℝ} (hc : Measurable c) :
    Measurable fun g => tiltD μ a (fun w => Y w g) c :=
  h.measurable_integral (φ := fun w y => a w * (c w * Real.sinh y))
    ((ha.meas.comp measurable_fst).mul ((hc.comp measurable_fst).mul
      (Real.measurable_sinh.comp measurable_snd))) μ

/-- The joint law of the values, of `Z` and of `D` is the same for two fields. -/
theorem integral_transfer (h : IsFieldLaw β γ Y) (h' : IsFieldLaw β γ' Y')
    (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a) {u : E} (hu : ‖u‖ ≤ 1) {n : ℕ} (v : Fin n → E)
    {H : (Fin n → ℝ) × (ℝ × ℝ) → ℝ} (hH : Measurable H) :
    ∫ g, H (fun l => Y (v l) g, tiltZ μ a (fun w => Y w g),
        tiltD μ a (fun w => Y w g) fun w => ⟪u, w⟫) ∂γ
      = ∫ g, H (fun l => Y' (v l) g, tiltZ μ a (fun w => Y' w g),
        tiltD μ a (fun w => Y' w g) fun w => ⟪u, w⟫) ∂γ' := by
  let φ : E → ℝ → ℝ × ℝ := fun w y => (a w * Real.cosh y, a w * (⟪u, w⟫ * Real.sinh y))
  have ha1 : Measurable fun p : E × ℝ => a p.1 := ha.meas.comp measurable_fst
  have hφ : Measurable (Function.uncurry φ) :=
    (ha1.mul (Real.measurable_cosh.comp measurable_snd)).prodMk
      (ha1.mul (((measurable_inner_left u).comp measurable_fst).mul
        (Real.measurable_sinh.comp measurable_snd)))
  have hub : ∀ᵐ w ∂μ, |⟪u, w⟫| ≤ 1 := hb.mono fun w hw => abs_inner_le_one hu hw
  have key : ∀ y : E → ℝ, Measurable y → Integrable (fun w => a w * Real.exp |y w|) μ →
      Integrable (fun w => φ w (y w)) μ ∧
        ∫ w, φ w (y w) ∂μ = (tiltZ μ a y, tiltD μ a y fun w => ⟪u, w⟫) := fun y hy hi => by
    have h1 := integrable_cosh_of_exp ha hy hi
    have h2 := integrable_sinh_of_exp ha hy (measurable_inner_left u) hub hi
    exact ⟨h1.prodMk h2, integral_pair h1 h2⟩
  have e1 : ∀ᵐ g ∂γ, Integrable (fun w => φ w (Y w g)) μ ∧ ∫ w, φ w (Y w g) ∂μ
      = (tiltZ μ a (fun w => Y w g), tiltD μ a (fun w => Y w g) fun w => ⟪u, w⟫) :=
    (ae_integrable_exp_field h hb ha).mono fun g hg => key _ (measurable_field_right h g) hg
  have e2 : ∀ᵐ g ∂γ', Integrable (fun w => φ w (Y' w g)) μ ∧ ∫ w, φ w (Y' w g) ∂μ
      = (tiltZ μ a (fun w => Y' w g), tiltD μ a (fun w => Y' w g) fun w => ⟪u, w⟫) :=
    (ae_integrable_exp_field h' hb ha).mono fun g hg => key _ (measurable_field_right h' g) hg
  have main := h.integral_comp_eq h' hφ μ (e1.mono fun _ hg => hg.1) (e2.mono fun _ hg => hg.1) v hH
  refine (integral_congr_ae (e1.mono fun g hg => ?_)).trans
    (main.trans (integral_congr_ae (e2.mono fun g hg => ?_)))
  · simp only [hg.2]
  · simp only [hg.2]

/-! ## Integrability on the product of the line and the field -/

theorem integrable_exp_abs_gaussian (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact IsFieldLaw.exp_abs_le c x

theorem exp_add_le (s t : ℝ) : Real.exp (s + t) ≤ Real.exp (2 * s) + Real.exp (2 * t) := by
  have h1 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add, h1, h2]
  nlinarith [sq_nonneg (Real.exp s - Real.exp t), Real.exp_pos s, Real.exp_pos t,
    mul_pos (Real.exp_pos s) (Real.exp_pos t)]

/-- The integrability test on the product of the line and the field. -/
theorem integrable_line_field [IsProbabilityMeasure γ] {S : E → ℝ × Γ → ℝ}
    (hS : IsFieldLaw β ((gaussianReal 0 1).prod γ) S) {n : ℕ} (v : Fin n → E) {K : ℝ × Γ → ℝ}
    (hK : Measurable K) {C c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ p, |K p| ≤ C * Real.exp (c * (|p.1| + ∑ l, |S (v l) p|))) :
    Integrable K ((gaussianReal 0 1).prod γ) := by
  have h1 : Integrable (fun p : ℝ × Γ => Real.exp (2 * c * |p.1|)) ((gaussianReal 0 1).prod γ) :=
    (integrable_exp_abs_gaussian (2 * c)).comp_fst γ
  have h2 := hS.integrable_exp_sum (c := 2 * c) (by linarith) v
  have hC : ∀ p : ℝ × Γ, 0 ≤ C := fun p => by
    have := (abs_nonneg _).trans (hb p)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ((h1.add h2).const_mul C).mono' hK.aestronglyMeasurable (.of_forall fun p => ?_)
  refine (hb p).trans (mul_le_mul_of_nonneg_left ?_ (hC p))
  have h3 := exp_add_le (c * |p.1|) (c * ∑ l, |S (v l) p|)
  rw [← mul_add, ← mul_assoc, ← mul_assoc] at h3
  exact h3

/-! ## The formula -/

section Formula

variable {n : ℕ} {f f' : ℝ → ℝ} {C c : ℝ}

/-- The hypotheses on the test function: `f` is differentiable with derivative `f'`, and both grow
at most exponentially. -/
structure IsExpTest (f f' : ℝ → ℝ) (C c : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt f (f' x) x
  meas : Measurable f'
  c_nonneg : 0 ≤ c
  bound : ∀ x, |f x| ≤ C * Real.exp (c * |x|)
  bound' : ∀ x, |f' x| ≤ C * Real.exp (c * |x|)

theorem IsExpTest.C_nonneg (hf : IsExpTest f f' C c) : 0 ≤ C := by
  have := (abs_nonneg _).trans (hf.bound 0)
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

theorem IsExpTest.meas_f (hf : IsExpTest f f' C c) : Measurable f :=
  (continuous_iff_continuousAt.2 fun x => (hf.deriv x).continuousAt).measurable

theorem measurable_tiltW_field (h : IsFieldLaw β γ Y) (μ : Measure E) [IsProbabilityMeasure μ]
    (ha : IsTiltWeight a) (v : Fin n → E) :
    Measurable fun g => tiltW μ a (fun w => Y w g) n v :=
  (Finset.measurable_prod _ fun l _ => (Real.measurable_cosh.comp
    (h.measurable_eval (v l))).const_mul (a (v l))).div
      ((measurable_tiltZ_field h μ ha).pow_const n)

theorem exp_mul_exp_sum_le (hc : 0 ≤ c) (x t : ℝ) :
    |x| * (Real.exp t * Real.exp (c * t)) ≤ Real.exp ((1 + c) * (|x| + t)) := by
  have h1 : |x| ≤ Real.exp |x| := (by linarith : |x| ≤ |x| + 1).trans (Real.add_one_le_exp _)
  calc |x| * (Real.exp t * Real.exp (c * t)) ≤ Real.exp |x| * (Real.exp t * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (|x| + (t + c * t)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc (abs_nonneg x)])

theorem exp_mul_exp_sum_le' (hc : 0 ≤ c) (x t : ℝ) :
    Real.exp t * Real.exp (c * t) ≤ Real.exp ((1 + c) * (|x| + t)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc (abs_nonneg x), abs_nonneg x])

section Integrable

variable [IsProbabilityMeasure γ] {S : E → ℝ × Γ → ℝ}

theorem abs_weight_test_le (hf : IsExpTest f f' C c) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1)
    (ha : IsTiltWeight a) {A : ℝ} (hA : ∀ w, ‖w‖ ≤ 1 → a w ≤ A) {v : Fin n → E}
    (hv : ∀ l, ‖v l‖ ≤ 1) (j : Fin n) (y : E → ℝ) :
    |tiltW μ a y n v * f (y (v j))|
      ≤ A ^ n * C * (Real.exp (∑ l, |y (v l)|) * Real.exp (c * ∑ l, |y (v l)|)) := by
  have h1 : |tiltW μ a y n v| ≤ A ^ n * Real.exp (∑ l, |y (v l)|) := by
    rw [abs_of_nonneg (tiltW_nonneg ha n v)]; exact tiltW_le ha hb hA hv
  rw [abs_mul]
  exact (mul_le_mul h1 ((hf.bound _).trans (mul_le_mul_of_nonneg_left
    (exp_single_le hf.c_nonneg j fun l => y (v l)) hf.C_nonneg)) (abs_nonneg _)
    ((abs_nonneg _).trans h1)).trans_eq (by ring)

theorem weight_bound_nonneg (ha : IsTiltWeight a) {A : ℝ} (hA : ∀ w, ‖w‖ ≤ 1 → a w ≤ A) :
    0 ≤ A := zero_le_one.trans ((ha.one_le 0 (by simp)).trans (hA 0 (by simp)))

theorem integrable_test (hS : IsFieldLaw β ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a) (hf : IsExpTest f f' C c) {v : Fin n → E}
    (hv : ∀ l, ‖v l‖ ≤ 1) (j : Fin n) :
    Integrable (fun p : ℝ × Γ => tiltW μ a (fun w => S w p) n v * f (S (v j) p))
      ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA⟩ := ha.bdd
  have hA0 := weight_bound_nonneg ha hA
  have hC := hf.C_nonneg
  refine integrable_line_field hS v ((measurable_tiltW_field hS μ ha v).mul
    (hf.meas_f.comp (hS.measurable_eval _))) (C := A ^ n * C) (c := 1 + c)
    (by linarith [hf.c_nonneg]) fun p => ?_
  exact (abs_weight_test_le hf hb ha hA hv j fun w => S w p).trans
    (mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le' hf.c_nonneg _ _) (by positivity))

theorem integrable_test_mul (hS : IsFieldLaw β ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a) (hf : IsExpTest f f' C c) {v : Fin n → E}
    (hv : ∀ l, ‖v l‖ ≤ 1) (j : Fin n) :
    Integrable (fun p : ℝ × Γ => p.1 * (tiltW μ a (fun w => S w p) n v * f (S (v j) p)))
      ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA⟩ := ha.bdd
  have hA0 := weight_bound_nonneg ha hA
  have hC := hf.C_nonneg
  refine integrable_line_field hS v (measurable_fst.mul ((measurable_tiltW_field hS μ ha v).mul
    (hf.meas_f.comp (hS.measurable_eval _)))) (C := A ^ n * C) (c := 1 + c)
    (by linarith [hf.c_nonneg]) fun p => ?_
  rw [abs_mul]
  calc |p.1| * _ ≤ |p.1| * (A ^ n * C * (Real.exp (∑ l, |S (v l) p|)
        * Real.exp (c * ∑ l, |S (v l) p|))) := mul_le_mul_of_nonneg_left
          (abs_weight_test_le hf hb ha hA hv j fun w => S w p) (abs_nonneg _)
    _ = A ^ n * C * (|p.1| * (Real.exp (∑ l, |S (v l) p|)
        * Real.exp (c * ∑ l, |S (v l) p|))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le hf.c_nonneg _ _) (by positivity)

theorem integrable_test_bracket (hS : IsFieldLaw β ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a) (hf : IsExpTest f f' C c) {v : Fin n → E}
    (hv : ∀ l, ‖v l‖ ≤ 1) (j : Fin n) {k : E → ℝ} (hkm : Measurable k) {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ w, ‖w‖ ≤ 1 → |k w| ≤ K) :
    Integrable (fun p : ℝ × Γ => tiltW μ a (fun w => S w p) n v
      * ibpTerm n f f' j (fun l => k (v l)) (fun l => S (v l) p)
        (tiltD μ a (fun w => S w p) k / tiltZ μ a fun w => S w p))
      ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA⟩ := ha.bdd
  have hA0 := weight_bound_nonneg ha hA
  have hC := hf.C_nonneg
  have hBm := measurable_ibpTerm hf.meas_f hf.meas j (fun l => measurable_const (a := k (v l)))
    (fun l => hS.measurable_eval (v l))
    ((measurable_tiltD_field hS μ ha hkm).div (measurable_tiltZ_field hS μ ha))
  refine integrable_line_field hS v ((measurable_tiltW_field hS μ ha v).mul hBm)
    (C := A ^ n * (K * C * (1 + 2 * n))) (c := 1 + c) (by linarith [hf.c_nonneg]) fun p => ?_
  have h1 := abs_ibpTerm_le (y := fun l => S (v l) p) hf.c_nonneg hC hf.bound hf.bound' j
    (fun l => hk _ (hv l)) (abs_tiltD_div_le (μ := μ) (y := fun w => S w p) ha hK (hb.mono hk))
  have h2 : |tiltW μ a (fun w => S w p) n v| ≤ A ^ n * Real.exp (∑ l, |S (v l) p|) := by
    rw [abs_of_nonneg (tiltW_nonneg ha n v)]; exact tiltW_le ha hb hA hv
  rw [abs_mul]
  calc _ ≤ A ^ n * Real.exp (∑ l, |S (v l) p|)
        * (K * C * (1 + 2 * n) * Real.exp (c * ∑ l, |S (v l) p|)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = A ^ n * (K * C * (1 + 2 * n)) * (Real.exp (∑ l, |S (v l) p|)
        * Real.exp (c * ∑ l, |S (v l) p|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le' hf.c_nonneg _ _) (by positivity)

end Integrable

theorem measurable_dir_coeff (β : ℝ) (e : E) : Measurable fun w : E => β * ⟪w, e⟫ :=
  ((continuous_id.inner continuous_const).measurable).const_mul β

theorem abs_dir_coeff_le {e w : E} (he : ‖e‖ ≤ 1) (hw : ‖w‖ ≤ 1) : |β * ⟪w, e⟫| ≤ |β| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (abs_inner_le_one hw he)

theorem measurable_rest (h : IsFieldLaw β γ Y) (e : E) (g : Γ) :
    Measurable fun w : E => Y w g - ⟪w, e⟫ * Y e g :=
  (measurable_field_right h g).sub
    (((continuous_id.inner continuous_const).measurable).mul_const _)

theorem integrable_rest (h : IsFieldLaw β γ Y) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a)
    {e : E} (he : ‖e‖ ≤ 1) {g : Γ} (hg : Integrable (fun w => a w * Real.exp |Y w g|) μ) :
    Integrable (fun w => a w * Real.exp |Y w g - ⟪w, e⟫ * Y e g|) μ := by
  refine (hg.const_mul (Real.exp |Y e g|)).mono' (ha.meas.mul (Real.measurable_exp.comp
    (continuous_abs.measurable.comp (measurable_rest h e g)))).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  rw [Real.norm_of_nonneg (mul_nonneg (ha.pos w).le (Real.exp_pos _).le)]
  have h1 : |Y w g - ⟪w, e⟫ * Y e g| ≤ |Y w g| + |Y e g| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_inner_le_one hw he)
  calc _ ≤ a w * (Real.exp |Y w g| * Real.exp |Y e g|) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (ha.pos w).le
    _ = _ := by ring

/-- The integration by parts formula in the new component `x` of the field. -/
theorem shift_ibp (h : IsFieldLaw β γ Y) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a)
    (hf : IsExpTest f f' C c) {e : E} (he : ‖e‖ = 1 ∨ e = 0) {v : Fin n → E}
    (hv : ∀ l, ‖v l‖ ≤ 1) (j : Fin n) :
    ∀ᵐ g ∂γ,
      ∫ x, x * (tiltW μ a (fun w => shiftField β e Y w (x, g)) n v
          * f (shiftField β e Y (v j) (x, g))) ∂gaussianReal 0 1
        = ∫ x, tiltW μ a (fun w => shiftField β e Y w (x, g)) n v
          * ibpTerm n f f' j (fun l => β * ⟪v l, e⟫) (fun l => shiftField β e Y (v l) (x, g))
            (tiltD μ a (fun w => shiftField β e Y w (x, g)) (fun w => β * ⟪w, e⟫)
              / tiltZ μ a fun w => shiftField β e Y w (x, g)) ∂gaussianReal 0 1 := by
  have := h.prob
  have hS := h.shift he
  have hen : ‖e‖ ≤ 1 := by rcases he with he | he <;> simp [he]
  have hce : ∀ w : E, ‖w‖ ≤ 1 → |β * ⟪w, e⟫| ≤ |β| := fun w hw => abs_dir_coeff_le hen hw
  have hcm := measurable_dir_coeff β e
  filter_upwards [(integrable_test hS hb ha hf hv j).prod_left_ae,
    (integrable_test_mul hS hb ha hf hv j).prod_left_ae,
    (integrable_test_bracket hS hb ha hf hv j hcm (abs_nonneg β) hce).prod_left_ae,
    ae_integrable_exp_field h hb ha] with g g0 g1 g2 hg
  refine stein (fun x => ?_) g0 g1 g2
  have hrm := measurable_rest h e g
  have hri := integrable_rest h hb ha hen hg
  have hZ := hasDerivAt_tiltZ_line ha hcm hrm (hb.mono hce) hri x
  have hZ1 := one_le_tiltZ ha hb (integrable_line ha hcm hrm (hb.mono hce) hri x)
  exact hasDerivAt_weight_line hf.deriv (fun l => a (v l)) (fun l => β * ⟪v l, e⟫)
    (fun l => Y (v l) g - ⟪v l, e⟫ * Y e g) j hZ (zero_lt_one.trans_le hZ1).ne'

theorem dir_coeff (β : ℝ) (u w : E) : β * ‖u‖ * (β * ⟪w, dir u⟫) = β ^ 2 * ⟪u, w⟫ := by
  rw [← norm_mul_inner_dir u w]; ring

/-- The coefficients in the direction `u` turn into the inner products with `u`. -/
theorem ibpTerm_dir (β : ℝ) (u : E) (j : Fin n) (v : Fin n → E) (y : E → ℝ) (Z : ℝ) :
    β * ‖u‖ * ibpTerm n f f' j (fun l => β * ⟪v l, dir u⟫) (fun l => y (v l))
        (tiltD μ a y (fun w => β * ⟪w, dir u⟫) / Z)
      = β ^ 2 * ibpTerm n f f' j (fun l => ⟪u, v l⟫) (fun l => y (v l))
        (tiltD μ a y (fun w => ⟪u, w⟫) / Z) := by
  rw [mul_ibpTerm, mul_ibpTerm, ← mul_div_assoc, ← mul_div_assoc, mul_tiltD, mul_tiltD]
  simp only [dir_coeff]

/-- The formula for the field with a new component in the direction of `v i`. -/
theorem shift_ibp_integral (h : IsFieldLaw β γ Y) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a)
    (hf : IsExpTest f f' C c) {v : Fin n → E} (hv : ∀ l, ‖v l‖ ≤ 1) (i j : Fin n) :
    ∫ p, tiltW μ a (fun w => shiftField β (dir (v i)) Y w p) n v
        * (shiftField β (dir (v i)) Y (v i) p * f (shiftField β (dir (v i)) Y (v j) p))
        ∂(gaussianReal 0 1).prod γ
      = β ^ 2 * ∫ p, tiltW μ a (fun w => shiftField β (dir (v i)) Y w p) n v
        * ibpTerm n f f' j (fun l => ⟪v i, v l⟫) (fun l => shiftField β (dir (v i)) Y (v l) p)
          (tiltD μ a (fun w => shiftField β (dir (v i)) Y w p) (fun w => ⟪v i, w⟫)
            / tiltZ μ a fun w => shiftField β (dir (v i)) Y w p) ∂(gaussianReal 0 1).prod γ := by
  have := h.prob
  have he := dir_norm (v i)
  have hS := h.shift he
  have i1 := integrable_test_mul hS hb ha hf hv j
  have i2 := integrable_test_bracket hS hb ha hf hv j (measurable_dir_coeff β (dir (v i)))
    (abs_nonneg β) fun w hw => abs_dir_coeff_le (dir_norm_le (v i)) hw
  have hself : ∀ᵐ p ∂(gaussianReal 0 1).prod γ,
      shiftField β (dir (v i)) Y (v i) p = β * ‖v i‖ * p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (shiftField_self h (v i))] with p hp
    exact hp p.1
  calc _ = ∫ p, β * ‖v i‖ * (p.1 * (tiltW μ a (fun w => shiftField β (dir (v i)) Y w p) n v
        * f (shiftField β (dir (v i)) Y (v j) p))) ∂(gaussianReal 0 1).prod γ := by
        refine integral_congr_ae (hself.mono fun p hp => ?_)
        simp only [hp]; ring
    _ = β * ‖v i‖ * ∫ p, tiltW μ a (fun w => shiftField β (dir (v i)) Y w p) n v
        * ibpTerm n f f' j (fun l => β * ⟪v l, dir (v i)⟫)
          (fun l => shiftField β (dir (v i)) Y (v l) p)
          (tiltD μ a (fun w => shiftField β (dir (v i)) Y w p) (fun w => β * ⟪w, dir (v i)⟫)
            / tiltZ μ a fun w => shiftField β (dir (v i)) Y w p) ∂(gaussianReal 0 1).prod γ := by
        rw [integral_const_mul, integral_prod_symm _ i1, integral_prod_symm _ i2]
        exact congrArg _ (integral_congr_ae (shift_ibp h hb ha hf he hv j))
    _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        have key := ibpTerm_dir (μ := μ) (a := a) (f := f) (f' := f') β (v i) j v
          (fun w => shiftField β (dir (v i)) Y w p)
          (tiltZ μ a fun w => shiftField β (dir (v i)) Y w p)
        simp only [mul_left_comm (β * ‖v i‖), mul_left_comm (β ^ 2), key]

/-- **Integration by parts for a fixed law and fixed vectors.** -/
theorem field_ibp (h : IsFieldLaw β γ Y) (hb : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) (ha : IsTiltWeight a)
    (hf : IsExpTest f f' C c) {v : Fin n → E} (hv : ∀ l, ‖v l‖ ≤ 1) (i j : Fin n) :
    ∫ g, tiltW μ a (fun w => Y w g) n v * (Y (v i) g * f (Y (v j) g)) ∂γ
      = β ^ 2 * ∫ g, tiltW μ a (fun w => Y w g) n v
        * ibpTerm n f f' j (fun l => ⟪v i, v l⟫) (fun l => Y (v l) g)
          (tiltD μ a (fun w => Y w g) (fun w => ⟪v i, w⟫) / tiltZ μ a fun w => Y w g) ∂γ := by
  have := h.prob
  have hS := h.shift (dir_norm (v i))
  have hy : ∀ l : Fin n, Measurable fun q : (Fin n → ℝ) × (ℝ × ℝ) => q.1 l := fun l =>
    (measurable_pi_apply l).comp measurable_fst
  have hz : Measurable fun q : (Fin n → ℝ) × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have hd : Measurable fun q : (Fin n → ℝ) × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  have hw : Measurable fun q : (Fin n → ℝ) × (ℝ × ℝ) =>
      (∏ l, a (v l) * Real.cosh (q.1 l)) / q.2.1 ^ n :=
    (Finset.measurable_prod _ fun l _ => (Real.measurable_cosh.comp (hy l)).const_mul _).div
      (hz.pow_const n)
  have e1 := integral_transfer h hS hb ha (hv i) v
    (H := fun q => (∏ l, a (v l) * Real.cosh (q.1 l)) / q.2.1 ^ n * (q.1 i * f (q.1 j)))
    (hw.mul ((hy i).mul (hf.meas_f.comp (hy j))))
  have e2 := integral_transfer h hS hb ha (hv i) v
    (H := fun q => (∏ l, a (v l) * Real.cosh (q.1 l)) / q.2.1 ^ n
      * ibpTerm n f f' j (fun l => ⟪v i, v l⟫) q.1 (q.2.2 / q.2.1))
    (hw.mul (measurable_ibpTerm hf.meas_f hf.meas j (fun _ => measurable_const) hy (hd.div hz)))
  exact e1.trans ((shift_ibp_integral h hb ha hf hv i j).trans (congrArg _ e2.symm))

end Formula

end KacSpinGlass.Limit
