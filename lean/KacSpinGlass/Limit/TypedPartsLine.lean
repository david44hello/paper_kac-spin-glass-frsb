-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsTransfer

/-!
# Integration by parts for finitely many labels: one new component of the field

The labels `l` have the fields `b l * z(w)` with a common field `z` of unit covariance. The field is
replaced by `shiftField 1 e z`, which has a new independent component `x` in the direction `e`.
`parts_shift_ibp` is the integration by parts in the variable `x`. The other theorems are the
measurability and the integrability that are used for it.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E Γ ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] [Fintype ι] {γ : Measure Γ} {z : E → Γ → ℝ}

/-! ## The scaled fields -/

/-- The fields of the labels. -/
abbrev scaledField (b : ι → ℝ) (z : E → Γ → ℝ) (g : Γ) : ι → E → ℝ := fun l w => b l * z w g

theorem IsFieldLaw.scale (h : IsFieldLaw 1 γ z) (t : ℝ) :
    IsFieldLaw t γ fun w g => t * z w g where
  prob := h.prob
  meas := h.meas.const_mul t
  charFun n v s := by
    have key := h.charFun n v fun j => t * s j
    have h1 : ∑ j, (t * s j) • v j = t • ∑ j, s j • v j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    have h2 : ∀ g, ∑ j, t * s j * z (v j) g = ∑ j, s j * (t * z (v j) g) := fun g =>
      Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow, one_mul] at key
    exact key

theorem abs_le_sum_abs (b : ι → ℝ) (l : ι) : |b l| ≤ ∑ l, |b l| :=
  Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)

theorem sum_abs_mul_le (b y : ι → ℝ) : ∑ l, |b l * y l| ≤ (∑ l, |b l|) * ∑ l, |y l| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le_sum_abs b l) (abs_nonneg _)

theorem exp_scaled_le (b y : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (c * ∑ l, |b l * y l|) ≤ Real.exp (c * (∑ l, |b l|) * ∑ l, |y l|) := by
  rw [mul_assoc]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_abs_mul_le b y) hc)

theorem coeff_nonneg (b : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ c * ∑ l, |b l| :=
  mul_nonneg hc (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem integrable_exp_scaled (h : IsFieldLaw 1 γ z) (b : ι → ℝ) (v : ι → E) {c : ℝ}
    (hc : 0 ≤ c) : Integrable (fun g => Real.exp (c * ∑ l, |b l * z (v l) g|)) γ := by
  have hm := fun l => h.measurable_eval (v l)
  refine (h.integrable_exp_sum (coeff_nonneg b hc) v).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_scaled_le b (fun l => z (v l) g) hc

theorem integral_exp_scaled_le (h : IsFieldLaw 1 γ z) (b : ι → ℝ) {v : ι → E} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ l, ‖v l‖ ≤ 1) :
    ∫ g, Real.exp (c * ∑ l, |b l * z (v l) g|) ∂γ
      ≤ expBound 1 (c * ∑ l, |b l|) (Fintype.card ι) :=
  (integral_mono (integrable_exp_scaled h b v hc) (h.integrable_exp_sum (coeff_nonneg b hc) v)
    fun g => exp_scaled_le b (fun l => z (v l) g) hc).trans
      (h.integral_exp_sum_le (coeff_nonneg b hc) hv)

/-! ## Measurability in the field -/

variable [BorelSpace E] {μ : ι → Measure E} [∀ l, IsProbabilityMeasure (μ l)] {a : ι → E → ℝ}
  {b : ι → ℝ} {f : (ι → ℝ) → ℝ} {C c : ℝ}

/-- The quotients `D_l / Z_l` with the coefficients `k l`. -/
noncomputable def partsQ (μ : ι → Measure E) (a y k : ι → E → ℝ) : ι → ℝ :=
  fun l => tiltD (μ l) (a l) (y l) (k l) / tiltZ (μ l) (a l) (y l)

theorem measurable_partsW_field (h : IsFieldLaw 1 γ z) (ha : ∀ l, IsTiltWeight (a l))
    (b : ι → ℝ) (v : ι → E) : Measurable fun g => partsW μ a (scaledField b z g) v :=
  Finset.measurable_prod _ fun l _ => ((Real.measurable_cosh.comp
    ((h.measurable_eval (v l)).const_mul (b l))).const_mul (a l (v l))).div
      (measurable_tiltZ_field (h.scale (b l)) (μ l) (ha l))

theorem measurable_partsQ_field (h : IsFieldLaw 1 γ z) (ha : ∀ l, IsTiltWeight (a l))
    (b : ι → ℝ) {k : ι → E → ℝ} (hk : ∀ l, Measurable (k l)) (l : ι) :
    Measurable fun g => partsQ μ a (scaledField b z g) k l :=
  (measurable_tiltD_field (h.scale (b l)) (μ l) (ha l) (hk l)).div
    (measurable_tiltZ_field (h.scale (b l)) (μ l) (ha l))

theorem measurable_values (h : IsFieldLaw 1 γ z) (b : ι → ℝ) (v : ι → E) :
    Measurable fun g => fun l => b l * z (v l) g :=
  Measurable.of_eval fun l => (h.measurable_eval (v l)).const_mul (b l)

theorem abs_partsQ_le (ha : ∀ l, IsTiltWeight (a l)) (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1)
    (y : ι → E → ℝ) {k : ι → E → ℝ} {K : ℝ} (hK : 0 ≤ K) (hk : ∀ l w, ‖w‖ ≤ 1 → |k l w| ≤ K)
    (l : ι) : |partsQ μ a y k l| ≤ K :=
  abs_tiltD_div_le (ha l) hK ((hb l).mono fun w hw => hk l w hw)

/-! ## Integrability on the product of the line and the field -/

section Line

variable [IsProbabilityMeasure γ] {S : E → ℝ × Γ → ℝ}

/-- The integrability test on the product of the line and the field. -/
theorem parts_integrable_line (hS : IsFieldLaw 1 ((gaussianReal 0 1).prod γ) S) (b : ι → ℝ)
    (v : ι → E) {K : ℝ × Γ → ℝ} (hK : Measurable K) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ p, |K p| ≤ C * Real.exp (c * (|p.1| + ∑ l, |b l * S (v l) p|))) :
    Integrable K ((gaussianReal 0 1).prod γ) := by
  have h1 : Integrable (fun p : ℝ × Γ => Real.exp (2 * c * |p.1|)) ((gaussianReal 0 1).prod γ) :=
    (integrable_exp_abs_gaussian (2 * c)).comp_fst γ
  have h2 := integrable_exp_scaled hS b v (c := 2 * c) (by linarith)
  refine ((h1.add h2).const_mul C).mono' hK.aestronglyMeasurable (.of_forall fun p => ?_)
  refine (hb p).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h3 := exp_add_le (c * |p.1|) (c * ∑ l, |b l * S (v l) p|)
  rw [← mul_add, ← mul_assoc, ← mul_assoc] at h3
  exact h3

theorem parts_integrable_test (hS : IsFieldLaw 1 ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1) (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c)
    {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    Integrable (fun p => partsW μ a (scaledField b S p) v * f fun l => b l * S (v l) p)
      ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA0, hA⟩ := exists_partsW_le ha
  have hC := hf.C_nonneg
  refine parts_integrable_line hS b v ((measurable_partsW_field hS ha b v).mul
    (hf.diff.continuous.measurable.comp (measurable_values hS b v))) (C := A * C) (c := 1 + c)
    (by linarith [hf.c_nonneg]) (by positivity) fun p => ?_
  rw [abs_mul]
  calc _ ≤ A * Real.exp (∑ l, |b l * S (v l) p|)
        * (C * Real.exp (c * ∑ l, |b l * S (v l) p|)) :=
        mul_le_mul (hA μ inferInstance hb _ v hv) (hf.bound _) (abs_nonneg _) (by positivity)
    _ = A * C * (Real.exp (∑ l, |b l * S (v l) p|)
        * Real.exp (c * ∑ l, |b l * S (v l) p|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le' hf.c_nonneg _ _) (by positivity)

theorem parts_integrable_test_mul (hS : IsFieldLaw 1 ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1) (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c)
    {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    Integrable (fun p => p.1 * (partsW μ a (scaledField b S p) v * f fun l => b l * S (v l) p))
      ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA0, hA⟩ := exists_partsW_le ha
  have hC := hf.C_nonneg
  refine parts_integrable_line hS b v (measurable_fst.mul ((measurable_partsW_field hS ha b v).mul
    (hf.diff.continuous.measurable.comp (measurable_values hS b v)))) (C := A * C) (c := 1 + c)
    (by linarith [hf.c_nonneg]) (by positivity) fun p => ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ |p.1| * (A * Real.exp (∑ l, |b l * S (v l) p|)
        * (C * Real.exp (c * ∑ l, |b l * S (v l) p|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hA μ inferInstance hb _ v hv) (hf.bound _)
          (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ = A * C * (|p.1| * (Real.exp (∑ l, |b l * S (v l) p|)
        * Real.exp (c * ∑ l, |b l * S (v l) p|))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le hf.c_nonneg _ _) (by positivity)

theorem parts_integrable_bracket (hS : IsFieldLaw 1 ((gaussianReal 0 1).prod γ) S)
    (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1) (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c)
    {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1) {k : ι → E → ℝ} (hkm : ∀ l, Measurable (k l)) {K : ℝ}
    (hK : 0 ≤ K) (hk : ∀ l w, ‖w‖ ≤ 1 → |k l w| ≤ K) :
    Integrable (fun p => partsW μ a (scaledField b S p) v
      * partsTerm f (fun l => k l (v l)) (fun l => b l * S (v l) p)
        (partsQ μ a (scaledField b S p) k)) ((gaussianReal 0 1).prod γ) := by
  obtain ⟨A, hA0, hA⟩ := exists_partsW_le ha
  have hC := hf.C_nonneg
  have hBm := measurable_partsTerm hf.diff (fun l => measurable_const (a := k l (v l)))
    (fun l => (hS.measurable_eval (v l)).const_mul (b l))
    fun l => measurable_partsQ_field (μ := μ) hS ha b hkm l
  refine parts_integrable_line hS b v ((measurable_partsW_field hS ha b v).mul hBm)
    (C := A * (K * C * (1 + 2 * Fintype.card ι))) (c := 1 + c) (by linarith [hf.c_nonneg])
    (by positivity) fun p => ?_
  rw [abs_mul]
  calc _ ≤ A * Real.exp (∑ l, |b l * S (v l) p|) * (K * C * (1 + 2 * Fintype.card ι)
        * Real.exp (c * ∑ l, |b l * S (v l) p|)) :=
        mul_le_mul (hA μ inferInstance hb _ v hv) (abs_partsTerm_le hf hK (fun l => hk l _ (hv l))
          (abs_partsQ_le ha hb _ hK hk)) (abs_nonneg _) (by positivity)
    _ = A * (K * C * (1 + 2 * Fintype.card ι)) * (Real.exp (∑ l, |b l * S (v l) p|)
        * Real.exp (c * ∑ l, |b l * S (v l) p|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_exp_sum_le' hf.c_nonneg _ _) (by positivity)

end Line

/-! ## The formula in the new component -/

/-- The scaled field along the new component. -/
theorem scaled_shift (t : ℝ) (e : E) (z : E → Γ → ℝ) (w : E) (x : ℝ) (g : Γ) :
    t * shiftField 1 e z w (x, g)
      = t * ⟪w, e⟫ * x + (t * z w g - ⟪w, e⟫ * (t * z e g)) := by
  rw [shiftField]; ring

theorem abs_scaled_coeff_le (b : ι → ℝ) {e : E} (he : ‖e‖ ≤ 1) (l : ι) (w : E) (hw : ‖w‖ ≤ 1) :
    |b l * ⟪w, e⟫| ≤ ∑ l, |b l| :=
  (abs_dir_coeff_le he hw).trans (abs_le_sum_abs b l)

/-- The integration by parts formula in the new component `x` of the field. -/
theorem parts_shift_ibp (h : IsFieldLaw 1 γ z) (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1)
    (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c) {e : E} (he : ‖e‖ = 1 ∨ e = 0)
    {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    ∀ᵐ g ∂γ,
      ∫ x, x * (partsW μ a (scaledField b (shiftField 1 e z) (x, g)) v
          * f fun l => b l * shiftField 1 e z (v l) (x, g)) ∂gaussianReal 0 1
        = ∫ x, partsW μ a (scaledField b (shiftField 1 e z) (x, g)) v
          * partsTerm f (fun l => b l * ⟪v l, e⟫) (fun l => b l * shiftField 1 e z (v l) (x, g))
            (partsQ μ a (scaledField b (shiftField 1 e z) (x, g)) fun l w => b l * ⟪w, e⟫)
          ∂gaussianReal 0 1 := by
  have := h.prob
  have hS := h.shift he
  have hen : ‖e‖ ≤ 1 := by rcases he with he | he <;> simp [he]
  have hB : 0 ≤ ∑ l, |b l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcm := fun l => measurable_dir_coeff (b l) e
  filter_upwards [(parts_integrable_test (b := b) hS hb ha hf hv).prod_left_ae,
    (parts_integrable_test_mul (b := b) hS hb ha hf hv).prod_left_ae,
    (parts_integrable_bracket (b := b) hS hb ha hf hv hcm hB
      (abs_scaled_coeff_le b hen)).prod_left_ae,
    ae_all_iff.2 fun l => ae_integrable_exp_field (h.scale (b l)) (hb l) (ha l)]
    with g g0 g1 g2 hg
  refine stein (fun x => ?_) g0 g1 g2
  have hrm := fun l => measurable_rest (h.scale (b l)) e g
  have hri := fun l => integrable_rest (h.scale (b l)) (hb l) (ha l) hen (hg l)
  have hcb := fun l => (hb l).mono (abs_scaled_coeff_le b hen l)
  have hZ := fun l => hasDerivAt_tiltZ_line (ha l) (hcm l) (hrm l) (hcb l) (hri l) x
  have hZ1 := fun l => one_le_tiltZ (ha l) (hb l)
    (integrable_line (ha l) (hcm l) (hrm l) (hcb l) (hri l) x)
  have key := hasDerivAt_partsW_line hf.diff (fun l => a l (v l)) (fun l => b l * ⟪v l, e⟫)
    (fun l => b l * z (v l) g - ⟪v l, e⟫ * (b l * z e g)) hZ
    fun l => (zero_lt_one.trans_le (hZ1 l)).ne'
  have e1 : ∀ x : ℝ, scaledField b (shiftField 1 e z) (x, g)
      = fun l w => b l * ⟪w, e⟫ * x + (b l * z w g - ⟪w, e⟫ * (b l * z e g)) := fun x =>
    funext fun l => funext fun w => scaled_shift (b l) e z w x g
  simp only [e1, scaled_shift]
  exact key

end KacSpinGlass.Limit
