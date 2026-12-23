-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsLine

/-!
# Integration by parts for finitely many labels with their own laws and temperatures

`parts_field_ibp`: for fixed laws `μ l` on the unit ball, fixed vectors `v l` of the unit ball, the
fields `Y l = b l * z(v l)` and `W = ∏ a_l(v_l) cosh(Y_l) / Z_l`,

`E[W Y_i f(Y)] = E[W (∑ K_l ∂_l f(Y) + f(Y) (∑ K_l tanh Y_l - ∑ D_l / Z_l))]`,

with `K_l = b_i b_l ⟪v_i, v_l⟫` and `D_l = ∫ a_l(w) b_i b_l ⟪v_i, w⟫ sinh(b_l z(w)) μ_l(dw)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E Γ Γ' ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Γ] [MeasurableSpace Γ'] [Fintype ι] {γ : Measure Γ}
  {z : E → Γ → ℝ} {γ' : Measure Γ'} {z' : E → Γ' → ℝ} {μ : ι → Measure E}
  [∀ l, IsProbabilityMeasure (μ l)] {a : ι → E → ℝ} {b : ι → ℝ} {f : (ι → ℝ) → ℝ} {C c : ℝ}

/-! ## The joint law of the values and of the normalizations -/

/-- The two integrands of the label `l`. -/
noncomputable def partsPair (a : ι → E → ℝ) (b : ι → ℝ) (k : ι → E → ℝ) (l : ι) (w : E) (y : ℝ) :
    ℝ × ℝ :=
  (a l w * Real.cosh (b l * y), a l w * (k l w * Real.sinh (b l * y)))

theorem measurable_partsPair (ha : ∀ l, IsTiltWeight (a l)) (b : ι → ℝ) {k : ι → E → ℝ}
    (hk : ∀ l, Measurable (k l)) (l : ι) : Measurable (Function.uncurry (partsPair a b k l)) := by
  have ha1 : Measurable fun p : E × ℝ => a l p.1 := (ha l).meas.comp measurable_fst
  have hy : Measurable fun p : E × ℝ => b l * p.2 := measurable_snd.const_mul (b l)
  exact (ha1.mul (Real.measurable_cosh.comp hy)).prodMk
    (ha1.mul (((hk l).comp measurable_fst).mul (Real.measurable_sinh.comp hy)))

/-- The integrals of the two integrands are `Z` and `D`. -/
theorem ae_partsPair (h : IsFieldLaw 1 γ z) (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1)
    (ha : ∀ l, IsTiltWeight (a l)) (b : ι → ℝ) {k : ι → E → ℝ} (hkm : ∀ l, Measurable (k l))
    (hk : ∀ l w, ‖w‖ ≤ 1 → |k l w| ≤ 1) :
    ∀ᵐ g ∂γ, ∀ l, Integrable (fun w => partsPair a b k l w (z w g)) (μ l) ∧
      ∫ w, partsPair a b k l w (z w g) ∂μ l
        = (tiltZ (μ l) (a l) (scaledField b z g l), tiltD (μ l) (a l) (scaledField b z g l)
            (k l)) := by
  refine ae_all_iff.2 fun l => ?_
  filter_upwards [ae_integrable_exp_field (h.scale (b l)) (hb l) (ha l)] with g hg
  have hy := measurable_field_right (h.scale (b l)) g
  have h1 := integrable_cosh_of_exp (ha l) hy hg
  have h2 := integrable_sinh_of_exp (ha l) hy (hkm l) ((hb l).mono fun w hw => hk l w hw) hg
  exact ⟨h1.prodMk h2, integral_pair h1 h2⟩

/-- The joint law of the values, of all `Z` and of all `D` is the same for two fields. -/
theorem parts_transfer [Nonempty ι] (h : IsFieldLaw 1 γ z) (h' : IsFieldLaw 1 γ' z')
    (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1) (ha : ∀ l, IsTiltWeight (a l)) (b : ι → ℝ) {k : ι → E → ℝ}
    (hkm : ∀ l, Measurable (k l)) (hk : ∀ l w, ‖w‖ ≤ 1 → |k l w| ≤ 1) (v : ι → E)
    {H : (ι → ℝ) × (ι → ℝ × ℝ) → ℝ} (hH : Measurable H) :
    ∫ g, H (fun l => z (v l) g, fun l => (tiltZ (μ l) (a l) (scaledField b z g l),
        tiltD (μ l) (a l) (scaledField b z g l) (k l))) ∂γ
      = ∫ g, H (fun l => z' (v l) g, fun l => (tiltZ (μ l) (a l) (scaledField b z' g l),
        tiltD (μ l) (a l) (scaledField b z' g l) (k l))) ∂γ' := by
  have e1 := ae_partsPair h hb ha b hkm hk
  have e2 := ae_partsPair h' hb ha b hkm hk
  have main := parts_integral_comp_eq h h' (measurable_partsPair ha b hkm)
    (e1.mono fun _ hg l => (hg l).1) (e2.mono fun _ hg l => (hg l).1) v hH
  refine (integral_congr_ae (e1.mono fun g hg => ?_)).trans
    (main.trans (integral_congr_ae (e2.mono fun g hg => ?_)))
  · simp only [(hg _).2]
  · simp only [(hg _).2]

/-! ## The formula -/

theorem coeff_dir (s t : ℝ) (u w : E) : s * ‖u‖ * (t * ⟪w, dir u⟫) = s * t * ⟪u, w⟫ := by
  rw [← norm_mul_inner_dir u w]; ring

/-- The coefficients in the direction `u` turn into the inner products with `u`. -/
theorem partsTerm_dir (μ : ι → Measure E) (a : ι → E → ℝ) (b : ι → ℝ) (s : ℝ) (u : E) (v : ι → E)
    (x : ι → ℝ) (y : ι → E → ℝ) :
    s * ‖u‖ * partsTerm f (fun l => b l * ⟪v l, dir u⟫) x
        (partsQ μ a y fun l w => b l * ⟪w, dir u⟫)
      = partsTerm f (fun l => s * b l * ⟪u, v l⟫) x (partsQ μ a y fun l w => s * b l * ⟪u, w⟫) := by
  rw [mul_partsTerm]
  simp only [partsQ, ← mul_div_assoc, mul_tiltD, coeff_dir]
  rfl

/-- The formula for the field with a new component in the direction of `v i`. -/
theorem parts_shift_integral (h : IsFieldLaw 1 γ z) (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1)
    (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c) {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1)
    (i : ι) :
    ∫ p, partsW μ a (scaledField b (shiftField 1 (dir (v i)) z) p) v
        * (b i * shiftField 1 (dir (v i)) z (v i) p
          * f fun l => b l * shiftField 1 (dir (v i)) z (v l) p) ∂(gaussianReal 0 1).prod γ
      = ∫ p, partsW μ a (scaledField b (shiftField 1 (dir (v i)) z) p) v
        * partsTerm f (fun l => b i * b l * ⟪v i, v l⟫)
          (fun l => b l * shiftField 1 (dir (v i)) z (v l) p)
          (partsQ μ a (scaledField b (shiftField 1 (dir (v i)) z) p)
            fun l w => b i * b l * ⟪v i, w⟫) ∂(gaussianReal 0 1).prod γ := by
  have := h.prob
  have he := dir_norm (v i)
  have hS := h.shift he
  have i1 := parts_integrable_test_mul (b := b) hS hb ha hf hv
  have i2 := parts_integrable_bracket (b := b) hS hb ha hf hv
    (fun l => measurable_dir_coeff (b l) (dir (v i)))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_scaled_coeff_le b (dir_norm_le (v i)))
  have hself : ∀ᵐ p ∂(gaussianReal 0 1).prod γ,
      shiftField 1 (dir (v i)) z (v i) p = 1 * ‖v i‖ * p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (shiftField_self h (v i))] with p hp
    exact hp p.1
  calc _ = b i * ‖v i‖ * ∫ p, p.1 * (partsW μ a
        (scaledField b (shiftField 1 (dir (v i)) z) p) v
        * f fun l => b l * shiftField 1 (dir (v i)) z (v l) p) ∂(gaussianReal 0 1).prod γ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hself.mono fun p hp => ?_)
        simp only [hp]; ring
    _ = b i * ‖v i‖ * ∫ p, partsW μ a (scaledField b (shiftField 1 (dir (v i)) z) p) v
        * partsTerm f (fun l => b l * ⟪v l, dir (v i)⟫)
          (fun l => b l * shiftField 1 (dir (v i)) z (v l) p)
          (partsQ μ a (scaledField b (shiftField 1 (dir (v i)) z) p)
            fun l w => b l * ⟪w, dir (v i)⟫) ∂(gaussianReal 0 1).prod γ := by
        rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
        exact congrArg _ (integral_congr_ae (parts_shift_ibp h hb ha hf he hv))
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [mul_left_comm (b i * ‖v i‖), partsTerm_dir]

/-- **Integration by parts for fixed laws and fixed vectors.** -/
theorem parts_field_ibp (h : IsFieldLaw 1 γ z) (hb : ∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1)
    (ha : ∀ l, IsTiltWeight (a l)) (hf : IsPartsTest f C c) {v : ι → E} (hv : ∀ l, ‖v l‖ ≤ 1)
    (i : ι) :
    ∫ g, partsW μ a (scaledField b z g) v * (b i * z (v i) g * f fun l => b l * z (v l) g) ∂γ
      = ∫ g, partsW μ a (scaledField b z g) v
        * partsTerm f (fun l => b i * b l * ⟪v i, v l⟫) (fun l => b l * z (v l) g)
          (partsQ μ a (scaledField b z g) fun l w => b i * b l * ⟪v i, w⟫) ∂γ := by
  have := h.prob
  have : Nonempty ι := ⟨i⟩
  have hS := h.shift (dir_norm (v i))
  have hy : ∀ l, Measurable fun q : (ι → ℝ) × (ι → ℝ × ℝ) => q.1 l := fun l =>
    (measurable_pi_apply l).comp measurable_fst
  have hy' : ∀ l, Measurable fun q : (ι → ℝ) × (ι → ℝ × ℝ) => b l * q.1 l := fun l =>
    (hy l).const_mul (b l)
  have hz : ∀ l, Measurable fun q : (ι → ℝ) × (ι → ℝ × ℝ) => (q.2 l).1 := fun l =>
    measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
  have hd : ∀ l, Measurable fun q : (ι → ℝ) × (ι → ℝ × ℝ) => (q.2 l).2 := fun l =>
    measurable_snd.comp ((measurable_pi_apply l).comp measurable_snd)
  have hw : Measurable fun q : (ι → ℝ) × (ι → ℝ × ℝ) =>
      ∏ l, a l (v l) * Real.cosh (b l * q.1 l) / (q.2 l).1 :=
    Finset.measurable_prod _ fun l _ =>
      ((Real.measurable_cosh.comp (hy' l)).const_mul _).div (hz l)
  have hkm : ∀ _l : ι, Measurable fun w : E => ⟪v i, w⟫ := fun _ => measurable_inner_left (v i)
  have hk : ∀ (_l : ι) (w : E), ‖w‖ ≤ 1 → |⟪v i, w⟫| ≤ 1 := fun _ w hw =>
    abs_inner_le_one (hv i) hw
  have e1 := parts_transfer (μ := μ) h hS hb ha b hkm hk v
    (H := fun q => (∏ l, a l (v l) * Real.cosh (b l * q.1 l) / (q.2 l).1)
      * (b i * q.1 i * f fun l => b l * q.1 l))
    (hw.mul ((hy' i).mul (hf.diff.continuous.measurable.comp (Measurable.of_eval hy'))))
  have e2 := parts_transfer (μ := μ) h hS hb ha b hkm hk v
    (H := fun q => (∏ l, a l (v l) * Real.cosh (b l * q.1 l) / (q.2 l).1)
      * partsTerm f (fun l => b i * b l * ⟪v i, v l⟫) (fun l => b l * q.1 l)
        fun l => b i * b l * (q.2 l).2 / (q.2 l).1)
    (hw.mul (measurable_partsTerm hf.diff (fun _ => measurable_const) hy'
      fun l => ((hd l).const_mul _).div (hz l)))
  have e3 := parts_shift_integral (b := b) h hb ha hf hv i
  have e4 : ∀ y : ι → E → ℝ, partsQ μ a y (fun l w => b i * b l * ⟪v i, w⟫)
      = fun l => b i * b l * tiltD (μ l) (a l) (y l) (fun w => ⟪v i, w⟫)
        / tiltZ (μ l) (a l) (y l) := fun y => funext fun l => by rw [partsQ, ← mul_tiltD]
  simp only [e4] at e3 ⊢
  exact e1.trans (e3.trans e2.symm)

end KacSpinGlass.Limit
