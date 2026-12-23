-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldFormula
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integration by parts for finitely many labels: the weights and the bracket

Every label `l` of a finite set has its own law `μ l`, its own radial weight `a l` and its own
field `y l`.

* `partsW`: the density `∏ a_l(v_l) cosh(y_l(v_l)) / Z_l` of the reweighted labels;
* `partsTerm`: the bracket `Df(y) s + f(y) (∑ s_l tanh y_l - ∑ q_l)`;
* `hasDerivAt_partsW_line`: the derivative of the density times `f(y)` along a line of fields.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## The bracket -/

section Bracket

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {C c : ℝ}

/-- The bracket of the integration by parts formula, with coefficients `s l` and `q l`. -/
noncomputable def partsTerm (f : (ι → ℝ) → ℝ) (s y q : ι → ℝ) : ℝ :=
  fderiv ℝ f y s + f y * (∑ l, s l * Real.tanh (y l) - ∑ l, q l)

/-- A `C¹` function of finitely many variables that grows at most exponentially together with its
derivative. -/
structure IsPartsTest (f : (ι → ℝ) → ℝ) (C c : ℝ) : Prop where
  diff : ContDiff ℝ 1 f
  c_nonneg : 0 ≤ c
  bound : ∀ y, |f y| ≤ C * Real.exp (c * ∑ l, |y l|)
  bound' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * Real.exp (c * ∑ l, |y l|)

theorem IsPartsTest.C_nonneg (hf : IsPartsTest f C c) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf.bound 0)) (Real.exp_pos _)

theorem isPartsTest_of_bound (hf : ContDiff ℝ 1 f)
    (hb : ∀ y, |f y| + ‖fderiv ℝ f y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) :
    IsPartsTest f C |c| := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hb 0)) (Real.exp_pos _)
  have h1 : ∀ y : ι → ℝ, C * Real.exp (c * ∑ l, |y l|) ≤ C * Real.exp (|c| * ∑ l, |y l|) :=
    fun y => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_abs_self c) (Finset.sum_nonneg fun _ _ => abs_nonneg _))) hC
  exact ⟨hf, abs_nonneg c,
    fun y => ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb y)).trans (h1 y),
    fun y => ((le_add_of_nonneg_left (abs_nonneg _)).trans (hb y)).trans (h1 y)⟩

theorem mul_partsTerm (s y q : ι → ℝ) (k : ℝ) :
    k * partsTerm f s y q = partsTerm f (fun l => k * s l) y fun l => k * q l := by
  have h1 : (fun l => k * s l) = k • s := rfl
  have h2 : ∑ l, k * s l * Real.tanh (y l) = k * ∑ l, s l * Real.tanh (y l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [partsTerm, partsTerm, h2, ← Finset.mul_sum, h1, map_smul, smul_eq_mul]
  ring

theorem abs_sum_le_card {K : ℝ} {q : ι → ℝ} (hq : ∀ l, |q l| ≤ K) :
    |∑ l, q l| ≤ Fintype.card ι * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |q l| ≤ ∑ _l : ι, K := Finset.sum_le_sum fun l _ => hq l
    _ = _ := by simp

theorem abs_partsTerm_le (hf : IsPartsTest f C c) {s y q : ι → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ l, |s l| ≤ K) (hq : ∀ l, |q l| ≤ K) :
    |partsTerm f s y q|
      ≤ K * C * (1 + 2 * Fintype.card ι) * Real.exp (c * ∑ l, |y l|) := by
  set X := C * Real.exp (c * ∑ l, |y l|) with hX
  have hX0 : 0 ≤ X := mul_nonneg hf.C_nonneg (Real.exp_pos _).le
  have h1 : |fderiv ℝ f y s| ≤ X * K := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hf.bound' y) ?_
      (norm_nonneg _) hX0)
    exact (pi_norm_le_iff_of_nonneg hK).2 fun l => hs l
  have h2 : ∀ l, |s l * Real.tanh (y l)| ≤ K := fun l => by
    rw [abs_mul]
    exact (mul_le_mul (hs l) (abs_tanh_le_one _) (abs_nonneg _) hK).trans_eq (mul_one K)
  have h3 : |∑ l, s l * Real.tanh (y l) - ∑ l, q l| ≤ 2 * Fintype.card ι * K :=
    (abs_sub _ _).trans ((add_le_add (abs_sum_le_card h2) (abs_sum_le_card hq)).trans_eq
      (by ring))
  have h4 : |f y * (∑ l, s l * Real.tanh (y l) - ∑ l, q l)| ≤ X * (2 * Fintype.card ι * K) := by
    rw [abs_mul]; exact mul_le_mul (hf.bound y) h3 (abs_nonneg _) hX0
  calc _ ≤ X * K + X * (2 * Fintype.card ι * K) := (abs_add_le _ _).trans (add_le_add h1 h4)
    _ = _ := by rw [hX]; ring

theorem measurable_partsTerm {Ξ : Type*} [MeasurableSpace Ξ] (hf : ContDiff ℝ 1 f)
    {s y q : Ξ → ι → ℝ} (hs : ∀ l, Measurable fun x => s x l)
    (hy : ∀ l, Measurable fun x => y x l) (hq : ∀ l, Measurable fun x => q x l) :
    Measurable fun x => partsTerm f (s x) (y x) (q x) := by
  have hy' : Measurable y := Measurable.of_eval hy
  have hs' : Measurable s := Measurable.of_eval hs
  have h1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) => fderiv ℝ f p.1 p.2 :=
    ((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  exact (h1.measurable.comp (hy'.prodMk hs')).add ((hf.continuous.measurable.comp hy').mul
    ((Finset.measurable_sum _ fun l _ => (hs l).mul (measurable_tanh.comp (hy l))).sub
      (Finset.measurable_sum _ fun l _ => hq l)))

/-- The derivative of `f(y) ∏ A_l cosh(y_l) / Z_l` along a line of fields. -/
theorem hasDerivAt_partsW_line (hf : ContDiff ℝ 1 f) (A S R : ι → ℝ) {Z : ι → ℝ → ℝ}
    {Z' : ι → ℝ} {x : ℝ} (hZ : ∀ l, HasDerivAt (Z l) (Z' l) x) (hZ0 : ∀ l, Z l x ≠ 0) :
    HasDerivAt (fun x => (∏ l, A l * Real.cosh (S l * x + R l) / Z l x)
        * f fun l => S l * x + R l)
      ((∏ l, A l * Real.cosh (S l * x + R l) / Z l x)
        * partsTerm f S (fun l => S l * x + R l) fun l => Z' l / Z l x) x := by
  have hl : ∀ l, HasDerivAt (fun x => S l * x + R l) (S l) x := fun l => by
    simpa using ((hasDerivAt_id x).const_mul (S l)).add_const (R l)
  have hP := hasDerivAt_prod Finset.univ
    (b := fun l x => A l * Real.cosh (S l * x + R l) / Z l x)
    (t := fun l => S l * Real.tanh (S l * x + R l) - Z' l / Z l x) (x := x) fun l _ => by
      refine (((hl l).cosh.const_mul (A l)).div (hZ l) (hZ0 l)).congr_deriv ?_
      have h1 := (Real.cosh_pos (S l * x + R l)).ne'
      have h2 := hZ0 l
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
  have hF : HasDerivAt (fun x => f fun l => S l * x + R l)
      (fderiv ℝ f (fun l => S l * x + R l) S) x :=
    ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.2 hl)
  refine (hP.mul hF).congr_deriv ?_
  rw [partsTerm, Finset.sum_sub_distrib]
  ring

end Bracket

/-! ## The density -/

section Density

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Fintype ι] {μ : ι → Measure E} [∀ l, IsProbabilityMeasure (μ l)] {a : ι → E → ℝ}

/-- The density of independent vectors from the reweighted laws of the labels. -/
noncomputable def partsW (μ : ι → Measure E) (a y : ι → E → ℝ) (v : ι → E) : ℝ :=
  ∏ l, a l (v l) * Real.cosh (y l (v l)) / tiltZ (μ l) (a l) (y l)

theorem partsW_nonneg (ha : ∀ l, IsTiltWeight (a l)) (y : ι → E → ℝ) (v : ι → E) :
    0 ≤ partsW μ a y v :=
  Finset.prod_nonneg fun l _ => div_nonneg
    (mul_nonneg ((ha l).pos _).le (Real.cosh_pos _).le) (tiltZ_nonneg (ha l))

/-- The density is at most `A exp (∑ |y_l(v_l)|)` for vectors in the unit ball. -/
theorem exists_partsW_le (ha : ∀ l, IsTiltWeight (a l)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ μ : ι → Measure E, (∀ l, IsProbabilityMeasure (μ l)) →
      (∀ l, ∀ᵐ w ∂μ l, ‖w‖ ≤ 1) → ∀ (y : ι → E → ℝ) (v : ι → E), (∀ l, ‖v l‖ ≤ 1) →
        |partsW μ a y v| ≤ A * Real.exp (∑ l, |y l (v l)|) := by
  choose A hA using fun l => (ha l).bdd
  have hA0 : ∀ l, 0 ≤ A l := fun l => weight_bound_nonneg (ha l) (hA l)
  refine ⟨∏ l, A l, Finset.prod_nonneg fun l _ => hA0 l, fun μ _ hb y v hv => ?_⟩
  rw [abs_of_nonneg (partsW_nonneg ha y v), Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun l _ => div_nonneg
    (mul_nonneg ((ha l).pos _).le (Real.cosh_pos _).le) (tiltZ_nonneg (ha l))) fun l _ => ?_
  rw [div_eq_mul_inv]
  refine (mul_le_of_le_one_right (mul_nonneg ((ha l).pos _).le (Real.cosh_pos _).le)
    (inv_tiltZ_le_one (ha l) (hb l))).trans ?_
  exact mul_le_mul (hA l _ (hv l)) (cosh_le_exp_abs' _) (Real.cosh_pos _).le (hA0 l)

end Density

end KacSpinGlass.Limit
