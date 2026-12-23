-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Finite-dimensional laws of the Gaussian field

`IsFieldLaw β γ Y` keeps the measurability and the characteristic functions of `IsGaussField`. It
determines the finite-dimensional laws (`IsFieldLaw.map_eq`), gives the exponential moments, and is
stable under the resampling of the field in one direction `e` (`IsFieldLaw.shift`): with an
independent standard Gaussian `x`, the field `β ⟪v, e⟫ x + Y(v) - ⟪v, e⟫ Y(e)` has the same law.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E Γ Γ' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] [MeasurableSpace Γ']

/-- `Y v`, `v ∈ E`, is a jointly measurable centered Gaussian field with covariance
`β² ⟪v, w⟫`. -/
structure IsFieldLaw (β : ℝ) (γ : Measure Γ) (Y : E → Γ → ℝ) : Prop where
  prob : IsProbabilityMeasure γ
  meas : Measurable fun p : E × Γ => Y p.1 p.2
  charFun : ∀ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ),
    ∫ g, Complex.exp (Complex.I * ((∑ j, t j * Y (v j) g : ℝ) : ℂ)) ∂γ
      = Complex.exp (-((β ^ 2 * ‖∑ j, t j • v j‖ ^ 2 / 2 : ℝ) : ℂ))

theorem IsGaussField.law {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} (h : IsGaussField β γ Y) :
    IsFieldLaw β γ Y := ⟨h.prob, h.meas, h.charFun⟩

namespace IsFieldLaw

variable {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} {γ' : Measure Γ'} {Y' : E → Γ' → ℝ}
  {ι : Type*} [Fintype ι]

theorem measurable_eval (h : IsFieldLaw β γ Y) (v : E) : Measurable (Y v) :=
  h.meas.comp measurable_prodMk_left

theorem charFun_fintype (h : IsFieldLaw β γ Y) (v : ι → E) (t : ι → ℝ) :
    ∫ g, Complex.exp (Complex.I * ((∑ j, t j * Y (v j) g : ℝ) : ℂ)) ∂γ
      = Complex.exp (-((β ^ 2 * ‖∑ j, t j • v j‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have e := Fintype.equivFin ι
  have key := h.charFun _ (fun k => v (e.symm k)) (fun k => t (e.symm k))
  have h1 : ∀ g, ∑ k, t (e.symm k) * Y (v (e.symm k)) g = ∑ j, t j * Y (v j) g := fun g =>
    Equiv.sum_comp e.symm fun j => t j * Y (v j) g
  have h2 : ∑ k, t (e.symm k) • v (e.symm k) = ∑ j, t j • v j :=
    Equiv.sum_comp e.symm fun j => t j • v j
  simpa only [h1, h2] using key

/-- A finite linear combination of the field is a centered Gaussian variable. -/
theorem map_sum (h : IsFieldLaw β γ Y) (v : ι → E) (t : ι → ℝ) :
    γ.map (fun g => ∑ j, t j * Y (v j) g)
      = gaussianReal 0 (Real.toNNReal (β ^ 2 * ‖∑ j, t j • v j‖ ^ 2)) := by
  have := h.prob
  have hm : Measurable fun g => ∑ j, t j * Y (v j) g :=
    Finset.measurable_sum _ fun j _ => (h.measurable_eval _).const_mul _
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable (by fun_prop)]
  have key := h.charFun_fintype v fun j => s * t j
  have h1 : ∀ g, ∑ j, s * t j * Y (v j) g = s * ∑ j, t j * Y (v j) g := fun g => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have h2 : ∑ j, (s * t j) • v j = s • ∑ j, t j • v j := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  simp only [h1, h2] at key
  convert key using 2
  · funext g
    congr 1
    push_cast
    ring
  · rw [Real.coe_toNNReal _ (by positivity), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast
    ring

theorem map_eval (h : IsFieldLaw β γ Y) (v : E) :
    γ.map (Y v) = gaussianReal 0 (Real.toNNReal (β ^ 2 * ‖v‖ ^ 2)) := by
  simpa using h.map_sum (fun _ : Unit => v) fun _ => 1

/-- A linear relation between vectors holds for the field, almost surely. -/
theorem ae_sum_eq_zero (h : IsFieldLaw β γ Y) (v : ι → E) (t : ι → ℝ)
    (hv : ∑ j, t j • v j = 0) : ∀ᵐ g ∂γ, ∑ j, t j * Y (v j) g = 0 := by
  have hm : Measurable fun g => ∑ j, t j * Y (v j) g :=
    Finset.measurable_sum _ fun j _ => (h.measurable_eval _).const_mul _
  have key := h.map_sum v t
  rw [hv] at key
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.toNNReal_zero, gaussianReal_zero_var] at key
  refine ae_of_ae_map (p := fun x : ℝ => x = 0) hm.aemeasurable ?_
  rw [key]
  simp

/-- The finite-dimensional laws of two fields with the same covariance are equal. -/
theorem map_eq (h : IsFieldLaw β γ Y) (h' : IsFieldLaw β γ' Y') (v : ι → E) :
    γ.map (fun g j => Y (v j) g) = γ'.map (fun g j => Y' (v j) g) := by
  classical
  have := h.prob
  have := h'.prob
  have hm : Measurable fun g j => Y (v j) g := Measurable.of_eval fun j => h.measurable_eval _
  have hm' : Measurable fun g j => Y' (v j) g :=
    Measurable.of_eval fun j => h'.measurable_eval _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : ∀ x : ι → ℝ, L x = ∑ j, L (Pi.single j 1) * x j := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (x j) : ι → ℝ) = x j • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_map hm'.aemeasurable (by fun_prop)]
  have k := (h.charFun_fintype v fun j => L (Pi.single j 1)).trans
    (h'.charFun_fintype v fun j => L (Pi.single j 1)).symm
  simp only [← hL] at k
  simpa only [mul_comm Complex.I] using k

/-! ## Exponential moments -/

theorem integrable_exp_eval (h : IsFieldLaw β γ Y) (v : E) (c : ℝ) :
    Integrable (fun g => Real.exp (c * Y v g)) γ := by
  have key : Integrable (fun x => Real.exp (c * x)) (γ.map (Y v)) := by
    rw [h.map_eval]; exact integrable_exp_mul_gaussianReal c
  exact key.comp_measurable (h.measurable_eval v)

theorem integral_exp_eval (h : IsFieldLaw β γ Y) (v : E) (c : ℝ) :
    ∫ g, Real.exp (c * Y v g) ∂γ = Real.exp (β ^ 2 * ‖v‖ ^ 2 * c ^ 2 / 2) := by
  have key := congrFun (mgf_fun_id_gaussianReal (μ := 0)
    (v := Real.toNNReal (β ^ 2 * ‖v‖ ^ 2))) c
  rw [mgf, ← h.map_eval, integral_map (h.measurable_eval v).aemeasurable (by fun_prop)] at key
  rw [key, Real.coe_toNNReal _ (by positivity)]
  simp

theorem exp_abs_le (c x : ℝ) : Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
  · linarith [Real.exp_pos (-c * x)]
  · rw [show c * -x = -c * x by ring]
    linarith [Real.exp_pos (c * x)]

theorem integrable_exp_abs (h : IsFieldLaw β γ Y) (v : E) (c : ℝ) :
    Integrable (fun g => Real.exp (c * |Y v g|)) γ := by
  have hm := h.measurable_eval v
  refine ((h.integrable_exp_eval v c).add (h.integrable_exp_eval v (-c))).mono'
    (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_abs_le _ _

theorem integral_exp_abs_le (h : IsFieldLaw β γ Y) {v : E} (hv : ‖v‖ ≤ 1) (c : ℝ) :
    ∫ g, Real.exp (c * |Y v g|) ∂γ ≤ 2 * Real.exp (β ^ 2 * c ^ 2 / 2) := by
  calc ∫ g, Real.exp (c * |Y v g|) ∂γ
      ≤ ∫ g, (Real.exp (c * Y v g) + Real.exp (-c * Y v g)) ∂γ :=
        integral_mono (h.integrable_exp_abs v c)
          ((h.integrable_exp_eval v c).add (h.integrable_exp_eval v (-c))) fun g => exp_abs_le _ _
    _ = 2 * Real.exp (β ^ 2 * ‖v‖ ^ 2 * c ^ 2 / 2) := by
        rw [integral_add (h.integrable_exp_eval v c) (h.integrable_exp_eval v (-c)),
          h.integral_exp_eval, h.integral_exp_eval, neg_sq, two_mul]
    _ ≤ 2 * Real.exp (β ^ 2 * c ^ 2 / 2) := by
        have h1 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
        have h2 : β ^ 2 * ‖v‖ ^ 2 * c ^ 2 ≤ β ^ 2 * c ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg c)]
        gcongr

end IsFieldLaw

/-- The exponential of a sum is below a sum of exponentials. -/
theorem exp_sum_le {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (y : ι → ℝ) :
    Real.exp (c * ∑ j, y j) ≤ 1 + ∑ j, Real.exp (c * Fintype.card ι * y j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨k, hk⟩ := Finite.exists_max y
  have h1 : ∑ j, y j ≤ Fintype.card ι * y k := by
    simpa using Finset.sum_le_card_nsmul Finset.univ y (y k) fun j _ => hk j
  have h2 : Real.exp (c * Fintype.card ι * y k) ≤ ∑ j, Real.exp (c * Fintype.card ι * y j) :=
    Finset.single_le_sum (f := fun j => Real.exp (c * Fintype.card ι * y j))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  have h3 : Real.exp (c * ∑ j, y j) ≤ Real.exp (c * Fintype.card ι * y k) := by
    rw [mul_assoc]; gcongr
  linarith

/-- A bound for the joint exponential moments of `n` values of the field on the unit ball. -/
noncomputable def expBound (β c : ℝ) (n : ℕ) : ℝ :=
  1 + n * (2 * Real.exp (β ^ 2 * (c * n) ^ 2 / 2))

namespace IsFieldLaw

variable {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} {ι : Type*} [Fintype ι]

theorem integrable_exp_sum (h : IsFieldLaw β γ Y) {c : ℝ} (hc : 0 ≤ c) (v : ι → E) :
    Integrable (fun g => Real.exp (c * ∑ j, |Y (v j) g|)) γ := by
  have := h.prob
  have hm := fun j => h.measurable_eval (v j)
  refine ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun j _ =>
    h.integrable_exp_abs (v j) (c * Fintype.card ι))).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa using exp_sum_le hc fun j => |Y (v j) g|

theorem integral_exp_sum_le (h : IsFieldLaw β γ Y) {c : ℝ} (hc : 0 ≤ c) {v : ι → E}
    (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∫ g, Real.exp (c * ∑ j, |Y (v j) g|) ∂γ ≤ expBound β c (Fintype.card ι) := by
  have := h.prob
  have hi := fun j : ι => h.integrable_exp_abs (v j) (c * Fintype.card ι)
  calc ∫ g, Real.exp (c * ∑ j, |Y (v j) g|) ∂γ
      ≤ ∫ g, (1 + ∑ j, Real.exp (c * Fintype.card ι * |Y (v j) g|)) ∂γ :=
        integral_mono (h.integrable_exp_sum hc v)
          ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun j _ => hi j))
          fun g => exp_sum_le hc _
    _ = 1 + ∑ j, ∫ g, Real.exp (c * Fintype.card ι * |Y (v j) g|) ∂γ := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hi j),
          integral_finsetSum _ fun j _ => hi j]
        simp
    _ ≤ 1 + ∑ _j : ι, 2 * Real.exp (β ^ 2 * (c * Fintype.card ι) ^ 2 / 2) := by
        gcongr with j; exact h.integral_exp_abs_le (hv j) _
    _ = expBound β c (Fintype.card ι) := by simp [expBound]

end IsFieldLaw

/-! ## Resampling the field in one direction -/

/-- The field with the component in the direction `e` replaced by an independent one. -/
noncomputable def shiftField (β : ℝ) (e : E) (Y : E → Γ → ℝ) : E → ℝ × Γ → ℝ :=
  fun v p => β * ⟪v, e⟫ * p.1 + (Y v p.2 - ⟪v, e⟫ * Y e p.2)

theorem norm_sub_proj_sq {e : E} (he : ‖e‖ = 1 ∨ e = 0) (V : E) :
    ‖-⟪V, e⟫ • e + V‖ ^ 2 = ‖V‖ ^ 2 - ⟪V, e⟫ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_left, real_inner_comm V e, mul_pow]
  rcases he with he | he
  · simp [he]; ring
  · simp [he]

theorem integral_cexp_gaussian (s : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) ∂gaussianReal 0 1
      = Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ)) := by
  have key := charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at key
  convert key using 2
  · funext x; congr 1; push_cast; ring
  · push_cast; ring

theorem IsFieldLaw.shift [BorelSpace E] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}
    (h : IsFieldLaw β γ Y) {e : E} (he : ‖e‖ = 1 ∨ e = 0) :
    IsFieldLaw β ((gaussianReal 0 1).prod γ) (shiftField β e Y) := by
  have := h.prob
  refine ⟨inferInstance, ?_, fun n v t => ?_⟩
  · have h1 : Measurable fun p : E × (ℝ × Γ) => Y p.1 p.2.2 :=
      h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun p : E × (ℝ × Γ) => Y e p.2.2 :=
      (h.measurable_eval e).comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable fun p : E × (ℝ × Γ) => ⟪p.1, e⟫ :=
      (by fun_prop : Continuous fun v : E => ⟪v, e⟫).measurable.comp measurable_fst
    exact ((h3.const_mul β).mul (measurable_fst.comp measurable_snd)).add (h1.sub (h3.mul h2))
  · set V := ∑ j, t j • v j with hV
    have hin : ∑ j, t j * ⟪v j, e⟫ = ⟪V, e⟫ := by
      rw [hV, sum_inner]; exact Finset.sum_congr rfl fun j _ => (real_inner_smul_left _ _ _).symm
    have key := h.charFun (n + 1) (Fin.cons e v) (Fin.cons (-⟪V, e⟫) t)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hV, norm_sub_proj_sq he] at key
    have hs : ∀ p : ℝ × Γ, ∑ j, t j * shiftField β e Y (v j) p
        = β * ⟪V, e⟫ * p.1 + (-⟪V, e⟫ * Y e p.2 + ∑ j, t j * Y (v j) p.2) := fun p => by
      rw [← hin]
      simp only [shiftField, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hs, Complex.ofReal_add (β * ⟪V, e⟫ * _), mul_add, Complex.exp_add]
    rw [integral_prod_mul (fun x : ℝ => Complex.exp (Complex.I * ((β * ⟪V, e⟫ * x : ℝ) : ℂ)))
      (fun g : Γ => Complex.exp (Complex.I *
        ((-⟪V, e⟫ * Y e g + ∑ j, t j * Y (v j) g : ℝ) : ℂ))), key, integral_cexp_gaussian,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The unit vector in the direction of `u` (`0` for `u = 0`). -/
noncomputable def dir (u : E) : E := ‖u‖⁻¹ • u

theorem dir_norm (u : E) : ‖dir u‖ = 1 ∨ dir u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact .inr (by simp [dir])
  · refine .inl ?_
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem dir_norm_le (u : E) : ‖dir u‖ ≤ 1 := by
  rcases dir_norm u with h | h
  · exact h.le
  · simp [h]

theorem norm_mul_inner_dir (u v : E) : ‖u‖ * ⟪v, dir u⟫ = ⟪u, v⟫ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [dir, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_mul,
      real_inner_comm]

theorem inner_self_dir (u : E) : ⟪u, dir u⟫ = ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [dir, inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), one_mul]

/-- In the direction `u` itself, the new field is `β ‖u‖ x`. -/
theorem shiftField_self {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} (h : IsFieldLaw β γ Y) (u : E) :
    ∀ᵐ g ∂γ, ∀ x : ℝ, shiftField β (dir u) Y u (x, g) = β * ‖u‖ * x := by
  have hz : ∑ j : Fin 2, (![1, -‖u‖] : Fin 2 → ℝ) j • (![u, dir u] : Fin 2 → E) j = 0 := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two, dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu)]
  filter_upwards [h.ae_sum_eq_zero _ _ hz] with g hg x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hg
  simp only [shiftField, inner_self_dir]
  linarith

end KacSpinGlass.Limit
