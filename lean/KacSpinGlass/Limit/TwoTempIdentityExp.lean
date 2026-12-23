-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityRef

/-!
# Two temperatures: integration by parts with an exponential of the two reference fields

`TwoTemp.ibp_exp`: the integration by parts for the field `Y_{l₀}` with the function
`(u + v Y_j) exp (t (p Y₁ + q Y₂))`, where `Y₁, Y₂` are the fields of the two references.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## A linear function times the exponential of a linear function -/

section Calculus

variable {ι : Type*} [Fintype ι] (j : ι) (u v : ℝ) (L : (ι → ℝ) →L[ℝ] ℝ)

/-- The function `(u + v y_j) exp (L y)`. -/
noncomputable def linExp (y : ι → ℝ) : ℝ := (u + v * y j) * Real.exp (L y)

theorem contDiff_linExp : ContDiff ℝ 1 (linExp j u v L) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : ι => ℝ) j))).mul
    (Real.contDiff_exp.comp L.contDiff)

theorem hasFDerivAt_linExp (y : ι → ℝ) : HasFDerivAt (linExp j u v L)
    ((u + v * y j) • (Real.exp (L y) • L)
      + Real.exp (L y) • (v • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ))) y :=
  (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) j y).const_mul v).const_add u).mul
    (L.hasFDerivAt.exp)

theorem fderiv_linExp_single [DecidableEq ι] (y : ι → ℝ) (l : ι) :
    fderiv ℝ (linExp j u v L) y (Pi.single l 1)
      = (u + v * y j) * Real.exp (L y) * L (Pi.single l 1)
        + Real.exp (L y) * v * (if j = l then 1 else 0) := by
  rw [(hasFDerivAt_linExp j u v L y).fderiv]
  simp [Pi.single_apply, mul_assoc]

theorem abs_coord_le_sum (y : ι → ℝ) : |y j| ≤ ∑ l, |y l| :=
  Finset.single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem abs_clm_le_sum (y : ι → ℝ) : |L y| ≤ ‖L‖ * ∑ l, |y l| := by
  refine (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2
    fun l => abs_coord_le_sum l y

theorem norm_coord_le : ‖(ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact norm_le_pi_norm w j

theorem norm_fderiv_linExp_le (y : ι → ℝ) : ‖fderiv ℝ (linExp j u v L) y‖
    ≤ |u + v * y j| * Real.exp (L y) * ‖L‖ + Real.exp (L y) * |v| := by
  rw [(hasFDerivAt_linExp j u v L y).fderiv]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (norm_coord_le j) (abs_nonneg v)).trans_eq (mul_one _)

theorem linExp_bound (y : ι → ℝ) : |linExp j u v L y| + ‖fderiv ℝ (linExp j u v L) y‖
    ≤ (|u| + |v|) * (‖L‖ + 2) * Real.exp ((1 + ‖L‖) * ∑ l, |y l|) := by
  set T := ∑ l, |y l| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 1 ≤ Real.exp T := Real.one_le_exp hT0
  have h2 : |u + v * y j| ≤ (|u| + |v|) * Real.exp T := by
    have h3 : |v * y j| ≤ |v| * Real.exp T := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [abs_coord_le_sum j y, Real.add_one_le_exp T]
    have h4 := le_mul_of_one_le_right (abs_nonneg u) h1
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add h4 h3)
  have h5 : Real.exp (L y) ≤ Real.exp (‖L‖ * T) :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (abs_clm_le_sum L y))
  have h6 : |u + v * y j| * Real.exp (L y) ≤ (|u| + |v|) * Real.exp ((1 + ‖L‖) * T) := by
    have h10 : Real.exp ((1 + ‖L‖) * T) = Real.exp T * Real.exp (‖L‖ * T) := by
      rw [add_mul, one_mul, Real.exp_add]
    rw [h10, ← mul_assoc]
    exact mul_le_mul h2 h5 (Real.exp_pos _).le (by positivity)
  have h7 : Real.exp (L y) * |v| ≤ (|u| + |v|) * Real.exp ((1 + ‖L‖) * T) := by
    rw [mul_comm]
    refine mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (h5.trans (Real.exp_le_exp.2 ?_))
      (Real.exp_pos _).le (by positivity)
    linarith
  have h8 := norm_fderiv_linExp_le j u v L y
  have h9 := mul_le_mul_of_nonneg_right h6 (norm_nonneg L)
  rw [linExp, abs_mul, Real.abs_exp]
  linarith

end Calculus

/-! ## The formula -/

section Formula

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- `p Y₁ + q Y₂` for the fields of the two references. -/
noncomputable def refField (M : S → TLabel → ℝ) (a : Bool) (p q : ℝ) (s : S) : ℝ :=
  p * Real.artanh (M s (a, 0)) + q * Real.artanh (M s (a, 1))

/-- `p x + q y` for the overlaps `x, y` of the label `l` with the two references. -/
noncomputable def refComb (Q : Bool → ℝ) (a : Bool) (p q : ℝ) (R : TArr) (l : TLabel) : ℝ :=
  p * diagQ Q R (a, 0) l + q * diagQ Q R (a, 1) l

theorem sum_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (j j₁ j₂ : ι)
    (e v t p q : ℝ) :
    ∑ l, w l * (e * (t * (p * (if j₁ = l then 1 else 0) + q * (if j₂ = l then 1 else 0)))
        + v * (if j = l then 1 else 0))
      = e * (t * (p * w j₁ + q * w j₂)) + v * w j := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- **Integration by parts with an exponential of the reference fields.** -/
theorem TwoTemp.ibp_exp (h : TwoTemp β μ Q c₁ P X U M) {a : Bool} (p q t u v : ℝ)
    {I : Finset TLabel} {l₀ j : TLabel} (hl₀ : l₀ ∈ I) (hj : j ∈ I) (h0 : (a, 0) ∈ I)
    (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) {Φ : TArr × TArr → ℝ}
    (hΦ : ArrTest P X U Φ) (hI : OnBlock I Φ) :
    ∫ s, Φ (X s, U s) * (Real.artanh (M s l₀)
        * ((u + v * Real.artanh (M s j)) * Real.exp (t * refField M a p q s))) ∂P
      = β l₀.1 * ∫ s, Φ (X s, U s) * ((v * (β j.1 * diagQ Q (X s) l₀ j)
          + (u + v * Real.artanh (M s j)) * (t * β a * refComb Q a p q (X s) l₀
            + ibpDrift β Q I N (X s) (M s) l₀)) * Real.exp (t * refField M a p q s)) ∂P := by
  classical
  let L : (I → ℝ) →L[ℝ] ℝ := t • (p • ContinuousLinearMap.proj (⟨(a, 0), h0⟩ : I)
    + q • ContinuousLinearMap.proj (⟨(a, 1), h1⟩ : I))
  have hL : ∀ y : I → ℝ, L y = t * (p * y ⟨(a, 0), h0⟩ + q * y ⟨(a, 1), h1⟩) := fun y => rfl
  have h2 := h.ibp_test hl₀ hN hΦ hI (contDiff_linExp (⟨j, hj⟩ : I) u v L)
    ⟨_, _, linExp_bound (⟨j, hj⟩ : I) u v L⟩
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [fderiv_linExp_single, hL, linExp, Pi.single_apply]
  have h3 := sum_single_eq (fun l : I => β l.1.1 * diagQ Q (X s) l₀ l) ⟨j, hj⟩ ⟨(a, 0), h0⟩
    ⟨(a, 1), h1⟩ ((u + v * Real.artanh (M s j)) * Real.exp (t * refField M a p q s))
    (Real.exp (t * refField M a p q s) * v) t p q
  simp only [refField] at h3 ⊢
  rw [h3, refComb, diagQ_symm (h.symmX s) (a, 0), diagQ_symm (h.symmX s) (a, 1)]
  ring

end Formula

end KacSpinGlass.Limit
