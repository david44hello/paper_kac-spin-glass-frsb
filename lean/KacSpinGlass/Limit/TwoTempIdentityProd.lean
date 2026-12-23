-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityRef

/-!
# Two temperatures: the identity for the observable `(x - y) x'`

Integration by parts for the fields of the two references with the function `tanh Y₁ = M₁`, and the
difference of the two formulas. The left side `E[F (Y₁ - Y₂) M₁]` and the derivative term are means
of `F` times a function of the overlap of the references, and `E[Φ M₁ M_l] = E[Φ U₁ₗ]`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## The function `tanh` of one coordinate -/

section Tanh

theorem tt_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h0 := (Real.cosh_pos x).ne'
  have h1 := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) h0
  have h2 : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  have h3 : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2
      = 1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [← h3, ← h2]
  exact h1

theorem tt_contDiff_tanh : ContDiff ℝ 1 Real.tanh := by
  have h2 : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [h2]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

variable {ι : Type*} [Fintype ι] (j : ι)

theorem hasFDerivAt_tanh_coord (y : ι → ℝ) : HasFDerivAt (fun y : ι → ℝ => Real.tanh (y j))
    ((1 - Real.tanh (y j) ^ 2) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) y :=
  HasDerivAt.comp_hasFDerivAt (h₂ := Real.tanh) y (tt_hasDerivAt_tanh (y j)) (hasFDerivAt_apply j y)

theorem contDiff_tanh_coord : ContDiff ℝ 1 fun y : ι → ℝ => Real.tanh (y j) :=
  tt_contDiff_tanh.comp (contDiff_apply ℝ (fun _ : ι => ℝ) j)

theorem norm_proj_coord_le : ‖(ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_le_pi_norm v j

theorem tanh_coord_bound (y : ι → ℝ) : |Real.tanh (y j)| +
    ‖fderiv ℝ (fun y : ι → ℝ => Real.tanh (y j)) y‖ ≤ 2 * Real.exp (0 * ∑ l, |y l|) := by
  have h1 := Real.abs_tanh_lt_one (y j)
  have h2 : |1 - Real.tanh (y j) ^ 2| ≤ 1 := by
    have h3 := (Real.tanh_sq_lt_one (y j)).le
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg (Real.tanh (y j))]
  rw [(hasFDerivAt_tanh_coord j y).fderiv, norm_smul, zero_mul, Real.exp_zero, mul_one]
  have h4 := mul_le_mul h2 (norm_proj_coord_le j) (norm_nonneg _) zero_le_one
  rw [Real.norm_eq_abs]
  linarith

theorem fderiv_tanh_coord [DecidableEq ι] (y : ι → ℝ) (l : ι) :
    fderiv ℝ (fun y : ι → ℝ => Real.tanh (y j)) y (Pi.single l 1)
      = if j = l then 1 - Real.tanh (y j) ^ 2 else 0 := by
  rw [(hasFDerivAt_tanh_coord j y).fderiv]
  simp [Pi.single_apply]

end Tanh

/-! ## The integration by parts with `tanh Y₁` -/

section Prod

variable (h : TwoTemp β μ Q c₁ P X U M)
include h

/-- Integration by parts for the field of `l₀` with the function `tanh Y₁ = M₁`. -/
theorem TwoTemp.ibp_tanh {I : Finset TLabel} {l₀ l₁ : TLabel} (hl₀ : l₀ ∈ I) (hl₁ : l₁ ∈ I)
    {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) {Φ : TArr × TArr → ℝ} (hΦ : ArrTest P X U Φ)
    (hI : OnBlock I Φ) :
    ∫ s, Φ (X s, U s) * (Real.artanh (M s l₀) * M s l₁) ∂P
      = β l₀.1 * ∫ s, Φ (X s, U s) * (β l₁.1 * diagQ Q (X s) l₀ l₁ * (1 - M s l₁ ^ 2)
          + M s l₁ * ibpDrift β Q I N (X s) (M s) l₀) ∂P := by
  classical
  have h1 := h.ibp_test hl₀ hN hΦ hI (contDiff_tanh_coord (⟨l₁, hl₁⟩ : I))
    ⟨2, 0, tanh_coord_bound (⟨l₁, hl₁⟩ : I)⟩
  simp only [h.tanh_field] at h1
  rw [h1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  congr 2
  rw [Finset.sum_eq_single (⟨l₁, hl₁⟩ : I) (fun l _ hl => ?_)
    fun hl => absurd (Finset.mem_univ _) hl]
  · rw [fderiv_tanh_coord, ite_eq_left rfl, h.tanh_field]
  · rw [fderiv_tanh_coord, ite_eq_right (Ne.symm hl), mul_zero]

/-- The observable `(x - y) x'`. -/
noncomputable def prodObs (Q : Bool → ℝ) (X U : S → TArr) (a : Bool) (s : S) (l : TLabel) : ℝ :=
  (diagQ Q (X s) (a, 0) l - diagQ Q (X s) (a, 1) l) * diagQ Q (U s) (a, 0) l

theorem TwoTemp.meas_diagX (l l' : TLabel) : Measurable fun s => diagQ Q (X s) l l' :=
  (measurable_diagQ_entry Q l l').comp h.measX

theorem TwoTemp.meas_diagU (l l' : TLabel) : Measurable fun s => diagQ Q (U s) l l' :=
  (measurable_diagQ_entry Q l l').comp h.measU

theorem TwoTemp.meas_prodObs (a : Bool) (l : TLabel) : Measurable fun s => prodObs Q X U a s l :=
  ((h.meas_diagX _ l).sub (h.meas_diagX _ l)).mul (h.meas_diagU _ l)

theorem TwoTemp.abs_prodObs_le (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) (l : TLabel) :
    ∀ᵐ s ∂P, |prodObs Q X U a s l| ≤ 2 := by
  filter_upwards [h.ae_abs_X_le, h.ae_abs_U_le] with s h1 h2
  have h3 := abs_diagQ_le hQ h1 (a, 0) l
  have h4 := abs_diagQ_le hQ h1 (a, 1) l
  have h5 := abs_diagQ_le hQ h2 (a, 0) l
  rw [prodObs, abs_mul]
  have h6 := (abs_sub (diagQ Q (X s) (a, 0) l) (diagQ Q (X s) (a, 1) l)).trans (add_le_add h3 h4)
  have h7 := mul_le_mul h6 h5 (abs_nonneg _) (by norm_num)
  linarith

/-- The terms with the additional spins in the difference of the two formulas. -/
theorem TwoTemp.integral_drift_sub (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) (I : Finset TLabel)
    (N : Bool → ℕ) {F : TArr × TArr → ℝ} (hF : ArrTest P X U F) :
    ∫ s, F (X s, U s) * (M s (a, 0) * (ibpDrift β Q I N (X s) (M s) (a, 0)
        - ibpDrift β Q I N (X s) (M s) (a, 1))) ∂P
      = blockSum β I N fun l => ∫ s, F (X s, U s) * prodObs Q X U a s l ∂P := by
  have hT : ∀ l, ArrTest P X U fun R =>
      F R * (diagQ Q R.1 (a, 0) l - diagQ Q R.1 (a, 1) l) := fun l =>
    hF.mul ((h.test_diagX hQ _ l).sub (h.test_diagX hQ _ l))
  have h1 : ∀ l, ∫ s, F (X s, U s) * prodObs Q X U a s l ∂P
      = ∫ s, F (X s, U s) * (diagQ Q (X s) (a, 0) l - diagQ Q (X s) (a, 1) l)
        * (M s (a, 0) * M s l) ∂P := fun l => by
    rw [h.site_test (hT l) (a, 0) l]
    exact integral_congr_ae (Eventually.of_forall fun s => (mul_assoc _ _ _).symm)
  simp only [h1]
  rw [← integral_blockSum fun l =>
    ((h.dom_test (hT l)).mul ((h.dom_M (a, 0)).mul (h.dom_M l))).integrable h]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [ibpDrift_eq]
  rw [← blockSum_sub, ← blockSum_mul, ← blockSum_mul]
  congr 1
  funext l
  ring

/-- The derivative term: a function of the overlap of the references. -/
theorem TwoTemp.integral_deriv_term (a : Bool)
    {F : TArr × TArr → ℝ} (hF : ArrTest P X U F) :
    ∫ s, F (X s, U s) * ((Q a - refOverlap X a s) * (1 - M s (a, 0) ^ 2)) ∂P
      = ∫ s, F (X s, U s) * ((1 - Q a) * (Q a - refOverlap X a s)) ∂P := by
  have hT : ArrTest P X U fun R => F R * (Q a - R.1 (a, 0) (a, 1)) :=
    hF.mul ((ArrTest.const _).sub (h.test_X _ _))
  have h1 := h.site_test hT (a, 0) (a, 0)
  simp only [diagQ_self] at h1
  have h2 := (h.dom_test hT).integrable h
  have h3 := ((h.dom_test hT).mul ((h.dom_M (a, 0)).mul (h.dom_M (a, 0)))).integrable h
  calc _ = ∫ s, (F (X s, U s) * (Q a - X s (a, 0) (a, 1))
        - F (X s, U s) * (Q a - X s (a, 0) (a, 1)) * (M s (a, 0) * M s (a, 0))) ∂P :=
        integral_congr_ae (Eventually.of_forall fun s => by simp only [refOverlap]; ring)
    _ = ∫ s, (F (X s, U s) * (Q a - X s (a, 0) (a, 1))
        - F (X s, U s) * (Q a - X s (a, 0) (a, 1)) * Q a) ∂P := by
        rw [integral_sub h2 h3, integral_sub h2 (h2.mul_const _), h1]
    _ = _ := integral_congr_ae (Eventually.of_forall fun s => by simp only [refOverlap]; ring)

/-- The difference of the integrations by parts for the two references. -/
theorem TwoTemp.integral_field_sub (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool} {I : Finset TLabel}
    (h0 : (a, 0) ∈ I) (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I)
    {F : TArr × TArr → ℝ} (hF : ArrTest P X U F) (hI : OnBlock I F) :
    ∫ s, F (X s, U s) *
        ((Real.artanh (M s (a, 0)) - Real.artanh (M s (a, 1))) * M s (a, 0)) ∂P
      = β a * (β a * ∫ s, F (X s, U s) * ((1 - Q a) * (Q a - refOverlap X a s)) ∂P
        + blockSum β I N fun l => ∫ s, F (X s, U s) * prodObs Q X U a s l ∂P) := by
  have hd := h.dom_test hF
  have hr : ∀ l, FieldDom P M fun s => F (X s, U s) *
      (β a * diagQ Q (X s) l (a, 0) * (1 - M s (a, 0) ^ 2)
        + M s (a, 0) * ibpDrift β Q I N (X s) (M s) l) := fun l => by
    refine hd.mul ((((h.dom_test (h.test_diagX hQ _ _)).const_mul _).mul
      ((FieldDom.const 1).sub ?_)).add ((h.dom_M _).mul (h.dom_drift hQ I N l)))
    simpa only [pow_two] using (h.dom_M (a, 0)).mul (h.dom_M (a, 0))
  have hl : ∀ l, FieldDom P M fun s => F (X s, U s) * (Real.artanh (M s l) * M s (a, 0)) :=
    fun l => hd.mul ((h.dom_field l).mul (h.dom_M _))
  have hT : FieldDom P M fun s => F (X s, U s) *
      ((Q a - refOverlap X a s) * (1 - M s (a, 0) ^ 2)) := by
    refine hd.mul (((FieldDom.const _).sub (h.dom_test (h.test_X (a, 0) (a, 1)))).mul
      ((FieldDom.const 1).sub ?_))
    simpa only [pow_two] using (h.dom_M (a, 0)).mul (h.dom_M (a, 0))
  have hD : FieldDom P M fun s => F (X s, U s) * (M s (a, 0) *
      (ibpDrift β Q I N (X s) (M s) (a, 0) - ibpDrift β Q I N (X s) (M s) (a, 1))) :=
    hd.mul ((h.dom_M _).mul ((h.dom_drift hQ I N _).sub (h.dom_drift hQ I N _)))
  rw [← h.integral_drift_sub hQ a I N hF, ← h.integral_deriv_term a hF, ← integral_const_mul,
    ← integral_add ((hT.integrable h).const_mul _) (hD.integrable h)]
  calc _ = ∫ s, F (X s, U s) * (Real.artanh (M s (a, 0)) * M s (a, 0)) ∂P
        - ∫ s, F (X s, U s) * (Real.artanh (M s (a, 1)) * M s (a, 0)) ∂P := by
        rw [← integral_sub ((hl _).integrable h) ((hl _).integrable h)]
        exact integral_congr_ae (Eventually.of_forall fun s => by ring)
    _ = _ := by
        rw [h.ibp_tanh h0 h0 hN hF hI, h.ibp_tanh h1 h0 hN hF hI, ← mul_sub,
          ← integral_sub ((hr _).integrable h) ((hr _).integrable h)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        have h2 : diagQ Q (X s) (a, 1) (a, 0) = refOverlap X a s := by
          rw [diagQ_of_ne (by simp), h.symmX]; rfl
        simp only [diagQ_self, h2]
        ring

/-- **The identity for the observable `(x - y) x'`.** -/
theorem TwoTemp.refIdentity_prod (hβ : ∀ a, 0 < β a) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧
      RefIdentity β P X U a (prodObs Q X U a) c := by
  have := h.prob
  obtain ⟨k, hk, hki, he⟩ := h.exists_pair_fun a
    (g := fun y => (y.1 - y.2) * Real.tanh y.1) (C := 1) (c := 1)
    ((continuous_fst.sub continuous_snd).mul (tt_contDiff_tanh.continuous.comp continuous_fst))
    zero_le_one zero_le_one fun y => by
      rw [abs_mul, one_mul, one_mul]
      have h1 := mul_le_mul (abs_sub y.1 y.2) (Real.abs_tanh_lt_one y.1).le (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith [Real.add_one_le_exp (|y.1| + |y.2|)]
  have hL : Integrable (fun s => (1 - Q a) * (Q a - refOverlap X a s)) P :=
    (((FieldDom.const _).sub (h.dom_test (h.test_X (a, 0) (a, 1)))).const_mul _).integrable h
  refine h.refIdentity_of_approx (h.meas_prodObs a) (h.abs_prodObs_le hQ a) hβ
    (A := fun _ x => (β a * β a)⁻¹ * k x - (1 - Q a) * (Q a - x))
    (fun _ => (hk.const_mul _).sub (by fun_prop)) (fun _ => (hki.const_mul _).sub hL)
    fun I h0 h1 N hN => ⟨fun _ => 0, tendsto_const_nhds, fun _ F hF B hB hI => ?_⟩
  have hT : ArrTest P X U F := .of_bdd hF ⟨B, hB⟩
  have h2 := he F hT
  simp only [h.tanh_field] at h2
  rw [h.integral_field_sub hQ h0 h1 hN hT hI] at h2
  have h3 : ∫ s, F (X s, U s) * ((β a * β a)⁻¹ * k (refOverlap X a s)
      - (1 - Q a) * (Q a - refOverlap X a s)) ∂P
      = (β a * β a)⁻¹ * ∫ s, F (X s, U s) * k (refOverlap X a s) ∂P
        - ∫ s, F (X s, U s) * ((1 - Q a) * (Q a - refOverlap X a s)) ∂P := by
    rw [← integral_const_mul, ← integral_sub ((h.integrable_ref_mul hki hF hB).const_mul _)
      (integrable_arr_mul h.meas_pair hF hB hL)]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have h4 := (hβ a).ne'
  rw [zero_mul, refError, h3, ← h2]
  refine (abs_eq_zero.2 ?_).le
  generalize ∫ s, F (X s, U s) * ((1 - Q a) * (Q a - refOverlap X a s)) ∂P = T
  field_simp
  ring

end Prod

end KacSpinGlass.Limit
