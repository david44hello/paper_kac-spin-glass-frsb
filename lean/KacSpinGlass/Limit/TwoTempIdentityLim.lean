-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityAbs

/-!
# Two temperatures: the identity for the observable `|p x + q y|`

The integrations by parts for the two reference fields under the weight `refWt`, with the
coefficients `p, q`, give the identity for the observable `d_l M_l` under the weight, with an
explicit function `tiltFun` of the overlap of the references. For `t → ∞` the observable becomes
`|d_l|`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- `(p² + q²) Q + 2 p q x`, the variance of `p Y₁ + q Y₂` divided by `β_a²`. -/
def refVar (Q : Bool → ℝ) (a : Bool) (p q x : ℝ) : ℝ := (p ^ 2 + q ^ 2) * Q a + 2 * p * q * x

/-- The function of the overlap in the identity under the weight; `K (r)` is the conditional mean of
`(p Y₁ + q Y₂) exp (t (p Y₁ + q Y₂))`. -/
noncomputable def tiltFun (β Q : Bool → ℝ) (a : Bool) (p q t : ℝ) (L K : ℝ → ℝ) (x : ℝ) : ℝ :=
  (β a * β a)⁻¹ * ((L x)⁻¹ * K x) - t * refVar Q a p q x

/-- `K (r)` is the conditional mean of `(p Y₁ + q Y₂) exp (t (p Y₁ + q Y₂))`. -/
structure TiltMean (P : Measure S) (X U : S → TArr) (M : S → TLabel → ℝ) (a : Bool) (p q t : ℝ)
    (K : ℝ → ℝ) : Prop where
  meas : Measurable K
  int : Integrable (fun s => K (refOverlap X a s)) P
  mean : ∀ Φ : TArr × TArr → ℝ, ArrTest P X U Φ →
    ∫ s, Φ (X s, U s) * (refField M a p q s * Real.exp (t * refField M a p q s)) ∂P
      = ∫ s, Φ (X s, U s) * K (refOverlap X a s) ∂P

section Existence

theorem abs_comb_le (p q x y : ℝ) : |p * x + q * y| ≤ (|p| + |q|) * (|x| + |y|) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_nonneg (abs_nonneg p) (abs_nonneg y), mul_nonneg (abs_nonneg q) (abs_nonneg x)]

theorem TwoTemp.exists_tiltMean (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) (p q t : ℝ) :
    ∃ K, TiltMean P X U M a p q t K := by
  obtain ⟨k, hk, hki, he⟩ := h.exists_pair_fun a
    (g := fun y => (p * y.1 + q * y.2) * Real.exp (t * (p * y.1 + q * y.2))) (C := 1)
    (c := (1 + |t|) * (|p| + |q|)) (by fun_prop) zero_le_one (by positivity) fun y => by
      have h1 := abs_comb_le p q y.1 y.2
      have h2 : t * (p * y.1 + q * y.2) ≤ |t| * ((|p| + |q|) * (|y.1| + |y.2|)) :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
      have h3 := Real.add_one_le_exp ((|p| + |q|) * (|y.1| + |y.2|))
      rw [abs_mul, Real.abs_exp, one_mul, mul_assoc, add_mul, one_mul, Real.exp_add]
      exact mul_le_mul (by linarith) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
  exact ⟨k, hk, hki, he⟩

end Existence

section Identity

variable (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
  {a : Bool} {p q t : ℝ} {L K : ℝ → ℝ} (hL : TiltNorm P X U M a p q t L)
  (hK : TiltMean P X U M a p q t K)

include h in
theorem TwoTemp.test_refVar (a : Bool) (p q : ℝ) :
    ArrTest P X U fun R => refVar Q a p q (R.1 (a, 0) (a, 1)) :=
  (ArrTest.const _).add ((h.test_X _ _).const_mul _)

include h in
/-- The derivative terms of the two integrations by parts. -/
theorem TwoTemp.refComb_refs (a : Bool) (p q : ℝ) (s : S) :
    p * refComb Q a p q (X s) (a, 0) + q * refComb Q a p q (X s) (a, 1)
      = refVar Q a p q (refOverlap X a s) := by
  have h1 : diagQ Q (X s) (a, 1) (a, 0) = refOverlap X a s := by
    rw [diagQ_of_ne (by simp), h.symmX]; rfl
  have h2 : diagQ Q (X s) (a, 0) (a, 1) = refOverlap X a s := diagQ_of_ne (by simp)
  simp only [refComb, refVar, diagQ_self, h1, h2]
  ring

/-- The terms with the spins of the two integrations by parts. -/
theorem drift_refs (a : Bool) (p q : ℝ) (I : Finset TLabel) (N : Bool → ℕ) (R : TArr)
    (m : TLabel → ℝ) :
    p * ibpDrift β Q I N R m (a, 0) + q * ibpDrift β Q I N R m (a, 1)
      = blockSum β I N fun l => refComb Q a p q R l * m l := by
  rw [ibpDrift_eq, ibpDrift_eq, ← blockSum_mul, ← blockSum_mul, ← blockSum_add]
  congr 1
  funext l
  rw [refComb]; ring

include h hQ hL

omit hQ in
/-- One integration by parts for a reference field. -/
theorem TwoTemp.ibp_ref {I : Finset TLabel} {i : ℕ} (hi : (a, i) ∈ I) (h0 : (a, 0) ∈ I)
    (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ}
    (hF : ArrTest P X U F) (hI : OnBlock I F) :
    ∫ s, F (X s, U s) * Real.artanh (M s (a, i)) * refWt X M a p q t L s ∂P
      = β a * ∫ s, F (X s, U s) * (t * β a * refComb Q a p q (X s) (a, i)
        + ibpDrift β Q I N (X s) (M s) (a, i)) * refWt X M a p q t L s ∂P := by
  have h2 := h.ibp_tilt hL 1 0 hi hi h0 h1 hN hF hI
  simpa only [zero_mul, add_zero, mul_one, zero_add, one_mul] using h2

/-- The two integrations by parts together. -/
theorem TwoTemp.ibp_refs {I : Finset TLabel} (h0 : (a, 0) ∈ I) (h1 : (a, 1) ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ} (hF : ArrTest P X U F) (hI : OnBlock I F) :
    ∫ s, F (X s, U s) * refField M a p q s * refWt X M a p q t L s ∂P
      = β a * ∫ s, F (X s, U s) * (t * β a * refVar Q a p q (refOverlap X a s)
        + blockSum β I N fun l => refComb Q a p q (X s) l * M s l)
          * refWt X M a p q t L s ∂P := by
  have dF := h.dom_test hF
  have dw := h.dom_refWt hL
  have i1 : ∀ i, Integrable (fun s => F (X s, U s) * Real.artanh (M s (a, i))
      * refWt X M a p q t L s) P := fun i => ((dF.mul (h.dom_field _)).mul dw).integrable h
  have i2 : ∀ i, Integrable (fun s => F (X s, U s) * (t * β a * refComb Q a p q (X s) (a, i)
      + ibpDrift β Q I N (X s) (M s) (a, i)) * refWt X M a p q t L s) P := fun i =>
    ((dF.mul (((h.dom_test (h.test_refComb hQ a p q _)).const_mul _).add
      (h.dom_drift hQ I N _))).mul dw).integrable h
  calc _ = p * ∫ s, F (X s, U s) * Real.artanh (M s (a, 0)) * refWt X M a p q t L s ∂P
        + q * ∫ s, F (X s, U s) * Real.artanh (M s (a, 1)) * refWt X M a p q t L s ∂P := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((i1 0).const_mul p) ((i1 1).const_mul q)]
        exact integral_congr_ae (Eventually.of_forall fun s => by simp only [refField]; ring)
    _ = β a * (p * ∫ s, F (X s, U s) * (t * β a * refComb Q a p q (X s) (a, 0)
          + ibpDrift β Q I N (X s) (M s) (a, 0)) * refWt X M a p q t L s ∂P
        + q * ∫ s, F (X s, U s) * (t * β a * refComb Q a p q (X s) (a, 1)
          + ibpDrift β Q I N (X s) (M s) (a, 1)) * refWt X M a p q t L s ∂P) := by
        rw [h.ibp_ref hL h0 h0 h1 hN hF hI, h.ibp_ref hL h1 h0 h1 hN hF hI]
        ring
    _ = _ := by
        rw [← integral_const_mul p, ← integral_const_mul q,
          ← integral_add ((i2 0).const_mul p) ((i2 1).const_mul q)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [← h.refComb_refs a p q s, ← drift_refs a p q I N (X s) (M s)]
        ring

omit hL in
/-- The product of the observable and the spin under the weight. -/
theorem TwoTemp.dom_combM (a : Bool) (p q : ℝ) (l : TLabel) :
    FieldDom P M fun s => refComb Q a p q (X s) l * M s l :=
  (h.dom_test (h.test_refComb hQ a p q l)).mul (h.dom_M l)

/-- The right side of `ibp_refs`, term by term. -/
theorem TwoTemp.ibp_refs_right (I : Finset TLabel) (N : Bool → ℕ) {F : TArr × TArr → ℝ}
    (hF : ArrTest P X U F) :
    ∫ s, F (X s, U s) * (t * β a * refVar Q a p q (refOverlap X a s)
        + blockSum β I N fun l => refComb Q a p q (X s) l * M s l) * refWt X M a p q t L s ∂P
      = t * β a * ∫ s, F (X s, U s) * refVar Q a p q (refOverlap X a s) ∂P
        + blockSum β I N fun l => ∫ s, F (X s, U s) * (refComb Q a p q (X s) l * M s l)
          * refWt X M a p q t L s ∂P := by
  have dF := h.dom_test hF
  have dw := h.dom_refWt hL
  have hT := hF.mul (h.test_refVar (Q := Q) a p q)
  have i1 : ∀ l, Integrable (fun s => F (X s, U s) * (refComb Q a p q (X s) l * M s l)
      * refWt X M a p q t L s) P := fun l =>
    ((dF.mul (h.dom_combM hQ a p q l)).mul dw).integrable h
  have i2 : Integrable (fun s => t * β a * (F (X s, U s) * refVar Q a p q (refOverlap X a s)
      * refWt X M a p q t L s)) P := (((h.dom_test hT).mul dw).integrable h).const_mul (t * β a)
  have e1 : ∫ s, F (X s, U s) * refVar Q a p q (refOverlap X a s) * refWt X M a p q t L s ∂P
      = ∫ s, F (X s, U s) * refVar Q a p q (refOverlap X a s) ∂P := hL.mean_weight hT
  rw [← e1, ← integral_blockSum i1, ← integral_const_mul,
    ← integral_add i2 (integrable_blockSum i1 I N)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have h1 : blockSum β I N (fun l => F (X s, U s) * (refComb Q a p q (X s) l * M s l)
      * refWt X M a p q t L s) = F (X s, U s) * refWt X M a p q t L s
        * blockSum β I N fun l => refComb Q a p q (X s) l * M s l := by
    rw [← blockSum_mul]
    congr 1
    funext l
    ring
  simp only [h1]
  ring

include hK

omit h hQ in
/-- The left side of `ibp_refs` is a mean of a function of the arrays. -/
theorem TiltNorm.integral_refField {F : TArr × TArr → ℝ} (hF : ArrTest P X U F) :
    ∫ s, F (X s, U s) * refField M a p q s * refWt X M a p q t L s ∂P
      = ∫ s, F (X s, U s) * ((L (refOverlap X a s))⁻¹ * K (refOverlap X a s)) ∂P := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
    ((hK.mean _ (hF.mul hL.test_inv)).trans (integral_congr_ae (Eventually.of_forall fun s => ?_)))
  · simp only [refWt, refOverlap]; ring
  · simp only [refOverlap]; ring

omit hQ in
theorem TwoTemp.integrable_quot :
    Integrable (fun s => (L (refOverlap X a s))⁻¹ * K (refOverlap X a s)) P := by
  refine hK.int.bdd_mul (c := 1) (hL.meas.comp (h.meas_ref a)).inv.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have h1 := hL.one_le (refOverlap X a s)
  rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans h1))]
  exact inv_le_one_of_one_le₀ h1

omit hQ in
theorem TwoTemp.integrable_tiltFun :
    Integrable (fun s => tiltFun β Q a p q t L K (refOverlap X a s)) P :=
  ((h.integrable_quot hL hK).const_mul _).sub
    (((h.dom_test (h.test_refVar a p q)).integrable h).const_mul t)

/-- **The identity under the weight**: the error for `|d_l|` with the function `tiltFun`. -/
theorem TwoTemp.refError_tilt (hβ : ∀ a, 0 < β a) {I : Finset TLabel} (h0 : (a, 0) ∈ I)
    (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ}
    (hF : ArrTest P X U F) (hI : OnBlock I F) :
    refError β P X U a (fun s l => |refComb Q a p q (X s) l|) (tiltFun β Q a p q t L K) I N F
      = blockSum β I N fun l => ∫ s, F (X s, U s) * (refComb Q a p q (X s) l * M s l
        - |refComb Q a p q (X s) l|) * refWt X M a p q t L s ∂P := by
  have dF := h.dom_test hF
  have dw := h.dom_refWt hL
  have hA : ∀ l, ArrTest P X U fun R => |refComb Q a p q R.1 l| := fun l =>
    ⟨(h.test_refComb hQ a p q l).meas.norm, |p| + |q|,
      (h.abs_refComb_le hQ a p q l).mono fun s hs => (abs_abs _).trans_le hs⟩
  have h2 : ∀ l, ∫ s, F (X s, U s) * (refComb Q a p q (X s) l * M s l
        - |refComb Q a p q (X s) l|) * refWt X M a p q t L s ∂P
      = ∫ s, F (X s, U s) * (refComb Q a p q (X s) l * M s l) * refWt X M a p q t L s ∂P
        - ∫ s, F (X s, U s) * |refComb Q a p q (X s) l| ∂P := fun l => by
    rw [← hL.mean_weight (hF.mul (hA l)), ← integral_sub
      (((dF.mul (h.dom_combM hQ a p q l)).mul dw).integrable h)
      (((h.dom_test (hF.mul (hA l))).mul dw).integrable h)]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have iQ : Integrable (fun s => F (X s, U s)
      * ((L (refOverlap X a s))⁻¹ * K (refOverlap X a s))) P := by
    obtain ⟨B, hB⟩ := hF.bdd
    exact (h.integrable_quot hL hK).bdd_mul (hF.meas.comp h.meas_pair).aestronglyMeasurable hB
  have iV : Integrable (fun s => F (X s, U s) * refVar Q a p q (refOverlap X a s)) P :=
    (h.dom_test (hF.mul (h.test_refVar a p q))).integrable h
  have h3 : ∫ s, F (X s, U s) * tiltFun β Q a p q t L K (refOverlap X a s) ∂P
      = (β a * β a)⁻¹ * ∫ s, F (X s, U s)
          * ((L (refOverlap X a s))⁻¹ * K (refOverlap X a s)) ∂P
        - t * ∫ s, F (X s, U s) * refVar Q a p q (refOverlap X a s) ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iQ.const_mul _) (iV.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [tiltFun]; ring)
  have h4 := (hβ a).ne'
  simp only [h2]
  rw [blockSum_sub, refError, h3, ← hL.integral_refField hK hF, h.ibp_refs hQ hL h0 h1 hN hF hI,
    h.ibp_refs_right hQ hL I N hF]
  congr 1
  field_simp
  ring

omit hK in
/-- The error of one label. -/
theorem TwoTemp.abs_integral_sign_le {F : TArr × TArr → ℝ} {B : ℝ}
    (hB : ∀ R, |F R| ≤ B) (l : TLabel) :
    |∫ s, F (X s, U s) * (refComb Q a p q (X s) l * M s l - |refComb Q a p q (X s) l|)
        * refWt X M a p q t L s ∂P|
      ≤ B * ∫ s, (|refComb Q a p q (X s) l| - refComb Q a p q (X s) l * M s l)
        * refWt X M a p q t L s ∂P := by
  have dA : FieldDom P M fun s => |refComb Q a p q (X s) l| :=
    .of_bdd ((h.dom_test (h.test_refComb hQ a p q l)).meas.norm)
      ((h.abs_refComb_le hQ a p q l).mono fun s hs => (abs_abs _).trans_le hs)
  have dS := (dA.sub (h.dom_combM hQ a p q l)).mul (h.dom_refWt hL)
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((dS.integrable h).const_mul B)
    (Eventually.of_forall fun s => ?_))
  have h1 : refComb Q a p q (X s) l * M s l ≤ |refComb Q a p q (X s) l| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.bound s l).le
  simp only
  rw [abs_mul, abs_mul, abs_of_nonneg (hL.nonneg s), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1),
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB _) (mul_nonneg (sub_nonneg.2 h1) (hL.nonneg s))

end Identity

/-! ## The limit -/

section Limit

theorem meas_tiltFun {a : Bool} {p q t : ℝ} {L K : ℝ → ℝ} (hL : Measurable L) (hK : Measurable K) :
    Measurable (tiltFun β Q a p q t L K) :=
  ((hL.inv.mul hK).const_mul _).sub (by unfold refVar; fun_prop)

theorem scaled_blockSum_bound (I : Finset TLabel) (N : Bool → ℕ) (z : ℝ) (C : TLabel → ℝ) :
    ∑ l ∈ I, β l.1 * (z * C l)
        + ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * (z * C (b, N b))
      = z * (∑ l ∈ I, β l.1 * C l
        + ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * C (b, N b)) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The identity for the observable `|p x + q y|`.** -/
theorem TwoTemp.refIdentity_abs (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) (p q : ℝ) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧
      RefIdentity β P X U a (fun s l => |refComb Q a p q (X s) l|) c := by
  choose C hC using h.exists_tilt_sign hβ hQ a p q
  choose L hL using fun n : ℕ => h.exists_tiltNorm a p q ((n : ℝ) + 1)
  choose K hK using fun n : ℕ => h.exists_tiltMean a p q ((n : ℝ) + 1)
  refine h.refIdentity_of_approx (B₀ := |p| + |q|)
    (fun l => ((h.test_refComb hQ a p q l).meas.comp h.meas_pair).norm)
    (fun l => (h.abs_refComb_le hQ a p q l).mono fun s hs => (abs_abs _).trans_le hs) hβ
    (A := fun n => tiltFun β Q a p q ((n : ℝ) + 1) (L n) (K n))
    (fun n => meas_tiltFun (hL n).meas (hK n).meas)
    (fun n => h.integrable_tiltFun (hL n) (hK n)) fun I h0 h1 N hN => ?_
  set D := ∑ l ∈ I, β l.1 * C l
    + ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * C (b, N b) with hD
  refine ⟨fun n => D * (1 / ((n : ℝ) + 1)), ?_, fun n F hF B hB hI => ?_⟩
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ _ => 0, fun _ _ => 0))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [h.refError_tilt hQ (hL n) (hK n) hβ h0 h1 hN (.of_bdd hF ⟨B, hB⟩) hI]
  refine (abs_blockSum_le hβ I N (G' := fun l => B / ((n : ℝ) + 1) * C l) fun l => ?_).trans
    (le_of_eq ?_)
  · refine (h.abs_integral_sign_le hQ (hL n) hB l).trans
      ((mul_le_mul_of_nonneg_left (hC l _ hn _ (hL n)) hB0).trans_eq ?_)
    ring
  · rw [scaled_blockSum_bound, ← hD]
    ring

end Limit

end KacSpinGlass.Limit
