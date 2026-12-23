-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityExp

/-!
# Two temperatures: the tilt with the fields of the two references

`TiltNorm t L`: `L (r) ≥ 1` is the conditional mean of `exp (t (p Y₁ + q Y₂))`, given both arrays.
It exists for every `t`: the conditional mean is a function of the overlap `r` of the references,
and it is at least `1` because both references may be flipped. The weight
`refWt = exp (t (p Y₁ + q Y₂)) / L (r)` does not change the means of functions of the arrays.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## Both references flipped -/

section Flip

/-- The sample with the sign `e l` at the label `l`. -/
def signed (e : TLabel → ℝ) (w : (TArr × TArr) × (TLabel → ℝ)) : (TArr × TArr) × (TLabel → ℝ) :=
  ((fun l l' => e l * e l' * w.1.1 l l', fun l l' => e l * e l' * w.1.2 l l'), fun l => e l * w.2 l)

theorem measurable_signed (e : TLabel → ℝ) : Measurable (signed e) := by
  have h1 : ∀ l l', Measurable fun w : (TArr × TArr) × (TLabel → ℝ) => w.1.1 l l' := fun l l' =>
    (measurable_tentry l l').comp (measurable_fst.comp measurable_fst)
  have h2 : ∀ l l', Measurable fun w : (TArr × TArr) × (TLabel → ℝ) => w.1.2 l l' := fun l l' =>
    (measurable_tentry l l').comp (measurable_snd.comp measurable_fst)
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
  · exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => (h1 l l').const_mul _
  · exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => (h2 l l').const_mul _
  · exact measurable_pi_iff.2 fun l => ((measurable_pi_apply l).comp measurable_snd).const_mul _

/-- The sign that flips one label. -/
def flipSign (l₀ l : TLabel) : ℝ := if l = l₀ then -1 else 1

theorem TwoTemp.integral_flip (h : TwoTemp β μ Q c₁ P X U M) (l₀ : TLabel)
    {G : (TArr × TArr) × (TLabel → ℝ) → ℝ} (hG : Measurable G) :
    ∫ s, G (signed (flipSign l₀) ((X s, U s), M s)) ∂P = ∫ s, G ((X s, U s), M s) ∂P := by
  have hm : Measurable fun s => ((X s, U s), M s) := h.meas_pair.prodMk h.measM
  have h1 := h.flip l₀ (flipSign l₀) fun _ => rfl
  have h2 : ∫ w, G w ∂(P.map fun s => signed (flipSign l₀) ((X s, U s), M s))
      = ∫ w, G w ∂(P.map fun s => ((X s, U s), M s)) := by
    rw [← h1]; rfl
  have hs : Measurable fun s => signed (flipSign l₀) ((X s, U s), M s) :=
    (measurable_signed _).comp hm
  rwa [integral_map hs.aemeasurable hG.aestronglyMeasurable,
    integral_map hm.aemeasurable hG.aestronglyMeasurable] at h2

/-- A function of the overlap and an exponential of the two fields. -/
noncomputable def expTest (φ : ℝ → ℝ) (a : Bool) (p q : ℝ) (w : (TArr × TArr) × (TLabel → ℝ)) : ℝ :=
  φ (w.1.1 (a, 0) (a, 1))
    * Real.exp (p * Real.artanh (w.2 (a, 0)) + q * Real.artanh (w.2 (a, 1)))

theorem measurable_expTest {φ : ℝ → ℝ} (hφ : Measurable φ) (a : Bool) (p q : ℝ) :
    Measurable (expTest φ a p q) := by
  have h1 : ∀ l, Measurable fun w : (TArr × TArr) × (TLabel → ℝ) => Real.artanh (w.2 l) := fun l =>
    tt_measurable_artanh.comp ((measurable_pi_apply l).comp measurable_snd)
  exact (hφ.comp ((measurable_tentry _ _).comp (measurable_fst.comp measurable_fst))).mul
    (Real.measurable_exp.comp (((h1 _).const_mul p).add ((h1 _).const_mul q)))

theorem expTest_flip₀ (φ : ℝ → ℝ) (a : Bool) (p q : ℝ) {w : (TArr × TArr) × (TLabel → ℝ)}
    (hw : ∀ l, |w.2 l| < 1) : expTest φ a p q (signed (flipSign (a, 0)) w)
      = expTest (fun x => φ (-x)) a (-p) q w := by
  have h1 : ((a, 1) : TLabel) ≠ (a, 0) := by simp
  simp only [expTest, signed, flipSign, ite_true, ite_eq_right h1, one_mul, mul_one, neg_mul,
    artanh_neg_of_abs_lt (hw _), mul_neg]

theorem expTest_flip₁ (φ : ℝ → ℝ) (a : Bool) (p q : ℝ) {w : (TArr × TArr) × (TLabel → ℝ)}
    (hw : ∀ l, |w.2 l| < 1) : expTest φ a p q (signed (flipSign (a, 1)) w)
      = expTest (fun x => φ (-x)) a p (-q) w := by
  have h1 : ((a, 0) : TLabel) ≠ (a, 1) := by simp
  simp only [expTest, signed, flipSign, ite_true, ite_eq_right h1, one_mul, neg_mul,
    artanh_neg_of_abs_lt (hw _), mul_neg]

/-- Both references flipped: the overlap stays, both fields change the sign. -/
theorem TwoTemp.integral_flip_refs (h : TwoTemp β μ Q c₁ P X U M) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (a : Bool) (p q : ℝ) :
    ∫ s, expTest φ a p q ((X s, U s), M s) ∂P
      = ∫ s, expTest φ a (-p) (-q) ((X s, U s), M s) ∂P := by
  have h1 := h.integral_flip (a, 0) (measurable_expTest hφ a p q)
  have h2 := h.integral_flip (a, 1) (measurable_expTest (hφ.comp measurable_neg) a (-p) q)
  rw [← h1, integral_congr_ae (Eventually.of_forall fun s => expTest_flip₀ φ a p q (h.bound s))]
  refine Eq.trans h2.symm ?_
  rw [integral_congr_ae (Eventually.of_forall fun s => expTest_flip₁ _ a (-p) q (h.bound s))]
  simp only [Function.comp_apply, neg_neg]

end Flip

/-! ## The normalization -/

section Norm

/-- `L (r) ≥ 1` is the conditional mean of `exp (t (p Y₁ + q Y₂))`. -/
structure TiltNorm (P : Measure S) (X U : S → TArr) (M : S → TLabel → ℝ) (a : Bool) (p q t : ℝ)
    (L : ℝ → ℝ) : Prop where
  meas : Measurable L
  one_le : ∀ x, 1 ≤ L x
  int : Integrable (fun s => L (refOverlap X a s)) P
  mean : ∀ Φ : TArr × TArr → ℝ, ArrTest P X U Φ →
    ∫ s, Φ (X s, U s) * Real.exp (t * refField M a p q s) ∂P
      = ∫ s, Φ (X s, U s) * L (refOverlap X a s) ∂P

variable (h : TwoTemp β μ Q c₁ P X U M)
include h

theorem TwoTemp.dom_exp_ref (a : Bool) (p q t : ℝ) :
    FieldDom P M fun s => Real.exp (t * refField M a p q s) := by
  have h1 := (h.dom_exp_field (t * p) (a, 0)).mul (h.dom_exp_field (t * q) (a, 1))
  simpa only [← Real.exp_add, refField, mul_add, mul_assoc] using h1

theorem TwoTemp.dom_refField (a : Bool) (p q : ℝ) : FieldDom P M fun s => refField M a p q s :=
  ((h.dom_field _).const_mul p).add ((h.dom_field _).const_mul q)

/-- The mean of the exponential with a nonnegative function of the overlap. -/
theorem TwoTemp.integral_le_exp_ref (a : Bool) (p q t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    ∫ s, φ (refOverlap X a s) ∂P
      ≤ ∫ s, φ (refOverlap X a s) * Real.exp (t * refField M a p q s) ∂P := by
  have hT : ArrTest P X U fun R => φ (R.1 (a, 0) (a, 1)) :=
    .of_bdd (hφ.comp ((measurable_tentry _ _).comp measurable_fst)) ⟨B, fun _ => hB _⟩
  have hd : FieldDom P M fun s => φ (refOverlap X a s) := h.dom_test hT
  have hi : ∀ t, Integrable (fun s => φ (refOverlap X a s) * Real.exp (t * refField M a p q s)) P :=
    fun t => (hd.mul (h.dom_exp_ref a p q t)).integrable h
  have h1 : ∀ t, ∫ s, φ (refOverlap X a s) * Real.exp (t * refField M a p q s) ∂P
      = ∫ s, expTest φ a (t * p) (t * q) ((X s, U s), M s) ∂P := fun t =>
    integral_congr_ae (Eventually.of_forall fun s => by
      simp only [expTest, refField, refOverlap, mul_add, mul_assoc])
  have h2 := h.integral_flip_refs hφ a (t * p) (t * q)
  rw [← neg_mul, ← neg_mul, ← h1, ← h1] at h2
  have h3 : ∫ s, 2 * φ (refOverlap X a s) ∂P
      ≤ ∫ s, (φ (refOverlap X a s) * Real.exp (t * refField M a p q s)
        + φ (refOverlap X a s) * Real.exp (-t * refField M a p q s)) ∂P := by
    refine integral_mono ((hd.integrable h).const_mul 2) ((hi t).add (hi (-t))) fun s => ?_
    have h4 := Real.add_one_le_exp (t * refField M a p q s)
    have h5 := Real.add_one_le_exp (-t * refField M a p q s)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (h0 (refOverlap X a s))
    simp only
    linarith
  rw [integral_const_mul, integral_add (hi t) (hi (-t)), ← h2] at h3
  linarith

/-- A function with the integrals of the exponential is almost surely at least `1`. -/
theorem TwoTemp.one_le_of_mean (a : Bool) (p q t : ℝ) {k : ℝ → ℝ} (hk : Measurable k)
    (hki : Integrable (fun s => k (refOverlap X a s)) P)
    (he : ∀ Φ : TArr × TArr → ℝ, ArrTest P X U Φ →
      ∫ s, Φ (X s, U s) * Real.exp (t * refField M a p q s) ∂P
        = ∫ s, Φ (X s, U s) * k (refOverlap X a s) ∂P) :
    ∀ᵐ s ∂P, 1 ≤ k (refOverlap X a s) := by
  let φ : ℝ → ℝ := fun x => if k x < 1 then 1 else 0
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_lt hk measurable_const) measurable_const measurable_const
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by simp only [φ]; split_ifs <;> simp
  have hF : Measurable fun R : TArr × TArr => φ (R.1 (a, 0) (a, 1)) :=
    hφ.comp ((measurable_tentry _ _).comp measurable_fst)
  have hT : ArrTest P X U fun R => φ (R.1 (a, 0) (a, 1)) := .of_bdd hF ⟨1, fun _ => hφ1 _⟩
  have h1 := h.integral_le_exp_ref a p q t hφ (fun x => by simp only [φ]; split_ifs <;> simp) hφ1
  have h2 := he _ hT
  have i1 : Integrable (fun s => φ (refOverlap X a s)) P := (h.dom_test hT).integrable h
  have i2 : Integrable (fun s => φ (refOverlap X a s) * k (refOverlap X a s)) P :=
    h.integrable_ref_mul hki hF fun _ => hφ1 _
  have h0 : ∀ s, 0 ≤ φ (refOverlap X a s) - φ (refOverlap X a s) * k (refOverlap X a s) :=
    fun s => by
      simp only [φ]
      split_ifs with h3 <;> linarith
  have h3 : ∫ s, (φ (refOverlap X a s) - φ (refOverlap X a s) * k (refOverlap X a s)) ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg h0)
    rw [integral_sub i1 i2]
    exact sub_nonpos.2 (h1.trans_eq h2)
  filter_upwards [(integral_eq_zero_iff_of_nonneg h0 (i1.sub i2)).1 h3] with s hs
  by_contra h4
  have h5 : φ (refOverlap X a s) = 1 := ite_eq_left (not_le.1 h4)
  simp only [h5, one_mul, Pi.zero_apply] at hs
  exact h4 (by linarith)

/-- The normalization exists. -/
theorem TwoTemp.exists_tiltNorm (a : Bool) (p q t : ℝ) : ∃ L, TiltNorm P X U M a p q t L := by
  obtain ⟨k, hk, hki, he⟩ := h.exists_pair_fun a
    (g := fun y => Real.exp (t * (p * y.1 + q * y.2))) (C := 1) (c := |t| * (|p| + |q|))
    (by fun_prop) zero_le_one (by positivity) fun y => by
      rw [Real.abs_exp, one_mul]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul]
      nlinarith [mul_nonneg (abs_nonneg p) (abs_nonneg y.2),
        mul_nonneg (abs_nonneg q) (abs_nonneg y.1)]
  have h1 := h.one_le_of_mean a p q t hk hki he
  have h2 : (fun s => k (refOverlap X a s)) =ᵐ[P] fun s => max (k (refOverlap X a s)) 1 :=
    h1.mono fun s hs => (max_eq_left hs).symm
  refine ⟨fun x => max (k x) 1, hk.max measurable_const, fun x => le_max_right _ _,
    hki.congr h2, fun Φ hΦ => (he Φ hΦ).trans (integral_congr_ae (h2.mono fun s hs => ?_))⟩
  simp only at hs ⊢
  rw [← hs]

end Norm

/-! ## The weight -/

section Weight

/-- The weight `exp (t (p Y₁ + q Y₂)) / L (r)`. -/
noncomputable def refWt (X : S → TArr) (M : S → TLabel → ℝ) (a : Bool) (p q t : ℝ) (L : ℝ → ℝ)
    (s : S) : ℝ :=
  (L (refOverlap X a s))⁻¹ * Real.exp (t * refField M a p q s)

variable (h : TwoTemp β μ Q c₁ P X U M) {a : Bool} {p q t : ℝ} {L : ℝ → ℝ}
  (hL : TiltNorm P X U M a p q t L)

include hL in
theorem TiltNorm.nonneg (s : S) : 0 ≤ refWt X M a p q t L s :=
  mul_nonneg (inv_nonneg.2 (zero_le_one.trans (hL.one_le _))) (Real.exp_pos _).le

include hL in
theorem TiltNorm.test_inv : ArrTest P X U fun R => (L (R.1 (a, 0) (a, 1)))⁻¹ := by
  refine .of_bdd (hL.meas.comp ((measurable_tentry _ _).comp measurable_fst)).inv ⟨1, fun R => ?_⟩
  have h1 := hL.one_le (R.1 (a, 0) (a, 1))
  rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans h1))]
  exact inv_le_one_of_one_le₀ h1

include hL in
/-- The weight does not change the mean of a function of the arrays. -/
theorem TiltNorm.mean_weight {Φ : TArr × TArr → ℝ} (hΦ : ArrTest P X U Φ) :
    ∫ s, Φ (X s, U s) * refWt X M a p q t L s ∂P = ∫ s, Φ (X s, U s) ∂P := by
  have h1 := hL.mean _ (hΦ.mul hL.test_inv)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) (h1.trans
    (integral_congr_ae (Eventually.of_forall fun s => ?_)))
  · simp only [refWt, refOverlap]; ring
  · have h2 : L (X s (a, 0) (a, 1)) ≠ 0 := (zero_lt_one.trans_le (hL.one_le _)).ne'
    simp only [refOverlap]
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]

include h hL

theorem TwoTemp.dom_refWt : FieldDom P M (refWt X M a p q t L) :=
  (h.dom_test hL.test_inv).mul (h.dom_exp_ref a p q t)

/-- The integration by parts under the weight. -/
theorem TwoTemp.ibp_tilt (u v : ℝ) {I : Finset TLabel} {l₀ j : TLabel} (hl₀ : l₀ ∈ I) (hj : j ∈ I)
    (h0 : (a, 0) ∈ I) (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I)
    {Φ : TArr × TArr → ℝ} (hΦ : ArrTest P X U Φ) (hI : OnBlock I Φ) :
    ∫ s, Φ (X s, U s) * (Real.artanh (M s l₀) * (u + v * Real.artanh (M s j)))
        * refWt X M a p q t L s ∂P
      = β l₀.1 * ∫ s, Φ (X s, U s) * (v * (β j.1 * diagQ Q (X s) l₀ j)
          + (u + v * Real.artanh (M s j)) * (t * β a * refComb Q a p q (X s) l₀
            + ibpDrift β Q I N (X s) (M s) l₀)) * refWt X M a p q t L s ∂P := by
  have h2 := h.ibp_exp p q t u v hl₀ hj h0 h1 hN (hΦ.mul hL.test_inv) fun R R' hR => by
    simp only [hI R R' hR, (hR _ h0 _ h1).1]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) (h2.trans ?_)
  · simp only [refWt, refOverlap]; ring
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [refWt, refOverlap]; ring

end Weight

end KacSpinGlass.Limit
