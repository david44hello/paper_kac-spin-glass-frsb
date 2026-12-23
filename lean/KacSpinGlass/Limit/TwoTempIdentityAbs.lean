-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityTilt

/-!
# Two temperatures: the spins under a strong tilt

Under the weight `refWt` the field of a label `l` is `t β_a β_l d_l`, `d_l = p x_l + q y_l`, plus a
term with a bounded second moment. So `d_l M_l` is close to `|d_l|`:
`E_t [|d_l| - d_l M_l] ≤ C / t` for all `t > 0` (`TwoTemp.exists_tilt_sign`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## Elementary bounds -/

section Elementary

theorem mul_one_sub_tanh_le (u : ℝ) : u * (1 - Real.tanh u) ≤ 1 := by
  have h1 : 0 < 1 - Real.tanh u := by linarith [Real.tanh_lt_one u]
  rcases le_total u 0 with h0 | h0
  · linarith [mul_nonpos_of_nonpos_of_nonneg h0 h1.le]
  · have h2 : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := by
      rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div,
        div_self (Real.cosh_pos u).ne']
    rw [h2, mul_div_assoc', div_le_one (Real.cosh_pos u)]
    refine le_trans ?_ (Real.one_le_cosh u)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    linarith [Real.add_one_le_exp u]

theorem mul_one_sub_tanh_add_le (x z : ℝ) : x * (1 - Real.tanh (x + z)) ≤ 1 + 2 * |z| := by
  have h1 := mul_one_sub_tanh_le (x + z)
  have h2 : -z * (1 - Real.tanh (x + z)) ≤ |z| * 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      linarith [Real.tanh_lt_one (x + z), Real.neg_one_lt_tanh (x + z)]
  linarith

/-- If `y` is close to `κ d`, then `d tanh y` is close to `|d|`. -/
theorem mul_abs_sub_tanh_le (κ y d : ℝ) :
    κ * (|d| - d * Real.tanh y) ≤ 2 + (y - κ * d) ^ 2 := by
  have h0 : 1 + 2 * |y - κ * d| ≤ 2 + (y - κ * d) ^ 2 := by
    nlinarith [sq_abs (y - κ * d), sq_nonneg (|y - κ * d| - 1)]
  refine le_trans ?_ h0
  rcases le_total 0 d with hd | hd
  · have h1 := mul_one_sub_tanh_add_le (κ * d) (y - κ * d)
    rw [add_sub_cancel] at h1
    rw [abs_of_nonneg hd]
    linarith
  · have h1 := mul_one_sub_tanh_add_le (κ * -d) (-(y - κ * d))
    have h2 : κ * -d + -(y - κ * d) = -y := by ring
    rw [h2, Real.tanh_neg, abs_neg] at h1
    rw [abs_of_nonpos hd]
    linarith

theorem exists_fresh (I : Finset TLabel) : ∃ N : Bool → ℕ, ∀ b, (b, N b) ∉ I := by
  have h1 : ∀ b : Bool, ∃ n : ℕ, (b, n) ∉ I := fun b => by
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
    exact ⟨n, fun hb => hn (Finset.mem_image_of_mem Prod.snd hb)⟩
  exact ⟨fun b => (h1 b).choose, fun b => (h1 b).choose_spec⟩

end Elementary

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## The combination of the two overlaps -/

section Comb

variable (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)

include h hQ in
theorem TwoTemp.test_refComb (a : Bool) (p q : ℝ) (l : TLabel) :
    ArrTest P X U fun R => refComb Q a p q R.1 l :=
  ((h.test_diagX hQ _ l).const_mul p).add ((h.test_diagX hQ _ l).const_mul q)

include h hQ in
theorem TwoTemp.abs_refComb_le (a : Bool) (p q : ℝ) (l : TLabel) :
    ∀ᵐ s ∂P, |refComb Q a p q (X s) l| ≤ |p| + |q| := by
  filter_upwards [h.ae_abs_X_le] with s hs
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_diagQ_le hQ hs _ _)

theorem onBlock_refComb (a : Bool) (p q : ℝ) {I : Finset TLabel} {l : TLabel} (h0 : (a, 0) ∈ I)
    (h1 : (a, 1) ∈ I) (hl : l ∈ I) : OnBlock I fun R => refComb Q a p q R.1 l := fun R R' hR => by
  simp only [refComb, diagQ, (hR _ h0 _ hl).1, (hR _ h1 _ hl).1]

/-- The bound for the sum over the block. -/
noncomputable def driftBound (β : Bool → ℝ) (I : Finset TLabel) : ℝ :=
  ∑ l ∈ I, β l.1 * 1 + ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * 1

include h hQ in
theorem TwoTemp.abs_drift_le (hβ : ∀ a, 0 < β a) (I : Finset TLabel) (N : Bool → ℕ)
    (l₀ : TLabel) : ∀ᵐ s ∂P, |ibpDrift β Q I N (X s) (M s) l₀| ≤ driftBound β I := by
  filter_upwards [h.ae_abs_X_le] with s hs
  refine abs_blockSum_le hβ I N (G' := fun _ => 1) fun l => ?_
  rw [abs_mul]
  exact (mul_le_mul (abs_diagQ_le hQ hs _ _) (h.bound s l).le (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

end Comb

/-! ## The second moment under the weight -/

section Moment

theorem integral_comb_eq_zero {f₁ g₁ f₂ g₂ : S → ℝ} (i₁ : Integrable f₁ P) (j₁ : Integrable g₁ P)
    (i₂ : Integrable f₂ P) (j₂ : Integrable g₂ P) {b : ℝ} (c : ℝ)
    (h₁ : ∫ s, f₁ s ∂P = b * ∫ s, g₁ s ∂P) (h₂ : ∫ s, f₂ s ∂P = b * ∫ s, g₂ s ∂P) :
    ∫ s, ((f₁ s - b * g₁ s) - c * (f₂ s - b * g₂ s)) ∂P = 0 := by
  have k₁ : Integrable (fun s => f₁ s - b * g₁ s) P := i₁.sub (j₁.const_mul b)
  have k₂ : Integrable (fun s => f₂ s - b * g₂ s) P := i₂.sub (j₂.const_mul b)
  rw [integral_sub k₁ (k₂.const_mul c), integral_const_mul, integral_sub i₁ (j₁.const_mul b),
    integral_sub i₂ (j₂.const_mul b), integral_const_mul, integral_const_mul, h₁, h₂]
  ring

variable (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
  {a : Bool} {p q t : ℝ} {L : ℝ → ℝ} (hL : TiltNorm P X U M a p q t L)

/-- The field without its main part. -/
noncomputable def restField (β Q : Bool → ℝ) (X : S → TArr) (M : S → TLabel → ℝ) (a : Bool)
    (p q t : ℝ) (l : TLabel) (s : S) : ℝ :=
  Real.artanh (M s l) - t * (β a * β l.1) * refComb Q a p q (X s) l

include h hQ hL

/-- The identity for the second moment of `restField`. -/
theorem TwoTemp.integral_restField_sq {I : Finset TLabel} {l : TLabel} (hl : l ∈ I)
    (h0 : (a, 0) ∈ I) (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) :
    ∫ s, (restField β Q X M a p q t l s ^ 2 - β l.1 ^ 2 * Q l.1
      - β l.1 * ibpDrift β Q I N (X s) (M s) l * restField β Q X M a p q t l s)
        * refWt X M a p q t L s ∂P = 0 := by
  have hT := h.test_refComb hQ a p q l
  have e1 := h.ibp_tilt hL 0 1 hl hl h0 h1 hN (ArrTest.const 1) fun _ _ _ => rfl
  have e2 := h.ibp_tilt hL 1 0 hl hl h0 h1 hN hT (onBlock_refComb a p q h0 h1 hl)
  have dw := h.dom_refWt hL
  have dl : ∀ {Φ : TArr × TArr → ℝ} (u v : ℝ), ArrTest P X U Φ → Integrable (fun s =>
      Φ (X s, U s) * (Real.artanh (M s l) * (u + v * Real.artanh (M s l)))
        * refWt X M a p q t L s) P := fun u v hΦ =>
    (((h.dom_test hΦ).mul ((h.dom_field l).mul ((FieldDom.const u).add
      ((h.dom_field l).const_mul v)))).mul dw).integrable h
  have dr : ∀ {Φ : TArr × TArr → ℝ} (u v : ℝ), ArrTest P X U Φ → Integrable (fun s =>
      Φ (X s, U s) * (v * (β l.1 * diagQ Q (X s) l l) + (u + v * Real.artanh (M s l))
        * (t * β a * refComb Q a p q (X s) l + ibpDrift β Q I N (X s) (M s) l))
        * refWt X M a p q t L s) P := fun u v hΦ =>
    (((h.dom_test hΦ).mul ((((h.dom_test (h.test_diagX hQ l l)).const_mul _).const_mul v).add
      (((FieldDom.const u).add ((h.dom_field l).const_mul v)).mul
        (((h.dom_test hT).const_mul _).add (h.dom_drift hQ I N l))))).mul dw).integrable h
  have key := integral_comb_eq_zero (dl 0 1 (ArrTest.const 1)) (dr 0 1 (ArrTest.const 1))
    (dl 1 0 hT) (dr 1 0 hT) (t * (β a * β l.1)) e1 e2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) key
  simp only [restField, diagQ_self]
  ring

include hβ

/-- The bound for one `t`. -/
theorem TwoTemp.tilt_sign_le {I : Finset TLabel} {l : TLabel} (hl : l ∈ I)
    (h0 : (a, 0) ∈ I) (h1 : (a, 1) ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) :
    t * (β a * β l.1) * ∫ s, (|refComb Q a p q (X s) l| - refComb Q a p q (X s) l * M s l)
        * refWt X M a p q t L s ∂P
      ≤ 2 + 2 * (β l.1 ^ 2 * Q l.1) + β l.1 ^ 2 * driftBound β I ^ 2 := by
  set C := 2 + 2 * (β l.1 ^ 2 * Q l.1) + β l.1 ^ 2 * driftBound β I ^ 2 with hC
  have dT := h.dom_test (h.test_refComb hQ a p q l)
  have dw := h.dom_refWt hL
  have dA : FieldDom P M fun s => |refComb Q a p q (X s) l| :=
    .of_bdd ((h.dom_test (h.test_refComb hQ a p q l)).meas.norm)
      ((h.abs_refComb_le hQ a p q l).mono fun s hs => (abs_abs _).trans_le hs)
  have dD : FieldDom P M (restField β Q X M a p q t l) := (h.dom_field l).sub (dT.const_mul _)
  have dS : FieldDom P M fun s => (|refComb Q a p q (X s) l| - refComb Q a p q (X s) l * M s l)
      * refWt X M a p q t L s := (dA.sub (dT.mul (h.dom_M l))).mul dw
  have dR : FieldDom P M fun s => (restField β Q X M a p q t l s ^ 2 - β l.1 ^ 2 * Q l.1
      - β l.1 * ibpDrift β Q I N (X s) (M s) l * restField β Q X M a p q t l s)
        * refWt X M a p q t L s := by
    simp only [pow_two (restField β Q X M a p q t l _)]
    exact (((dD.mul dD).sub (FieldDom.const _)).sub
      (((h.dom_drift hQ I N l).const_mul _).mul dD)).mul dw
  have i1 := ((dS.integrable h).const_mul (t * (β a * β l.1) / 2))
  have i2 := (dw.integrable h).const_mul (C / 2)
  have h2 : ∫ s, (t * (β a * β l.1) / 2 * ((|refComb Q a p q (X s) l|
      - refComb Q a p q (X s) l * M s l) * refWt X M a p q t L s)
        - C / 2 * refWt X M a p q t L s) ∂P ≤ 0 := by
    rw [← h.integral_restField_sq hQ hL hl h0 h1 hN]
    refine integral_mono_ae (i1.sub i2) (dR.integrable h) ?_
    filter_upwards [h.abs_drift_le hQ hβ I N l] with s hs
    have h3 := mul_abs_sub_tanh_le (t * (β a * β l.1)) (Real.artanh (M s l))
      (refComb Q a p q (X s) l)
    rw [h.tanh_field] at h3
    change _ ≤ 2 + restField β Q X M a p q t l s ^ 2 at h3
    have h4 : ibpDrift β Q I N (X s) (M s) l ^ 2 ≤ driftBound β I ^ 2 := sq_le_sq' (abs_le.1 hs).1
      (abs_le.1 hs).2
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (β l.1))
    have h6 := sq_nonneg (restField β Q X M a p q t l s - β l.1 * ibpDrift β Q I N (X s) (M s) l)
    have h7 : t * (β a * β l.1) / 2 * (|refComb Q a p q (X s) l| - refComb Q a p q (X s) l * M s l)
        - C / 2 ≤ restField β Q X M a p q t l s ^ 2 - β l.1 ^ 2 * Q l.1
          - β l.1 * ibpDrift β Q I N (X s) (M s) l * restField β Q X M a p q t l s := by
      rw [hC]
      nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 (hL.nonneg s)
    linarith
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at h2
  have h3 := hL.mean_weight (ArrTest.const 1)
  have := h.prob
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h3
  rw [h3] at h2
  linarith

omit hL in
/-- **The spins under a strong tilt.** -/
theorem TwoTemp.exists_tilt_sign (a : Bool) (p q : ℝ) (l : TLabel) : ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    ∀ L : ℝ → ℝ, TiltNorm P X U M a p q t L →
      ∫ s, (|refComb Q a p q (X s) l| - refComb Q a p q (X s) l * M s l)
        * refWt X M a p q t L s ∂P ≤ C / t := by
  classical
  obtain ⟨N, hN⟩ := exists_fresh (insert l {(a, 0), (a, 1)})
  refine ⟨(2 + 2 * (β l.1 ^ 2 * Q l.1)
    + β l.1 ^ 2 * driftBound β (insert l {(a, 0), (a, 1)}) ^ 2) / (β a * β l.1),
    fun t ht L hL => ?_⟩
  have hκ := mul_pos (hβ a) (hβ l.1)
  rw [div_div, le_div_iff₀ (mul_pos hκ ht)]
  refine le_trans (le_of_eq ?_) (h.tilt_sign_le hβ hQ hL (Finset.mem_insert_self _ _) (by simp)
    (by simp) hN)
  ring

end Moment

end KacSpinGlass.Limit
