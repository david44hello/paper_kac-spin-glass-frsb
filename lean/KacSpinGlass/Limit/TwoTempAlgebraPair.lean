-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebraHom
public import KacSpinGlass.Limit.TwoTempAlgebraTie

/-!
# Two temperatures: the rule for the overlaps of one label with two labels of the other type

The rule `PairRule` holds almost surely for all pairs of labels of one type with nonzero overlap `r`
and all labels of the other type. If `r > 0`, then the overlaps `x, y` do not have opposite signs.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## The two functions at the labels of type `a` -/

theorem ratioFun_refPair {K r x y : ℝ} (hr : 0 < r) (hK : r ≤ K) (h : RefPair K r x y) :
    ratioFun K r⁻¹ (x, y) = 0 := by
  have h1 : 1 ≤ K * r⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hr]
    exact hK
  rcases h with rfl | ⟨h2, h3, h4, h5⟩
  · have h6 := le_mul_of_one_le_left (abs_nonneg x) h1
    exact ratioFun_eq_zero (mul_self_nonneg x) h6 h6
  · have h6 : ∀ t, r ≤ t → K ≤ K * r⁻¹ * t := fun t ht => by
      have h7 : K * r⁻¹ * r = K := by field_simp
      calc K = K * r⁻¹ * r := h7.symm
        _ ≤ K * r⁻¹ * t := mul_le_mul_of_nonneg_left ht (zero_le_one.trans h1)
    exact ratioFun_eq_zero h2.le (h4.trans (h6 _ (h3 ▸ min_le_right _ _)))
      (h5.trans (h6 _ (h3 ▸ min_le_left _ _)))

theorem crossFun_refPair {K r x y : ℝ} (hr : 0 < r) (hK : r ≤ K) (h : RefPair K r x y) :
    crossFun K r⁻¹ (x, y) = (x - y) * x := by
  rcases h with rfl | ⟨h2, h3, h4, h5⟩
  · simp [crossFun]
  · unfold crossFun
    simp only []
    rw [h3, mul_inv_cancel₀ hr.ne',
      max_eq_left ((div_le_one (hr.trans_le hK)).2 (max_le h4 h5)), div_one]

/-! ## The rule from the two functions -/

theorem pairRule_of {K r x y x' : ℝ} (hr : 0 < r) (hK : 0 < K)
    (h1 : ratioFun K r⁻¹ (x, y) = 0) (h2 : crossFun K r⁻¹ (x, y) = (x - y) * x') :
    0 ≤ x * y ∧ PairRule K r x y x' := by
  obtain ⟨h3, h4, h5⟩ := of_ratioFun_eq_zero h1
  have e1 : ∀ t, r * (K * r⁻¹ * t) = K * t := fun t => by field_simp
  have h6 : r * |x| ≤ K * |y| := (mul_le_mul_of_nonneg_left h4 hr.le).trans (e1 _).le
  have h7 : r * |y| ≤ K * |x| := (mul_le_mul_of_nonneg_left h5 hr.le).trans (e1 _).le
  refine ⟨h3, ?_⟩
  unfold PairRule
  rw [abs_of_pos hr]
  refine ⟨h6, h7, fun hne => ?_⟩
  have hxy : x - y ≠ 0 := sub_ne_zero.2 fun h0 => hne (by rw [h0])
  have hM : 0 < max |x| |y| := max_abs_pos fun h0 => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact hne rfl
  have hMm : max |x| |y| / K ≤ min |x| |y| * r⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hK hr]
    rcases le_total |x| |y| with h8 | h8
    · rw [max_eq_right h8, min_eq_left h8]
      linarith
    · rw [max_eq_left h8, min_eq_right h8]
      linarith
  have hm : 0 < min |x| |y| * r⁻¹ := (div_pos hM hK).trans_le hMm
  unfold crossFun at h2
  simp only [] at h2
  rw [max_eq_left hMm, div_eq_iff hm.ne', mul_assoc] at h2
  have h9 := mul_left_cancel₀ hxy h2
  calc x' * min |x| |y| = r * (x' * (min |x| |y| * r⁻¹)) := by field_simp
    _ = r * x := by rw [← h9]

/-! ## The first labels -/

theorem TwoTemp.first_rule (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hsupp : ∀ a, (μ a).support = Icc 0 (Q a)) (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a))
    (a : Bool) :
    ∀ᵐ s ∂P, 0 < X s (a, 0) (a, 1) → 0 ≤ X s (a, 0) (!a, 0) * X s (a, 1) (!a, 0) ∧
      PairRule (Q a) (X s (a, 0) (a, 1)) (X s (a, 0) (!a, 0)) (X s (a, 1) (!a, 0))
        (U s (a, 0) (!a, 0)) := by
  have h1 := h.hom_vanish hβ hQ hμ hsupp hμQ a (isHomFamily_ratioFun (hQ a).1.le) 0
    fun r x y hr hK hxy => by rw [ratioFun_refPair hr hK hxy, zero_mul]
  have h2 := h.hom_vanish hβ hQ hμ hsupp hμQ a (isHomFamily_crossFun (hQ a).1) 1
    fun r x y hr hK hxy => by rw [crossFun_refPair hr hK hxy, one_mul]
  filter_upwards [h1, h2] with s hs1 hs2 hr
  have e1 := hs1 hr
  have e2 := hs2 hr
  rw [zero_mul] at e1
  rw [one_mul] at e2
  exact pairRule_of hr (hQ a).1 e1 e2

/-! ## All labels -/

theorem measurableSet_pairRule (K : ℝ) {Ω : Type*} [MeasurableSpace Ω] {r x y x' : Ω → ℝ}
    (hr : Measurable r) (hx : Measurable x) (hy : Measurable y) (hx' : Measurable x') :
    MeasurableSet {R | PairRule K (r R) (x R) (y R) (x' R)} := by
  have ha : ∀ {f : Ω → ℝ}, Measurable f → Measurable fun R => |f R| := fun hf =>
    continuous_abs.measurable.comp hf
  unfold PairRule
  refine (measurableSet_le ((ha hr).mul (ha hx)) ((ha hy).const_mul K)).inter
    ((measurableSet_le ((ha hr).mul (ha hy)) ((ha hx).const_mul K)).inter ?_)
  have h1 : {R | |x R| ≠ |y R| → x' R * min |x R| |y R| = |r R| * x R}
      = {R | |x R| = |y R|} ∪ {R | x' R * min |x R| |y R| = |r R| * x R} := by
    ext R
    simp only [mem_ofPred_eq, mem_union, ne_eq]
    tauto
  change MeasurableSet {R | |x R| ≠ |y R| → x' R * min |x R| |y R| = |r R| * x R}
  rw [h1]
  exact (measurableSet_eq_fun (ha hx) (ha hy)).union
    (measurableSet_eq_fun (hx'.mul ((ha hx).min (ha hy))) ((ha hr).mul hx))

/-- The rule for the labels `i₁, i₂` of type `a` and the label `j` of the other type, with sign. -/
def SignedRule (K : ℝ) (a : Bool) (i₁ i₂ j : ℕ) (R : TArr × TArr) : Prop :=
  0 < R.1 (a, i₁) (a, i₂) → 0 ≤ R.1 (a, i₁) (!a, j) * R.1 (a, i₂) (!a, j) ∧
    PairRule K (R.1 (a, i₁) (a, i₂)) (R.1 (a, i₁) (!a, j)) (R.1 (a, i₂) (!a, j))
      (R.2 (a, i₁) (!a, j))

theorem measurableSet_signedRule (K : ℝ) (a : Bool) (i₁ i₂ j : ℕ) :
    MeasurableSet {R | SignedRule K a i₁ i₂ j R} := by
  have h1 : {R | SignedRule K a i₁ i₂ j R}
      = {R : TArr × TArr | R.1 (a, i₁) (a, i₂) ≤ 0}
        ∪ ({R | 0 ≤ R.1 (a, i₁) (!a, j) * R.1 (a, i₂) (!a, j)}
          ∩ {R | PairRule K (R.1 (a, i₁) (a, i₂)) (R.1 (a, i₁) (!a, j)) (R.1 (a, i₂) (!a, j))
            (R.2 (a, i₁) (!a, j))}) := by
    ext R
    simp only [SignedRule, mem_ofPred_eq, mem_union, mem_inter_iff, ← not_lt (a := (0 : ℝ))]
    tauto
  rw [h1]
  exact (measurableSet_le (measurable_tentry₁ _ _) measurable_const).union
    ((measurableSet_le measurable_const
      ((measurable_tentry₁ _ _).mul (measurable_tentry₁ _ _))).inter
      (measurableSet_pairRule K (measurable_tentry₁ _ _) (measurable_tentry₁ _ _)
        (measurable_tentry₁ _ _) (measurable_tentry₂ _ _)))

/-- The rule for all labels with positive overlap. -/
theorem TwoTemp.signedRule (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hsupp : ∀ a, (μ a).support = Icc 0 (Q a)) (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) (a : Bool)
    {i₁ i₂ : ℕ} (hij : i₁ ≠ i₂) (j : ℕ) :
    ∀ᵐ s ∂P, SignedRule (Q a) a i₁ i₂ j (X s, U s) := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_two hij
  have h2 : ∀ᵐ s ∂P, SignedRule (Q a) a 0 1 0 (X s, U s) := h.first_rule hβ hQ hμ hsupp hμQ a
  filter_upwards [h.ae_relabel (fun b => if b = a then σ else Equiv.swap 0 j)
    (measurableSet_signedRule _ _ _ _ _) h2] with s hs
  simpa only [SignedRule, relabelT, tperm, ite_true, ite_eq_right (not_ne_type a), h0, h1,
    Equiv.swap_apply_left] using hs

/-- The rule for all labels with nonzero overlap. -/
theorem TwoTemp.pairRule (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hsupp : ∀ a, (μ a).support = Icc 0 (Q a)) (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) (a : Bool)
    {i₁ i₂ : ℕ} (hij : i₁ ≠ i₂) (j : ℕ) :
    ∀ᵐ s ∂P, X s (a, i₁) (a, i₂) ≠ 0 →
      PairRule (Q a) (X s (a, i₁) (a, i₂)) (X s (a, i₁) (!a, j)) (X s (a, i₂) (!a, j))
        (U s (a, i₁) (!a, j)) := by
  have h1 := h.signedRule hβ hQ hμ hsupp hμQ a hij j
  filter_upwards [h1, h.ae_sign (a, i₂) (measurableSet_signedRule _ _ _ _ _) h1] with s hs hs' hr
  rcases lt_or_gt_of_ne hr with hr | hr
  · have e1 : ((a, i₁) : TLabel) ≠ (a, i₂) := fun h0 => hij (congrArg Prod.snd h0)
    have e2 : ((!a, j) : TLabel) ≠ (a, i₂) := fun h0 => not_ne_type a (congrArg Prod.fst h0)
    simp only [SignedRule, signT, ite_eq_right e1, ite_eq_right e2, ite_true, mul_one, one_mul,
      neg_mul, mul_neg, neg_pos] at hs'
    have h2 := (hs' hr).2
    simpa only [PairRule, abs_neg] using h2
  · exact (hs hr).2

end KacSpinGlass.Limit
