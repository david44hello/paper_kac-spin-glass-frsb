-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebraPair

/-!
# Two temperatures: the overlaps of one label with two labels of the other type

Let `r > 0` be the overlap of two labels of the same type, `x, y` their overlaps with a label of
the other type, and `x', y'` the entries of the second array. If `x ≠ y`, then
`x' = r x / min |x| |y|` and `y' = r y / min |x| |y|`. If `x = y ≠ 0`, then `x' = y'` has the
sign of `x`: this follows from the first case with a third label.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- The case `x ≠ y`. -/
theorem noTie_rule {K r x y x' y' : ℝ} (hK : 0 < K) (hr : 0 < r) (hx : x ≠ 0) (hxy : 0 ≤ x * y)
    (hne : x ≠ y) (h1 : PairRule K r x y x') (h2 : PairRule K r y x y') :
    0 < x * y ∧ 0 < x * x' ∧ 0 < y * y' ∧ min |x'| |y'| = r := by
  have hx0 := abs_pos.2 hx
  have hr0 := abs_pos.2 hr.ne'
  have hy0 : 0 < |y| := (mul_pos_iff_of_pos_left hK).1 ((mul_pos hr0 hx0).trans_le h1.1)
  have hy : y ≠ 0 := abs_pos.1 hy0
  have hp : 0 < x * y := lt_of_le_of_ne hxy (mul_ne_zero hx hy).symm
  have hab : |x| ≠ |y| := fun h0 => by
    rcases abs_eq_abs.1 h0 with h3 | h3
    · exact hne h3
    · rw [h3] at hp
      nlinarith [sq_nonneg y]
  have hm : 0 < min |x| |y| := lt_min hx0 hy0
  have e1 := h1.2.2 hab
  have e2 := h2.2.2 hab.symm
  rw [min_comm |y| |x|] at e2
  rw [abs_of_pos hr] at e1 e2
  have hsg : ∀ t t' : ℝ, t ≠ 0 → t' * min |x| |y| = r * t → 0 < t * t' := fun t t' ht h3 => by
    have h4 : t * t' * min |x| |y| = r * t ^ 2 := by rw [mul_assoc, h3]; ring
    have h5 : 0 < t * t' * min |x| |y| := by rw [h4]; positivity
    exact (mul_pos_iff_of_pos_right hm).1 h5
  refine ⟨hp, hsg x x' hx e1, hsg y y' hy e2, mul_right_cancel₀ hm.ne' ?_⟩
  have hab' : ∀ t t' : ℝ, t' * min |x| |y| = r * t → |t'| * min |x| |y| = r * |t| :=
    fun t t' h3 => by
      have h4 := congrArg abs h3
      rwa [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hr] at h4
  rw [min_mul_of_nonneg _ _ hm.le, hab' x x' e1, hab' y y' e2, ← mul_min_of_nonneg _ _ hr.le]

/-- For two labels `1, 2` of type `a` with overlap `r > 0` and a label `j` of the other type: if one
of the two overlaps `x = X₁ⱼ`, `y = X₂ⱼ` is not `0`, then both are not `0` and have the same sign,
`x' = U₁ⱼ` and `y' = U₂ⱼ` have this sign too, and if `x' ≠ y'` then `min |x'| |y'| = r`. -/
theorem TwoTemp.cross_rule (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    (hμ : ∀ a, IsProbabilityMeasure (μ a)) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
    (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, ∀ (a : Bool) (i₁ i₂ j : ℕ), i₁ ≠ i₂ → 0 < X s (a, i₁) (a, i₂) →
      X s (a, i₁) (!a, j) ≠ 0 →
      0 < X s (a, i₁) (!a, j) * X s (a, i₂) (!a, j) ∧
      0 < X s (a, i₁) (!a, j) * U s (a, i₁) (!a, j) ∧
      0 < X s (a, i₂) (!a, j) * U s (a, i₂) (!a, j) ∧
      (U s (a, i₁) (!a, j) ≠ U s (a, i₂) (!a, j) →
        min |U s (a, i₁) (!a, j)| |U s (a, i₂) (!a, j)| = X s (a, i₁) (a, i₂)) := by
  have h1 : ∀ᵐ s ∂P, ∀ (a : Bool) (i₁ i₂ j : ℕ), i₁ ≠ i₂ →
      SignedRule (Q a) a i₁ i₂ j (X s, U s) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun i₁ => ae_all_iff.2 fun i₂ => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun hij => h.signedRule hβ hQ hμ hsupp hμQ a hij j
  have h2 : ∀ᵐ s ∂P, ∀ (a : Bool) (i₁ i₂ j : ℕ), i₁ ≠ i₂ → X s (a, i₁) (a, i₂) ≠ 0 →
      PairRule (Q a) (X s (a, i₁) (a, i₂)) (X s (a, i₁) (!a, j)) (X s (a, i₂) (!a, j))
        (U s (a, i₁) (!a, j)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun i₁ => ae_all_iff.2 fun i₂ => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun hij => h.pairRule hβ hQ hμ hsupp hμQ a hij j
  filter_upwards [h1, h2, h.exists_separating hQ hμ hsupp hμQ]
    with s hs1 hs2 hs3 a i₁ i₂ j hij hr hx
  have hr' : X s (a, i₂) (a, i₁) = X s (a, i₁) (a, i₂) := h.symmX s _ _
  by_cases hxy : X s (a, i₁) (!a, j) = X s (a, i₂) (!a, j)
  · obtain ⟨i, hi₁, hi₂, hne, heq, hlt⟩ := hs3 a i₁ i₂ j hij hr.ne' _ (abs_pos.2 hx)
    have hne' : X s (a, i₂) (a, i) ≠ 0 := by
      rw [← abs_pos, heq]
      exact abs_pos.2 hne
    have p1 := hs2 a i₁ i j hi₁.symm hne
    have p2 := hs2 a i₂ i j hi₂.symm hne'
    rw [← hxy] at p2
    obtain ⟨h3, h4⟩ := tie_rule (hQ a).1 hne hx heq hlt p1 p2
    rw [← hxy, ← h4]
    exact ⟨mul_self_pos.2 hx, h3, h3, fun h0 => absurd rfl h0⟩
  · have p1 := hs2 a i₁ i₂ j hij hr.ne'
    have p2 := hs2 a i₂ i₁ j hij.symm (by rw [hr']; exact hr.ne')
    rw [hr'] at p2
    obtain ⟨h3, h4, h5, h6⟩ := noTie_rule (hQ a).1 hr hx (hs1 a i₁ i₂ j hij hr).1 hxy p1 p2
    exact ⟨h3, h4, h5, fun _ => h6⟩

end KacSpinGlass.Limit
