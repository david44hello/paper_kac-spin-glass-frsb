-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedDefs
public import KacSpinGlass.Limit.TwoTempLabelsKer
public import KacSpinGlass.Limit.TwoTempLabelsLaw
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Two temperatures: labels with prescribed overlaps

In an array with the cascade law every interval `[p, q)` of positive mass contains the overlaps of
infinitely many labels with a given label and with each other: the new labels of
`TwoTempLabelsNew`. If the law of an overlap charges every neighbourhood of `0`, there are labels of
each type which are almost orthogonal to two given labels of any type.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- An array with the cascade law has, for every reference and every interval `[p, q)` of positive
mass, infinitely many labels whose overlaps with the reference and with each other are in it. -/
theorem HasCascadeLaw.exists_near {T : S → Arr} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure P] (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ)
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hpos : 0 < ρ (Ico p q)) (i₀ : ℕ) :
    ∀ᵐ s ∂P, ∃ L : Set ℕ, L.Infinite ∧ i₀ ∉ L ∧ (∀ i ∈ L, |T s i₀ i| ∈ Ico p q) ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → |T s i j| ∈ Ico p q := by
  have hκ : 0 < ρ.real (Ici p) - ρ.real (Ici q) := by
    rw [real_Ici_sub hpq.le, measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  filter_upwards [isUltraArr_ae hT h, infinite_newLabel hT h hpq.le hq hκ i₀] with s hs hinf
  exact ⟨_, hinf, fun hi => lt_irrefl _ hi.1, fun i hi => hi.2.mem hi.1,
    fun i hi j hj hij => hs.new_pair_mem hi.2 hj.2 hij⟩

/-- For any two labels and `ε > 0` there is a label of type `b` with overlaps below `ε` with
both. -/
theorem TwoTemp.exists_small (h : TwoTemp β μ Q c₁ P X U M) (b : Bool)
    [IsProbabilityMeasure (μ b)] (hμ : ∀ᵐ t ∂μ b, t ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ ε : ℝ, 0 < ε → 0 < μ b (Ico 0 ε)) (l₁ l₂ : TLabel) :
    ∀ᵐ s ∂P, ∀ ε : ℝ, 0 < ε → ∃ i : ℕ, (b, i) ≠ l₁ ∧ (b, i) ≠ l₂ ∧ |X s l₁ (b, i)| < ε ∧
      |X s l₂ (b, i)| < ε := by
  have := h.prob
  have hall : ∀ᵐ s ∂P, ∀ k : ℕ, ∃ L : Set ℕ, L.Infinite ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → |X s (b, i) (b, j)| < 1 / ((k : ℝ) + 1) := by
    refine ae_all_iff.2 fun k => ?_
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    filter_upwards [(h.cascade b).exists_near (h.exchArr b) hμ le_rfl hk hk1
      (h0 _ hk) 0] with s ⟨L, hL, _, _, hLL⟩
    exact ⟨L, hL, fun i hi j hj hij => (hLL i hi j hj hij).2⟩
  filter_upwards [hall, h.kerX] with s hs hk ε hε
  obtain ⟨k, hkε⟩ := exists_nat_gt (4 / ε ^ 2)
  obtain ⟨L, hL, hLk⟩ := hs k
  refine exists_label_small (h.symmX s) (h.diagX s) hk b hL hLk hε ?_ l₁ l₂
  rw [div_lt_iff₀ (by positivity)] at hkε
  linarith [sq_nonneg ε]

end KacSpinGlass.Limit
