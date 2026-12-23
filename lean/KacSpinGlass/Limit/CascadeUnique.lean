-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AbsLaw
public import KacSpinGlass.Limit.SignLaw
public import KacSpinGlass.Limit.CascadeRule

/-!
# Uniqueness of the cascade array

An exchangeable array with the Ghirlanda–Guerra law of a new overlap, ultrametricity, consistent
signs and invariance under flips of labels has the law `cascadeLaw K ρ` of the explicit recursion.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {ρ : Measure ℝ} {P : Measure Ω} {T : Ω → Arr}

theorem measurable_absArr : Measurable absArr := by
  unfold absArr
  fun_prop

theorem measurable_blockArr (n : ℕ) : Measurable (block n) := by
  unfold block
  fun_prop

theorem measurable_relabel (s : ℕ → ℕ) : Measurable fun (R : Arr) i j => R (s i) (s j) := by
  fun_prop

/-- The new overlap of the label `i` instead of the label `0`. -/
theorem row_of_gg (hT : IsExchArray K P T) (h : HasCascadeLaw P T ρ) {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i < n) {Φ : (Fin n → Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B)
    {g : ℝ → ℝ} (hg : Measurable g) (hgb : ∃ B, ∀ x, |g x| ≤ B) :
    n * ∫ ω, Φ (block n (absArr (T ω))) * g |T ω i n| ∂P
      = ∫ ω, Φ (block n (absArr (T ω))) *
          ((∫ t, g t ∂ρ) + ∑ j ∈ (Finset.range n).erase i, g |T ω i j|) ∂P := by
  set s : Equiv.Perm ℕ := Equiv.swap 0 i with hs
  have hsn : s n = n := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hs0 : s 0 = i := Equiv.swap_apply_left 0 i
  have hsi : s i = 0 := Equiv.swap_apply_right 0 i
  have hlt : ∀ a, a < n → s a < n := fun a ha => by
    rw [hs, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hss : ∀ a, s (s a) = a := fun a => Equiv.swap_apply_self 0 i a
  let Φ' : (Fin n → Fin n → ℝ) → ℝ := fun x =>
    Φ fun a b => |x ⟨s a, hlt a a.2⟩ ⟨s b, hlt b b.2⟩|
  have hΦ' : Measurable Φ' := hΦ.comp (by fun_prop)
  have key := h.gg n hn Φ' hΦ' (hb.imp fun B hB x => hB _) g hg hgb
  -- both sides are integrals of functions of the array
  have htr : ∀ F : Arr → ℝ, Measurable F →
      ∫ ω, F (T ω) ∂P = ∫ ω, F (fun a b => T ω (s a) (s b)) ∂P := by
    intro F hF
    have h1 := integral_map (μ := P) hT.meas.aemeasurable (f := F) hF.aestronglyMeasurable
    have h2 := integral_map (μ := P) ((measurable_relabel s).comp hT.meas).aemeasurable (f := F)
      hF.aestronglyMeasurable
    rw [← h1, ← hT.exch s]
    exact h2
  have hm : Measurable fun R : Arr => Φ' (block n R) := hΦ'.comp (measurable_blockArr n)
  have hg' : ∀ a b : ℕ, Measurable fun R : Arr => g |R a b| := fun a b =>
    hg.comp (by fun_prop)
  rw [htr (fun R => Φ' (block n R) * g |R 0 n|) (hm.mul (hg' 0 n)),
    htr (fun R => Φ' (block n R) * ((∫ t, g t ∂ρ) + ∑ j ∈ Finset.Ico 1 n, g |R 0 j|))
      (hm.mul (measurable_const.add (Finset.measurable_fun_sum _ fun j _ => hg' 0 j)))] at key
  have hbl : ∀ ω, Φ' (block n fun a b => T ω (s a) (s b)) = Φ (block n (absArr (T ω))) := by
    intro ω
    change Φ _ = Φ _
    congr 1
    funext a b
    simp only [block, absArr, hss]
  have hsum : ∀ ω, ∑ j ∈ Finset.Ico 1 n, g |T ω i (s j)|
      = ∑ j ∈ (Finset.range n).erase i, g |T ω i j| := by
    intro ω
    refine Finset.sum_bij' (fun j _ => s j) (fun j _ => s j) ?_ ?_ (fun j _ => hss j)
      (fun j _ => hss j) (fun j _ => rfl)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_range.2 (hlt j hj.2)⟩
      have h1 : s (s j) = s i := by rw [h0]
      rw [hss, hsi] at h1
      omega
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      refine Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hj.1 ?_, hlt j hj.2⟩
      have h1 : s (s j) = s 0 := by rw [h0]
      rwa [hss, hs0] at h1
  simp only [hbl, hs0, hsn, hsum] at key
  exact key

/-- The absolute values satisfy the row rule. -/
theorem isRowArray_abs (hK : 0 ≤ K) (hT : IsExchArray K P T) (h : HasCascadeLaw P T ρ) :
    IsRowArray K ρ P fun ω => absArr (T ω) where
  meas := measurable_absArr.comp hT.meas
  symm ω i j := by simp only [absArr, hT.symm ω i j]
  diag ω i := by simp only [absArr, hT.diag ω i, abs_of_nonneg hK]
  mem := hT.bound.mono fun ω hω i j => ⟨abs_nonneg _, hω i j⟩
  ultra := by
    filter_upwards [h.ultra, hT.bound] with ω hω hb i j k
    have hd : ∀ i, |T ω i i| = K := fun i => by rw [hT.diag, abs_of_nonneg hK]
    simp only [absArr]
    by_cases hij : i = j
    · subst hij
      exact min_le_right _ _
    by_cases hik : i = k
    · subst hik
      rw [hT.symm ω j i]
      exact min_le_left _ _
    by_cases hjk : j = k
    · subst hjk
      rw [hd]
      exact (min_le_left _ _).trans (hb i j)
    exact hω i j k hij hik hjk
  row n hn i hi Φ hΦ hb t := by
    have key := row_of_gg hT h hn hi hΦ hb (g := (Ioi t).indicator 1)
      (measurable_one.indicator measurableSet_Ioi)
      ⟨1, fun x => by by_cases hx : x ∈ Ioi t <;> simp [hx]⟩
    rw [integral_indicator_one measurableSet_Ioi] at key
    exact key

theorem isSignArray_of (hT : IsExchArray K P T) (h : HasCascadeLaw P T ρ)
    (hflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite → P.map (fun ω => flipArr s (T ω)) = P.map
        T) :
    IsSignArray K P T :=
  ⟨hT.meas, hT.symm, hT.diag, h.sign, hflip⟩

theorem isRowArray_cascade [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    IsRowArray K ρ (cascadeInputLaw ρ) (cascadeAbs K) where
  meas := measurable_cascadeAbs
  symm := cascadeAbs_symm
  diag := cascadeAbs_diag
  mem := cascadeAbs_mem hρ
  ultra := cascadeAbs_ultra hρ
  row n hn i hi Φ hΦ hb t := cascadeAbs_row hρ n hn i hi Φ hΦ hb t

theorem cascadeArray_eq (w : CascadeInput) (i j : ℕ) :
    cascadeArray K w i j = sgnB (w i).2.2 * sgnB (w j).2.2 * cascadeAbs K w i j := rfl

theorem isSignArray_cascade [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    IsSignArray K (cascadeInputLaw ρ) (cascadeArray K) where
  meas := measurable_cascadeArray
  symm w i j := by
    rw [cascadeArray_eq, cascadeArray_eq, cascadeAbs_symm w i j, mul_comm (sgnB (w i).2.2)]
  diag w i := by
    rw [cascadeArray_eq, cascadeAbs_diag]
    have : sgnB (w i).2.2 * sgnB (w i).2.2 = 1 := by cases (w i).2.2 <;> simp [sgnB]
    rw [this, one_mul]
  sign := cascadeArray_sign hρ
  flip s _ := cascadeArray_flip s

theorem abs_cascadeArray_ae [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    (fun w => absArr (cascadeArray K w)) =ᵐ[cascadeInputLaw ρ] cascadeAbs K := by
  filter_upwards [cascadeAbs_mem hρ] with w hw
  funext i j
  have h1 : ∀ b, |sgnB b| = 1 := fun b => by cases b <;> simp [sgnB]
  rw [absArr, cascadeArray_eq, abs_mul, abs_mul, h1, h1, one_mul, one_mul,
    abs_of_nonneg (hw i j).1]

/-- **Uniqueness.** The Ghirlanda–Guerra law, ultrametricity, consistent signs and flip invariance
determine the law of an exchangeable array: it is the law of the cascade array. -/
theorem cascade_unique [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] (hK : 0 ≤ K)
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (hT : IsExchArray K P T) (h : HasCascadeLaw P T ρ)
    (hflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T) :
    P.map T = cascadeLaw K ρ := by
  refine (isSignArray_of hT h hflip).map_eq hK (isSignArray_cascade hρ) ?_
  rw [Measure.map_congr (abs_cascadeArray_ae hρ)]
  exact (isRowArray_abs hK hT h).map_eq (isRowArray_cascade hρ)

end KacSpinGlass.Limit
