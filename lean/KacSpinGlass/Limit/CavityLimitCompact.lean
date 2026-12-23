-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityCont
public import KacSpinGlass.Limit.CavityLimitFinite
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Subsequential limits of overlap arrays

`exists_gramLaw_subseq`: every sequence of laws of positive semidefinite exchangeable arrays with
diagonal `1` has a subsequence that converges weakly to such a law.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

theorem gramSet_abs_le {R : Arr} (hR : R ∈ gramSet) (i j : ℕ) : |R i j| ≤ 1 := by
  have h := posSemidef_entry_le (hR.2.2 (max i j + 1)) (β := 1)
    (fun a => (hR.1 a).le.trans (by norm_num))
    ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  rw [one_pow] at h
  exact h

theorem isCompact_gramSet : IsCompact gramSet := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_gramSet fun R hR i _ j _ => ?_
  exact abs_le.mp (gramSet_abs_le hR i j)

theorem IsGramLaw.compl_eq_zero {L : Measure Arr} (h : IsGramLaw L) : L gramSetᶜ = 0 :=
  h.ae_gramSet

theorem isGramLaw_isTight {L : ℕ → Measure Arr} (h : ∀ k, IsGramLaw (L k)) :
    IsTightMeasureSet (Set.range L) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ =>
    ⟨gramSet, isCompact_gramSet, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [(h k).compl_eq_zero]
  exact zero_le

/-- A weak limit of such laws gives full mass to the same closed set. -/
theorem ae_gramSet_of_tendsto {L : ℕ → ProbabilityMeasure Arr} {L' : ProbabilityMeasure Arr}
    (h : ∀ k, IsGramLaw (L k : Measure Arr)) (hL : Tendsto L atTop (𝓝 L')) :
    ∀ᵐ R ∂(L' : Measure Arr), R ∈ gramSet := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL isClosed_gramSet
  have h2 (k : ℕ) : (L k : Measure Arr) gramSet = 1 :=
    (prob_compl_eq_zero_iff isClosed_gramSet.measurableSet).mp (h k).compl_eq_zero
  simp_rw [h2, limsup_const] at h1
  exact (prob_compl_eq_zero_iff isClosed_gramSet.measurableSet).mpr (le_antisymm prob_le_one h1)

/-- The invariance under permutations of the labels passes to the limit. -/
theorem exch_of_tendsto {L : ℕ → ProbabilityMeasure Arr} {L' : ProbabilityMeasure Arr}
    (h : ∀ k, IsGramLaw (L k : Measure Arr)) (hL : Tendsto L atTop (𝓝 L')) (s : Equiv.Perm ℕ) :
    (L' : Measure Arr).map (fun R i j => R (s i) (s j)) = L' := by
  have hs : Continuous fun (R : Arr) i j => R (s i) (s j) := by fun_prop
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous L L' hL hs
  have h2 (k : ℕ) : (L k).map (fun (R : Arr) i j => R (s i) (s j)) = L k :=
    Subtype.ext ((h k).exch s)
  have h3 := tendsto_nhds_unique (h1.congr h2) hL
  exact congrArg (fun μ : ProbabilityMeasure Arr => (μ : Measure Arr)) h3

/-- **Compactness of the laws of overlap arrays.** -/
theorem exists_gramLaw_subseq {L : ℕ → Measure Arr} (h : ∀ k, IsGramLaw (L k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L' : Measure Arr, IsGramLaw L' ∧
      ∀ F : Arr →ᵇ ℝ, Tendsto (fun l => ∫ R, F R ∂L (φ l)) atTop (𝓝 (∫ R, F R ∂L')) := by
  let M : ℕ → ProbabilityMeasure Arr := fun k => ⟨L k, (h k).prob⟩
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure Arr) : Measure Arr) | μ ∈ Set.range M} := by
    refine (isGramLaw_isTight h).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨L', -, φ, hφ, hL⟩ := hc.tendsto_subseq fun k => subset_closure (Set.mem_range_self k)
  have hg : ∀ k, IsGramLaw ((M ∘ φ) k : Measure Arr) := fun k => h (φ k)
  refine ⟨φ, hφ, L', isGramLaw_of_gramSet L'.2 (ae_gramSet_of_tendsto hg hL)
    (exch_of_tendsto hg hL), ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hL

end KacSpinGlass.Limit
