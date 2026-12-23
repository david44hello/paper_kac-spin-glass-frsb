-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitCompact
public import KacSpinGlass.Limit.TypedGram

/-!
# Subsequential limits of pairs of typed arrays

`tlim_exists_subseq`: every sequence of laws of pairs of positive semidefinite typed arrays with
diagonal `1` that are invariant under permutations of the labels of each type has a subsequence that
converges weakly to such a law.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## The compact set of the arrays -/

section Set

/-- The pairs of symmetric positive semidefinite typed arrays with diagonal `1`. -/
def tlimSet : Set (TArr × TArr) :=
  {R | (∀ l, R.1 l l = 1 ∧ R.2 l l = 1) ∧ (∀ l l', R.1 l l' = R.1 l' l ∧ R.2 l l' = R.2 l' l) ∧
    IsTKer R.1 ∧ IsTKer R.2}

theorem tlim_isClosed_ker : IsClosed {R : TArr | IsTKer R} := by
  unfold IsTKer
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun I => isClosed_iInter fun c => isClosed_le continuous_const (by fun_prop)

theorem tlim_isClosed_set : IsClosed tlimSet := by
  have h1 : IsClosed {R : TArr × TArr | ∀ l, R.1 l l = 1 ∧ R.2 l l = 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun l => (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have h2 : IsClosed {R : TArr × TArr | ∀ l l', R.1 l l' = R.1 l' l ∧ R.2 l l' = R.2 l' l} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun l' =>
      (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  exact h1.inter (h2.inter ((tlim_isClosed_ker.preimage continuous_fst).inter
    (tlim_isClosed_ker.preimage continuous_snd)))

theorem tlim_ker_abs_le {R : TArr} (hd : ∀ l, R l l = 1) (hs : ∀ l l', R l l' = R l' l)
    (hk : IsTKer R) (l l' : TLabel) : |R l l'| ≤ 1 := by
  by_cases h : l = l'
  · subst h
    rw [hd, abs_one]
  · have h1 := hk {l, l'} fun _ => 1
    have h2 := hk {l, l'} fun b => if b = l then 1 else -1
    simp only [Finset.sum_pair h, hd, hs l' l, ite_true, ite_eq_right (Ne.symm h)] at h1 h2
    rw [abs_le]
    constructor <;> linarith

theorem tlim_isCompact_set : IsCompact tlimSet := by
  have hK : IsCompact (Set.univ.pi fun _ : TLabel => Set.univ.pi fun _ : TLabel =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine (hK.prod hK).of_isClosed_subset tlim_isClosed_set fun R hR => ?_
  exact ⟨fun l _ l' _ => abs_le.mp (tlim_ker_abs_le (fun l => (hR.1 l).1)
      (fun l l' => (hR.2.1 l l').1) hR.2.2.1 l l'),
    fun l _ l' _ => abs_le.mp (tlim_ker_abs_le (fun l => (hR.1 l).2)
      (fun l l' => (hR.2.1 l l').2) hR.2.2.2 l l')⟩

end Set

/-! ## Laws on this set -/

section Law

/-- Both arrays with the labels permuted. -/
def tlimPerm (s : Bool → Equiv.Perm ℕ) (R : TArr × TArr) : TArr × TArr :=
  (fun l l' => R.1 (tperm s l) (tperm s l'), fun l l' => R.2 (tperm s l) (tperm s l'))

theorem tlim_continuous_perm (s : Bool → Equiv.Perm ℕ) : Continuous (tlimPerm s) := by
  unfold tlimPerm
  fun_prop

theorem tlim_isTypedGramLaw {L : Measure (TArr × TArr)} (hL : IsProbabilityMeasure L)
    (h : ∀ᵐ R ∂L, R ∈ tlimSet) (he : ∀ s, L.map (tlimPerm s) = L) : IsTypedGramLaw L where
  prob := hL
  diag := h.mono fun _ hR => hR.1
  symm := h.mono fun _ hR => hR.2.1
  ker := h.mono fun _ hR => hR.2.2
  exch := he

theorem IsTypedGramLaw.tlim_ae {L : Measure (TArr × TArr)} (h : IsTypedGramLaw L) :
    ∀ᵐ R ∂L, R ∈ tlimSet := by
  filter_upwards [h.diag, h.symm, h.ker] with R h1 h2 h3 using ⟨h1, h2, h3⟩

theorem IsTypedGramLaw.tlim_compl {L : Measure (TArr × TArr)} (h : IsTypedGramLaw L) :
    L tlimSetᶜ = 0 := h.tlim_ae

theorem tlim_isTight {L : ℕ → Measure (TArr × TArr)} (h : ∀ k, IsTypedGramLaw (L k)) :
    IsTightMeasureSet (Set.range L) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ =>
    ⟨tlimSet, tlim_isCompact_set, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [(h k).tlim_compl]
  exact zero_le

/-- A weak limit of such laws gives full mass to the same closed set. -/
theorem tlim_ae_of_tendsto {L : ℕ → ProbabilityMeasure (TArr × TArr)}
    {L' : ProbabilityMeasure (TArr × TArr)}
    (h : ∀ k, IsTypedGramLaw (L k : Measure (TArr × TArr))) (hL : Tendsto L atTop (𝓝 L')) :
    ∀ᵐ R ∂(L' : Measure (TArr × TArr)), R ∈ tlimSet := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL tlim_isClosed_set
  have h2 (k : ℕ) : (L k : Measure (TArr × TArr)) tlimSet = 1 :=
    (prob_compl_eq_zero_iff tlim_isClosed_set.measurableSet).mp (h k).tlim_compl
  simp_rw [h2, limsup_const] at h1
  exact (prob_compl_eq_zero_iff tlim_isClosed_set.measurableSet).mpr (le_antisymm prob_le_one h1)

theorem tlim_t2Space : T2Space (ProbabilityMeasure (TArr × TArr)) :=
  ProbabilityMeasure.t2Space (TArr × TArr)

/-- The invariance under permutations of the labels passes to the limit. -/
theorem tlim_exch_of_tendsto {L : ℕ → ProbabilityMeasure (TArr × TArr)}
    {L' : ProbabilityMeasure (TArr × TArr)}
    (h : ∀ k, IsTypedGramLaw (L k : Measure (TArr × TArr))) (hL : Tendsto L atTop (𝓝 L'))
    (s : Bool → Equiv.Perm ℕ) :
    (L' : Measure (TArr × TArr)).map (tlimPerm s) = L' := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous L L' hL
    (tlim_continuous_perm s)
  have h2 (k : ℕ) : (L k).map (tlimPerm s) = L k := Subtype.ext ((h k).exch s)
  have := tlim_t2Space
  have h3 := tendsto_nhds_unique (h1.congr h2) hL
  exact congrArg (fun μ : ProbabilityMeasure (TArr × TArr) => (μ : Measure (TArr × TArr))) h3

/-- **Compactness of the laws of pairs of typed arrays.** -/
theorem tlim_exists_subseq {L : ℕ → Measure (TArr × TArr)} (h : ∀ k, IsTypedGramLaw (L k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L' : Measure (TArr × TArr), IsTypedGramLaw L' ∧
      ∀ F : (TArr × TArr) →ᵇ ℝ,
        Tendsto (fun l => ∫ R, F R ∂L (φ l)) atTop (𝓝 (∫ R, F R ∂L')) := by
  let M : ℕ → ProbabilityMeasure (TArr × TArr) := fun k => ⟨L k, (h k).prob⟩
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (TArr × TArr)) : Measure (TArr × TArr)) | μ ∈ Set.range M} := by
    refine (tlim_isTight h).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨L', -, φ, hφ, hL⟩ := hc.tendsto_subseq fun k => subset_closure (Set.mem_range_self k)
  have hg : ∀ k, IsTypedGramLaw ((M ∘ φ) k : Measure (TArr × TArr)) := fun k => h (φ k)
  refine ⟨φ, hφ, L', tlim_isTypedGramLaw L'.2 (tlim_ae_of_tendsto hg hL)
    (tlim_exch_of_tendsto hg hL), ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hL

end Law

end KacSpinGlass.Limit
