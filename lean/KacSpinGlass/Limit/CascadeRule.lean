-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# The cascade array: ultrametricity and the law of one new overlap
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

variable {K : ℝ} {ρ : Measure ℝ}

instance [IsProbabilityMeasure ρ] : IsProbabilityMeasure (cascadeInputLaw ρ) := by
  unfold cascadeInputLaw
  infer_instance

private theorem fold_max_insert_aux (s : Finset ℕ) (j : ℕ)
    (x : ℝ) (f : ℕ → ℝ) :
    (insert j s).fold max x f = max (f j) (s.fold max x f) := by
  exact Finset.fold_insert_idem

private theorem measurable_newLevel_aux {α : Type*} [MeasurableSpace α]
    (U : α → Arr) (ξ : α → ℝ)
    (hU : ∀ i j, Measurable fun a => U a i j)
    (hξ : Measurable ξ) (I : ℕ) :
    Measurable (fun a => newLevel (U a) I (ξ a)) := by
  classical
  unfold newLevel
  have hfold (s : Finset ℕ) :
      Measurable (fun a => s.fold max (ξ a) (fun j => U a j I)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.fold_empty] using hξ
    | @insert j s hj hs =>
        simpa only [fold_max_insert_aux] using (hU j I).max hs
  exact hfold (Finset.range I)

private theorem measurable_newRow_aux {α : Type*} [MeasurableSpace α]
    (U : α → Arr) (ξ : α → ℝ)
    (hU : ∀ i j, Measurable fun a => U a i j)
    (hξ : Measurable ξ) (I k : ℕ) :
    Measurable (fun a => newRow (U a) I (ξ a) k) := by
  classical
  by_cases h : k = I
  · simpa only [newRow, if_pos h] using
      measurable_newLevel_aux U ξ hU hξ I
  · simpa only [newRow, if_neg h] using
      (hU k I).min (measurable_newLevel_aux U ξ hU hξ I)

private theorem measurable_finite_choice {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β]
    (f : α → β) (hf : Measurable f)
    (g : β → α → ℝ) (hg : ∀ b, Measurable (g b)) :
    Measurable (fun a => g (f a) a) := by
  classical
  have hsum :
      Measurable (fun a => ∑ b : β, if f a = b then g b a else 0) := by
    refine Finset.measurable_sum _ fun b hb => ?_
    apply Measurable.ite <;>
      first
      | exact (measurableSet_singleton b).preimage hf
      | exact hg b
      | exact measurable_const
  simpa using hsum

private theorem measurable_cascadeStep_aux (K : ℝ) (n : ℕ) :
    ∀ i j, Measurable (fun w : CascadeInput => cascadeStep K w n i j) := by
  classical
  induction n with
  | zero =>
      intro i j
      exact measurable_const
  | succ n ih =>
      have hI : Measurable (fun w : CascadeInput => (w n).1) :=
        measurable_fst.comp (measurable_pi_apply n)
      have hξ : Measurable (fun w : CascadeInput => (w n).2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))
      have hr (k : ℕ) :
          Measurable (fun w : CascadeInput =>
            newRow (cascadeStep K w n) (w n).1 (w n).2.1 k) := by
        exact measurable_finite_choice
          (fun w : CascadeInput => (w n).1) hI
          (fun I w => newRow (cascadeStep K w n) (I : ℕ) (w n).2.1 k)
          (fun I =>
            measurable_newRow_aux
              (fun w : CascadeInput => cascadeStep K w n)
              (fun w : CascadeInput => (w n).2.1)
              ih hξ (I : ℕ) k)
      intro i j
      by_cases h₁ : i ≤ n ∧ j = n + 1
      · simpa only [cascadeStep, if_pos h₁] using hr i
      · by_cases h₂ : i = n + 1 ∧ j ≤ n
        · simpa only [cascadeStep, if_neg h₁, if_pos h₂] using hr j
        · simpa only [cascadeStep, if_neg h₁, if_neg h₂] using ih i j

theorem measurable_cascadeAbs : Measurable (cascadeAbs K) := by
  exact measurable_pi_lambda fun i =>
    measurable_pi_lambda fun j =>
      measurable_cascadeStep_aux K (max i j) i j

theorem measurable_cascadeArray : Measurable (cascadeArray K) := by
  classical
  have hs (i : ℕ) :
      Measurable (fun w : CascadeInput =>
        if (w i).2.2 then (1 : ℝ) else -1) := by
    have hi : Measurable (fun w : CascadeInput => (w i).2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
    apply Measurable.ite <;>
      first
      | exact (measurableSet_singleton true).preimage hi
      | exact measurable_const
  have habs (i j : ℕ) :
      Measurable (fun w : CascadeInput => cascadeAbs K w i j) := by
    exact measurable_cascadeStep_aux K (max i j) i j
  exact measurable_pi_lambda fun i =>
    measurable_pi_lambda fun j =>
      ((hs i).mul (hs j)).mul (habs i j)

private theorem cascadeStep_symm_aux (K : ℝ) (w : CascadeInput) (n i j : ℕ) :
    cascadeStep K w n i j = cascadeStep K w n j i := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      simp only [cascadeStep]
      split_ifs <;>
        first
        | rfl
        | exact ih
        | omega

private theorem cascadeStep_diag_aux (K : ℝ) (w : CascadeInput) (n i : ℕ) :
    cascadeStep K w n i i = K := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      have h₁ : ¬ (i ≤ n ∧ i = n + 1) := by omega
      have h₂ : ¬ (i = n + 1 ∧ i ≤ n) := by omega
      simpa only [cascadeStep, if_neg h₁, if_neg h₂] using ih

private theorem cascadeStep_stable_aux (K : ℝ) (w : CascadeInput) (n i j : ℕ)
    (hi : i ≤ n) (hj : j ≤ n) :
    cascadeStep K w (n + 1) i j = cascadeStep K w n i j := by
  have h₁ : ¬ (i ≤ n ∧ j = n + 1) := by omega
  have h₂ : ¬ (i = n + 1 ∧ j ≤ n) := by omega
  simp only [cascadeStep, if_neg h₁, if_neg h₂]

private theorem cascadeStep_restrict_aux (K : ℝ) (w : CascadeInput)
    (n m i j : ℕ) (hij : max i j ≤ n) (hnm : n ≤ m) :
    cascadeStep K w m i j = cascadeStep K w n i j := by
  revert hnm
  induction m with
  | zero =>
      intro hnm
      have hn : n = 0 := by omega
      subst n
      rfl
  | succ m ih =>
      intro hnm
      by_cases hnm' : n ≤ m
      · have hi : i ≤ m :=
          (le_max_left i j).trans (hij.trans hnm')
        have hj : j ≤ m :=
          (le_max_right i j).trans (hij.trans hnm')
        rw [cascadeStep_stable_aux K w m i j hi hj]
        exact ih hnm'
      · have hn : n = m + 1 := by omega
        subst n
        rfl

private theorem cascadeStep_congr_aux (K : ℝ) (w v : CascadeInput) (n : ℕ)
    (hwv : ∀ m, m < n →
      (w m).1 = (v m).1 ∧ (w m).2.1 = (v m).2.1) :
    cascadeStep K w n = cascadeStep K v n := by
  revert hwv
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hwv
      have hs : cascadeStep K w n = cascadeStep K v n :=
        ih (fun m hm => hwv m (by omega))
      have hn := hwv n (Nat.lt_succ_self n)
      funext i j
      simp only [cascadeStep, hs, hn.1, hn.2]

private theorem cascadeAbs_eq_step_aux (K : ℝ) (w : CascadeInput)
    (n i j : ℕ) (hn : max i j ≤ n) :
    cascadeAbs K w i j = cascadeStep K w n i j := by
  exact (cascadeStep_restrict_aux K w (max i j) n i j le_rfl hn).symm

private theorem cascadeAbs_block_congr_aux (K : ℝ) (w v : CascadeInput) (n : ℕ)
    (hwv : ∀ m, m + 1 < n →
      (w m).1 = (v m).1 ∧ (w m).2.1 = (v m).2.1) :
    block n (cascadeAbs K w) = block n (cascadeAbs K v) := by
  funext i j
  let m := max (i : ℕ) (j : ℕ)
  have hm : m < n := max_lt_iff.mpr ⟨i.isLt, j.isLt⟩
  change cascadeStep K w m i j = cascadeStep K v m i j
  have hs : cascadeStep K w m = cascadeStep K v m :=
    cascadeStep_congr_aux K w v m (fun l hl => hwv l (by omega))
  exact congrFun (congrFun hs i) j

private theorem newLevel_mem_aux (K : ℝ) (U : Arr) (I : ℕ) (ξ : ℝ)
    (hξ : ξ ∈ Icc 0 K)
    (hU : ∀ j, j < I → U j I ∈ Icc 0 K) :
    newLevel U I ξ ∈ Icc 0 K := by
  classical
  unfold newLevel
  have hfold (s : Finset ℕ) :
      (∀ j ∈ s, U j I ∈ Icc 0 K) →
        s.fold max ξ (fun j => U j I) ∈ Icc 0 K := by
    induction s using Finset.induction_on with
    | empty =>
        intro hs
        simpa only [Finset.fold_empty] using hξ
    | @insert j s hj ih =>
        intro hs
        have hj' : U j I ∈ Icc 0 K :=
          hs j (Finset.mem_insert_self j s)
        have hs' : s.fold max ξ (fun j => U j I) ∈ Icc 0 K :=
          ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
        rw [fold_max_insert_aux]
        exact ⟨hj'.1.trans (le_max_left _ _), max_le hj'.2 hs'.2⟩
  exact hfold (Finset.range I) (fun j hj => hU j (Finset.mem_range.mp hj))

private theorem newLevel_le_iff_aux (U : Arr) (I : ℕ) (ξ t : ℝ) :
    newLevel U I ξ ≤ t ↔ ξ ≤ t ∧ ∀ j, j < I → U j I ≤ t := by
  classical
  unfold newLevel
  have hfold (s : Finset ℕ) :
      s.fold max ξ (fun j => U j I) ≤ t ↔
        ξ ≤ t ∧ ∀ j ∈ s, U j I ≤ t := by
    induction s using Finset.induction_on with
    | empty =>
        simp [Finset.fold_empty]
    | @insert j s hj ih =>
        rw [fold_max_insert_aux, max_le_iff, ih]
        constructor
        · rintro ⟨hj', hξ, hs⟩
          refine ⟨hξ, ?_⟩
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hj'
          · exact hs k hk
        · rintro ⟨hξ, hs⟩
          exact ⟨hs j (Finset.mem_insert_self j s), hξ,
            fun k hk => hs k (Finset.mem_insert_of_mem hk)⟩
  simpa only [Finset.mem_range] using hfold (Finset.range I)

private theorem newLevel_gt_iff_aux (U : Arr) (I : ℕ) (ξ t : ℝ) :
    t < newLevel U I ξ ↔ t < ξ ∨ ∃ j, j < I ∧ t < U j I := by
  classical
  constructor
  · intro ht
    by_cases hξ : t < ξ
    · exact Or.inl hξ
    · right
      by_contra h
      have hle : newLevel U I ξ ≤ t :=
        (newLevel_le_iff_aux U I ξ t).2
          ⟨le_of_not_gt hξ, fun j hj =>
            le_of_not_gt (fun htj => h ⟨j, hj, htj⟩)⟩
      exact (not_le_of_gt ht) hle
  · intro h
    apply lt_of_not_ge
    intro hle
    have hb := (newLevel_le_iff_aux U I ξ t).1 hle
    rcases h with hξ | ⟨j, hj, htj⟩
    · exact (not_le_of_gt hξ) hb.1
    · exact (not_le_of_gt htj) (hb.2 j hj)

private theorem newRow_mem_aux (K : ℝ) (U : Arr) (I : ℕ) (ξ : ℝ)
    (hξ : ξ ∈ Icc 0 K)
    (hU : ∀ i j, U i j ∈ Icc 0 K) (k : ℕ) :
    newRow U I ξ k ∈ Icc 0 K := by
  have hl : newLevel U I ξ ∈ Icc 0 K :=
    newLevel_mem_aux K U I ξ hξ (fun j _ => hU j I)
  unfold newRow
  split_ifs
  · exact hl
  · exact ⟨le_min (hU k I).1 hl.1, (min_le_right _ _).trans hl.2⟩

private theorem cascadeStep_mem_aux (K : ℝ) (w : CascadeInput)
    (hw : ∀ n, (w n).2.1 ∈ Icc 0 K) (n : ℕ) :
    ∀ i j, cascadeStep K w n i j ∈ Icc 0 K := by
  induction n with
  | zero =>
      intro i j
      exact ⟨(hw 0).1.trans (hw 0).2, le_rfl⟩
  | succ n ih =>
      have hr (k : ℕ) :
          newRow (cascadeStep K w n) (w n).1 (w n).2.1 k ∈ Icc 0 K :=
        newRow_mem_aux K (cascadeStep K w n) (w n).1 (w n).2.1 (hw n) ih k
      intro i j
      simp only [cascadeStep]
      split_ifs
      · exact hr i
      · exact hr j
      · exact ih i j

private theorem newRow_eq_min_aux (K : ℝ) (U : Arr) (I : ℕ) (ξ : ℝ) (k : ℕ)
    (hdiag : U I I = K) (hl : newLevel U I ξ ≤ K) :
    newRow U I ξ k = min (U k I) (newLevel U I ξ) := by
  by_cases hk : k = I
  · subst k
    simp [newRow, hdiag, min_eq_right hl]
  · simp only [newRow, if_neg hk]

private theorem newRow_gt_iff_aux (K : ℝ) (U : Arr) (I : ℕ) (ξ t : ℝ) (k : ℕ)
    (hdiag : U I I = K) (hl : newLevel U I ξ ≤ K) :
    t < newRow U I ξ k ↔
      t < U k I ∧ (t < ξ ∨ ∃ j, j < I ∧ t < U j I) := by
  rw [newRow_eq_min_aux K U I ξ k hdiag hl, lt_min_iff,
    newLevel_gt_iff_aux]

private theorem newRow_ultra_aux (K : ℝ) (U : Arr) (n I : ℕ) (ξ : ℝ)
    (hI : I ≤ n)
    (hsymm : ∀ a b, U a b = U b a)
    (hdiag : U I I = K)
    (hl : newLevel U I ξ ≤ K)
    (hu : ∀ a b c, a ≤ n → b ≤ n → c ≤ n →
      min (U a b) (U a c) ≤ U b c) :
    ∀ j k, j ≤ n → k ≤ n →
      min (newRow U I ξ j) (newRow U I ξ k) ≤ U j k ∧
        min (newRow U I ξ j) (U j k) ≤ newRow U I ξ k := by
  intro j k hj hk
  simp only [newRow_eq_min_aux K U I ξ j hdiag hl,
    newRow_eq_min_aux K U I ξ k hdiag hl]
  constructor
  · calc
      min (min (U j I) (newLevel U I ξ))
          (min (U k I) (newLevel U I ξ))
          ≤ min (U j I) (U k I) :=
        min_le_min (min_le_left _ _) (min_le_left _ _)
      _ ≤ U j k := by
        simpa only [hsymm I j, hsymm I k] using hu I j k hI hj hk
  · apply le_min
    · calc
        min (min (U j I) (newLevel U I ξ)) (U j k)
            ≤ min (U j I) (U j k) :=
          min_le_min (min_le_left _ _) le_rfl
        _ ≤ U k I := by
          simpa only [min_comm] using hu j k I hj hk hI
    · exact (min_le_left _ _).trans (min_le_right _ _)

private theorem cascadeStep_ultra_aux (K : ℝ) (w : CascadeInput)
    (hw : ∀ n, (w n).2.1 ∈ Icc 0 K) (n : ℕ) :
    ∀ i j k, i ≤ n → j ≤ n → k ≤ n →
      min (cascadeStep K w n i j) (cascadeStep K w n i k)
        ≤ cascadeStep K w n j k := by
  induction n with
  | zero =>
      intro i j k hi hj hk
      simp only [cascadeStep, min_self, le_refl]
  | succ n ih =>
      let U : Arr := cascadeStep K w n
      let r : ℕ → ℝ := newRow U (w n).1 (w n).2.1
      have hI : ((w n).1 : ℕ) ≤ n :=
        Nat.le_of_lt_succ (w n).1.isLt
      have hbound : ∀ a b, U a b ∈ Icc 0 K :=
        cascadeStep_mem_aux K w hw n
      have hl : newLevel U (w n).1 (w n).2.1 ≤ K :=
        (newLevel_mem_aux K U (w n).1 (w n).2.1 (hw n)
          (fun j _ => hbound j (w n).1)).2
      have hr_bound (a : ℕ) : r a ≤ K :=
        (newRow_mem_aux K U (w n).1 (w n).2.1 (hw n) hbound a).2
      have hrow :=
        newRow_ultra_aux K U n (w n).1 (w n).2.1 hI
          (fun a b => cascadeStep_symm_aux K w n a b)
          (cascadeStep_diag_aux K w n (w n).1) hl ih
      have hold (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
          cascadeStep K w (n + 1) a b = U a b :=
        cascadeStep_stable_aux K w n a b ha hb
      have hnew (a : ℕ) (ha : a ≤ n) :
          cascadeStep K w (n + 1) a (n + 1) = r a := by
        simp [cascadeStep, ha, r, U]
      have hnew' (a : ℕ) (ha : a ≤ n) :
          cascadeStep K w (n + 1) (n + 1) a = r a :=
        (cascadeStep_symm_aux K w (n + 1) (n + 1) a).trans (hnew a ha)
      have hdiag : cascadeStep K w (n + 1) (n + 1) (n + 1) = K :=
        cascadeStep_diag_aux K w (n + 1) (n + 1)
      intro i j k hi hj hk
      by_cases ei : i = n + 1
      · subst i
        by_cases ej : j = n + 1
        · subst j
          by_cases ek : k = n + 1
          · subst k
            simp only [hdiag, min_self, le_refl]
          · have hk' : k ≤ n := by omega
            simpa only [hdiag, hnew' k hk'] using
              (min_le_right K (r k))
        · have hj' : j ≤ n := by omega
          by_cases ek : k = n + 1
          · subst k
            simpa only [hdiag, hnew' j hj', hnew j hj'] using
              (min_le_left (r j) K)
          · have hk' : k ≤ n := by omega
            simpa only [hnew' j hj', hnew' k hk', hold j k hj' hk'] using
              (hrow j k hj' hk').1
      · have hi' : i ≤ n := by omega
        by_cases ej : j = n + 1
        · subst j
          by_cases ek : k = n + 1
          · subst k
            simpa only [hnew i hi', hdiag, min_self] using hr_bound i
          · have hk' : k ≤ n := by omega
            simpa only [hnew i hi', hold i k hi' hk', hnew' k hk'] using
              (hrow i k hi' hk').2
        · have hj' : j ≤ n := by omega
          by_cases ek : k = n + 1
          · subst k
            simpa only [hold i j hi' hj', hnew i hi', hnew j hj', min_comm] using
              (hrow i j hi' hj').2
          · have hk' : k ≤ n := by omega
            simpa only [hold i j hi' hj', hold i k hi' hk', hold j k hj' hk'] using
              ih i j k hi' hj' hk'

private theorem threshold_indicator_congr_aux (t x y : ℝ)
    (h : t < x ↔ t < y) :
    (Ioi t).indicator (1 : ℝ → ℝ) x =
      (Ioi t).indicator (1 : ℝ → ℝ) y := by
  simp only [Set.indicator, Set.mem_Ioi, h] <;> split_ifs <;> rfl

/-- The deterministic count, before averaging the fresh level. -/
private theorem newRow_threshold_sum_aux (K : ℝ) (U : Arr) (m i : ℕ)
    (hi : i ≤ m)
    (hsymm : ∀ a b, U a b = U b a)
    (hdiag : ∀ a, U a a = K)
    (hmem : ∀ a b, U a b ∈ Icc 0 K)
    (hu : ∀ a b c, a ≤ m → b ≤ m → c ≤ m →
      min (U a b) (U a c) ≤ U b c)
    (ξ t : ℝ) (hξ : ξ ∈ Icc 0 K) :
    (∑ I ∈ Finset.range (m + 1),
      (Ioi t).indicator (1 : ℝ → ℝ) (newRow U I ξ i)) =
      (Ioi t).indicator (1 : ℝ → ℝ) ξ +
        ∑ j ∈ (Finset.range (m + 1)).erase i,
          (Ioi t).indicator (1 : ℝ → ℝ) (U i j) := by
  classical
  by_cases ht : t < K
  · have hex : ∃ j : ℕ, j ≤ m ∧ t < U i j := by
      refine ⟨i, hi, ?_⟩
      simpa only [hdiag i] using ht
    let j0 : ℕ := Nat.find hex
    have hj0 : j0 ≤ m ∧ t < U i j0 := Nat.find_spec hex
    have hleast (j : ℕ) (hj : j ≤ m) (htj : t < U i j) :
        j0 ≤ j :=
      Nat.find_min' hex ⟨hj, htj⟩
    have hl (I : ℕ) : newLevel U I ξ ≤ K :=
      (newLevel_mem_aux K U I ξ hξ (fun j _ => hmem j I)).2
    have hrow0 : t < newRow U j0 ξ i ↔ t < ξ := by
      rw [newRow_gt_iff_aux K U j0 ξ t i (hdiag j0) (hl j0)]
      constructor
      · rintro ⟨_, hx | ⟨j, hj, htj⟩⟩
        · exact hx
        · have hjm : j ≤ m := by omega
          have htij : t < U i j := by
            apply lt_of_lt_of_le _ (hu j0 i j hj0.1 hi hjm)
            apply lt_min
            · simpa only [hsymm j0 i] using hj0.2
            · simpa only [hsymm j0 j] using htj
          have hmin := hleast j hjm htij
          omega
      · intro hx
        exact ⟨hj0.2, Or.inl hx⟩
    have hrow_other (I : ℕ) (hI : I ≤ m) (hne : I ≠ j0) :
        t < newRow U I ξ i ↔ t < U i I := by
      rw [newRow_gt_iff_aux K U I ξ t i (hdiag I) (hl I)]
      constructor
      · exact And.left
      · intro htI
        have hj0I : j0 < I := by
          have hmin := hleast I hI htI
          omega
        refine ⟨htI, Or.inr ⟨j0, hj0I, ?_⟩⟩
        exact lt_of_lt_of_le (lt_min hj0.2 htI) (hu i j0 I hi hj0.1 hI)
    let S : Finset ℕ := Finset.range (m + 1)
    let f : ℕ → ℝ := fun j => (Ioi t).indicator 1 (U i j)
    let r : ℕ → ℝ := fun I => (Ioi t).indicator 1 (newRow U I ξ i)
    let q : ℝ := (Ioi t).indicator 1 ξ
    have hiS : i ∈ S := Finset.mem_range.mpr (by omega)
    have hj0S : j0 ∈ S := Finset.mem_range.mpr (by omega)
    have hfi : f i = 1 := by
      simp [f, Set.indicator, hdiag i, ht]
    have hf0 : f j0 = 1 := by
      simp [f, Set.indicator, hj0.2]
    have hr0 : r j0 = q :=
      threshold_indicator_congr_aux t (newRow U j0 ξ i) ξ hrow0
    have hsum :
        (∑ I ∈ S.erase j0, r I) = ∑ I ∈ S.erase j0, f I := by
      apply Finset.sum_congr rfl
      intro I hI
      obtain ⟨hne, hIS⟩ := Finset.mem_erase.mp hI
      have hIm : I ≤ m := by
        have hlt : I < m + 1 := Finset.mem_range.mp hIS
        omega
      exact threshold_indicator_congr_aux t (newRow U I ξ i) (U i I)
        (hrow_other I hIm hne)
    have hsplit (g : ℕ → ℝ) (a : ℕ) (ha : a ∈ S) :
        (∑ x ∈ S, g x) = g a + ∑ x ∈ S.erase a, g x := by
      calc
        (∑ x ∈ S, g x) = ∑ x ∈ insert a (S.erase a), g x := by
          rw [Finset.insert_erase ha]
        _ = g a + ∑ x ∈ S.erase a, g x := by
          rw [Finset.sum_insert (by simp)]
    have hsplit0 := hsplit f j0 hj0S
    have hspliti := hsplit f i hiS
    have hsplitr := hsplit r j0 hj0S
    rw [hf0] at hsplit0
    rw [hfi] at hspliti
    rw [hr0, hsum] at hsplitr
    change (∑ I ∈ S, r I) = q + ∑ j ∈ S.erase i, f j
    linarith
  · have hKt : K ≤ t := le_of_not_gt ht
    have hz (x : ℝ) (hx : x ≤ K) :
        (Ioi t).indicator (1 : ℝ → ℝ) x = 0 := by
      simp [Set.indicator, not_lt.mpr (hx.trans hKt)]
    have hr (I : ℕ) :
        (Ioi t).indicator (1 : ℝ → ℝ) (newRow U I ξ i) = 0 :=
      hz _ (newRow_mem_aux K U I ξ hξ hmem i).2
    have hf (j : ℕ) :
        (Ioi t).indicator (1 : ℝ → ℝ) (U i j) = 0 :=
      hz _ (hmem i j).2
    have hx : (Ioi t).indicator (1 : ℝ → ℝ) ξ = 0 := hz ξ hξ.2
    simp only [hr, hf, hx, Finset.sum_const_zero, zero_add]

theorem cascadeAbs_symm (w : CascadeInput) (i j : ℕ) : cascadeAbs K w i j = cascadeAbs K w j i := by
  change cascadeStep K w (max i j) i j = cascadeStep K w (max j i) j i
  rw [max_comm j i]
  exact cascadeStep_symm_aux K w (max i j) i j

theorem cascadeAbs_diag (w : CascadeInput) (i : ℕ) : cascadeAbs K w i i = K := by
  simpa only [cascadeAbs, max_self] using cascadeStep_diag_aux K w i i

private theorem cascadeInput_levels_aux [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    ∀ᵐ w ∂cascadeInputLaw ρ, ∀ n, (w n).2.1 ∈ Icc 0 K := by
  refine ae_all_iff.2 fun n => ?_
  have hpair :
      ∀ᵐ p ∂ρ.prod (uniformOn (univ : Set Bool)), p.1 ∈ Icc 0 K :=
    measurePreserving_fst.quasiMeasurePreserving.ae hρ
  have hstep :
      ∀ᵐ p ∂(uniformOn (univ : Set (Fin (n + 1)))).prod
        (ρ.prod (uniformOn (univ : Set Bool))), p.2.1 ∈ Icc 0 K :=
    measurePreserving_snd.quasiMeasurePreserving.ae hpair
  exact (measurePreserving_eval_infinitePi
    (fun m : ℕ =>
      (uniformOn (univ : Set (Fin (m + 1)))).prod
        (ρ.prod (uniformOn (univ : Set Bool)))) n).quasiMeasurePreserving.ae hstep

theorem cascadeAbs_mem [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    ∀ᵐ w ∂cascadeInputLaw ρ, ∀ i j, cascadeAbs K w i j ∈ Icc 0 K := by
  filter_upwards [cascadeInput_levels_aux hρ] with w hw
  intro i j
  exact cascadeStep_mem_aux K w hw (max i j) i j

theorem cascadeAbs_ultra [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    ∀ᵐ w ∂cascadeInputLaw ρ, ∀ i j k,
      min (cascadeAbs K w i j) (cascadeAbs K w i k) ≤ cascadeAbs K w j k := by
  filter_upwards [cascadeInput_levels_aux hρ] with w hw
  intro i j k
  let n := max i (max j k)
  have hi : i ≤ n := le_max_left i (max j k)
  have hj : j ≤ n :=
    (le_max_left j k).trans (le_max_right i (max j k))
  have hk : k ≤ n :=
    (le_max_right j k).trans (le_max_right i (max j k))
  simpa only [cascadeAbs_eq_step_aux K w n i j (max_le hi hj),
    cascadeAbs_eq_step_aux K w n i k (max_le hi hk),
    cascadeAbs_eq_step_aux K w n j k (max_le hj hk)] using
      cascadeStep_ultra_aux K w hw n i j k hi hj hk

/-- Fresh-coordinate averaging, with all dependence on the cascade removed.
The parameter function is unchanged when input `m` is replaced arbitrarily. -/
private theorem cascadeInput_fresh_average_aux [IsProbabilityMeasure ρ]
    (m : ℕ) (f : CascadeInput → ℕ → ℝ → ℝ)
    (hf : ∀ I, Measurable (fun p : CascadeInput × ℝ => f p.1 I p.2))
    (hb : ∃ B, ∀ w I ξ, |f w I ξ| ≤ B)
    (hignore : ∀ (w : CascadeInput) (x : Fin (m + 1) × ℝ × Bool)
      (I : ℕ) (ξ : ℝ),
      f (Function.update w m x) I ξ = f w I ξ) :
    ((m + 1 : ℕ) : ℝ) *
        ∫ w, f w ((w m).1 : ℕ) (w m).2.1 ∂cascadeInputLaw ρ
      = ∫ w, (∫ ξ, ∑ I ∈ Finset.range (m + 1), f w I ξ ∂ρ)
          ∂cascadeInputLaw ρ := by
  classical
  obtain ⟨B, hB⟩ := hb
  let ν : (n : ℕ) → Measure (Fin (n + 1) × ℝ × Bool) := fun n =>
    (uniformOn (univ : Set (Fin (n + 1)))).prod (ρ.prod (uniformOn (univ : Set Bool)))
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n => inferInstance
  have hlaw : cascadeInputLaw ρ = Measure.infinitePi ν := rfl
  have hup : Measurable fun p : CascadeInput × (Fin (m + 1) × ℝ × Bool) =>
      Function.update p.1 m p.2 := by
    refine Measurable.of_eval fun n => ?_
    by_cases hn : n = m
    · subst hn
      simpa using measurable_snd
    · have h0 : (fun p : CascadeInput × (Fin (m + 1) × ℝ × Bool) => Function.update p.1 m p.2 n)
          = fun p => p.1 n := funext fun p => Function.update_of_ne hn _ _
      rw [h0]
      exact (measurable_pi_apply n).comp measurable_fst
  have hmap : ((cascadeInputLaw ρ).prod (ν m)).map (fun p => Function.update p.1 m p.2)
      = cascadeInputLaw ρ := by
    rw [hlaw]
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hup (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : (fun p : CascadeInput × (Fin (m + 1) × ℝ × Bool) => Function.update p.1 m p.2)
        ⁻¹' (s : Set ℕ).pi t
        = ((s.erase m : Finset ℕ) : Set ℕ).pi t ×ˢ (if m ∈ s then t m else univ) := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using h i hi.2, ?_⟩
        split_ifs with hms
        · simpa using h m hms
        · trivial
      · rintro ⟨h1, h2⟩ i hi
        by_cases him : i = m
        · subst him
          simpa [hi] using h2
        · simpa [Function.update_of_ne him] using h1 i ⟨him, hi⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
    by_cases hms : m ∈ s
    · rw [ite_eq_left hms, mul_comm]
      exact Finset.mul_prod_erase s (fun i => ν i (t i)) hms
    · rw [ite_eq_right hms, measure_univ, mul_one, Finset.erase_eq_of_notMem hms]
  -- the function of the input `m` with the other inputs fixed
  have hfm : Measurable fun q : CascadeInput × (Fin (m + 1) × ℝ × Bool) =>
      f q.1 (q.2.1 : ℕ) q.2.2.1 := by
    have h1 : Measurable fun q : Fin (m + 1) × (CascadeInput × ℝ) => f q.2.1 (q.1 : ℕ) q.2.2 :=
      measurable_from_prod_countable_right fun I => hf I
    exact h1.comp (((measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hgm : Measurable fun w : CascadeInput => f w ((w m).1 : ℕ) (w m).2.1 :=
    hfm.comp (measurable_id.prodMk (measurable_pi_apply m))
  have hprob : IsProbabilityMeasure (cascadeInputLaw ρ) := by rw [hlaw]; infer_instance
  have h1 : ∫ w, f w ((w m).1 : ℕ) (w m).2.1 ∂cascadeInputLaw ρ
      = ∫ w, ∫ x, f w (x.1 : ℕ) x.2.1 ∂ν m ∂cascadeInputLaw ρ := by
    conv_lhs => rw [← hmap]
    rw [integral_map hup.aemeasurable hgm.aestronglyMeasurable]
    simp only [Function.update_self, hignore]
    exact integral_prod _ (Integrable.of_bound hfm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q => hB _ _ _))
  have h2 : ∀ w, ((m + 1 : ℕ) : ℝ) * ∫ x, f w (x.1 : ℕ) x.2.1 ∂ν m
      = ∫ ξ, ∑ I ∈ Finset.range (m + 1), f w I ξ ∂ρ := by
    intro w
    have hfI : ∀ I, Measurable (f w I) := fun I => (hf I).comp measurable_prodMk_left
    have hi : ∀ I, Integrable (f w I) ρ := fun I =>
      Integrable.of_bound (hfI I).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun ξ => hB _ _ _)
    have h3 : ∫ x, f w (x.1 : ℕ) x.2.1 ∂ν m
        = ∫ I, ∫ y : ℝ × Bool, f w (I : ℕ) y.1 ∂(ρ.prod (uniformOn (univ : Set Bool)))
            ∂uniformOn (univ : Set (Fin (m + 1))) :=
      integral_prod _ (Integrable.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun q => hB _ _ _))
    have h4 : ∀ I : Fin (m + 1), ∫ y : ℝ × Bool, f w (I : ℕ) y.1
        ∂(ρ.prod (uniformOn (univ : Set Bool))) = ∫ ξ, f w I ξ ∂ρ := by
      intro I
      rw [integral_fun_fst (μ := ρ) (ν := uniformOn (univ : Set Bool)) (f w I), probReal_univ,
        one_smul]
    have h5 : ∀ I : Fin (m + 1), (uniformOn (univ : Set (Fin (m + 1)))).real {I}
        = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      intro I
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [h3]
    simp only [h4]
    rw [integral_fintype (Integrable.of_finite), integral_finsetSum _ fun I _ => hi I,
      Finset.sum_range]
    simp only [h5, smul_eq_mul, ← Finset.mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h1, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall h2)

/-- Average the input at step `m`, keeping the old block and old array fixed.
This is the independence/Fubini part of the row rule. -/
private theorem cascadeAbs_row_average_aux [IsProbabilityMeasure ρ]
    (m i : ℕ) (hi : i ≤ m)
    (Φ : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ)
    (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B) (t : ℝ) :
    ((m + 1 : ℕ) : ℝ) *
        ∫ w, Φ (block (m + 1) (cascadeAbs K w)) *
          (Ioi t).indicator 1 (cascadeAbs K w i (m + 1)) ∂cascadeInputLaw ρ
      = ∫ w, Φ (block (m + 1) (cascadeAbs K w)) *
          (∫ ξ, ∑ I ∈ Finset.range (m + 1),
            (Ioi t).indicator 1 (newRow (cascadeStep K w m) I ξ i) ∂ρ)
          ∂cascadeInputLaw ρ := by
  classical
  let f : CascadeInput → ℕ → ℝ → ℝ := fun w I ξ =>
    Φ (block (m + 1) (cascadeAbs K w)) *
      (Ioi t).indicator 1 (newRow (cascadeStep K w m) I ξ i)
  have hblock :
      Measurable (fun w : CascadeInput => block (m + 1) (cascadeAbs K w)) := by
    refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
    exact measurable_cascadeStep_aux K (max (a : ℕ) (b : ℕ)) a b
  have hindicator : Measurable ((Ioi t).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  have hf (I : ℕ) :
      Measurable (fun p : CascadeInput × ℝ => f p.1 I p.2) := by
    have hr :
        Measurable (fun p : CascadeInput × ℝ =>
          newRow (cascadeStep K p.1 m) I p.2 i) :=
      measurable_newRow_aux
        (fun p : CascadeInput × ℝ => cascadeStep K p.1 m)
        (fun p : CascadeInput × ℝ => p.2)
        (fun a b => (measurable_cascadeStep_aux K m a b).comp measurable_fst)
        measurable_snd I i
    exact ((hΦ.comp hblock).comp measurable_fst).mul (hindicator.comp hr)
  have hbound : ∃ B, ∀ w I ξ, |f w I ξ| ≤ B := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨max B 0, ?_⟩
    intro w I ξ
    by_cases h : t < newRow (cascadeStep K w m) I ξ i
    · simpa [f, Set.indicator, h] using
        (hB (block (m + 1) (cascadeAbs K w))).trans (le_max_left B 0)
    · simpa [f, Set.indicator, h] using (le_max_right B (0 : ℝ))
  have hignore :
      ∀ (w : CascadeInput) (x : Fin (m + 1) × ℝ × Bool)
        (I : ℕ) (ξ : ℝ),
        f (Function.update w m x) I ξ = f w I ξ := by
    intro w x I ξ
    have hs :
        cascadeStep K (Function.update w m x) m = cascadeStep K w m := by
      refine cascadeStep_congr_aux K (Function.update w m x) w m ?_
      intro l hl
      have hne : l ≠ m := ne_of_lt hl
      simp [Function.update, hne, hne.symm]
    have hblock' :
        block (m + 1) (cascadeAbs K (Function.update w m x)) =
          block (m + 1) (cascadeAbs K w) := by
      refine cascadeAbs_block_congr_aux K (Function.update w m x) w (m + 1) ?_
      intro l hl
      have hne : l ≠ m := by omega
      simp [Function.update, hne, hne.symm]
    dsimp only [f]
    rw [hblock', hs]
  have hrow (w : CascadeInput) :
      cascadeAbs K w i (m + 1) =
        newRow (cascadeStep K w m) (w m).1 (w m).2.1 i := by
    have him : i ≤ m + 1 := by omega
    simp [cascadeAbs, max_eq_right him, cascadeStep, hi]
  calc
    _ = ((m + 1 : ℕ) : ℝ) *
          ∫ w, f w ((w m).1 : ℕ) (w m).2.1 ∂cascadeInputLaw ρ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [f]
      rw [hrow w]
    _ = ∫ w, (∫ ξ, ∑ I ∈ Finset.range (m + 1), f w I ξ ∂ρ)
          ∂cascadeInputLaw ρ :=
      cascadeInput_fresh_average_aux (ρ := ρ) m f hf hbound hignore
    _ = ∫ w, Φ (block (m + 1) (cascadeAbs K w)) *
          (∫ ξ, ∑ I ∈ Finset.range (m + 1),
            (Ioi t).indicator 1 (newRow (cascadeStep K w m) I ξ i) ∂ρ)
          ∂cascadeInputLaw ρ := by
      apply integral_congr_ae
      filter_upwards [] with w
      simp only [f, ← Finset.mul_sum, integral_const_mul]

/-- Given the labels `< n`, the overlap of the label `n` with an old label `i` has the law
`(ρ + ∑_{j ≠ i} δ_{U i j}) / n`. -/
theorem cascadeAbs_row [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (n : ℕ) (hn : 1 ≤ n)
    (i : ℕ) (hi : i < n) (Φ : (Fin n → Fin n → ℝ) → ℝ) (hΦ : Measurable Φ)
    (hb : ∃ B, ∀ x, |Φ x| ≤ B) (t : ℝ) :
    n * ∫ w, Φ (block n (cascadeAbs K w)) * (Ioi t).indicator 1 (cascadeAbs K w i n)
        ∂cascadeInputLaw ρ
      = ∫ w, Φ (block n (cascadeAbs K w)) * (ρ.real (Ioi t)
          + ∑ j ∈ (Finset.range n).erase i, (Ioi t).indicator 1 (cascadeAbs K w i j))
          ∂cascadeInputLaw ρ := by
  classical
  cases n with
  | zero =>
      omega
  | succ m =>
      have hi' : i ≤ m := by omega
      rw [cascadeAbs_row_average_aux m i hi' Φ hΦ hb t]
      apply integral_congr_ae
      filter_upwards [cascadeInput_levels_aux hρ] with w hw
      apply congrArg
        (fun x : ℝ => Φ (block (m + 1) (cascadeAbs K w)) * x)
      let C : ℝ :=
        ∑ j ∈ (Finset.range (m + 1)).erase i,
          (Ioi t).indicator 1 (cascadeStep K w m i j)
      have hind : Integrable ((Ioi t).indicator (1 : ℝ → ℝ)) ρ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
      have hval :
          (∫ ξ, (Ioi t).indicator (1 : ℝ → ℝ) ξ ∂ρ) = ρ.real (Ioi t) := by
        rw [integral_indicator measurableSet_Ioi]
        simp [measureReal_def]
      calc
        (∫ ξ, ∑ I ∈ Finset.range (m + 1),
            (Ioi t).indicator 1 (newRow (cascadeStep K w m) I ξ i) ∂ρ)
            = ∫ ξ, (Ioi t).indicator 1 ξ + C ∂ρ := by
                apply integral_congr_ae
                filter_upwards [hρ] with ξ hξ
                exact newRow_threshold_sum_aux K (cascadeStep K w m) m i hi'
                  (fun a b => cascadeStep_symm_aux K w m a b)
                  (fun a => cascadeStep_diag_aux K w m a)
                  (cascadeStep_mem_aux K w hw m)
                  (cascadeStep_ultra_aux K w hw m) ξ t hξ
        _ = ρ.real (Ioi t) + C := by
          rw [integral_add hind (integrable_const C), hval]
          simp
        _ = ρ.real (Ioi t) +
            ∑ j ∈ (Finset.range (m + 1)).erase i,
              (Ioi t).indicator 1 (cascadeAbs K w i j) := by
          congr 1
          dsimp only [C]
          apply Finset.sum_congr rfl
          intro j hj
          have hjrange : j ∈ Finset.range (m + 1) :=
            (Finset.mem_erase.mp hj).2
          have hjm : j ≤ m := by
            have hjlt := Finset.mem_range.mp hjrange
            omega
          rw [cascadeAbs_eq_step_aux K w m i j (max_le hi' hjm)]

/-- The signs are consistent. -/
theorem cascadeArray_sign [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    ∀ᵐ w ∂cascadeInputLaw ρ, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      cascadeArray K w i j ≠ 0 → cascadeArray K w i k ≠ 0 →
      cascadeArray K w j k ≠ 0 ∧ SignType.sign (cascadeArray K w j k)
        = SignType.sign (cascadeArray K w i j) * SignType.sign (cascadeArray K w i k) := by
  filter_upwards [cascadeAbs_mem hρ, cascadeAbs_ultra hρ] with w hmem hultra
  intro i j k hij hik hjk hTij hTik
  have huij : cascadeAbs K w i j ≠ 0 := by
    intro hz
    apply hTij
    simp only [cascadeArray, hz, mul_zero]
  have huik : cascadeAbs K w i k ≠ 0 := by
    intro hz
    apply hTik
    simp only [cascadeArray, hz, mul_zero]
  have hpij : 0 < cascadeAbs K w i j := by
    by_contra h
    exact huij (le_antisymm (le_of_not_gt h) (hmem i j).1)
  have hpik : 0 < cascadeAbs K w i k := by
    by_contra h
    exact huik (le_antisymm (le_of_not_gt h) (hmem i k).1)
  have hmin : 0 < min (cascadeAbs K w i j) (cascadeAbs K w i k) := by
    positivity
  have hpjk : 0 < cascadeAbs K w j k :=
    lt_of_lt_of_le hmin (hultra i j k)
  have psij : SignType.sign (cascadeAbs K w i j) = 1 :=
    sign_pos hpij
  have psik : SignType.sign (cascadeAbs K w i k) = 1 :=
    sign_pos hpik
  have psjk : SignType.sign (cascadeAbs K w j k) = 1 :=
    sign_pos hpjk
  have nsij : SignType.sign (-cascadeAbs K w i j) = -1 :=
    sign_neg (neg_lt_zero.mpr hpij)
  have nsik : SignType.sign (-cascadeAbs K w i k) = -1 :=
    sign_neg (neg_lt_zero.mpr hpik)
  have nsjk : SignType.sign (-cascadeAbs K w j k) = -1 :=
    sign_neg (neg_lt_zero.mpr hpjk)
  cases hsi : (w i).2.2 <;>
    cases hsj : (w j).2.2 <;>
      cases hsk : (w k).2.2 <;>
        simp [cascadeArray, hsi, hsj, hsk, ne_of_gt hpjk,
          psij, psik, psjk, nsij, nsik, nsjk]

private def cascadeFlipInput_aux (s : ℕ → Bool) (w : CascadeInput) : CascadeInput :=
  fun n => ((w n).1, (w n).2.1,
    if s n then (w n).2.2 else if (w n).2.2 then false else true)

private theorem measurable_cascadeFlipInput_aux (s : ℕ → Bool) :
    Measurable (cascadeFlipInput_aux s) := by
  refine measurable_pi_lambda fun n => ?_
  have hI : Measurable (fun w : CascadeInput => (w n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hξ : Measurable (fun w : CascadeInput => (w n).2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))
  have hε : Measurable (fun w : CascadeInput => (w n).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))
  have hnot :
      Measurable (fun w : CascadeInput => if (w n).2.2 then false else true) := by
    apply Measurable.ite <;>
      first
      | exact (measurableSet_singleton true).preimage hε
      | exact measurable_const
  have hsign :
      Measurable (fun w : CascadeInput =>
        if s n then (w n).2.2 else if (w n).2.2 then false else true) := by
    by_cases hs : s n = true
    · simpa [hs] using hε
    · simpa [hs] using hnot
  exact hI.prodMk (hξ.prodMk hsign)

private theorem cascadeAbs_flipInput_aux (K : ℝ) (s : ℕ → Bool) (w : CascadeInput) :
    cascadeAbs K (cascadeFlipInput_aux s w) = cascadeAbs K w := by
  funext i j
  have hs :
      cascadeStep K (cascadeFlipInput_aux s w) (max i j) =
        cascadeStep K w (max i j) :=
    cascadeStep_congr_aux K (cascadeFlipInput_aux s w) w (max i j)
      (fun m hm => ⟨rfl, rfl⟩)
  exact congrFun (congrFun hs i) j

private theorem cascadeArray_flipInput_aux (K : ℝ) (s : ℕ → Bool) (w : CascadeInput) :
    cascadeArray K (cascadeFlipInput_aux s w) =
      fun i j => (if s i then (1 : ℝ) else -1) * (if s j then 1 else -1)
        * cascadeArray K w i j := by
  funext i j
  simp only [cascadeArray, cascadeAbs_flipInput_aux]
  cases hsi : s i <;>
    cases hsj : s j <;>
      cases hwi : (w i).2.2 <;>
        cases hwj : (w j).2.2 <;>
          simp [cascadeFlipInput_aux, hsi, hsj, hwi, hwj] <;> ring

private theorem measurable_bool_flip_aux (b : Bool) :
    Measurable (fun e : Bool => if b then e else if e then false else true) := by
  cases b with
  | false =>
      change Measurable (fun e : Bool => if e then false else true)
      apply Measurable.ite
      · exact (measurableSet_singleton true).preimage measurable_id
      · exact measurable_const
      · exact measurable_const
  | true =>
      exact measurable_id

private theorem uniformOn_bool_flip_aux (b : Bool) :
    (uniformOn (univ : Set Bool)).map
        (fun e : Bool => if b then e else if e then false else true)
      = uniformOn (univ : Set Bool) := by
  cases b with
  | true =>
      simp
  | false =>
      let f : Bool → Bool := fun e => if e then false else true
      have hf : Measurable f := measurable_bool_flip_aux false
      change (uniformOn (univ : Set Bool)).map f = uniformOn (univ : Set Bool)
      ext A hA
      rw [Measure.map_apply hf hA]
      have hcases :
          A = ∅ ∨ A = univ ∨ A = {false} ∨ A = {true} := by
        by_cases hfalse : false ∈ A
        · by_cases htrue : true ∈ A
          · right
            left
            ext x
            cases x <;> simp_all
          · right
            right
            left
            ext x
            cases x <;> simp_all
        · by_cases htrue : true ∈ A
          · right
            right
            right
            ext x
            cases x <;> simp_all
          · left
            ext x
            cases x <;> simp_all
      rcases hcases with rfl | rfl | rfl | rfl
      · simp
      · rw [Set.preimage_univ]
      · have hpre : f ⁻¹' ({false} : Set Bool) = {true} := by
          ext x
          cases x <;> simp [f]
        rw [hpre]
        simp only [uniformOn_univ, Measure.count_singleton]
      · have hpre : f ⁻¹' ({true} : Set Bool) = {false} := by
          ext x
          cases x <;> simp [f]
        rw [hpre]
        simp only [uniformOn_univ, Measure.count_singleton]

private theorem cascadeInput_flip_map_aux [IsProbabilityMeasure ρ] (s : ℕ → Bool) :
    (cascadeInputLaw ρ).map (cascadeFlipInput_aux s) = cascadeInputLaw ρ := by
  let μ : (n : ℕ) → Measure (Fin (n + 1) × ℝ × Bool) :=
    fun n => (uniformOn (univ : Set (Fin (n + 1)))).prod
      (ρ.prod (uniformOn (univ : Set Bool)))
  let f : (n : ℕ) →
      (Fin (n + 1) × ℝ × Bool) → (Fin (n + 1) × ℝ × Bool) :=
    fun n => Prod.map id
      (Prod.map id (fun e : Bool => if s n then e else if e then false else true))
  have hinner (n : ℕ) :
      Measurable (Prod.map (id : ℝ → ℝ)
        (fun e : Bool => if s n then e else if e then false else true)) := by
    exact measurable_fst.prodMk
      ((measurable_bool_flip_aux (s n)).comp measurable_snd)
  have hf (n : ℕ) : Measurable (f n) := by
    exact measurable_fst.prodMk ((hinner n).comp measurable_snd)
  have hmap (n : ℕ) : (μ n).map (f n) = μ n := by
    dsimp only [μ, f]
    rw [← Measure.map_prod_map _ _ measurable_id (hinner n)]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_bool_flip_aux (s n))]
    simp only [Measure.map_id, uniformOn_bool_flip_aux]
  have hpi :
      (Measure.infinitePi μ).map (fun w n => f n (w n)) =
        Measure.infinitePi (fun n => (μ n).map (f n)) := by
    exact Measure.infinitePi_map_pi μ hf
  change (Measure.infinitePi μ).map (fun w n => f n (w n)) = Measure.infinitePi μ
  simpa only [hmap] using hpi

/-- The law does not change when labels are flipped. -/
theorem cascadeArray_flip [IsProbabilityMeasure ρ] (s : ℕ → Bool) :
    (cascadeInputLaw ρ).map (fun w i j => (if s i then (1 : ℝ) else -1) * (if s j then 1 else -1)
        * cascadeArray K w i j) = cascadeLaw K ρ := by
  calc
    (cascadeInputLaw ρ).map (fun w i j =>
        (if s i then (1 : ℝ) else -1) * (if s j then 1 else -1)
          * cascadeArray K w i j)
        = (cascadeInputLaw ρ).map (cascadeArray K ∘ cascadeFlipInput_aux s) := by
            apply congrArg (fun f : CascadeInput → Arr => (cascadeInputLaw ρ).map f)
            funext w
            exact (cascadeArray_flipInput_aux K s w).symm
    _ = ((cascadeInputLaw ρ).map (cascadeFlipInput_aux s)).map (cascadeArray K) := by
      rw [Measure.map_map measurable_cascadeArray (measurable_cascadeFlipInput_aux s)]
    _ = cascadeLaw K ρ := by
      rw [cascadeInput_flip_map_aux]
      rfl

end KacSpinGlass.Limit
