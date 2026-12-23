-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeRule
public import KacSpinGlass.Limit.ClusterFormula
public import Mathlib.Tactic

/-!
# The clusters of the cascade array: the induction step of the sampling formula

`absClusterPartition q c` is the event that the clusters of the labels `0, …, n - 1` at the level
`q` are the blocks of `c`. The rule for one new overlap (`cascadeAbs_row`) gives the probability
that the label `n` joins a block of size `m`, it is `(m - a) / n` with `a = μ [0, q]`, and what is
left, `k a / n`, is the probability that it opens a new block.

* `cascadeAbs_partition_join_recurrence`: the label `n` joins an old block.
* `cascadeAbs_partition_single_recurrence`: the label `n` opens a new block.
* `cascadeAbs_cluster_step`: the sampling formula for `n` labels implies the one for `n + 1`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

/-- The clusters of the first `n` labels at the level `q` are the blocks of `c`. -/
def absClusterPartition (q : ℝ) {n k : ℕ} (c : Fin n → Fin k) : Set CascadeInput :=
  {w | ∀ i j : Fin n,
    (i = j ∨ q < cascadeAbs 1 w i j) ↔ c i = c j}

private def absBlockPartition (q : ℝ) {n k : ℕ}
    (c : Fin n → Fin k) : Set (Fin n → Fin n → ℝ) :=
  {x | ∀ i j : Fin n, (i = j ∨ q < x i j) ↔ c i = c j}

private theorem measurableSet_absBlockPartition (q : ℝ) {n k : ℕ}
    (c : Fin n → Fin k) :
    MeasurableSet (absBlockPartition q c) := by
  classical
  change MeasurableSet {x : Fin n → Fin n → ℝ |
    ∀ i j : Fin n, (i = j ∨ q < x i j) ↔ c i = c j}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hm : MeasurableSet {x : Fin n → Fin n → ℝ | i = j ∨ q < x i j} := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, false_or]
      exact measurableSet_lt measurable_const
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  by_cases h : c i = c j
  · simpa only [h, iff_true] using hm
  · convert hm.compl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, h, iff_false]

private theorem measurable_cascadeAbs_block (n : ℕ) :
    Measurable (fun w : CascadeInput => block n (cascadeAbs 1 w)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  change Measurable (fun w : CascadeInput => cascadeAbs 1 w (i : ℕ) (j : ℕ))
  have hrow : Measurable (fun w : CascadeInput => cascadeAbs 1 w (i : ℕ)) :=
    (measurable_pi_apply (i : ℕ)).comp
      (measurable_cascadeAbs (K := (1 : ℝ)))
  have hentry := (measurable_pi_apply (j : ℕ)).comp hrow
  exact hentry

private theorem measurableSet_absClusterPartition (q : ℝ) {n k : ℕ}
    (c : Fin n → Fin k) :
    MeasurableSet (absClusterPartition q c) := by
  exact (measurableSet_absBlockPartition q c).preimage
    (measurable_cascadeAbs_block n)

/-- On a prescribed old partition, the old-row sum counts the other labels in the block. -/
private theorem cascadeAbs_partition_old_sum (q : ℝ) {n k : ℕ}
    (c : Fin n → Fin k) (i : Fin n) (w : CascadeInput)
    (hw : w ∈ absClusterPartition q c) :
    (∑ j ∈ (Finset.range n).erase (i : ℕ),
      (Ioi q).indicator 1 (cascadeAbs 1 w i j))
      = ((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ) - 1 := by
  classical
  change ∀ a b : Fin n,
    (a = b ∨ q < cascadeAbs 1 w a b) ↔ c a = c b at hw
  have hsum :
      (∑ j ∈ (Finset.univ.erase i), if c j = c i then (1 : ℝ) else 0)
        = ∑ j ∈ (Finset.range n).erase (i : ℕ),
          (Ioi q).indicator 1 (cascadeAbs 1 w i j) := by
    refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr j.isLt⟩
      intro hval
      exact (Finset.mem_erase.mp hj).1 (Fin.ext hval)
    · intro a ha b hb hab
      exact Fin.ext hab
    · intro j hj
      have hjn : j < n := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      refine ⟨⟨j, hjn⟩, ?_, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact (Finset.mem_erase.mp hj).1 (congrArg Fin.val heq)
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hrel : q < cascadeAbs 1 w i j ↔ c j = c i := by
        constructor
        · intro hpos
          exact ((hw i j).mp (Or.inr hpos)).symm
        · intro hc
          rcases (hw i j).mpr hc.symm with heq | hpos
          · exact (hji heq.symm).elim
          · exact hpos
      by_cases hc : c j = c i
      · have hpos : cascadeAbs 1 w i j ∈ Ioi q := hrel.mpr hc
        simp only [ite_eq_left hc, Set.indicator_of_mem hpos, Pi.one_apply]
      · have hnot : cascadeAbs 1 w i j ∉ Ioi q := by
          intro hpos
          exact hc (hrel.mp hpos)
        simp only [ite_eq_right hc, Set.indicator_of_notMem hnot]
  have hcard :
      (∑ j ∈ (Finset.univ.erase i), if c j = c i then (1 : ℝ) else 0) + 1
        = ((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ) := by
    calc
      _ = ∑ j : Fin n, if c j = c i then (1 : ℝ) else 0 := by
        simpa using
          (Finset.sum_erase_add (s := Finset.univ)
            (f := fun j : Fin n => if c j = c i then (1 : ℝ) else 0)
            (Finset.mem_univ i))
      _ = _ := by
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith only [hsum, hcard]

/-- The row rule tested against a partition event, with its old-row sum evaluated. -/
private theorem cascadeAbs_partition_join {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) (n : ℕ) (hn : 1 ≤ n)
    {k : ℕ} (c : Fin n → Fin k) (i : Fin n) :
    (n : ℝ) * (cascadeInputLaw μ).real
        (absClusterPartition q c ∩ {w | q < cascadeAbs 1 w i n})
      = (((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ)
          - μ.real (Iic q)) *
        (cascadeInputLaw μ).real (absClusterPartition q c) := by
  classical
  let Φ : (Fin n → Fin n → ℝ) → ℝ := (absBlockPartition q c).indicator 1
  have hΦ : Measurable Φ :=
    measurable_const.indicator (measurableSet_absBlockPartition q c)
  have hb : ∃ B, ∀ x, |Φ x| ≤ B := by
    refine ⟨1, ?_⟩
    intro x
    by_cases hx : x ∈ absBlockPartition q c
    · simp [Φ, hx]
    · simp [Φ, hx]
  have hΦw (w : CascadeInput) :
      Φ (block n (cascadeAbs 1 w)) = (absClusterPartition q c).indicator 1 w := by
    rfl
  have hE : MeasurableSet (absClusterPartition q c) :=
    measurableSet_absClusterPartition q c
  have hrow : Measurable (fun w : CascadeInput => cascadeAbs 1 w (i : ℕ)) :=
    (measurable_pi_apply (i : ℕ)).comp
      (measurable_cascadeAbs (K := (1 : ℝ)))
  have hentry := (measurable_pi_apply n).comp hrow
  have hnew : MeasurableSet {w : CascadeInput | q < cascadeAbs 1 w i n} :=
    measurableSet_lt measurable_const hentry
  have hleft :
      (∫ w, Φ (block n (cascadeAbs 1 w)) *
          (Ioi q).indicator 1 (cascadeAbs 1 w i n) ∂cascadeInputLaw μ)
        = (cascadeInputLaw μ).real
          (absClusterPartition q c ∩ {w | q < cascadeAbs 1 w i n}) := by
    calc
      _ = ∫ w, (absClusterPartition q c ∩
          {w | q < cascadeAbs 1 w i n}).indicator 1 w ∂cascadeInputLaw μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => by
          change Φ (block n (cascadeAbs 1 w)) * _ = _
          rw [hΦw w]
          by_cases hw : w ∈ absClusterPartition q c <;>
            by_cases hpos : q < cascadeAbs 1 w i n <;>
            simp [hw, hpos]
      _ = _ := integral_indicator_one (hE.inter hnew)
  have hright :
      (∫ w, Φ (block n (cascadeAbs 1 w)) *
          (μ.real (Ioi q) +
            ∑ j ∈ (Finset.range n).erase (i : ℕ),
              (Ioi q).indicator 1 (cascadeAbs 1 w i j)) ∂cascadeInputLaw μ)
        = (μ.real (Ioi q) +
            (((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ) - 1)) *
          (cascadeInputLaw μ).real (absClusterPartition q c) := by
    calc
      _ = ∫ w, (absClusterPartition q c).indicator
          (fun _ => μ.real (Ioi q) +
            (((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ) - 1)) w
            ∂cascadeInputLaw μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => by
          change Φ (block n (cascadeAbs 1 w)) * _ = _
          rw [hΦw w]
          by_cases hw : w ∈ absClusterPartition q c
          · simp only [Set.indicator_of_mem hw, Pi.one_apply, one_mul]
            rw [cascadeAbs_partition_old_sum q c i w hw]
          · simp only [Set.indicator_of_notMem hw, zero_mul]
      _ = _ := by
        rw [integral_indicator_const _ hE]
        simp only [smul_eq_mul]
        ring
  have htail : μ.real (Ioi q) = 1 - μ.real (Iic q) := by
    have htotal : μ.real (Iic q) + μ.real (Ioi q) = 1 := by
      simpa using
        (probReal_add_probReal_compl (μ := μ) (s := Iic q) measurableSet_Iic)
    linarith
  have hr := cascadeAbs_row (K := (1 : ℝ)) hμ n hn (i : ℕ) i.isLt
    Φ hΦ hb q
  calc
    (n : ℝ) * (cascadeInputLaw μ).real
        (absClusterPartition q c ∩ {w | q < cascadeAbs 1 w i n})
        = (μ.real (Ioi q) +
            (((Finset.univ.filter fun j : Fin n => c j = c i).card : ℝ) - 1)) *
          (cascadeInputLaw μ).real (absClusterPartition q c) := by
      simpa only [hleft, hright] using hr
    _ = _ := by
      rw [htail]
      ring

/-- For an equivalence relation, one connection to an old block determines the new label. -/
private theorem finite_partition_extension_iff {n k : ℕ}
    (r : Fin (n + 1) → Fin (n + 1) → Prop) (hr : Equivalence r)
    (c : Fin (n + 1) → Fin k) (i : Fin n)
    (hi : c i.castSucc = c (Fin.last n)) :
    (∀ a b, r a b ↔ c a = c b) ↔
      (∀ a b : Fin n, r a.castSucc b.castSucc ↔ c a.castSucc = c b.castSucc) ∧
        r i.castSucc (Fin.last n) := by
  constructor
  · intro h
    exact ⟨fun a b => h a.castSucc b.castSucc, (h _ _).mpr hi⟩
  · rintro ⟨hold, hjoin⟩ a b
    have hlast (a : Fin n) :
        r a.castSucc (Fin.last n) ↔ c a.castSucc = c (Fin.last n) := by
      calc
        r a.castSucc (Fin.last n) ↔ r a.castSucc i.castSucc :=
          ⟨fun h => hr.trans h (hr.symm hjoin), fun h => hr.trans h hjoin⟩
        _ ↔ c a.castSucc = c i.castSucc := hold a i
        _ ↔ c a.castSucc = c (Fin.last n) := by rw [hi]
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · exact ⟨fun _ => rfl, fun _ => hr.refl _⟩
      · constructor
        · intro h
          exact ((hlast b).mp (hr.symm h)).symm
        · intro h
          exact hr.symm ((hlast b).mpr h.symm)
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · exact hlast a
      · exact hold a b

/-- A prescribed singleton extension means that the old partition holds and the new label
is unrelated to every old label. -/
private theorem finite_partition_extension_singleton_iff {n k : ℕ}
    (r : Fin (n + 1) → Fin (n + 1) → Prop) (hr : Equivalence r)
    (c : Fin (n + 1) → Fin k)
    (hc : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n)) :
    (∀ a b, r a b ↔ c a = c b) ↔
      (∀ a b : Fin n, r a.castSucc b.castSucc ↔ c a.castSucc = c b.castSucc) ∧
        ∀ a : Fin n, ¬ r a.castSucc (Fin.last n) := by
  constructor
  · intro h
    refine ⟨fun a b => h a.castSucc b.castSucc, ?_⟩
    intro a ha
    exact hc a ((h _ _).mp ha)
  · rintro ⟨hold, hnew⟩ a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · exact ⟨fun _ => rfl, fun _ => hr.refl _⟩
      · constructor
        · intro h
          exact (hnew b (hr.symm h)).elim
        · intro h
          exact (hc b h.symm).elim
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · constructor
        · intro h
          exact (hnew a h).elim
        · intro h
          exact (hc a h).elim
      · exact hold a b

/-- "In the same cluster" is almost surely an equivalence relation. -/
private theorem ae_absCluster_equivalence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) (n : ℕ) :
    ∀ᵐ w ∂cascadeInputLaw μ,
      Equivalence (fun a b : Fin n => a = b ∨ q < cascadeAbs 1 w a b) := by
  filter_upwards [cascadeAbs_ultra (K := (1 : ℝ)) hμ] with w hu
  refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
  · rintro a b (hab | hab)
    · exact Or.inl hab.symm
    · exact Or.inr (by rwa [cascadeAbs_symm w b a])
  · rintro a b d (rfl | hab) hbd
    · exact hbd
    rcases hbd with rfl | hbd
    · exact Or.inr hab
    · rw [cascadeAbs_symm w a b] at hab
      exact Or.inr ((lt_min hab hbd).trans_le (hu b a d))

/-- The label `n` joins the block of `i`: one new overlap decides. -/
private theorem cascadeAbs_partition_extension_join {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (q : ℝ) {n k : ℕ} (c : Fin (n + 1) → Fin k) (i : Fin n)
    (hi : c i.castSucc = c (Fin.last n)) :
    (cascadeInputLaw μ).real (absClusterPartition q c)
      = (cascadeInputLaw μ).real
        (absClusterPartition q (fun j : Fin n => c j.castSucc) ∩
          {w | q < cascadeAbs 1 w i n}) := by
  simp only [measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_absCluster_equivalence hμ q (n + 1)] with w hr
  have hne : i.castSucc ≠ Fin.last n := by
    intro h
    have hv : (i : ℕ) = n := congrArg Fin.val h
    exact (Nat.ne_of_lt i.isLt) hv
  have hcast (a : Fin n) : (a.castSucc : ℕ) = (a : ℕ) := rfl
  have hlast : ((Fin.last n : Fin (n + 1)) : ℕ) = n := rfl
  apply propext
  change
    (∀ a b : Fin (n + 1),
      (a = b ∨ q < cascadeAbs 1 w a b) ↔ c a = c b) ↔
    ((∀ a b : Fin n,
      (a = b ∨ q < cascadeAbs 1 w a b) ↔ c a.castSucc = c b.castSucc) ∧
      q < cascadeAbs 1 w i n)
  simpa only [Fin.castSucc_inj, hcast, hlast, hne, false_or] using
    (finite_partition_extension_iff
      (fun a b : Fin (n + 1) => a = b ∨ q < cascadeAbs 1 w a b) hr c i hi)

/-- The existing-block branch of the probability recursion, before applying the induction
hypothesis and the algebraic recursion for `samplingFormula`. -/
theorem cascadeAbs_partition_join_recurrence {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (q : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (c : Fin (n + 1) → Fin k) (i : Fin n),
      c i.castSucc = c (Fin.last n) →
      (n : ℝ) * (cascadeInputLaw μ).real (absClusterPartition q c)
        = (((Finset.univ.filter
              fun j : Fin n => c j.castSucc = c i.castSucc).card : ℝ)
            - μ.real (Iic q)) *
          (cascadeInputLaw μ).real
            (absClusterPartition q (fun j : Fin n => c j.castSucc)) := by
  intro k c i hi
  rw [cascadeAbs_partition_extension_join hμ q c i hi]
  exact cascadeAbs_partition_join hμ q n hn (fun j : Fin n => c j.castSucc) i

/-- The label `n` opens a new block: it has no overlap above `q` with an old label. -/
private theorem cascadeAbs_partition_extension_single {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (q : ℝ) {n k : ℕ} (c : Fin (n + 1) → Fin k)
    (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n)) :
    (cascadeInputLaw μ).real (absClusterPartition q c)
      = (cascadeInputLaw μ).real
        (absClusterPartition q (fun j : Fin n => c j.castSucc) ∩
          {w | ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n}) := by
  simp only [measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_absCluster_equivalence hμ q (n + 1)] with w hr
  have hne (a : Fin n) : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
  apply propext
  change
    (∀ a b : Fin (n + 1),
      (a = b ∨ q < cascadeAbs 1 w a b) ↔ c a = c b) ↔
    ((∀ a b : Fin n,
      (a = b ∨ q < cascadeAbs 1 w a b) ↔ c a.castSucc = c b.castSucc) ∧
      ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n)
  simpa only [Fin.castSucc_inj, Fin.val_castSucc, Fin.val_last, hne, false_or] using
    (finite_partition_extension_singleton_iff
      (fun a b : Fin (n + 1) => a = b ∨ q < cascadeAbs 1 w a b) hr c hs)

/-- If the label `n` is in the cluster of `a`, it is in the cluster of `i` exactly if `i` and `a`
are in one block. -/
private theorem join_iff_of_join {q : ℝ} {n k : ℕ} {d : Fin n → Fin k} {w : CascadeInput}
    (hu : ∀ i j l : ℕ, min (cascadeAbs 1 w i j) (cascadeAbs 1 w i l) ≤ cascadeAbs 1 w j l)
    (hw : w ∈ absClusterPartition q d) {a : Fin n} (ha : q < cascadeAbs 1 w a n) (i : Fin n) :
    q < cascadeAbs 1 w i n ↔ d i = d a := by
  constructor
  · intro hi
    rw [cascadeAbs_symm w a n] at ha
    rw [cascadeAbs_symm w i n] at hi
    exact (hw i a).1 (Or.inr ((lt_min hi ha).trans_le (hu n i a)))
  · intro h
    rcases (hw i a).2 h with rfl | hia
    · exact ha
    · rw [cascadeAbs_symm w i a] at hia
      exact (lt_min hia ha).trans_le (hu a i n)

/-- The label `n` opens a new block or joins exactly one of the old blocks, `r j` is a label of
the block `j`. -/
private theorem indicator_partition_split {q : ℝ} {n k : ℕ} {d : Fin n → Fin k}
    {r : Fin k → Fin n} (hr : ∀ j, d (r j) = j) {w : CascadeInput}
    (hu : ∀ i j l : ℕ, min (cascadeAbs 1 w i j) (cascadeAbs 1 w i l) ≤ cascadeAbs 1 w j l) :
    (absClusterPartition q d).indicator (1 : CascadeInput → ℝ) w
      = (absClusterPartition q d ∩ {w | ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n}).indicator 1 w
        + ∑ j, (absClusterPartition q d ∩ {w | q < cascadeAbs 1 w (r j) n}).indicator 1 w := by
  classical
  by_cases hw : w ∈ absClusterPartition q d
  swap
  · simp [hw]
  by_cases hN : ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n
  · simp [Set.indicator_apply, hw, hN]
  · obtain ⟨a, ha⟩ := not_forall_not.1 hN
    have hj (j : Fin k) : q < cascadeAbs 1 w (r j) n ↔ j = d a := by
      rw [join_iff_of_join hu hw ha, hr]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hw, hN, hj, true_and,
      Pi.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false, zero_add]

private theorem measurableSet_join (q : ℝ) (i n : ℕ) :
    MeasurableSet {w : CascadeInput | q < cascadeAbs 1 w i n} :=
  measurableSet_lt measurable_const
    ((measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_cascadeAbs))

private theorem measurableSet_single (q : ℝ) (n : ℕ) :
    MeasurableSet {w : CascadeInput | ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun a => (measurableSet_join q a n).compl

/-- The probabilities of the ways to add the label `n` add up. -/
private theorem measureReal_partition_split {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) {n k : ℕ} {d : Fin n → Fin k}
    {r : Fin k → Fin n} (hr : ∀ j, d (r j) = j) :
    (cascadeInputLaw μ).real (absClusterPartition q d)
      = (cascadeInputLaw μ).real
          (absClusterPartition q d ∩ {w | ∀ a : Fin n, ¬ q < cascadeAbs 1 w a n})
        + ∑ j, (cascadeInputLaw μ).real
            (absClusterPartition q d ∩ {w | q < cascadeAbs 1 w (r j) n}) := by
  have hE := measurableSet_absClusterPartition q d
  have hN := hE.inter (measurableSet_single q n)
  have hJ (j : Fin k) := hE.inter (measurableSet_join q (r j) n)
  have hi {s : Set CascadeInput} (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : CascadeInput → ℝ)) (cascadeInputLaw μ) :=
    (integrable_const (1 : ℝ)).indicator hs
  simp only [← integral_indicator_one hE, ← integral_indicator_one hN,
    fun j => (integral_indicator_one (μ := cascadeInputLaw μ) (hJ j)).symm]
  rw [← integral_finsetSum _ fun j _ => hi (hJ j),
    ← integral_add (hi hN) (integrable_finsetSum _ fun j _ => hi (hJ j))]
  apply integral_congr_ae
  filter_upwards [cascadeAbs_ultra (K := (1 : ℝ)) hμ] with w hu
  exact indicator_partition_split hr hu

/-- The new-block branch of the probability recursion: `k a / n` is left for a new block. -/
theorem cascadeAbs_partition_single_recurrence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) {n k : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → Fin (k + 1)) (d : Fin n → Fin k) (hd : Function.Surjective d)
    (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n))
    (hcd : ∀ i, (c (Fin.last n)).succAbove (d i) = c i.castSucc) :
    (n : ℝ) * (cascadeInputLaw μ).real (absClusterPartition q c)
      = k * μ.real (Iic q) * (cascadeInputLaw μ).real (absClusterPartition q d) := by
  choose r hr using hd
  have hset : absClusterPartition q (fun j : Fin n => c j.castSucc) = absClusterPartition q d := by
    simp only [absClusterPartition, ← hcd, Fin.succAbove_right_inj]
  have hsplit := congrArg ((n : ℝ) * ·) (measureReal_partition_split hμ q hr)
  simp only [mul_add, Finset.mul_sum, cascadeAbs_partition_join hμ q n hn d, hr,
    ← Finset.sum_mul, Finset.sum_sub_distrib, sum_card_blocks, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  rw [cascadeAbs_partition_extension_single hμ q c hs, hset]
  linear_combination -hsplit

/-- The sampling formula for `n + 1` labels, if the label `n` joins an old block. -/
private theorem cascadeAbs_cluster_step_join {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) {n k : ℕ} (hn : 1 ≤ n)
    (ih : ∀ (k : ℕ) (c : Fin n → Fin k), Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c)
    (c : Fin (n + 1) → Fin k) (hc : Function.Surjective c)
    (i : Fin n) (hi : c i.castSucc = c (Fin.last n)) :
    (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn0
  rw [cascadeAbs_partition_join_recurrence hμ q n hn k c i hi,
    ih k _ (partition_restriction_surjective c hc i hi), samplingFormula_join _ hn c i hi]

/-- The sampling formula for `n + 1` labels, if the label `n` opens a new block. -/
private theorem cascadeAbs_cluster_step_single {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) {n k : ℕ} (hn : 1 ≤ n)
    (ih : ∀ (k : ℕ) (c : Fin n → Fin k), Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c)
    (c : Fin (n + 1) → Fin (k + 1)) (hc : Function.Surjective c)
    (hs : ∀ i : Fin n, c i.castSucc ≠ c (Fin.last n)) :
    (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c := by
  obtain ⟨d, hd, hcd⟩ := exists_partition_restriction c hc hs
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ d ⟨0, hn⟩).elim0
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn0
  rw [cascadeAbs_partition_single_recurrence hμ q hn c d hd hs hcd, ih k d hd,
    samplingFormula_single _ hn hk c d hs hcd]

/-- **The induction step of the sampling formula**: from `n` to `n + 1` labels. -/
theorem cascadeAbs_cluster_step {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ (k : ℕ) (c : Fin n → Fin k), Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c)
    (k : ℕ) (c : Fin (n + 1) → Fin k) (hc : Function.Surjective c) :
    (cascadeInputLaw μ).real (absClusterPartition q c) = samplingFormula (μ.real (Iic q)) c := by
  by_cases hex : ∃ i : Fin n, c i.castSucc = c (Fin.last n)
  · obtain ⟨i, hi⟩ := hex
    exact cascadeAbs_cluster_step_join hμ q hn ih c hc i hi
  · cases k with
    | zero => exact (c (Fin.last n)).elim0
    | succ k => exact cascadeAbs_cluster_step_single hμ q hn ih c hc (not_exists.1 hex)

end KacSpinGlass.Limit
