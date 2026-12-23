-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Limit.CascadeRule
public import KacSpinGlass.Limit.ClusterStep
public import Mathlib.Tactic

/-!
# Theorem 1.2(a), "in particular": the clusters of the cascade array

* `clusters_law`: being in one cluster at the level `q` is almost surely an equivalence relation,
  and the partition of the first `n` labels has the sampling formula with the parameters
  `(μ [0, q], 0)`. The proof is an induction over `n`, its step is `cascadeAbs_cluster_step`.
* `single_cluster`: without an atom at `0` all labels are in one cluster at the level `0`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

private theorem measurableSet_imp_aux {α : Type*} [MeasurableSpace α]
    {p r : α → Prop} (hp : MeasurableSet {x | p x})
    (hr : MeasurableSet {x | r x}) :
    MeasurableSet {x | p x → r x} := by
  classical
  convert hp.compl.union hr using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
  tauto

private theorem measurableSet_sameCluster (q : ℝ) (i j : ℕ) :
    MeasurableSet {R : Arr | SameCluster q R i j} := by
  classical
  by_cases hij : i = j
  · simp [SameCluster, hij]
  · simp only [SameCluster, hij, false_or]
    have hev : Measurable (fun R : Arr => R i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have habs : Measurable (fun R : Arr => |R i j|) :=
      (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp hev
    exact measurableSet_lt measurable_const habs

private theorem measurableSet_clusterPartition (q : ℝ) {n k : ℕ}
    (c : Fin n → Fin k) :
    MeasurableSet {R : Arr |
      ∀ i j : Fin n, SameCluster q R i j ↔ c i = c j} := by
  classical
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : c i = c j
  · simpa only [h, iff_true] using
      (measurableSet_sameCluster q (i : ℕ) (j : ℕ))
  · convert (measurableSet_sameCluster q (i : ℕ) (j : ℕ)).compl using 1
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, h, iff_false]

private theorem measurableSet_clusterEquivalence (q : ℝ) :
    MeasurableSet {R : Arr | Equivalence (SameCluster q R)} := by
  have hs : MeasurableSet {R : Arr |
      ∀ i j : ℕ, SameCluster q R i j → SameCluster q R j i} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_imp_aux
      (measurableSet_sameCluster q i j)
      (measurableSet_sameCluster q j i)
  have ht : MeasurableSet {R : Arr |
      ∀ i j k : ℕ, SameCluster q R i j →
        SameCluster q R j k → SameCluster q R i k} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => ?_
    exact measurableSet_imp_aux
      (measurableSet_sameCluster q i j)
      (measurableSet_imp_aux
        (measurableSet_sameCluster q j k)
        (measurableSet_sameCluster q i k))
  convert hs.inter ht using 1
  ext R
  constructor
  · intro h
    exact ⟨fun i j hij => h.symm hij,
      fun i j k hij hjk => h.trans hij hjk⟩
  · rintro ⟨hs', ht'⟩
    exact ⟨fun i => Or.inl rfl,
      fun {i j} hij => hs' i j hij,
      fun {i j k} hij hjk => ht' i j k hij hjk⟩

private theorem cascadeArray_abs_of_nonneg (w : CascadeInput) (i j : ℕ)
    (h : 0 ≤ cascadeAbs 1 w i j) :
    |cascadeArray 1 w i j| = cascadeAbs 1 w i j := by
  have hs (b : Bool) : |(if b then (1 : ℝ) else -1)| = 1 := by
    cases b <;> norm_num
  simp only [cascadeArray, abs_mul, hs, one_mul, abs_of_nonneg h]

private theorem ae_clusterEquivalence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    ∀ᵐ R ∂cascadeLaw 1 μ, Equivalence (SameCluster q R) := by
  have hw : ∀ᵐ w ∂cascadeInputLaw μ,
      Equivalence (SameCluster q (cascadeArray 1 w)) := by
    filter_upwards [cascadeAbs_mem (K := (1 : ℝ)) hμ,
      cascadeAbs_ultra (K := (1 : ℝ)) hμ] with w hmem hultra
    have ha : ∀ i j : ℕ,
        |cascadeArray 1 w i j| = cascadeAbs 1 w i j :=
      fun i j => cascadeArray_abs_of_nonneg w i j (hmem i j).1
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact Or.inl rfl
    · intro i j hij
      rcases hij with hij | hij
      · exact Or.inl hij.symm
      · apply Or.inr
        rw [ha j i, cascadeAbs_symm w j i]
        rwa [ha i j] at hij
    · intro i j k hij hjk
      rcases hij with rfl | hij
      · exact hjk
      rcases hjk with rfl | hjk
      · exact Or.inr hij
      apply Or.inr
      rw [ha i k]
      have hij' : q < cascadeAbs 1 w j i := by
        rw [cascadeAbs_symm w j i]
        rwa [ha i j] at hij
      have hjk' : q < cascadeAbs 1 w j k := by
        rwa [ha j k] at hjk
      exact (lt_min hij' hjk').trans_le (hultra j i k)
  change ∀ᵐ R ∂(cascadeInputLaw μ).map (cascadeArray 1),
    Equivalence (SameCluster q R)
  rw [ae_iff] at hw ⊢
  have hm : MeasurableSet {R : Arr | ¬ Equivalence (SameCluster q R)} := by
    convert (measurableSet_clusterEquivalence q).compl using 1
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  rw [Measure.map_apply (measurable_cascadeArray (K := (1 : ℝ))) hm]
  simpa only [Set.preimage_ofPred_eq] using hw

private theorem samplingFormula_zero_const (n : ℕ) :
    samplingFormula 0 (fun _ : Fin n => (0 : Fin 1)) = 1 := by
  classical
  have hprod (m : ℕ) :
      (∏ i ∈ Finset.range m, ((i : ℝ) + 1)) = (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        simp only [Finset.prod_range_succ, ih, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ]
        ring
  simp [samplingFormula, hprod, Nat.factorial_ne_zero]

private theorem samplingFormula_one (a : ℝ) {k : ℕ}
    (c : Fin 1 → Fin k) (hc : Function.Surjective c) :
    samplingFormula a c = 1 := by
  classical
  have hk_le : k ≤ 1 := by
    simpa using Fintype.card_le_of_surjective c hc
  have hk : k = 1 := by
    have hck := (c (0 : Fin 1)).isLt
    omega
  subst k
  have heq : c = (fun _ : Fin 1 => (0 : Fin 1)) := by
    funext i
    exact Subsingleton.elim _ _
  rw [heq]
  simp [samplingFormula]

private theorem ae_mem_of_real_measure_eq_one {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {s : Set α}
    (hs : MeasurableSet s) (h : ν.real s = 1) :
    ∀ᵐ x ∂ν, x ∈ s := by
  have hmass : ν s = 1 := by
    calc
      ν s = ENNReal.ofReal (ν.real s) :=
        (ENNReal.ofReal_toReal (measure_ne_top ν s)).symm
      _ = 1 := by simp only [h, ENNReal.ofReal_one]
  rw [ae_iff]
  change ν sᶜ = 0
  rw [measure_compl hs (measure_ne_top ν s), measure_univ, hmass, tsub_self]

private theorem cascadeAbs_cluster_sampling_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (q : ℝ) {k : ℕ}
    (c : Fin 1 → Fin k) (hc : Function.Surjective c) :
    (cascadeInputLaw μ).real (absClusterPartition q c)
      = samplingFormula (μ.real (Iic q)) c := by
  have hs : absClusterPartition q c = Set.univ := by
    ext w
    simp only [absClusterPartition, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  rw [hs, samplingFormula_one (μ.real (Iic q)) c hc]
  simp [measureReal_def]

private theorem cascadeAbs_cluster_sampling_step {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (q : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ih : ∀ (k : ℕ) (c : Fin n → Fin k), Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c)
        = samplingFormula (μ.real (Iic q)) c) :
    ∀ (k : ℕ) (c : Fin (n + 1) → Fin k), Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c)
        = samplingFormula (μ.real (Iic q)) c :=
  cascadeAbs_cluster_step hμ q hn ih

private theorem cascadeAbs_cluster_sampling {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {q : ℝ}
    (_hq : q ∈ Ico (0 : ℝ) 1) :
    ∀ (n k : ℕ), 1 ≤ n → ∀ c : Fin n → Fin k, Function.Surjective c →
      (cascadeInputLaw μ).real (absClusterPartition q c)
        = samplingFormula (μ.real (Iic q)) c := by
  intro n
  induction n with
  | zero =>
      intro k hn
      omega
  | succ n ih =>
      intro k hn c hc
      by_cases hzero : n = 0
      · subst n
        exact cascadeAbs_cluster_sampling_one q c hc
      · have hn' : 1 ≤ n := by omega
        exact cascadeAbs_cluster_sampling_step hμ q n hn'
          (fun k c hc => ih k hn' c hc) k c hc

private theorem cascade_cluster_sampling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {q : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) :
    ∀ (n k : ℕ), 1 ≤ n → ∀ c : Fin n → Fin k, Function.Surjective c →
      (cascadeLaw 1 μ).real {U | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j}
        = samplingFormula (μ.real (Iic q)) c := by
  intro n k hn c hc
  have hm :
      (cascadeInputLaw μ) ((cascadeArray 1) ⁻¹'
        {U : Arr | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j})
        = (cascadeInputLaw μ) (absClusterPartition q c) := by
    apply measure_congr
    filter_upwards [cascadeAbs_mem (K := (1 : ℝ)) hμ] with w hmem
    have ha : ∀ i j : ℕ,
        |cascadeArray 1 w i j| = cascadeAbs 1 w i j :=
      fun i j => cascadeArray_abs_of_nonneg w i j (hmem i j).1
    simp only [absClusterPartition, Set.mem_preimage, Set.mem_ofPred_eq,
      SameCluster, ha, Fin.val_inj]
  calc
    (cascadeLaw 1 μ).real
        {U | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j}
        = (cascadeInputLaw μ).real (absClusterPartition q c) := by
      simp only [measureReal_def, cascadeLaw]
      rw [Measure.map_apply (measurable_cascadeArray (K := (1 : ℝ)))
        (measurableSet_clusterPartition q c), hm]
    _ = samplingFormula (μ.real (Iic q)) c :=
      cascadeAbs_cluster_sampling hμ hq n k hn c hc

/-- **Theorem 1.2(a)**, "in particular": the law of the clusters `|R_ij| > q` of the cascade array.
The partition of the labels into clusters is the exchangeable random partition with the
sampling formula of parameters `(μ([0,q]), 0)`, whose ranked block frequencies have the
Poisson–Dirichlet law `PD(μ([0,q]), 0)`. -/
theorem clusters_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    (∀ᵐ U ∂cascadeLaw 1 μ, Equivalence (SameCluster q U)) ∧
    ∀ (n k : ℕ), 1 ≤ n → ∀ c : Fin n → Fin k, Function.Surjective c →
      (cascadeLaw 1 μ).real {U | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j}
        = samplingFormula (μ.real (Iic q)) c := by
  exact ⟨ae_clusterEquivalence hμ q, cascade_cluster_sampling hμ hq⟩

/-- If `μ` has no atom at `0`, all labels are in one cluster at the level `0`. -/
theorem single_cluster {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (h0 : μ {0} = 0) :
    ∀ᵐ U ∂cascadeLaw 1 μ, ∀ i j, SameCluster 0 U i j := by
  let _ : IsProbabilityMeasure (cascadeLaw 1 μ) := by
    constructor
    change ((cascadeInputLaw μ).map (cascadeArray (1 : ℝ))) univ = 1
    rw [Measure.map_apply (measurable_cascadeArray (K := (1 : ℝ)))
      MeasurableSet.univ]
    simp
  have hne : ∀ᵐ t ∂μ, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simpa using h0
  have hpos : ∀ᵐ t ∂μ, (0 : ℝ) < t := by
    filter_upwards [hμ, hne] with t ht hnt
    by_contra h
    exact hnt (le_antisymm (le_of_not_gt h) ht.1)
  have hIic : μ (Iic (0 : ℝ)) = 0 := by
    have hset : {t : ℝ | ¬ ((0 : ℝ) < t)} = Iic (0 : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_lt]
    simpa only [hset] using (ae_iff.mp hpos)
  have ha : μ.real (Iic (0 : ℝ)) = 0 := by
    simp only [measureReal_def, hIic, ENNReal.toReal_zero]
  have hblocks : ∀ n : ℕ, ∀ᵐ U ∂cascadeLaw 1 μ,
      ∀ i j : Fin (n + 1), SameCluster 0 U i j := by
    intro n
    let c : Fin (n + 1) → Fin 1 := fun _ => 0
    have hc : Function.Surjective c := by
      intro j
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, Subsingleton.elim _ _⟩
    have hE : (cascadeLaw 1 μ).real
        {U | ∀ i j : Fin (n + 1), SameCluster 0 U i j ↔ c i = c j} = 1 := by
      calc
        (cascadeLaw 1 μ).real
            {U | ∀ i j : Fin (n + 1), SameCluster 0 U i j ↔ c i = c j}
            = samplingFormula (μ.real (Iic (0 : ℝ))) c :=
          (clusters_law hμ (by norm_num : (0 : ℝ) ∈ Ico (0 : ℝ) 1)).2
            (n + 1) 1 (by omega) c hc
        _ = 1 := by
          rw [ha]
          exact samplingFormula_zero_const (n + 1)
    have hpart : ∀ᵐ U ∂cascadeLaw 1 μ,
        ∀ i j : Fin (n + 1), SameCluster 0 U i j ↔ c i = c j :=
      ae_mem_of_real_measure_eq_one (measurableSet_clusterPartition 0 c) hE
    filter_upwards [hpart] with U hU
    intro i j
    exact (hU i j).mpr (Subsingleton.elim _ _)
  have hAll : ∀ᵐ U ∂cascadeLaw 1 μ,
      ∀ n : ℕ, ∀ i j : Fin (n + 1), SameCluster 0 U i j :=
    ae_all_iff.mpr hblocks
  filter_upwards [hAll] with U hU
  intro i j
  exact hU (max i j)
    ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩

end KacSpinGlass
