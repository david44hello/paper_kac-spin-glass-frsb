-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Assembly

/-!
# The norms of the vectors are determined by the array

If two random laws on Hilbert spaces have overlap arrays with the same law, and the vectors of one
of them lie on the sphere `‖v‖² = Q`, then the vectors of the other one do. The reweighting of the
cavity step does not change the null sets, so a random law and its reweighted law live on the same
sphere. On the sphere of radius `√Q` the array of a cavity system has the cascade law.

* `NearRow Q` is the set of arrays whose row `0` has, off the diagonal, the supremum `Q`.
* `ae_exists_mem_open`: an i.i.d. sequence comes back to every open set that contains its first
  vector, so `‖v 0‖²` is at most the supremum of the overlaps `⟪v 0, v j⟫`
  (`ae_exists_inner_gt`).
* `ae_gram_mem_nearRow` and `ae_sq_norm_of_nearRow`: the vectors of a law lie on the sphere
  `‖v‖² = Q` if and only if the array is almost surely in `NearRow Q`.
-/

@[expose] public section

namespace KacSpinGlass.Limit.ArrayNorm

open MeasureTheory ProbabilityTheory Filter Topology Set Assembly
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## The arrays of a sphere -/

/-- The arrays whose row `0` has, off the diagonal, the supremum `Q`. -/
def NearRow (Q : ℝ) : Set Arr :=
  {R | (∀ j, j ≠ 0 → R 0 j ≤ Q) ∧ ∀ n : ℕ, ∃ j, j ≠ 0 ∧ Q - 1 / ((n : ℝ) + 1) < R 0 j}

theorem measurable_entry (i j : ℕ) : Measurable fun R : Arr => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem measurableSet_nearRow (Q : ℝ) : MeasurableSet (NearRow Q) := by
  have h1 : MeasurableSet {R : Arr | ∀ j, j ≠ 0 → R 0 j ≤ Q} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_entry 0 j) measurable_const
  have h2 : MeasurableSet
      {R : Arr | ∀ n : ℕ, ∃ j, j ≠ 0 ∧ Q - 1 / ((n : ℝ) + 1) < R 0 j} := by
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_entry 0 j))
  exact h1.inter h2

/-! ## An i.i.d. sequence comes back to its first vector -/

section Return

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]

theorem ae_eval_infinitePi {C : E → Prop} (h : ∀ᵐ w ∂π, C w) (i : ℕ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), C (v i) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).quasiMeasurePreserving.ae h

theorem ae_of_ae_eval_infinitePi {C : E → Prop} (hC : MeasurableSet {w | C w}) (i : ℕ)
    (h : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), C (v i)) : ∀ᵐ w ∂π, C w := by
  have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => π) i
  rw [← hm.map_eq]
  exact (ae_map_iff hm.measurable.aemeasurable hC).2 h

/-- The probability that the labels `1, …, N` all miss a set. -/
theorem measure_forall_miss_le {U : Set E} (hU : MeasurableSet U) (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ => π) {v | ∀ j, j ≠ 0 → v j ∉ U} ≤ π Uᶜ ^ N := by
  have hsub : {v : ℕ → E | ∀ j, j ≠ 0 → v j ∉ U}
      ⊆ Set.pi (Finset.Ico 1 (N + 1) : Set ℕ) fun _ => Uᶜ := fun v hv j hj =>
    hv j (by have := (Finset.mem_Ico.1 (Finset.mem_coe.1 hj)).1; omega)
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Measure.infinitePi_pi _ fun _ _ => hU.compl, Finset.prod_const, Nat.card_Ico,
    Nat.add_sub_cancel]

/-- A set of positive mass is hit by a label `j ≠ 0`. -/
theorem ae_exists_hit {U : Set E} (hU : MeasurableSet U) (h : π U ≠ 0) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), ∃ j, j ≠ 0 ∧ v j ∈ U := by
  have hlt : π Uᶜ < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h1 => h ?_
    exact (prob_compl_eq_one_iff hU).1 h1
  have h0 : (Measure.infinitePi fun _ : ℕ => π) {v | ∀ j, j ≠ 0 → v j ∉ U} = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (measure_forall_miss_le hU)) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with v hv
  simpa only [mem_ofPred_eq, not_forall, not_not, exists_prop] using hv

theorem ae_hit_of_mem {U : Set E} (hU : MeasurableSet U) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), v 0 ∈ U → ∃ j, j ≠ 0 ∧ v j ∈ U := by
  by_cases h : π U = 0
  · filter_upwards [ae_eval_infinitePi (measure_eq_zero_iff_ae_notMem.1 h) 0] with v hv hv'
    exact absurd hv' hv
  · exact (ae_exists_hit hU h).mono fun v hv _ => hv

/-- **The sequence comes back to every open set that contains its first vector.** -/
theorem ae_exists_mem_open [TopologicalSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π),
      ∀ O : Set E, IsOpen O → v 0 ∈ O → ∃ j, j ≠ 0 ∧ v j ∈ O := by
  have h : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π),
      ∀ U ∈ TopologicalSpace.countableBasis E, v 0 ∈ U → ∃ j, j ≠ 0 ∧ v j ∈ U :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis E)).2 fun U hU =>
      ae_hit_of_mem (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
  filter_upwards [h] with v hv O hO h0
  obtain ⟨U, hU, h0U, hUO⟩ :=
    (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open h0 hO
  obtain ⟨j, hj, hjU⟩ := hv U hU h0U
  exact ⟨j, hj, hUO hjU⟩

end Return

/-! ## The norm from the row -/

section Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {π : Measure E} [IsProbabilityMeasure π] {Q : ℝ}

/-- `‖v 0‖²` is at most the supremum of the overlaps with the other vectors. -/
theorem ae_exists_inner_gt : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π),
    ∀ ε : ℝ, 0 < ε → ∃ j, j ≠ 0 ∧ ‖v 0‖ ^ 2 - ε < ⟪v 0, v j⟫ := by
  filter_upwards [ae_exists_mem_open (π := π)] with v hv ε hε
  refine hv {w | ‖v 0‖ ^ 2 - ε < ⟪v 0, w⟫} (isOpen_lt continuous_const (by fun_prop)) ?_
  rw [mem_ofPred_eq, real_inner_self_eq_norm_sq]
  linarith

/-- On the sphere `‖v‖² = Q` the array is almost surely in `NearRow Q`. -/
theorem ae_gram_mem_nearRow (h : ∀ᵐ w ∂π, ‖w‖ ^ 2 = Q) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), gram v ∈ NearRow Q := by
  filter_upwards [ae_exists_inner_gt (π := π), ae_all_iff.2 (ae_eval_infinitePi h)] with v hv hQ
  refine ⟨fun j hj => ?_, fun n => ?_⟩
  · rw [gram_ne hj.symm]
    exact (le_abs_self _).trans (abs_inner_le_of_sq (hQ 0).le (hQ j).le)
  · obtain ⟨j, hj, hlt⟩ := hv (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨j, hj, ?_⟩
    rwa [gram_ne hj.symm, ← hQ 0]

/-- The upper bound of the norms. -/
theorem ae_sq_norm_le_of_nearRow
    (h : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), gram v ∈ NearRow Q) :
    ∀ᵐ w ∂π, ‖w‖ ^ 2 ≤ Q := by
  refine ae_of_ae_eval_infinitePi (measurableSet_le (by fun_prop) measurable_const) 0 ?_
  filter_upwards [ae_exists_inner_gt (π := π), h] with v hv hR
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, hj, hlt⟩ := hv ε hε
  have hle := hR.1 j hj
  rw [gram_ne hj.symm] at hle
  linarith

theorem two_mul_inner_le (x y : E) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := norm_sub_sq_real x y
  nlinarith [sq_nonneg ‖x - y‖]

/-- The lower bound for one sequence. -/
theorem le_sq_norm_of_mem_nearRow {v : ℕ → E} (hR : gram v ∈ NearRow Q)
    (hQ : ∀ i, ‖v i‖ ^ 2 ≤ Q) : Q ≤ ‖v 0‖ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨j, hj, hlt⟩ := hR.2 n
  rw [gram_ne hj.symm] at hlt
  linarith [two_mul_inner_le (v 0) (v j), hQ j]

/-- If the array is almost surely in `NearRow Q`, then the vectors lie on the sphere. -/
theorem ae_sq_norm_of_nearRow
    (h : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), gram v ∈ NearRow Q) :
    ∀ᵐ w ∂π, ‖w‖ ^ 2 = Q := by
  have hle := ae_sq_norm_le_of_nearRow h
  refine ae_of_ae_eval_infinitePi (measurableSet_eq_fun (by fun_prop) measurable_const) 0 ?_
  filter_upwards [h, ae_all_iff.2 (ae_eval_infinitePi hle)] with v hR hQ
  exact le_antisymm (hQ 0) (le_sq_norm_of_mem_nearRow hR hQ)

end Row

/-! ## The random laws -/

section Sample

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {P : Measure α}
  [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ] {Q : ℝ}

theorem measurable_gram_snd : Measurable fun p : α × (ℕ → E) => gram p.2 :=
  measurable_gram.comp measurable_snd

theorem ae_map_mem_nearRow (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ^ 2 = Q) :
    ∀ᵐ R ∂(sampleLaw P κ).map (fun p => gram p.2), R ∈ NearRow Q := by
  refine (ae_map_iff measurable_gram_snd.aemeasurable (measurableSet_nearRow Q)).2 ?_
  refine Measure.ae_compProd_of_ae_ae (measurable_gram_snd (measurableSet_nearRow Q)) ?_
  filter_upwards [h] with a ha
  exact ae_gram_mem_nearRow ha

theorem ae_sq_norm_of_map (h : ∀ᵐ R ∂(sampleLaw P κ).map (fun p => gram p.2), R ∈ NearRow Q) :
    ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ^ 2 = Q := by
  have h1 := (ae_map_iff measurable_gram_snd.aemeasurable (measurableSet_nearRow Q)).1 h
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
  exact ae_sq_norm_of_nearRow ha

end Sample

end KacSpinGlass.Limit.ArrayNorm

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set Assembly
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-- Two random laws with the same law of the array live on the same sphere. -/
theorem sphere_of_arrayLaw {α α' E E' : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [SecondCountableTopology E']
    [MeasurableSpace E'] [BorelSpace E'] {P : Measure α} [IsProbabilityMeasure P]
    {P' : Measure α'} [IsProbabilityMeasure P'] {κ : Kernel α E} [IsMarkovKernel κ]
    {κ' : Kernel α' E'} [IsMarkovKernel κ'] {Q : ℝ}
    (hlaw : (sampleLaw P κ).map (fun p => gram p.2) = (sampleLaw P' κ').map fun p => gram p.2)
    (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ^ 2 = Q) : ∀ᵐ a ∂P', ∀ᵐ v ∂κ' a, ‖v‖ ^ 2 = Q :=
  ArrayNorm.ae_sq_norm_of_map (hlaw ▸ ArrayNorm.ae_map_mem_nearRow h)

variable {E Ω₀ Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω₀]
  [MeasurableSpace Γ] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} {β Q : ℝ} {Y : E → Γ → ℝ}

set_option linter.unusedVariables false in
/-- If the reweighted law lives on a sphere, then so does the law itself. -/
theorem sphere_of_tilt (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (h : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q,
      ‖v‖ ^ 2 = Q) : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q := by
  have := hY.prob
  have h1 : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂G q.1, ‖v‖ ^ 2 = Q := by
    filter_upwards [h] with q hq
    have hy : Measurable fun v => Y v q.2 := hY.meas.comp (measurable_id.prodMk measurable_const)
    exact (tiltMeasure_eq_zero_iff (isTiltWeight_radial β) hy).1 hq
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with ω hω
  exact hω.exists.choose_spec

/-- **From a cavity system on the sphere to the cascade law.** As `hasCascadeLaw_of_cavity`, with
the sphere known instead of the energy. -/
theorem hasCascadeLaw_of_sphere [CompleteSpace E] (hY : IsGaussField β γ Y)
    (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ}
    {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)}
    {C : ℝ → ℝ → ℝ → ℝ} (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
    (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
    (hsph : ∀ᵐ q ∂Q₀.prod γ,
      ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q, ‖v‖ ^ 2 = Q) :
    IsExchArray 1 (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas) (fun p => gram p.2)
      ∧ HasCascadeLaw (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas) (fun p => gram p.2) μ := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  constructor
  · rw [gram_eq_gramK]
    refine isExchArray_gramK zero_le_one zero_le_one ?_
    filter_upwards [hspin.ball] with q hq
    filter_upwards [hq] with v hv
    rw [one_mul]
    exact (sq_norm_mem hv).2
  · have hpos : Q₀ {ω | G ω (sphereSet E Q) ≠ 0} ≠ 0 := fun h0 => by
      obtain ⟨ω, h1, h2⟩ := ((ae_sphere_ne_zero hY hG hsph).and
        (measure_eq_zero_iff_ae_notMem.1 h0)).exists
      exact h2 h1
    have h := cascade_sphereLaw hY hG hs hspin ⟨le_rfl, hs.top_mem.2⟩ hpos
    rw [sphereLaw_eq_cavityLaw hY hG hsph] at h
    exact Assembly.HasCascadeLaw.of_covArr hs.beta_pos h

end KacSpinGlass.Limit
