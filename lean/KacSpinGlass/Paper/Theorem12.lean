-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ArrayLimit
public import KacSpinGlass.Limit.CascadeFacts
public import KacSpinGlass.Limit.DiffusionExists
public import KacSpinGlass.Limit.ClusterLaw
public import KacSpinGlass.Limit.Lopatto
public import KacSpinGlass.Limit.OverlapVariance
public import KacSpinGlass.Limit.QuenchedLimit

/-!
# Theorem 1.2: convergence of the overlap arrays, the limit array, and the quenched laws

* `theorem_1_2_a`: the overlap arrays of all windows converge jointly to one cascade array.
* `theorem_1_2_a_limit`: the properties of the limit array.
* `theorem_1_2_unique`: these properties determine the law of the array.
* `theorem_1_2_directing`: the limit array has a directing measure.
* `theorem_1_2_b_quenched`, `theorem_1_2_b_variance`, `theorem_1_2_b_no_deterministic_limit`: part
  (b).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal BoundedContinuousFunction

/-- **Uniqueness of the limit array**: every exchangeable array with diagonal `1` that has the
Ghirlanda–Guerra law of the absolute value of a new overlap for `μ`, ultrametricity of the absolute values and consistent signs, and whose law
does not change when finitely many labels are flipped, has the law `cascadeLaw 1 μ`. So the
recursion that defines `cascadeLaw` describes the symmetrized Parisi cascade array of `μ`. -/
theorem theorem_1_2_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Arr} (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T μ)
    (hflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T) :
    P.map T = cascadeLaw 1 μ :=
  cascade_unique zero_le_one hμ hT h hflip

section Theorem12
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1`, `0 < c < a(d)/12`, `R n → ∞` and
`L n / R n ^ (1 + c) → ∞`. The windows are cubes whose sides tend to infinity, all inside one cube of side
`O(R n ^ (1 + c))`. The cited theorems are hypotheses. -/

-- the model
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
-- the Parisi measure and its diffusion
variable {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
  (hX : IsParisiDiffusionOf β μ u P B X)
-- cited theorems
variable (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
  (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
  (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
  (hLop : LopattoTheorem μ)
-- the sequence of tori and windows
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
  {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
  (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
  (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n), ∀ j,
    cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)

include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR

/-- The cascade array of the Parisi measure has a directing measure and the cascade law. -/
theorem parisi_cascade_facts :
    (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀) (_ : IsProbabilityMeasure Q₀)
        (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
        (∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = topPoint μ) ∧ IsDirectingMeasure μ Q₀ G) ∧
      IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1) ∧
      HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ := by
  obtain ⟨Cβ, hAL⟩ := hAL
  have hp := hμ.prob
  obtain ⟨nu, pair, C, hscal⟩ :=
    exists_scalarInput_flow (one_pos.trans hβ) hμ hX h53 h54 hLop.lopattoSupport
  have hin := sec_4_3_inputs_proof window_sync_closed deviation_closed energy_closed hd hK hβ hc hca
    Cβ hAL (∫ q, q ^ 2 ∂μ) hB1 _ (skDeviationBound_of_lemma34 h34) L R hR hLR 1 one_pos
  exact cascade_facts hscal rfl
    (fun k a ha hak S hS => Or.inl ⟨k, a, S, ha, hak, hS, rfl⟩)
    (fun k a b hab hak hbk r S hr hS => Or.inr ⟨k, a, b, r, S, hab, hak, hbk, hr, hS, rfl⟩)
    (fun a _ => continuousOn_coefOne hμ.sol hX a)
    (fun a b _ => continuousOn_coefTwo (covMeasure_ae_mem hμ.supp) hμ.sol hX a b) hin

/-- **The directing measure of the limit array**: there is a random law on the sphere of radius
`√q_β` of a Hilbert space whose i.i.d. draws have the overlap array of the cascade. The statement is
about `β` and `μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_2_directing :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀) (_ : IsProbabilityMeasure Q₀)
      (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
      (∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = topPoint μ) ∧ IsDirectingMeasure μ Q₀ G :=
  (parisi_cascade_facts hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR).1

/-- **Theorem 1.2 (a), "in particular"**: the limit array is exchangeable; it has the
Ghirlanda–Guerra law of the absolute value of a new overlap, ultrametricity of the absolute values and consistent signs (`HasCascadeLaw`); its
law does not change when finitely many labels are flipped (with these properties it is unique, see
`theorem_1_2_unique`); for
`0 < q < q_β` the clusters `|R_ij| > q` are the exchangeable random partition with parameters
`(μ_β([0,q]), 0)`; at `q = 0` there is a single cluster; and the support of `μ_β` is `[0, q_β]`.

Lean proves the law of the partition. That its ranked block frequencies have the law
`PD(μ_β([0,q]), 0)` is a classical theorem, and it is not formalized. The statement is about `β` and
`μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_2_a_limit :
    IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1) ∧
    HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ ∧
    (∀ s : ℕ → Bool, {i | s i = false}.Finite →
      (cascadeInputLaw μ).map (fun w => flipArr s (cascadeArray 1 w)) = cascadeLaw 1 μ) ∧
    (∀ q ∈ Ioo 0 (topPoint μ), (∀ᵐ U ∂cascadeLaw 1 μ, Equivalence (SameCluster q U)) ∧
      ∀ (n k : ℕ), 1 ≤ n → ∀ c : Fin n → Fin k, Function.Surjective c →
        (cascadeLaw 1 μ).real {U | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j}
          = samplingFormula (μ.real (Icc 0 q)) c) ∧
    (∀ᵐ U ∂cascadeLaw 1 μ, ∀ i j, SameCluster 0 U i j) ∧
    topPoint μ ∈ Ioo (0 : ℝ) 1 ∧ μ.support = Icc 0 (topPoint μ) := by
  have hp := hμ.prob
  obtain ⟨-, hex, hcas⟩ :=
    parisi_cascade_facts hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
  have hsupp := hLop.lopattoSupport
  refine ⟨hex, hcas, fun s _ => cascadeArray_flip s, fun q hq => ?_, single_cluster hμ.supp
      hLop.no_atom_zero, hsupp.1, hsupp.2⟩
  have h := clusters_law hμ.supp (q := q) ⟨hq.1.le, hq.2.trans hsupp.1.2⟩
  have hIcc : μ.real (Iic q) = μ.real (Icc 0 q) := by
    refine measureReal_congr ?_
    filter_upwards [hμ.supp] with t ht
    exact propext ⟨fun h => ⟨ht.1, h⟩, fun h => h.2⟩
  rw [hIcc] at h
  exact h

include hs hdiam

/-- **Theorem 1.2 (a)**: for every finite number `m` of replicas the overlap arrays in the `p`
windows converge jointly in law to `p` copies of the same array, the cascade array of the Parisi
measure. -/
theorem theorem_1_2_a :
    ConvergesToCascade μ (fun n => kacProfile K (R n) (L n)) β fun n j => cube (x n j) (s n j) :=
  fun m T hT => thm_1_2_a_cascade hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop.lopattoSupport L R
      hR
    hLR x s hs A₀ hdiam m T hT

/-- **Theorem 1.2 (b)**, first part: the random law of the overlap arrays of the `p` windows
converges in distribution, as a random element of the space of probability measures on `Ω^p`, to
the `p`-fold repetition of the quenched law of the cascade array. -/
theorem theorem_1_2_b_quenched {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ (overlapArrayLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g)
        fun j => cube (x n j) (s n j)) ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) :=
  tendsto_overlapArrayLaw_of_directing
    (theorem_1_2_a hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR x s hs A₀ hdiam) hG Ψ

/-- One window of the family. -/
theorem converges_one_window (j : Fin p) :
    ConvergesToCascade (p := 1) μ (fun n => kacProfile K (R n) (L n)) β
      fun n _ => cube (x n j) (s n j) :=
  theorem_1_2_a hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR (fun n _ => x n j)
    (fun n _ => s n j) (fun _ => hs j) A₀
    (hdiam.mono fun _ ⟨x₀, h⟩ => ⟨x₀, fun _ => h j⟩)

/-- **Theorem 1.2 (b)**, non-self-averaging: for every bounded Borel function `ψ` whose
discontinuity set in `[0,1]` is a null set of `μ_β`, the variance over the disorder of `⟨ψ(|R¹²|)⟩`
in each window tends to a third of the variance of `ψ` under `μ_β`. -/
theorem theorem_1_2_b_variance (j : Fin p) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ M, ∀ t, |ψ t| ≤ M)
    (hcont : ∀ᵐ t ∂μ, ContinuousWithinAt ψ (Icc 0 1) t) :
    Tendsto (fun n => variance (fun g =>
        gibbsAvg (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (Fin 2) fun σ =>
          ψ |overlap (cube (x n j) (s n j)) (σ 0) (σ 1)|)
        (stdGaussian (Torus d (L n) × Torus d (L n)))) atTop (𝓝 (1 / 3 * variance ψ μ)) := by
  have hp := hμ.prob
  obtain ⟨-, hex, hcas⟩ :=
    parisi_cascade_facts hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
  exact tendsto_variance_overlap hμ.supp hcas hex (converges_one_window hd hK hβ hc hca hμ hX hAL
    h34 h53 h54 hB1 hLop L R hR hLR x s hs A₀ hdiam j) hψ hb hcont

/-- **Theorem 1.2 (b)**, last sentence: the quenched law of `|R¹²|` in a window does not converge
weakly in probability to a deterministic probability measure. -/
theorem theorem_1_2_b_no_deterministic_limit (j : Fin p) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (stdGaussian (Torus d (L n) × Torus d (L n))).real {g | ε ≤
        |gibbsAvg (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (Fin 2) (fun σ =>
          f |overlap (cube (x n j) (s n j)) (σ 0) (σ 1)|) - ∫ t, f t ∂ν|}) atTop (𝓝 0) := by
  have hp := hμ.prob
  obtain ⟨-, hex, hcas⟩ :=
    parisi_cascade_facts hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
  exact no_deterministic_limit hμ.supp hcas hex hLop.ne_dirac (converges_one_window hd hK hβ hc hca
    hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR x s hs A₀ hdiam j)

end Theorem12

end KacSpinGlass
