-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Convergence in distribution of random probability measures

`tendsto_random_law`: let `ν i` and `ν` be random probability measures on a metrizable space `Y`
which give full mass to one compact set `K`, and let `𝒜` be a set of continuous functions that
contains `1`, is closed under products and separates the points of `K`. If all moments
`E ∏ j, ∫ f j ∂ν i`, `f j ∈ 𝒜`, converge to those of `ν`, then `ν i` converges to `ν` in
distribution, as a random element of the space of probability measures on `Y`.

Proof. The probability measures on `K` are a compact space, and the products of the evaluations
`ρ ↦ ∫ f ∂ρ`, `f ∈ 𝒜`, separate its points, by the Stone–Weierstrass theorem on `K`. So their linear
span is dense in the continuous functions, by the Stone–Weierstrass theorem on this space.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

/-! ## A multiplicative set of functions that separates points -/

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The linear span of a multiplicative set of continuous functions that separates points is
dense. -/
theorem mem_closure_span_of_separates {S : Submonoid C(X, ℝ)}
    (hS : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y) (f : C(X, ℝ)) :
    f ∈ closure (Submodule.span ℝ (S : Set C(X, ℝ)) : Set C(X, ℝ)) := by
  have h1 : (Algebra.adjoin ℝ (S : Set C(X, ℝ))).SeparatesPoints := fun x y hxy => by
    obtain ⟨g, hg, h⟩ := hS x y hxy
    exact ⟨g, ⟨g, Algebra.subset_adjoin hg, rfl⟩, h⟩
  have h2 := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ h1 f
  have h3 : Subalgebra.toSubmodule (Algebra.adjoin ℝ (S : Set C(X, ℝ))) =
      Submodule.span ℝ (S : Set C(X, ℝ)) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
  rw [← h3]
  exact h2

/-- The mean of a continuous function of a random point. -/
theorem integrable_comp_of_compact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {x : Ω → X} {f : C(X, ℝ)}
    (h : AEStronglyMeasurable (fun ω => f (x ω)) P) : Integrable (fun ω => f (x ω)) P :=
  Integrable.of_bound h ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm (x ω))

/-- The mean of a continuous function of a random point is a contraction. -/
theorem abs_integral_comp_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → X} {f g : C(X, ℝ)}
    (hf : AEStronglyMeasurable (fun ω => f (x ω)) P)
    (hg : AEStronglyMeasurable (fun ω => g (x ω)) P) :
    |∫ ω, f (x ω) ∂P - ∫ ω, g (x ω) ∂P| ≤ dist f g := by
  rw [← integral_sub (integrable_comp_of_compact hf) (integrable_comp_of_compact hg),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist f g)
    (Eventually.of_forall fun ω => ?_)).trans (by simp)
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (x ω)

/-- If `f ∘ x` is measurable for all `f` in a multiplicative set of functions that separates points,
then for all continuous `f`. -/
theorem aestronglyMeasurable_of_separates {S : Submonoid C(X, ℝ)}
    (hS : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → X} (h : ∀ f ∈ S, AEStronglyMeasurable (fun ω => f (x ω)) P) (f : C(X, ℝ)) :
    AEStronglyMeasurable (fun ω => f (x ω)) P := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_span_of_separates hS f)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω => u n (x ω)) (fun n => ?_)
    (Eventually.of_forall fun ω =>
      ((continuous_eval_const (x ω)).tendsto f).comp hlim)
  refine Submodule.span_induction (p := fun g _ => AEStronglyMeasurable (fun ω => g (x ω)) P)
    h ?_ ?_ ?_ (hu n)
  · exact aestronglyMeasurable_const
  · exact fun g g' _ _ hg hg' => hg.add hg'
  · exact fun c g _ hg => hg.const_smul c

variable {ι : Type*} {l : Filter ι} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
  {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {x' : ∀ i, Ω' i → X} {x : Ω → X}

/-- Random points of a compact space converge in distribution if the means of all functions of a
multiplicative set that separates points converge. -/
theorem tendsto_integral_of_separates {S : Submonoid C(X, ℝ)}
    (hS : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (hm' : ∀ i, ∀ f ∈ S, AEStronglyMeasurable (fun ω => f (x' i ω)) (P' i))
    (hm : ∀ f ∈ S, AEStronglyMeasurable (fun ω => f (x ω)) P)
    (h : ∀ f ∈ S, Tendsto (fun i => ∫ ω, f (x' i ω) ∂P' i) l (𝓝 (∫ ω, f (x ω) ∂P)))
    (f : C(X, ℝ)) : Tendsto (fun i => ∫ ω, f (x' i ω) ∂P' i) l (𝓝 (∫ ω, f (x ω) ∂P)) := by
  have m' := fun i => aestronglyMeasurable_of_separates hS (hm' i)
  have m := aestronglyMeasurable_of_separates hS hm
  have key : ∀ g ∈ Submodule.span ℝ (S : Set C(X, ℝ)),
      Tendsto (fun i => ∫ ω, g (x' i ω) ∂P' i) l (𝓝 (∫ ω, g (x ω) ∂P)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simpa using tendsto_const_nhds
    | add g g' _ _ hg hg' =>
      simp only [ContinuousMap.add_apply, integral_add (integrable_comp_of_compact (m g))
        (integrable_comp_of_compact (m g')), fun i => integral_add
        (integrable_comp_of_compact (m' i g)) (integrable_comp_of_compact (m' i g'))]
      exact hg.add hg'
    | smul c g _ hg =>
      simp only [ContinuousMap.smul_apply, integral_smul]
      exact hg.const_smul c
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 (mem_closure_span_of_separates hS f) (ε / 3)
    (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (key g hg) (ε / 3) (by positivity)] with i hi
  have h1 := abs_integral_comp_sub_le (m' i f) (m' i g)
  have h2 := abs_integral_comp_sub_le (m f) (m g)
  rw [Real.dist_eq] at hi ⊢
  rw [abs_lt] at hi ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [hi.1, hi.2, h1.1, h1.2, h2.1, h2.2]

end Compact

/-! ## Products of evaluations on the space of probability measures -/

section Evaluations

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]

/-- The evaluation `ρ ↦ ∫ f ∂ρ`. -/
noncomputable def evalLaw [OpensMeasurableSpace X] (f : C(X, ℝ)) : C(ProbabilityMeasure X, ℝ) :=
  ⟨fun ρ => ∫ y, f y ∂(ρ : Measure X), ProbabilityMeasure.continuous_integral_continuousMap f⟩

/-- The products of evaluations of functions from `S`. -/
noncomputable def evalProducts [OpensMeasurableSpace X] (S : Submonoid C(X, ℝ)) :
    Submonoid C(ProbabilityMeasure X, ℝ) :=
  Submonoid.closure (evalLaw '' (S : Set C(X, ℝ)))

theorem exists_eq_prod_of_mem_evalProducts [OpensMeasurableSpace X] {S : Submonoid C(X, ℝ)}
    {F : C(ProbabilityMeasure X, ℝ)} (hF : F ∈ evalProducts S) :
    ∃ (r : ℕ) (f : Fin r → C(X, ℝ)), (∀ j, f j ∈ S) ∧ F = ∏ j, evalLaw (f j) := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨f, hf, rfl⟩ := hF
    exact ⟨1, fun _ => f, fun _ => hf, by simp⟩
  | one => exact ⟨0, fun _ => 1, fun j => j.elim0, by simp⟩
  | mul F F' _ _ hF hF' =>
    obtain ⟨r, f, hf, rfl⟩ := hF
    obtain ⟨r', f', hf', rfl⟩ := hF'
    refine ⟨r + r', Fin.append f f', fun j => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]
        exact hf i
      · rw [Fin.append_right]
        exact hf' i
    · simp [Fin.prod_univ_add]

/-- The products of evaluations separate the probability measures on `X`. -/
theorem evalProducts_separates [HasOuterApproxClosed X] [BorelSpace X] {S : Submonoid C(X, ℝ)}
    (hS : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y) (ρ ρ' : ProbabilityMeasure X) (h : ρ ≠ ρ') :
    ∃ F ∈ evalProducts S, F ρ ≠ F ρ' := by
  by_contra hc
  push Not at hc
  refine h (ProbabilityMeasure.toMeasure_injective
    (ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_))
  have h1 : ∀ g ∈ S, ∫ y, g y ∂(ρ : Measure X) = ∫ y, g y ∂(ρ' : Measure X) := fun g hg =>
    hc (evalLaw g) (Submonoid.subset_closure ⟨g, hg, rfl⟩)
  have h2 := tendsto_integral_of_separates (l := (⊤ : Filter Unit)) (P' := fun _ => (ρ : Measure X))
    (P := (ρ' : Measure X)) (x' := fun _ => id) (x := id) hS
    (fun _ g _ => g.continuous.measurable.aestronglyMeasurable)
    (fun g _ => g.continuous.measurable.aestronglyMeasurable)
    (fun g hg => by simpa only [id, h1 g hg] using tendsto_const_nhds) f.toContinuousMap
  exact tendsto_nhds_unique tendsto_const_nhds h2

end Evaluations

/-! ## Measures with full mass on a compact set -/

section Lift

variable {Y : Type*} [MeasurableSpace Y] {K : Set Y}

/-- A probability measure with full mass on `K` is the image of a probability measure on `K`. -/
theorem exists_map_subtype_eq (hK : MeasurableSet K) {μ : ProbabilityMeasure Y}
    (h : (μ : Measure Y) K = 1) : ∃ ρ : ProbabilityMeasure K, ρ.map Subtype.val = μ := by
  have h1 : IsProbabilityMeasure ((μ : Measure Y).comap ((↑) : K → Y)) :=
    ⟨by rw [(MeasurableEmbedding.subtype_coe hK).comap_apply, image_univ, Subtype.range_coe, h]⟩
  refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
  change ((μ : Measure Y).comap ((↑) : K → Y)).map ((↑) : K → Y) = μ
  rw [map_comap_subtype_coe hK]
  exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hK).2 h)

theorem nonempty_probabilityMeasure (hK : MeasurableSet K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → ProbabilityMeasure Y}
    (h : ∀ᵐ ω ∂P, (ν ω : Measure Y) K = 1) : Nonempty (ProbabilityMeasure K) := by
  obtain ⟨ω, hω⟩ := h.exists
  exact ⟨(exists_map_subtype_eq hK hω).choose⟩

/-- A choice of a probability measure on `K` whose image is `μ`. -/
noncomputable def liftLaw (K : Set Y) [Nonempty (ProbabilityMeasure K)]
    (μ : ProbabilityMeasure Y) : ProbabilityMeasure K :=
  Function.invFun (fun ρ : ProbabilityMeasure K => ρ.map Subtype.val) μ

variable [Nonempty (ProbabilityMeasure K)]

theorem map_liftLaw (hK : MeasurableSet K) {μ : ProbabilityMeasure Y}
    (h : (μ : Measure Y) K = 1) : (liftLaw K μ).map Subtype.val = μ :=
  Function.invFun_eq (exists_map_subtype_eq hK h)

variable [TopologicalSpace Y] [OpensMeasurableSpace Y]

theorem integral_liftLaw (hK : MeasurableSet K) {μ : ProbabilityMeasure Y}
    (h : (μ : Measure Y) K = 1) (f : C(Y, ℝ)) :
    ∫ y : K, f y ∂(liftLaw K μ : Measure K) = ∫ y, f y ∂(μ : Measure Y) := by
  conv_rhs => rw [← map_liftLaw hK h, ProbabilityMeasure.toMeasure_map]
  exact (integral_map measurable_subtype_coe.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

end Lift

/-! ## The convergence theorem -/

section Main

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The restrictions to `K` of the functions of a multiplicative set. -/
noncomputable def restrictSubmonoid (𝒜 : Submonoid C(Y, ℝ)) (K : Set Y) : Submonoid C(K, ℝ) :=
  𝒜.map (ContinuousMap.compMonoidHom' ⟨((↑) : K → Y), continuous_subtype_val⟩)

omit [MeasurableSpace Y] in
theorem restrictSubmonoid_separates {𝒜 : Submonoid C(Y, ℝ)} {K : Set Y}
    (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ f ∈ 𝒜, f x ≠ f y) (x y : K) (hxy : x ≠ y) :
    ∃ f ∈ restrictSubmonoid 𝒜 K, f x ≠ f y := by
  obtain ⟨f, hf, hne⟩ := h x x.2 y y.2 fun h => hxy (Subtype.ext h)
  exact ⟨_, ⟨f, hf, rfl⟩, hne⟩

/-- A product of evaluations of a random law is measurable. -/
theorem measurable_prod_integral [OpensMeasurableSpace Y] {Ω : Type*} [MeasurableSpace Ω]
    {ν : Ω → ProbabilityMeasure Y} (hν : Measurable ν) {r : ℕ} (f : Fin r → C(Y, ℝ)) :
    Measurable fun ω => ∏ j, ∫ y, f j y ∂(ν ω : Measure Y) := by
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  let κ : Kernel Ω Y := ⟨fun ω => (ν ω : Measure Y), measurable_subtype_coe.comp hν⟩
  exact ((f j).continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

variable [OpensMeasurableSpace Y] {K : Set Y} [CompactSpace K] [Nonempty (ProbabilityMeasure K)]

/-- A product of evaluations of the lifted random law. -/
theorem prod_evalLaw_liftLaw (hK : MeasurableSet K) {r : ℕ} (f : Fin r → C(Y, ℝ))
    {μ : ProbabilityMeasure Y} (h : (μ : Measure Y) K = 1) :
    (∏ j, evalLaw ((f j).comp ⟨((↑) : K → Y), continuous_subtype_val⟩)) (liftLaw K μ) =
      ∏ j, ∫ y, f j y ∂(μ : Measure Y) := by
  rw [ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun j _ => integral_liftLaw hK h (f j)

omit [Nonempty (ProbabilityMeasure K)] in
theorem exists_eq_prod_of_mem_restrict {𝒜 : Submonoid C(Y, ℝ)}
    {F : C(ProbabilityMeasure K, ℝ)} (hF : F ∈ evalProducts (restrictSubmonoid 𝒜 K)) :
    ∃ (r : ℕ) (f : Fin r → C(Y, ℝ)), (∀ j, f j ∈ 𝒜) ∧
      F = ∏ j, evalLaw ((f j).comp ⟨((↑) : K → Y), continuous_subtype_val⟩) := by
  obtain ⟨r, g, hg, rfl⟩ := exists_eq_prod_of_mem_evalProducts hF
  choose f hf hfg using hg
  exact ⟨r, f, hf, Finset.prod_congr rfl fun j _ => by rw [← hfg j]; rfl⟩

end Main

/-- **Convergence in distribution of random laws from their moments.** The random probability
measures `ν' i` and `ν` on `Y` have full mass on a compact set `K`, almost surely. The set `𝒜` of
continuous functions contains `1`, is closed under products, and separates the points of `K`. If
the moments `E ∏ j, ∫ f j ∂ν' i` converge to `E ∏ j, ∫ f j ∂ν` for all finite families in `𝒜`,
then `E Ψ(ν' i) → E Ψ(ν)` for every bounded continuous `Ψ` on the space of probability measures. -/
theorem tendsto_random_law {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K)
    {ι : Type*} {l : Filter ι} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
    {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν' : ∀ i, Ω' i → ProbabilityMeasure Y} {ν : Ω → ProbabilityMeasure Y}
    (hm' : ∀ i, Measurable (ν' i)) (hm : Measurable ν)
    (hK' : ∀ i, ∀ᵐ ω ∂P' i, (ν' i ω : Measure Y) K = 1) (hKν : ∀ᵐ ω ∂P, (ν ω : Measure Y) K = 1)
    (𝒜 : Submonoid C(Y, ℝ)) (hsep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ f ∈ 𝒜, f x ≠ f y)
    (h : ∀ (r : ℕ) (f : Fin r → C(Y, ℝ)), (∀ j, f j ∈ 𝒜) →
      Tendsto (fun i => ∫ ω, ∏ j, ∫ y, f j y ∂(ν' i ω : Measure Y) ∂P' i) l
        (𝓝 (∫ ω, ∏ j, ∫ y, f j y ∂(ν ω : Measure Y) ∂P)))
    (Ψ : ProbabilityMeasure Y →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, Ψ (ν' i ω) ∂P' i) l (𝓝 (∫ ω, Ψ (ν ω) ∂P)) := by
  have hKm := hK.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty (ProbabilityMeasure K) := nonempty_probabilityMeasure hKm hKν
  let Φ : C(ProbabilityMeasure K, ℝ) := ⟨fun ρ => Ψ (ρ.map Subtype.val),
    Ψ.continuous.comp (ProbabilityMeasure.continuous_map continuous_subtype_val)⟩
  have h1 : ∀ i, ∫ ω, Φ (liftLaw K (ν' i ω)) ∂P' i = ∫ ω, Ψ (ν' i ω) ∂P' i := fun i =>
    integral_congr_ae ((hK' i).mono fun ω hω => congrArg Ψ (map_liftLaw hKm hω))
  have h2 : ∫ ω, Φ (liftLaw K (ν ω)) ∂P = ∫ ω, Ψ (ν ω) ∂P :=
    integral_congr_ae (hKν.mono fun ω hω => congrArg Ψ (map_liftLaw hKm hω))
  simp only [← h1, ← h2]
  refine tendsto_integral_of_separates (S := evalProducts (restrictSubmonoid 𝒜 K))
    (evalProducts_separates (restrictSubmonoid_separates hsep)) ?_ ?_ ?_ Φ
  · intro i F hF
    obtain ⟨r, f, hf, rfl⟩ := exists_eq_prod_of_mem_restrict hF
    exact (measurable_prod_integral (hm' i) f).aestronglyMeasurable.congr
      ((hK' i).mono fun ω hω => (prod_evalLaw_liftLaw hKm f hω).symm)
  · intro F hF
    obtain ⟨r, f, hf, rfl⟩ := exists_eq_prod_of_mem_restrict hF
    exact (measurable_prod_integral hm f).aestronglyMeasurable.congr
      (hKν.mono fun ω hω => (prod_evalLaw_liftLaw hKm f hω).symm)
  · intro F hF
    obtain ⟨r, f, hf, rfl⟩ := exists_eq_prod_of_mem_restrict hF
    rw [integral_congr_ae (hKν.mono fun ω hω => prod_evalLaw_liftLaw hKm f hω)]
    refine (h r f hf).congr fun i => ?_
    exact (integral_congr_ae ((hK' i).mono fun ω hω => prod_evalLaw_liftLaw hKm f hω)).symm

/-- The measurability hypothesis of `tendsto_random_law` in terms of the masses of Borel sets. -/
theorem measurable_random_law {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {ν : Ω → ProbabilityMeasure Y}
    (h : ∀ B, MeasurableSet B → Measurable fun ω => (ν ω : Measure Y) B) : Measurable ν :=
  (Measure.measurable_of_measurable_coe _ h).subtype_mk

end KacSpinGlass.Limit
