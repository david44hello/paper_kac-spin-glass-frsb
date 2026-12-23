-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Limit.QuenchedRandomLaw
public import KacSpinGlass.Limit.QuenchedTests

/-!
# Theorem 1.2(b): convergence in distribution of the random law of the overlap arrays

For a sequence of Kac systems whose overlap arrays converge to the cascade array, for every finite
number of replicas (`ConvergesToCascade`), the random law of the overlap arrays of i.i.d. replicas
in `p` windows converges in distribution, as a random element of the space of probability measures
on `Ω^p`, to the `p`-fold repetition of the law of the overlap array of i.i.d. vectors from the
directing measure of the cascade array (`tendsto_overlapArrayLaw`).

Proof. A moment `E ∏ l, ∫ T l ∂ν` of the random law is an average over more replicas. So the
moments converge, and they are the moments of the limit, since disjoint blocks of i.i.d. vectors are
independent. All arrays have entries in `[-1, 1]`, a compact set, and `tendsto_random_law` applies.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

/-! ## The law of the overlap array of i.i.d. vectors -/

section Vectors

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {p : ℕ}

/-- The law of the repeated overlap array as an image of the law of the vectors. -/
theorem diagLaw_vectorArrayLaw (p : ℕ) (ρ : Measure E) [IsProbabilityMeasure ρ] :
    (diagLaw p (vectorArrayLaw ρ) : Measure (Fin p → Arr)) =
      (Measure.infinitePi fun _ : ℕ => ρ).map fun v _ => gram v :=
  Measure.map_map (by fun_prop) measurable_gram_vectors

theorem measurable_gram_repeat (p : ℕ) :
    Measurable fun (v : ℕ → E) (_ : Fin p) => gram v :=
  Measurable.of_eval fun _ => measurable_gram_vectors

theorem integral_diagLaw (ρ : Measure E) [IsProbabilityMeasure ρ] {F : (Fin p → Arr) → ℝ}
    (hF : Measurable F) : ∫ y, F y ∂(diagLaw p (vectorArrayLaw ρ) : Measure (Fin p → Arr)) =
      ∫ v, F (fun _ => gram v) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  rw [diagLaw_vectorArrayLaw]
  exact integral_map (measurable_gram_repeat p).aemeasurable hF.aestronglyMeasurable

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]

/-- The quenched law of the array is a random element of the space of probability measures. -/
theorem measurable_diagLaw (p : ℕ) :
    Measurable fun ω => diagLaw p (vectorArrayLaw (G ω)) := by
  refine Measurable.subtype_mk ?_
  exact (Measure.measurable_map _ (by fun_prop)).comp
    ((Measure.measurable_map _ measurable_gram_vectors).comp (iidKernel G).measurable)

end Vectors

/-! ## Full mass on the arrays with entries in `[-1, 1]` -/

section Mass

theorem measurableSet_boundedArrays (p : ℕ) : MeasurableSet (boundedArrays p) :=
  isCompact_boundedArrays.measurableSet

theorem overlapArrayLaw_boundedArrays {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}
    (H : (S → Bool) → ℝ) (D : Fin p → Finset S) :
    (overlapArrayLaw H D : Measure (Fin p → Arr)) (boundedArrays p) = 1 := by
  have h : windowArrays D ⁻¹' boundedArrays p = univ :=
    eq_univ_of_forall fun σ j a b => ident_abs_overlap_le (D j) (σ a) (σ b)
  refine (Measure.map_apply (measurable_windowArrays D) (measurableSet_boundedArrays p)).trans ?_
  rw [h, measure_univ]

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]
  {μ : Measure ℝ} {J : ∀ n, Λ n → ℝ} {β : ℝ} {p : ℕ} {D : ∀ n, Fin p → Finset (Λ n)}

/-- The amount by which `|t|` exceeds `1`, cut off at `1`. -/
noncomputable def excess (t : ℝ) : ℝ := min (max (|t| - 1) 0) 1

theorem excess_nonneg (t : ℝ) : 0 ≤ excess t := le_min (le_max_right _ _) zero_le_one

theorem excess_eq_zero {t : ℝ} : excess t = 0 ↔ |t| ≤ 1 := by
  rw [excess, min_eq_iff]
  simp only [max_eq_right_iff, one_ne_zero, false_and, or_false, sub_nonpos]
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [max_eq_right (by linarith)]; exact zero_le_one⟩⟩

theorem continuous_excess : Continuous excess := by
  unfold excess
  fun_prop

/-- The entries of the limit array are in `[-1, 1]`, since the overlaps are. -/
theorem _root_.KacSpinGlass.ConvergesToCascade.ae_abs_le [IsProbabilityMeasure (cascadeLaw 1 μ)]
    (h : ConvergesToCascade μ J β D) (j : Fin p) (a b : ℕ) :
    ∀ᵐ U ∂cascadeLaw 1 μ, |U a b| ≤ 1 := by
  have hc := continuous_excess
  have h1 := h (max a b + 1) (fun x => excess (x j ⟨a, by omega⟩ ⟨b, by omega⟩)) (by fun_prop)
  have h2 : ∀ n (σ : Fin (max a b + 1) → Λ n → Bool),
      excess (overlapMatrix (D n j) σ ⟨a, by omega⟩ ⟨b, by omega⟩) = 0 := fun n σ =>
    excess_eq_zero.2 (ident_abs_overlap_le _ _ _)
  simp only [h2, ident_kacMoment_const] at h1
  have h3 : ∫ U, excess (U a b) ∂cascadeLaw 1 μ = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h4 : Integrable (fun U : Arr => excess (U a b)) (cascadeLaw 1 μ) :=
    Integrable.of_bound (hc.measurable.comp (by fun_prop)).aestronglyMeasurable 1
      (Eventually.of_forall fun U => by
        rw [Real.norm_of_nonneg (excess_nonneg _)]
        exact min_le_right _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun U => excess_nonneg _) h4).1 h3] with U hU
  exact excess_eq_zero.1 hU

end Mass

/-! ## The directing measure -/

section Directing

variable {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure ℝ} {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]

theorem measurable_gram_sample : Measurable fun q : Ω₀ × (ℕ → E) => gram q.2 :=
  measurable_gram_vectors.comp measurable_snd

theorem _root_.KacSpinGlass.IsDirectingMeasure.isProbabilityMeasure
    (hG : IsDirectingMeasure μ Q₀ G) :
    IsProbabilityMeasure (cascadeLaw 1 μ) := by
  rw [← hG]
  exact (Measure.isProbabilityMeasure_map_iff measurable_gram_sample.aemeasurable).2 inferInstance

/-- An integral for the cascade array is the mean of an integral for i.i.d. vectors. -/
theorem _root_.KacSpinGlass.IsDirectingMeasure.integral_eq (hG : IsDirectingMeasure μ Q₀ G)
    {Φ : Arr → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) :
    ∫ U, Φ U ∂cascadeLaw 1 μ =
      ∫ ω, ∫ v, Φ (gram v) ∂(Measure.infinitePi fun _ : ℕ => G ω) ∂Q₀ := by
  rw [← hG, integral_map measurable_gram_sample.aemeasurable hΦ.aestronglyMeasurable]
  refine Measure.integral_compProd (f := fun q : Ω₀ × (ℕ → E) => Φ (gram q.2)) ?_
  exact Integrable.of_bound (hΦ.comp measurable_gram_sample).aestronglyMeasurable B
    (Eventually.of_forall fun q => hB _)

/-- The quenched law of the array has full mass on the arrays with entries in `[-1, 1]`. -/
theorem _root_.KacSpinGlass.IsDirectingMeasure.ae_boundedArrays (hG : IsDirectingMeasure μ Q₀ G)
    {p : ℕ}
    (h : ∀ (_ : Fin p) (a b : ℕ), ∀ᵐ U ∂cascadeLaw 1 μ, |U a b| ≤ 1) :
    ∀ᵐ ω ∂Q₀, (diagLaw p (vectorArrayLaw (G ω)) : Measure (Fin p → Arr)) (boundedArrays p) = 1 := by
  have h1 : ∀ᵐ U ∂cascadeLaw 1 μ, ∀ (_ : Fin p) (a b : ℕ), |U a b| ≤ 1 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun b => h j a b
  rw [← hG] at h1
  have h2 := Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_gram_sample.aemeasurable h1)
  filter_upwards [h2] with ω hω
  rw [diagLaw_vectorArrayLaw, Measure.map_apply (measurable_gram_repeat p)
    (measurableSet_boundedArrays p), ← mem_ae_iff_prob_eq_one
    (measurable_gram_repeat p (measurableSet_boundedArrays p))]
  exact hω

/-- The moments of the quenched law of the cascade array. -/
theorem _root_.KacSpinGlass.IsDirectingMeasure.integral_prod (hG : IsDirectingMeasure μ Q₀ G)
    {p r m : ℕ}
    (T : Fin r → (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ) :
    ∫ ω, ∏ l, ∫ y, T l (fun j => block m (y j))
        ∂(diagLaw p (vectorArrayLaw (G ω)) : Measure (Fin p → Arr)) ∂Q₀ =
      ∫ U, prodTest T (fun _ => block (r * m) U) ∂cascadeLaw 1 μ := by
  have h1 : Measurable fun U : Arr => prodTest T fun _ => block (r * m) U :=
    (continuous_prodTest T).measurable.comp (by unfold block; fun_prop)
  rw [hG.integral_eq h1 fun R => abs_prodTest_le T _]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine Eq.trans ?_ (integral_prodTest_gram T (G ω)).symm
  refine Finset.prod_congr rfl fun l _ => ?_
  exact integral_diagLaw (G ω) (F := fun y => T l fun j => block m (y j))
    ((T l).continuous.measurable.comp (by unfold block; fun_prop))

end Directing

/-! ## The convergence theorem -/

section Systems

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]

/-- Theorem 1.2(b), first part, for an arbitrary parameter `μ` of the cascade array: the hypotheses
on `μ` are not needed. -/
theorem tendsto_overlapArrayLaw_of_directing {μ : Measure ℝ} {J : ∀ n, Λ n → ℝ} {β : ℝ} {p : ℕ}
    {D : ∀ n, Fin p → Finset (Λ n)} (h : ConvergesToCascade μ J β D) {Ω₀ E : Type}
    [MeasurableSpace Ω₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Q₀ : Measure Ω₀}
    [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ (overlapArrayLaw (gaussHam (kacCoeff (J n) β) g) (D n))
        ∂stdGaussian (Λ n × Λ n)) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) := by
  have := hG.isProbabilityMeasure
  refine tendsto_random_law (P' := fun n => stdGaussian (Λ n × Λ n))
    (ν' := fun n g => overlapArrayLaw (gaussHam (kacCoeff (J n) β) g) (D n))
    (isCompact_boundedArrays (p := p)) (fun n => measurable_overlapArrayLaw (J n) β (D n))
    (measurable_diagLaw p)
    (fun n => Eventually.of_forall fun g => overlapArrayLaw_boundedArrays _ _)
    (hG.ae_boundedArrays h.ae_abs_le) (blockTests p)
    (fun x _ y _ hxy => blockTests_separates hxy) (fun r f hf => ?_) Ψ
  obtain ⟨m, T, hT⟩ := exists_common_block hf
  simp only [hT, integral_prod_overlapArrayLaw, hG.integral_prod]
  exact h (r * m) (prodTest T) (continuous_prodTest T)

set_option linter.unusedVariables false in
/-- **Theorem 1.2(b)**, first part: the random law of the overlap arrays of the `p` windows
converges in distribution, as a random element of the space of probability measures on `Ω^p`, to
the `p`-fold repetition of the quenched law of the cascade array. -/
theorem tendsto_overlapArrayLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    {J : ∀ n, Λ n → ℝ} {β : ℝ} {p : ℕ} {D : ∀ n, Fin p → Finset (Λ n)}
    (h : ConvergesToCascade μ J β D) {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ (overlapArrayLaw (gaussHam (kacCoeff (J n) β) g) (D n))
        ∂stdGaussian (Λ n × Λ n)) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) :=
  tendsto_overlapArrayLaw_of_directing h hG Ψ

end Systems

end KacSpinGlass.Limit
