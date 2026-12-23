-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.JointSites
public import KacSpinGlass.Limit.QuenchedLimit
public import KacSpinGlass.Limit.SpinLawLimitTests
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# From joint moments to the convergence of the random laws of spins and overlaps

`tendsto_spinLaw_arrayLaw`: if all joint moments of overlaps in `p` windows and of spins at `m`
sites converge to those of the cavity system, then the pair (law of the spins, law of the overlap
arrays) of the random Gibbs measure converges in distribution to the pair (quenched spin law,
quenched array law of the reweighted directing measure).

Proof. The pair consists of the two marginals of one random law, the product of the two laws, and
the marginals are continuous functions of it. So `tendsto_random_law` applies to the product, with
the products of a monomial in the spins and a test of finitely many labels as test functions. A
moment of the product law is a mean over more replicas, and it converges by hypothesis. For almost
every value of the environment and the fields all weights are integrable, and then the moment of the
limit law is the inner integral of the limit value.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction RealInnerProductSpace

/-! ## One law instead of a pair -/

section Pair

/-- A shortcut for the search of instances, which otherwise takes too many steps. -/
instance opensMeasurableSpace_spins_arrays (m p : ℕ) :
    OpensMeasurableSpace ((Fin m → Bool) × (Fin p → Arr)) := inferInstance

variable {m p : ℕ}

/-- A function of a pair of laws as a function of one law, by the two marginals. -/
noncomputable def marginalTest
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    ProbabilityMeasure ((Fin m → Bool) × (Fin p → Arr)) →ᵇ ℝ :=
  Ψ.compContinuous ⟨fun ρ => (ρ.map Prod.fst, ρ.map Prod.snd),
    (ProbabilityMeasure.continuous_map continuous_fst).prodMk
      (ProbabilityMeasure.continuous_map continuous_snd)⟩

theorem marginalTest_prod
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ)
    (ρ : ProbabilityMeasure (Fin m → Bool)) (ρ' : ProbabilityMeasure (Fin p → Arr)) :
    marginalTest Ψ (ρ.prod ρ') = Ψ (ρ, ρ') := by
  change Ψ ((ρ.prod ρ').map Prod.fst, (ρ.prod ρ').map Prod.snd) = _
  rw [ProbabilityMeasure.map_fst_prod, ProbabilityMeasure.map_snd_prod]

/-- The product of two random laws is a random law. -/
theorem measurable_prod_law {Ω : Type*} [MeasurableSpace Ω]
    {ν : Ω → ProbabilityMeasure (Fin m → Bool)} {ν' : Ω → ProbabilityMeasure (Fin p → Arr)}
    (h : Measurable ν) (h' : Measurable ν') : Measurable fun ω => (ν ω).prod (ν' ω) := by
  let κ : Kernel Ω (Fin m → Bool) :=
    ⟨fun ω => (ν ω : Measure (Fin m → Bool)), measurable_subtype_coe.comp h⟩
  let κ' : Kernel Ω (Fin p → Arr) :=
    ⟨fun ω => (ν' ω : Measure (Fin p → Arr)), measurable_subtype_coe.comp h'⟩
  have h1 : IsMarkovKernel κ := ⟨fun ω => (ν ω).2⟩
  have h2 : IsMarkovKernel κ' := ⟨fun ω => (ν' ω).2⟩
  refine Measurable.subtype_mk ?_
  have h3 : (fun ω => (ν ω : Measure (Fin m → Bool)).prod (ν' ω : Measure (Fin p → Arr))) =
      κ ×ₖ κ' := funext fun ω => (Kernel.prod_apply κ κ' ω).symm
  rw [h3]
  exact Kernel.measurable _

theorem prod_boundedArrays {ρ : ProbabilityMeasure (Fin m → Bool)}
    {ρ' : ProbabilityMeasure (Fin p → Arr)}
    (h : (ρ' : Measure (Fin p → Arr)) (boundedArrays p) = 1) :
    (ρ.prod ρ' : Measure ((Fin m → Bool) × (Fin p → Arr))) (univ ×ˢ boundedArrays p) = 1 := by
  rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, h, measure_univ, one_mul]

/-- The mean of a test under a product law. -/
theorem integral_pairTest {b : ℕ} (ρ : ProbabilityMeasure (Fin m → Bool))
    (ρ' : ProbabilityMeasure (Fin p → Arr)) (B : Finset (Fin m))
    (T : (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    ∫ z, signProd B z.1 * T (fun j => block b (z.2 j))
        ∂(ρ.prod ρ' : Measure ((Fin m → Bool) × (Fin p → Arr))) =
      (∫ e, signProd B e ∂(ρ : Measure (Fin m → Bool))) *
        ∫ U, T (fun j => block b (U j)) ∂(ρ' : Measure (Fin p → Arr)) :=
  integral_prod_mul (signProd B) fun U : Fin p → Arr => T fun j => block b (U j)

end Pair

/-! ## The random law of the Kac model -/

section Finite

variable {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) {m : ℕ}

theorem measurable_localSpinLaw (A : Fin m → Λ) :
    Measurable fun g => localSpinLaw (gaussHam (kacCoeff J β) g) A :=
  ((Measure.measurable_map _ (measurable_of_countable fun (σ : Λ → Bool) r => σ (A r))).comp
    (kacGibbsKernel J β).measurable).subtype_mk

end Finite

/-! ## The limit law -/

section LimitLaw

variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Y : E → Γ → ℝ} {m p : ℕ}

/-- The limit law of the spins and the arrays for one value of the environment and the fields. -/
noncomputable def limitPairLaw (G : Kernel Ω₀ E) [IsMarkovKernel G] (Y : E → Γ → ℝ) (m p : ℕ)
    (q : Ω₀ × (Fin m → Γ)) : ProbabilityMeasure ((Fin m → Bool) × (Fin p → Arr)) :=
  ProbabilityMeasure.prod ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
    (diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))

theorem measurable_limitPairLaw (hY : Measurable fun z : E × Γ => Y z.1 z.2) :
    Measurable (limitPairLaw G Y m p) := by
  let κ : Kernel (Ω₀ × (Fin m → Γ)) E :=
    ⟨fun q => cavityMeasure (G q.1) fun r v => Y v (q.2 r), measurable_cavityMeasure hY⟩
  have h1 : IsMarkovKernel κ := ⟨fun q => isProbabilityMeasure_cavityMeasure _ _⟩
  exact measurable_prod_law (measurable_quenchedSpinLaw hY).subtype_mk
    (measurable_diagLaw (G := κ) p)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] in
theorem cavityMeasure_absolutelyContinuous {ρ : Measure E} (y : Fin m → E → ℝ) :
    cavityMeasure ρ y ≪ ρ := by
  unfold cavityMeasure
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_gram_le {v : ℕ → E} (h : ∀ i, ‖v i‖ ≤ 1) (i j : ℕ) : |gram v i j| ≤ 1 := by
  unfold gram
  split_ifs
  · simp
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (h i) (h j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The arrays of i.i.d. vectors from a law on the unit ball have entries in `[-1, 1]`. -/
theorem diagLaw_boundedArrays {ρ : Measure E} [IsProbabilityMeasure ρ] (h : ∀ᵐ v ∂ρ, ‖v‖ ≤ 1) :
    (diagLaw p (vectorArrayLaw ρ) : Measure (Fin p → Arr)) (boundedArrays p) = 1 := by
  rw [diagLaw_vectorArrayLaw, Measure.map_apply (measurable_gram_repeat p)
    (measurableSet_boundedArrays p), ← mem_ae_iff_prob_eq_one
    (measurable_gram_repeat p (measurableSet_boundedArrays p))]
  have h1 : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ i, ‖v i‖ ≤ 1 := ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i).quasiMeasurePreserving.ae h
  filter_upwards [h1] with v hv using fun _ i j => abs_gram_le hv i j

/-- The product of the means of the tests under the limit law is the inner integral of the limit
value. -/
theorem prod_integral_limitPairLaw (hY : Measurable fun z : E × Γ => Y z.1 z.2)
    {q : Ω₀ × (Fin m → Γ)} (hq : Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1))
    {r b : ℕ} (B : Fin r → Finset (Fin m)) (T : Fin r → (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    ∏ l, ∫ z, signProd (B l) z.1 * T l (fun j => block b (z.2 j))
        ∂(limitPairLaw G Y m p q : Measure ((Fin m → Bool) × (Fin p → Arr))) =
      ∫ v, prodTest (fun l => shiftTest (T l)) (fun _ => block (r * (b + 1)) (gram v)) *
          ∏ s, ∏ a ∈ spinLabels b B s, Real.tanh (Y (v a) (q.2 s))
        ∂(Measure.infinitePi fun _ : ℕ => cavityMeasure (G q.1) fun r v => Y v (q.2 r)) := by
  have h1 (s : Fin m) : Measurable fun v => Y v (q.2 s) := hY.comp measurable_prodMk_right
  have h2 (s : Fin m) : Measurable fun v => Real.tanh (Y v (q.2 s)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.measurable_sinh.comp (h1 s)).div (Real.measurable_cosh.comp (h1 s))
  rw [← prod_pair_vectors _ h2]
  refine Finset.prod_congr rfl fun l _ => ?_
  refine (integral_pairTest _ _ _ _).trans ?_
  exact congrArg (· * _) (integral_signProd_quenchedSpinLaw (fun s => (h1 s).aemeasurable) hq _)

end LimitLaw

/-! ## The convergence theorem -/

section Convergence

variable {β : ℝ} {Λ : ℕ → Type} [∀ N, AddCommGroup (Λ N)] [∀ N, Fintype (Λ N)]
  [∀ N, DecidableEq (Λ N)] {J : ∀ N, Λ N → ℝ} {p m : ℕ} {D : ∀ N, Fin p → Finset (Λ N)}
  {y : ∀ N, Fin m → Λ N} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {γ : Measure Γ} {Y : E → Γ → ℝ}

omit [SecondCountableTopology E] [IsProbabilityMeasure Q₀] in
/-- For almost every value of the environment and the fields the weight is integrable. -/
theorem ae_integrable_coshWeight_env (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hY : IsGaussField β γ Y) : ∀ᵐ q ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)),
      Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1) := by
  have := hY.prob
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_integrable_env hY.meas)).2
    (hball.mono fun ω hω => ae_integrable_coshWeight hY hω)

omit [IsProbabilityMeasure Q₀] in
/-- The limit law has full mass on the arrays with entries in `[-1, 1]`. -/
theorem ae_limitPairLaw_boundedArrays (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hY : IsGaussField β γ Y) : ∀ᵐ q ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)),
      (limitPairLaw G Y m p q : Measure ((Fin m → Bool) × (Fin p → Arr)))
        (univ ×ˢ boundedArrays p) = 1 := by
  have := hY.prob
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hball] with q hq
  exact prod_boundedArrays
    (diagLaw_boundedArrays ((cavityMeasure_absolutelyContinuous _).ae_le hq))

/-- Convergence of the product of the law of the spins and the law of the overlap arrays. -/
theorem tendsto_pairLaw (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (hY : IsGaussField β γ Y)
    (hlim : ∀ (n : ℕ) (A : Fin m → Finset (Fin n)) (T : (Fin p → Fin n → Fin n → ℝ) → ℝ),
      Continuous T → Tendsto (fun N => kacMoment (J N) β (Fin n) fun σ =>
          T (fun j => overlapMatrix (D N j) σ) * ∏ r, ∏ a ∈ A r, spin (σ a (y N r))) atTop
        (𝓝 (sitesLimit Q₀ G γ Y n A fun M => T fun _ => M)))
    (Φ : ProbabilityMeasure ((Fin m → Bool) × (Fin p → Arr)) →ᵇ ℝ) :
    Tendsto (fun N => ∫ g, Φ ((localSpinLaw (gaussHam (kacCoeff (J N) β) g) (y N)).prod
        (overlapArrayLaw (gaussHam (kacCoeff (J N) β) g) (D N))) ∂stdGaussian (Λ N × Λ N)) atTop
      (𝓝 (∫ q, Φ (limitPairLaw G Y m p q) ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by
  have := hY.prob
  refine tendsto_random_law (P' := fun N => stdGaussian (Λ N × Λ N))
    (ν' := fun N g => (localSpinLaw (gaussHam (kacCoeff (J N) β) g) (y N)).prod
      (overlapArrayLaw (gaussHam (kacCoeff (J N) β) g) (D N)))
    (isCompact_univ.prod (isCompact_boundedArrays (p := p)))
    (fun N => measurable_prod_law (measurable_localSpinLaw (J N) β (y N))
      (measurable_overlapArrayLaw (J N) β (D N))) (measurable_limitPairLaw hY.meas)
    (fun N => ae_of_all _ fun g => prod_boundedArrays (overlapArrayLaw_boundedArrays _ _))
    (ae_limitPairLaw_boundedArrays hball hY) (pairTests m p)
    (fun x _ z _ hxz => pairTests_separates hxz) (fun r f hf => ?_) Φ
  obtain ⟨b, B, T, hT⟩ := exists_common_pair hf
  simp only [hT, integral_pairTest, integral_prod_pair_gibbs]
  have h := hlim (r * (b + 1)) (spinLabels b B) _ (continuous_prodTest fun l => shiftTest (T l))
  convert h using 2
  exact integral_congr_ae ((ae_integrable_coshWeight_env hball hY).mono fun q hq =>
    prod_integral_limitPairLaw hY.meas hq B T)

end Convergence

set_option linter.unusedVariables false in
/-- **Convergence of the pair of random laws.** If all joint moments of overlaps in `p` windows and
of spins at `m` sites converge to those of the cavity system, then the pair (law of the spins at the
`m` sites, law of the overlap arrays) converges in distribution to the pair (quenched spin law,
quenched array law of the reweighted directing measure). -/
theorem tendsto_spinLaw_arrayLaw {μ : Measure ℝ} {β : ℝ} {Λ : ℕ → Type}
    [∀ N, AddCommGroup (Λ N)] [∀ N, Fintype (Λ N)] [∀ N, DecidableEq (Λ N)] {J : ∀ N, Λ N → ℝ}
    {p m : ℕ} {D : ∀ N, Fin p → Finset (Λ N)} {y : ∀ N, Fin m → Λ N}
    {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {γ : Measure Γ} {Y : E → Γ → ℝ}
    (hY : IsGaussField β γ Y)
    (hlim : ∀ (n : ℕ) (A : Fin m → Finset (Fin n)) (T : (Fin p → Fin n → Fin n → ℝ) → ℝ),
      Continuous T → Tendsto (fun N => kacMoment (J N) β (Fin n) fun σ =>
          T (fun j => overlapMatrix (D N j) σ) * ∏ r, ∏ a ∈ A r, spin (σ a (y N r))) atTop
        (𝓝 (sitesLimit Q₀ G γ Y n A fun M => T fun _ => M)))
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun N => ∫ g, Ψ (localSpinLaw (gaussHam (kacCoeff (J N) β) g) (y N),
        overlapArrayLaw (gaussHam (kacCoeff (J N) β) g) (D N)) ∂stdGaussian (Λ N × Λ N)) atTop
      (𝓝 (∫ q, Ψ (⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩,
          diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
        ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by
  have h := tendsto_pairLaw hball hY hlim (marginalTest Ψ)
  have h1 := fun q : Ω₀ × (Fin m → Γ) => marginalTest_prod (p := p) Ψ
    ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
    (diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
  refine (h.congr fun N => integral_congr_ae (ae_of_all _ fun g =>
    marginalTest_prod Ψ _ _)).trans_eq (congrArg 𝓝 (integral_congr_ae (ae_of_all _ h1)))

end KacSpinGlass.Limit
