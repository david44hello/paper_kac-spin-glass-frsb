-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Limit.SpinLawLimit
public import KacSpinGlass.Limit.VolumeLawBorel
public import KacSpinGlass.Limit.VolumeLawTests

/-!
# The limiting random Gibbs law in infinite volume

`exists_volumeLaw`: if the laws of the spins at all finite lists of distinct sites converge in
distribution to the quenched spin laws, then the periodic extensions of the random Gibbs measures
converge in distribution, as random elements of the compact space of probability measures on
`{-1,1}^{ℤ^d}`, and the limit is the only law with these marginals.

Proof. The laws of the random measures live on a compact space, so they have a limit point, and it
has the right marginals. The products of the means of functions of finitely many spins are functions
of the marginals and separate the probability measures on `{-1,1}^{ℤ^d}`. By the Stone–Weierstrass
theorem they determine the limit and give the convergence.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

/-! ## Marginals -/

section Marginals

variable {d m : ℕ}

theorem continuous_siteMarginal (a : Fin m → Fin d → ℤ) : Continuous (siteMarginal a) :=
  ProbabilityMeasure.continuous_map (f := fun (σ : (Fin d → ℤ) → Bool) (r : Fin m) => σ (a r))
    (continuous_pi fun r => continuous_apply (a r))

/-- The marginal of the periodic extension is the law of the spins at the reduced sites. -/
theorem siteMarginal_periodicLaw {L : ℕ} [NeZero L] (H : (Torus d L → Bool) → ℝ)
    (a : Fin m → Fin d → ℤ) :
    siteMarginal a (periodicLaw H) = localSpinLaw H fun r => reduceMod d L (a r) :=
  Subtype.ext (Measure.map_map (Measurable.of_eval fun r => measurable_pi_apply (a r))
    (measurable_of_countable _))

/-- The periodic extension of the Gibbs measure is a measurable function of the disorder. -/
theorem measurable_periodicLaw {L : ℕ} [NeZero L] (J : Torus d L → ℝ) (β : ℝ) :
    Measurable fun g => periodicLaw (gaussHam (kacCoeff J β) g) :=
  ((Measure.measurable_map _ (measurable_of_countable _)).comp
    (kacGibbsKernel J β).measurable).subtype_mk

/-- The products of means of local tests separate the probability measures on `{-1,1}^{ℤ^d}`. -/
theorem localProducts_separates (Γ Γ' : ProbabilityMeasure ((Fin d → ℤ) → Bool)) (h : Γ ≠ Γ') :
    ∃ F ∈ evalProducts (localTests (Fin d → ℤ)), F Γ ≠ F Γ' :=
  evalProducts_separates localTests_separates Γ Γ' h

end Marginals

/-! ## Laws with quenched marginals -/

section Quenched

variable {d : ℕ} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace E]
  {Q₀ : Measure Ω₀} {G : Kernel Ω₀ E} [IsMarkovKernel G] {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- Two laws with the same quenched marginals are equal. -/
theorem HasQuenchedMarginals.unique {ℒ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))}
    [IsProbabilityMeasure ℒ] [IsProbabilityMeasure ℒ'] (h : HasQuenchedMarginals Q₀ G γ Y ℒ)
    (h' : HasQuenchedMarginals Q₀ G γ Y ℒ') : ℒ' = ℒ := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  refine ext_of_separates localProducts_separates fun F hF => ?_
  obtain ⟨m, a, ha, Ψ, hΨ⟩ := exists_eq_comp_marginal hF
  simp only [hΨ]
  exact (h' m a ha Ψ).trans (h m a ha Ψ).symm

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ν : ∀ n, Ω n → ProbabilityMeasure ((Fin d → ℤ) → Bool)}

/-- If the marginals of random laws converge to the quenched spin laws, then there is a law with
quenched marginals. -/
theorem exists_hasQuenchedMarginals [NeBot l] (hν : ∀ n, Measurable (ν n))
    (hlim : ∀ (m : ℕ) (a : Fin m → Fin d → ℤ), Function.Injective a →
      ∀ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (siteMarginal a (ν n g)) ∂P n) l
          (𝓝 (∫ q, Ψ ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
            ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ))))) :
    ∃ ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  have hp : ∀ n, IsProbabilityMeasure ((P n).map (ν n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hν n).aemeasurable).2 inferInstance
  obtain ⟨ℒ, hℒ⟩ := exists_limit_law (l := l)
    fun n => (⟨(P n).map (ν n), hp n⟩ : ProbabilityMeasure (ProbabilityMeasure _))
  refine ⟨ℒ, inferInstance, fun m a ha Ψ => ?_⟩
  let F : C(ProbabilityMeasure ((Fin d → ℤ) → Bool), ℝ) :=
    ⟨fun Γ' => Ψ (siteMarginal a Γ'), Ψ.continuous.comp (continuous_siteMarginal a)⟩
  refine hℒ F _ ((hlim m a ha Ψ).congr fun n => ?_)
  exact (integral_map (hν n).aemeasurable F.continuous.measurable.aestronglyMeasurable).symm

/-- If the marginals of random laws converge to those of `ℒ`, then the random laws converge to `ℒ`
in distribution. -/
theorem HasQuenchedMarginals.tendsto {ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))}
    [IsProbabilityMeasure ℒ] (h : HasQuenchedMarginals Q₀ G γ Y ℒ) (hν : ∀ n, Measurable (ν n))
    (hlim : ∀ (m : ℕ) (a : Fin m → Fin d → ℤ), Function.Injective a →
      ∀ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (siteMarginal a (ν n g)) ∂P n) l
          (𝓝 (∫ q, Ψ ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
            ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))))
    (Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ (ν n g) ∂P n) l (𝓝 (∫ Γ', Ψ Γ' ∂ℒ)) := by
  refine tendsto_integral_of_separates (x := id) localProducts_separates
    (fun n F hF => ((measurable_of_mem_evalProducts hF).comp (hν n)).aestronglyMeasurable)
    (fun F hF => (measurable_of_mem_evalProducts hF).aestronglyMeasurable) (fun F hF => ?_)
    Ψ.toContinuousMap
  obtain ⟨m, a, ha, Φ, hΦ⟩ := exists_eq_comp_marginal hF
  simp only [hΦ, id]
  have h1 := hlim m a ha Φ
  rw [← h m a ha Φ] at h1
  exact h1

end Quenched

/-- **The infinite-volume limit.** If for every finite list of distinct sites the law of the spins
converges in distribution to the quenched spin law, then there is exactly one law of a random
probability measure on `{-1,1}^{ℤ^d}` with these marginals, and the periodic extensions of the Gibbs
measures converge to it in distribution. -/
theorem exists_volumeLaw {d : ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)] (_hL : Tendsto L atTop atTop)
    {J : ∀ n, Torus d (L n) → ℝ} {β : ℝ} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
    [MeasurableSpace E] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E}
    [IsMarkovKernel G] {γ : Measure Γ} {Y : E → Γ → ℝ}
    (hlim : ∀ (m : ℕ) (a : Fin m → Fin d → ℤ), Function.Injective a →
      ∀ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (localSpinLaw (gaussHam (kacCoeff (J n) β) g)
            fun r => reduceMod d (L n) (a r)) ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop
          (𝓝 (∫ q, Ψ ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
            ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ))))) :
    ∃ ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ ∧
      (∀ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ' →
        HasQuenchedMarginals Q₀ G γ Y ℒ' → ℒ' = ℒ) ∧
      ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (J n) β) g))
          ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop (𝓝 (∫ Γ', Ψ Γ' ∂ℒ)) := by
  have hP : ∀ n, IsProbabilityMeasure (stdGaussian (Torus d (L n) × Torus d (L n))) := fun n => by
    unfold stdGaussian
    infer_instance
  have hν := fun n => measurable_periodicLaw (J n) β
  simp only [← siteMarginal_periodicLaw] at hlim
  obtain ⟨ℒ, hℒ, hmarg⟩ := exists_hasQuenchedMarginals hν hlim
  exact ⟨ℒ, hℒ, hmarg, fun ℒ' _ h' => hmarg.unique h', hmarg.tendsto hν hlim⟩

end KacSpinGlass
