-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.VolumeTransfer
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Limits jointly with the disorder, and metastates

The Polish space `𝒟` holds the disorder, `D k` maps the disorder on the torus number `k` to it. If
the joint laws of the disorder and of the periodic Gibbs measure converge along some sizes
`L_k → ∞`, then the law of the state under the limit is a limit in the sense of `IsVolumeLimit`
(`isVolumeLimit_of_joint`). If the limit law is written as `ν ⊗ₘ κ`, then `κ` is a metastate: `κ g`
is the conditional law of the random state given the disorder `g`. So a state sampled from `κ g`
with `g ~ ν` is covered as well (`isVolumeLimit_of_metastate`).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

section Joint
/-! In this section `K` is an admissible profile, `R > 0` is fixed and `L k → ∞`. -/

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
  {𝒟 : Type*} [TopologicalSpace 𝒟] [PolishSpace 𝒟] [MeasurableSpace 𝒟] [BorelSpace 𝒟]
  (L : ℕ → ℕ) [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop)
  (D : ∀ k, (Torus d (L k) × Torus d (L k) → ℝ) → 𝒟) (hD : ∀ k, Measurable (D k))

include hK hR hL hD

/-- A limit in distribution jointly with the disorder gives a limit in distribution of the states.
Here `D k` is a measurable map of the disorder on the torus of side `L k` into a Polish space. -/
theorem isVolumeLimit_of_joint {β : ℝ}
    {ℳ : Measure (𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool))} [IsProbabilityMeasure ℳ]
    (h : ∀ Ψ : 𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (D k g,
          periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂ℳ))) :
    IsVolumeLimit K R β (ℳ.map Prod.snd) := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance,
    L, inferInstance, hL, fun Ψ => ?_⟩
  rw [integral_map measurable_snd.aemeasurable Ψ.continuous.aestronglyMeasurable]
  exact h (Ψ.compContinuous ⟨Prod.snd, continuous_snd⟩)

/-- **States sampled from a metastate**: `ν` is the law of the disorder and `κ` a metastate, the
conditional law of the limit state given the disorder. -/
theorem isVolumeLimit_of_metastate {β : ℝ} {ν : Measure 𝒟} [IsProbabilityMeasure ν]
    {κ : Kernel 𝒟 (ProbabilityMeasure ((Fin d → ℤ) → Bool))} [IsMarkovKernel κ]
    (h : ∀ Ψ : 𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (D k g,
          periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂(ν ⊗ₘ κ)))) :
    IsVolumeLimit K R β (κ ∘ₘ ν) := by
  rw [← Measure.snd_compProd]
  exact isVolumeLimit_of_joint hK hR L hL D hD h

/-- The pairs of states at two temperatures, jointly with the common disorder, which `D k` maps into
a Polish space. -/
theorem isVolumeLimitPair_of_joint {β₁ β₂ : ℝ}
    {ℳ : Measure (𝒟 × (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
      ProbabilityMeasure ((Fin d → ℤ) → Bool)))} [IsProbabilityMeasure ℳ]
    (h : ∀ Ψ : 𝒟 × (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
        ProbabilityMeasure ((Fin d → ℤ) → Bool)) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (D k g,
          (periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₁) g),
            periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₂) g)))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂ℳ))) :
    IsVolumeLimitPair K R β₁ β₂ (ℳ.map Prod.snd) := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance,
    L, inferInstance, hL, fun Ψ => ?_⟩
  rw [integral_map measurable_snd.aemeasurable Ψ.continuous.aestronglyMeasurable]
  exact h (Ψ.compContinuous ⟨Prod.snd, continuous_snd⟩)

end Joint

end KacSpinGlass
