-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Brownian
public import KacSpinGlass.Limit.CoefBridge
public import KacSpinGlass.Limit.Diffusion

/-!
# The Parisi diffusion exists

A Brownian motion exists, and the diffusion equation of a solution of the Parisi equation has a
solution for every starting time and point. So the data `P, B, X` of the main theorems exist.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory
open KacSpinGlass.Limit
open scoped NNReal

/-- **The Parisi diffusion exists**: for `β ≠ 0` and a Parisi measure `μ` with the solution of its
equation there are a Brownian motion and a diffusion as in `IsParisiDiffusionOf`. -/
theorem exists_isParisiDiffusionOf {β : ℝ} (hβ : β ≠ 0) {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}
    (hμ : IsParisiMeasure β μ φ u V φ₃) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (X : ℝ → ℝ → ℝ → Ω → ℝ), IsParisiDiffusionOf β μ u P B X := by
  obtain ⟨Ω, _, P, B, hP, hB⟩ := exists_isBrownianReal
  have hμp := hμ.prob
  have hρ : IsProbabilityMeasure (covMeasure β μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  obtain ⟨X, hX⟩ := exists_isParisiFlow hB (by positivity) (covMeasure_ae_mem hμ.supp) hμ.sol
  exact ⟨Ω, inferInstance, P, B, X, hP, hB, hX⟩

end KacSpinGlass
