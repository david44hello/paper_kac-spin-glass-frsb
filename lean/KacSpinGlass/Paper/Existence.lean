-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.GaussField

/-!
# The Gaussian field of Theorem 1.3 exists
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory
open KacSpinGlass.Limit

/-- **The Gaussian field exists**: on every separable real Hilbert space there is a centered
Gaussian field with covariance `β² ⟪v, w⟫` that has all properties asked for in `IsGaussField`. -/
theorem exists_isGaussField (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (β : ℝ) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (γ : Measure Γ) (Y : E → Γ → ℝ), IsGaussField β γ Y := by
  obtain ⟨Y, hY⟩ := exists_gaussField E β
  exact ⟨_, _, _, Y, hY⟩

end KacSpinGlass
