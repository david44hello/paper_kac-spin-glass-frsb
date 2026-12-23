-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The statement of the Dovbysh–Sudakov theorem for overlap arrays with diagonal `1`
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-- The law of a positive semidefinite array with diagonal `1` that does not change when labels are
permuted. -/
structure IsGramLaw (L : Measure Arr) : Prop where
  prob : IsProbabilityMeasure L
  diag : ∀ᵐ R ∂L, ∀ i, R i i = 1
  symm : ∀ᵐ R ∂L, ∀ i j, R i j = R j i
  psd : ∀ᵐ R ∂L, ∀ n, (Matrix.of (block n R)).PosSemidef
  exch : ∀ s : Equiv.Perm ℕ, L.map (fun R i j => R (s i) (s j)) = L

/-- **Dovbysh–Sudakov**: every such array is the overlap array of i.i.d. draws from a random law on
the unit ball of the Hilbert space `E`. -/
def DovbyshSudakov (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] :
    Prop :=
  ∀ L : Measure Arr, IsGramLaw L →
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
      (G : Kernel Ω₀ E) (_ : IsMarkovKernel G),
      (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧ (sampleLaw Q G).map (fun p => gram p.2) = L

end KacSpinGlass.Limit
