-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Limit.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure

/-!
# Random Gibbs measures and the random laws of overlap arrays

`gibbsMeasure H` is the Gibbs measure `∝ exp(H(σ))` on the finite configuration space as a measure,
and `overlapArrayLaw H D` is the law of the infinite overlap arrays in the windows `D 1, …, D p` of
i.i.d. replicas `σ¹, σ², …` from it, `G^{⊗∞} ∘ (R_{D_1}, …, R_{D_p})⁻¹`. For a random Hamiltonian
this is the quenched overlap-array law of Theorem 1.2(b), a random element of the space of
probability measures on `Ω^p`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory
open KacSpinGlass.Limit

variable {S : Type} [Fintype S] [DecidableEq S]

end KacSpinGlass
