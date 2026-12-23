-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Quenched
public import KacSpinGlass.Limit.CascadeDefs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Notions for the statements of Theorem 1.2 (b) and of the "in particular" part of (a)

* `ConvergesToCascade`: the conclusion of Theorem 1.2 (a).
* `IsDirectingMeasure`: a random law on a Hilbert space whose i.i.d. draws have the overlap array of
  the cascade.
* `vectorArrayLaw`: the law of the overlap array of i.i.d. vectors from one fixed law.
* `SameCluster`, `samplingFormula`: clusters of labels, and the law of the exchangeable random
  partition with parameters `(a, 0)`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit

section Systems

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]

section Vectors

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

end Vectors

end Systems

section Clusters

end Clusters

end KacSpinGlass
