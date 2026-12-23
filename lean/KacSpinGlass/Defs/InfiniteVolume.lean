-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Quenched
public import KacSpinGlass.Defs.SpinLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Infinite-volume states of the Kac model

A state is a probability measure on `{-1,1}^{ℤ^d}`. `IsVolumeLimit K R β ℒ` says that the law `ℒ` of
a random state is a limit in distribution of the periodic Gibbs measures `G_{L,R,β}` along some
sizes `L → ∞` at the fixed range `R`; `IsVolumeLimitPair` is the same for the pairs
`(G_{L,R,β₁}, G_{L,R,β₂})` with common disorder.

For a state `Γ`, `stateArrayLaw C Γ` is the law of the overlap arrays in the windows `C 1, …, C p`
of i.i.d. replicas from `Γ`, and `pairMean C f Γ Γ'` is the mean of `f(R_C(σ, τ))` for independent
`σ ~ Γ`, `τ ~ Γ'`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

variable {d : ℕ}

end KacSpinGlass
