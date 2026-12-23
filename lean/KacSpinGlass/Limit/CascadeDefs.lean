-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Limit.Defs

/-!
# The symmetrized Ruelle cascade array of a probability measure `ρ` on `[0, K]`

The array is built by adding one label after the other. Given the overlaps of the labels
`0, …, n`, choose `I` uniformly among them and `ξ` with law `ρ`, independently, and put
`ℓ = max (ξ, max_{j < I} U j I)`. The new label `n + 1` has overlap `ℓ` with `I` and overlap
`min (U k I, ℓ)` with every other old label `k`. In the end every label gets an independent fair
sign, and the overlaps are multiplied by the signs of their two labels.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

end KacSpinGlass.Limit
