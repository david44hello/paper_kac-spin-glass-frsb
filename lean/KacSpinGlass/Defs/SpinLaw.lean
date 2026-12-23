-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Defs.Kac

/-!
# The limiting quenched spin law on finitely many sites

For a law `G` on a Hilbert space and fields `y_1, …, y_m` on it,
* `cavityMeasure G y` is `∏_r cosh(y_r(v)) G(dv) / Z`, `Z = ∫ ∏_r cosh(y_r) dG`;
* `quenchedSpinLaw G y` is the law on `{-1,1}^m` with the weights
  `(1/Z) ∫ ∏_r (1/2) exp(e_r y_r(v)) G(dv)`.
If `Z` is infinite (for the fields of the theorems this has probability `0`) they are `G` and the
uniform law by convention.
In finite volume, `localSpinLaw H A` is the law of the spins at the sites `A 1, …, A m` under the
Gibbs measure of `H`, and `periodicLaw H` is the Gibbs measure on the torus, seen as a law on
`{-1,1}^{ℤ^d}` by periodic extension.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory

section Limit

variable {E : Type} [MeasurableSpace E] {m : ℕ}

end Limit

section Finite

variable {S : Type} [Fintype S] [DecidableEq S] {m : ℕ}

end Finite

end KacSpinGlass
