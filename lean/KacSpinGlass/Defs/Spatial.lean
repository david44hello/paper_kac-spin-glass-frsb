-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.Gradient
public import KacSpinGlass.Defs.SKLimit

/-!
# The smoothed overlap and its spatial energy

We use a symmetric positive semidefinite convolution square root of the
coupling matrix. This is distinct from the entrywise roots in the Hamiltonian.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]

variable {d L : ℕ} [NeZero L]

end KacSpinGlass
