-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model

/-!
# The SK limit

`skLimit β = lim_{N → ∞} p_{N,β}`, the paper's `P_β := lim_N p_{N,β}` (Section 1.1). The limit
exists for every `β` (`KacSpinGlass.sec_1_1_sk_limit`).
-/

@[expose] public section

namespace KacSpinGlass

open Filter

/-- The limit `lim_{N → ∞} p_{N,β}` of the zero-field SK pressures. -/
noncomputable def skLimit (β : ℝ) : ℝ := limUnder atTop (fun N : ℕ => skPressure N β)

end KacSpinGlass
