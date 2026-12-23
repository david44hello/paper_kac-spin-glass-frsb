-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.SKLimit
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Defs.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ZMod.Basic

/-!
# The size condition of the infinite-volume-first limit

If every size `L_n` is at least `(n + 1) |R_n^{1+c}|`, then `L_n / R_n^{1+c} → ∞`. This is used in
the diagonal selection of Corollary 1.5 (`tendsto_of_volume_limits` in `Limit/VolumeTransfer.lean`).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-- If `L_n ≥ (n+1) |R_n^{1+c}|` and `R_n → ∞`, then `L_n / R_n^{1+c} → ∞`. -/
theorem infvol_ratio_tendsto (c : ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (L : ℕ → ℕ)
    (hL : ∀ n : ℕ, ((n : ℝ) + 1) * |R n ^ (1 + c)| ≤ L n) :
    Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  have hpos : 0 < R n ^ (1 + c) := Real.rpow_pos_of_pos (by linarith) _
  rw [le_div_iff₀ hpos]
  have h1 := hL n
  rwa [abs_of_pos hpos] at h1

end KacSpinGlass
