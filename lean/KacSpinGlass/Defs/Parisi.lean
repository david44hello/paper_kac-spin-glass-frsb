-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Identification
public import KacSpinGlass.General.ScalarStatements
public import KacSpinGlass.Limit.CascadeDefs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The Parisi measure of the zero-field SK model, its diffusion, and the cited facts

Everything is written in the covariance time `t = β² q ∈ [0, β²]`, `q ∈ [0, 1]`, as in Section 6.1
of Aronow–Lopatto, *Overlap structure of mixed even p-spin models* (AL below), for the SK model
`ξ(q) = β² q² / 2` without field. `ParisiSolution` is the Parisi equation (2.1) of AL with these
properties of its solution: the derivatives and bounds of AL Lemma 2.1, `V ≤ 1 - u²` of AL Lemma
2.2, the exponential bound of AL Lemma 2.3 with the constant `2 exp (4K)` from its proof (the same
bound in the time `t` is (6.8)), the symmetry in `x` (remark after (2.10)), and the time derivatives
outside the atoms, which follow from the integrated form of the equation.

The propositions `AL…` and `LopattoTheorem` are theorems of others, stated as printed for this
model. They are hypotheses of the main theorems and are not proved here, with one exception:
`ALLemma93` is proved in `Limit/ScalarTemperature.lean`. `LopattoSupport` follows from
`LopattoTheorem` (`Limit/Lopatto.lean`).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

section Diffusion

variable {Ω : Type} [MeasurableSpace Ω]

end Diffusion

/-- **Lopatto**, *Full replica symmetry breaking in the Sherrington–Kirkpatrick model*, Theorem 1.1:
for `β > 1` the support of `μ_β` is an interval `[0, q_β]` with `0 < q_β < 1`. -/
def LopattoSupport (μ : Measure ℝ) : Prop :=
  topPoint μ ∈ Ioo (0 : ℝ) 1 ∧ μ.support = Icc 0 (topPoint μ)

/-- **AL Lemma 9.3** for the SK model without field: for `q ∈ (0, 1]` the law of `|u(t, X_t)|` at
the time `t = β² q` determines the inverse temperature. The two temperatures are indexed by a
Boolean. -/
def ALLemma93 {Ω : Bool → Type} [∀ a, MeasurableSpace (Ω a)] (β : Bool → ℝ)
    (u : Bool → ℝ → ℝ → ℝ) (P : ∀ a, Measure (Ω a)) (X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ) : Prop :=
  ∀ q ∈ Ioc (0 : ℝ) 1,
    (P false).map (fun ω => |u false (β false ^ 2 * q) (X false 0 0 (β false ^ 2 * q) ω)|) =
      (P true).map (fun ω => |u true (β true ^ 2 * q) (X true 0 0 (β true ^ 2 * q) ω)|) →
    β false = β true

end KacSpinGlass
