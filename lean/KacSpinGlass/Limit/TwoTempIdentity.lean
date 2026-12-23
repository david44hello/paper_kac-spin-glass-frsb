-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityLim
public import KacSpinGlass.Limit.TwoTempIdentityProd

/-!
# Two temperatures: identities for the overlaps with two references of the same type

The two instances of `RefIdentity`: for the observable `|p x + q y|` and for the observable
`(x - y) x'`, where `x, y` are the overlaps with the two references and `x'` is the entry of `U` for
the first reference.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- The observables `|p x + q y|`, where `x, y` are the overlaps with the two references. -/
theorem TwoTemp.identity_abs (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) (p q : ℝ) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧ RefIdentity β P X U a
      (fun s l => |p * diagQ Q (X s) (a, 0) l + q * diagQ Q (X s) (a, 1) l|) c :=
  h.refIdentity_abs hβ hQ a p q

/-- The observable `(x - y) x'`, where `x'` is the entry of `U` for the first reference. -/
theorem TwoTemp.identity_prod (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧ RefIdentity β P X U a
      (fun s l => (diagQ Q (X s) (a, 0) l - diagQ Q (X s) (a, 1) l) * diagQ Q (U s) (a, 0) l) c :=
  h.refIdentity_prod hβ hQ a

end KacSpinGlass.Limit
