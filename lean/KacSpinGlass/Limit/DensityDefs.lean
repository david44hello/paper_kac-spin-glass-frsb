-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.ScalarStatements

/-!
# The Parisi diffusion started at `(r, x)`, written with its density

`startDens ρ φ B r x t` is the density, with respect to the Brownian path `y_q = x + B_q - B_r`, of
the diffusion `dX = a(q) u(q, X) dq + dB`, `X_r = x`, up to the time `t`:
`exp (a(t) φ(t, y_t) - a(r) φ(r, x) - ∫_(r,t] φ(q, y_q) ρ(dq))`.
`diffE … r x t g` is the expectation of `g(X_t)` in this form, and `densOne`, `densTwo` are the
one-group and two-group coefficients in this form. This file contains definitions only.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set
open KacSpinGlass.General
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Brownian path `y_q = x + B_q - B_r` that starts at the point `x` at the time `r`. -/
noncomputable def startPath (B : ℝ≥0 → Ω → ℝ) (r x : ℝ) (ω : Ω) (q : ℝ) : ℝ :=
  x + (B q.toNNReal ω - B r.toNNReal ω)

/-- The density of the diffusion started at `(r, x)` up to the time `t`. -/
noncomputable def startDens (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (r x t : ℝ)
    (ω : Ω) : ℝ :=
  Real.exp (distFun ρ t * φ t (startPath B r x ω t) - distFun ρ r * φ r x
    - ∫ q in Ioc r t, φ q (startPath B r x ω q) ∂ρ)

/-- `E g(X_t)` for the diffusion `X` started at `(r, x)`, written with the density. -/
noncomputable def diffE (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (r x t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ ω, startDens ρ φ B r x t ω * g (startPath B r x ω t) ∂P

/-- The one-group coefficient `E[u(β² q, X_{β² q})^a]` in density form. -/
noncomputable def densOne (β : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (a : ℕ) (q : ℝ) : ℝ :=
  diffE ρ φ P B 0 0 (β ^ 2 * q) fun y => u (β ^ 2 * q) y ^ a

/-- The two-group coefficient in density form: common path up to the level `|r|`, independent
continuations up to the level `S`, and a reflection of the second one for `r < 0`. -/
noncomputable def densTwo (β : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (a b : ℕ) (r S : ℝ) : ℝ :=
  (if r < 0 then (-1) ^ b else 1) * diffE ρ φ P B 0 0 (β ^ 2 * |r|) fun y =>
    diffE ρ φ P B (β ^ 2 * |r|) y (β ^ 2 * S) (fun z => u (β ^ 2 * S) z ^ a) *
    diffE ρ φ P B (β ^ 2 * |r|) y (β ^ 2 * S) (fun z => u (β ^ 2 * S) z ^ b)

end KacSpinGlass.Limit
