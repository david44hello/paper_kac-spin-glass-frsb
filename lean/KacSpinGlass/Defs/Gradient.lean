-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model

/-!
# The bond response and the gradient form

For a coupling profile `J` on a finite additive group with `N` sites,
`bondResponse J β x y = E⟨1 - q_x q_y⟩` with `q_x = σ¹_x σ²_x` for two replicas of the Kac Gibbs
measure, and `gradForm J D β = N⁻¹ ∑_{x,y} D(x-y) E⟨1 - q_x q_y⟩`. For `D = A J` with
`∑_z (A J)(z) = 0` this is the gradient energy `E⟨(q, -A J q)⟩` of the paper's Theorem 1.1(b).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory

/-- The bond response `E⟨1 - q_x q_y⟩` of the Kac Gibbs measure with coupling profile `J`. -/
noncomputable def bondResponse {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (x y : Λ) : ℝ :=
  ∫ g, gibbsPair (gaussHam (kacCoeff J β) g)
    (fun σ τ => 1 - spin (σ x) * spin (τ x) * (spin (σ y) * spin (τ y)))
      ∂(stdGaussian (Λ × Λ))

/-- The gradient form `N⁻¹ ∑_{x,y} D(x-y) E⟨1 - q_x q_y⟩`. -/
noncomputable def gradForm {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J D : Λ → ℝ) (β : ℝ) : ℝ :=
  (Fintype.card Λ : ℝ)⁻¹ * ∑ x, ∑ y, D (x - y) * bondResponse J β x y

end KacSpinGlass
