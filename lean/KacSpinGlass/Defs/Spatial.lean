-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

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

/-- Coordinate displacement on the torus. -/
def torusStep {d L : ℕ} (j : Fin d) : Torus d L :=
  fun i => if i = j then 1 else 0

/-- The spatial generator `R² Δ`. -/
noncomputable def scaledLap {d L : ℕ} (R : ℝ) (f : Torus d L → ℝ) (x : Torus d L) : ℝ :=
  ∑ j : Fin d, R ^ 2 * (f (x + torusStep j) + f (x - torusStep j) - 2 * f x)

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]

/-- The matrix with entries `B(x-y)` is symmetric positive semidefinite
and squares to the matrix with entries `J(x-y)`. -/
def IsSpatialRoot (J B : Λ → ℝ) : Prop :=
  (∀ x, B (-x) = B x) ∧ IsPosSemidefKernel B ∧
  ∀ x y, ∑ z, B (x-z) * B (z-y) = J (x-y)

/-- The field `F = B q` with `q(x) = σ(x) τ(x)` for the two replicas. -/
noncomputable def smoothOverlap (B : Λ → ℝ) (σ τ : Λ → Bool) (x : Λ) : ℝ :=
  ∑ y, B (x-y) * (spin (σ y) * spin (τ y))

/-- Gaussian average of a two-replica observable under the Kac Gibbs law. -/
noncomputable def kacPairMean [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
    (f : (Λ → Bool) → (Λ → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsPair (gaussHam (kacCoeff J β) g) f ∂stdGaussian (Λ × Λ)

variable {d L : ℕ} [NeZero L]

/-- Spatial energy `E⟨(F,-A F)⟩` with the normalized inner product. -/
noncomputable def spatialEnergy (J B : Torus d L → ℝ) (R β : ℝ) : ℝ :=
  kacPairMean J β fun σ τ =>
    let F := smoothOverlap B σ τ
    (Fintype.card (Torus d L) : ℝ)⁻¹ * ∑ x, F x * (-scaledLap R F x)

/-- The sum of expected squared increments from the origin, scaled by `R²`. -/
noncomputable def originEnergy (J B : Torus d L → ℝ) (R β : ℝ) : ℝ :=
  R ^ 2 * ∑ j : Fin d, kacPairMean J β fun σ τ =>
    (smoothOverlap B σ τ (torusStep j) - smoothOverlap B σ τ 0) ^ 2

end KacSpinGlass
