-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Limit.CavityDefs

/-!
# The one-site cavity step for replicas with their own inverse temperatures: definitions

* `typedCavFun m A` is the cavity ratio of the replicas `a : ι`, each with its own normalization,
  which is the mean of `m` auxiliary replicas `(a, j)`.
* `typedGauss m A C` is its mean for a centered Gaussian field vector with covariance `C`.
* `auxBeta b m` are the inverse temperatures of all replicas, `cutCov W U b τ` is the covariance of
  their cavity fields at the site `U`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cavity ratio: every replica `a` has its own normalization, given by `m` auxiliary replicas
`(a, j)`. -/
noncomputable def typedCavFun (m : ℕ) (A : Finset ι) (x : ι ⊕ ι × Fin m → ℝ) : ℝ :=
  (∏ a ∈ A, Real.sinh (x (.inl a))) * (∏ a ∈ Aᶜ, Real.cosh (x (.inl a))) /
    ∏ a, ((1 / (m : ℝ)) * ∑ j, Real.cosh (x (.inr (a, j))))

/-- The mean of `typedCavFun m A` under the centered Gaussian law with covariance matrix `C`. -/
noncomputable def typedGauss (m : ℕ) (A : Finset ι)
    (C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (ι ⊕ ι × Fin m), typedCavFun m A (fun i => x i)
    ∂(multivariateGaussian 0 C)

/-- The inverse temperatures of the displayed and of the auxiliary replicas. -/
def auxBeta (b : ι → ℝ) (m : ℕ) : ι ⊕ ι × Fin m → ℝ := Sum.elim b fun p => b p.1

/-- The covariance of the cavity field at the site `U`. -/
noncomputable def cutCov {Λ κ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (U : Λ)
    (b : κ → ℝ) (τ : κ → Λ → Bool) : Matrix κ κ ℝ :=
  Matrix.of fun i j => b i * b j * ∑ y, if y = U then 0 else W U y * (spin (τ i y) * spin (τ j y))

end KacSpinGlass.Limit
