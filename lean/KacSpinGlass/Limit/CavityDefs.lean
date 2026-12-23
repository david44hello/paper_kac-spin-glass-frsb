-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The one-site cavity step: definitions

* `redCoeff J β U` is the coefficient array of the Kac Hamiltonian with all bonds at the site `U`
  removed; the spin at `U` is then free and fair. `redMoment J β U ι f = E⟨f⟩` is the disorder
  average for this reduced Hamiltonian.
* `cavFun n m A` is the ratio of the cavity weight of `n` replicas, with the spins at the added
  site averaged against `∏_{a ∈ A} σ_U^a`, and of the `n`-th power of the empirical normalization
  given by `m` auxiliary replicas, as a function of the cavity fields.
* `cavGauss n m A C` is its mean for a centered Gaussian field vector with covariance `C`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-- Coefficients of the Kac Hamiltonian with all bonds at the site `U` removed. -/
noncomputable def redCoeff {Λ : Type} [AddGroup Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (U : Λ) :
    (Λ → Bool) → Λ × Λ → ℝ :=
  fun σ p => if p.1 = U ∨ p.2 = U then 0 else kacCoeff J β σ p

/-- `E⟨f⟩` for `ι`-indexed replicas of the reduced Gibbs measure, without the bonds at `U`. -/
noncomputable def redMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (U : Λ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsAvg (gaussHam (redCoeff J β U) g) ι f ∂(stdGaussian (Λ × Λ))

/-- The cavity ratio
`(∏_{a ∈ A} sinh x_a) (∏_{a ∉ A} cosh x_a) / (m⁻¹ ∑_j cosh x_{inr j})ⁿ`
of the fields `x` of `n` displayed and `m` auxiliary replicas. -/
noncomputable def cavFun (n m : ℕ) (A : Finset (Fin n)) (x : Fin n ⊕ Fin m → ℝ) : ℝ :=
  (∏ a ∈ A, Real.sinh (x (.inl a))) * (∏ a ∈ Aᶜ, Real.cosh (x (.inl a))) /
    ((1 / (m : ℝ)) * ∑ j, Real.cosh (x (.inr j))) ^ n

/-- The mean of `cavFun n m A` under the centered Gaussian law with covariance matrix `C`. -/
noncomputable def cavGauss (n m : ℕ) (A : Finset (Fin n))
    (C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n ⊕ Fin m), cavFun n m A (fun i => x i) ∂(multivariateGaussian 0 C)

end KacSpinGlass.Limit
