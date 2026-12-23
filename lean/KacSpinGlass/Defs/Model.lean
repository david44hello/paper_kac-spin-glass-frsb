-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Gaussian spin-glass free energies on finite configuration sets

A spin `σ_x ∈ {-1, 1}` is encoded by a Boolean (`spin true = 1`, `spin false = -1`).
A centered Gaussian Hamiltonian on the configurations `S → Bool` is given by a coefficient
array `a : (S → Bool) → ι → ℝ` and i.i.d. standard Gaussian disorder `g : ι → ℝ`:
`H_g(σ) = ∑_k a(σ,k) g_k`, with covariance `C_a(σ,τ) = ∑_k a(σ,k) a(τ,k)`.
`freeEnergy a = E log ∑_σ exp(H_g(σ))` is the unnormalized expected log partition function.

The zero-field Sherrington–Kirkpatrick pressure `skPressure N β` uses the unordered-pair
Hamiltonian `β N^{-1/2} ∑_{i<j} g_{ij} σ_i σ_j`; the Kac pressure `kacPressure J β` uses the
ordered-pair Hamiltonian `β ∑_{x,y} √(J(x-y)/2) g_{x,y} σ_x σ_y` of the paper's (3).

The Gaussian interpolation identity is stated here as a named proposition and is proved in this
library (`eq_11_gaussian_interpolation`). The SK bounds of Guerra and of Aronow–Lopatto, which the
paper cites, are stated as named propositions; theorems that use them take them as explicit
hypotheses.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory

/-- The covariance `C_a(σ,τ) = E[H(σ) H(τ)] = ∑_k a(σ,k) a(τ,k)`. -/
def hamCov {S ι : Type} [Fintype ι] (a : (S → Bool) → ι → ℝ) (σ τ : S → Bool) : ℝ :=
  ∑ k, a σ k * a τ k

/-- The interpolating Hamiltonian `√t X_σ + √(1-t) Y_σ`, with `X = H_a` driven by `g` and
`Y = H_b` driven by an independent disorder `g'`. -/
noncomputable def interpHam {S ι κ : Type} [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) (t : ℝ) (g : ι → ℝ) (g' : κ → ℝ)
    (σ : S → Bool) : ℝ :=
  Real.sqrt t * gaussHam a g σ + Real.sqrt (1 - t) * gaussHam b g' σ

/-- `φ(t) = E log ∑_σ exp(√t X_σ + √(1-t) Y_σ)` with `X`, `Y` independent. -/
noncomputable def interpFreeEnergy {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    [Fintype κ] (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) (t : ℝ) : ℝ :=
  ∫ g, ∫ g', Real.log (∑ σ, Real.exp (interpHam a b t g g' σ)) ∂(stdGaussian κ)
    ∂(stdGaussian ι)

/-- **Gaussian interpolation**, the identity (11) of the paper (which cites Talagrand 2011, *Mean
Field Models for Spin Glasses* Vol. I, and Panchenko 2013, *The Sherrington–Kirkpatrick Model*; in
this form, e.g., Panchenko, arXiv:1412.0170, Lemma 1), in unnormalized form: for independent
centered Gaussian processes `X = H_a`, `Y = H_b` on a finite configuration set,
`φ(t) = E log ∑_σ exp(√t X_σ + √(1-t) Y_σ)` is continuous on `[0,1]`, and on `(0,1)` it has
derivative `φ'(t) = ½ E⟨Δ(σ¹,σ¹) - Δ(σ¹,σ²)⟩_t` with `Δ = C_X - C_Y`. -/
def GaussianInterpolation : Prop :=
  ∀ (S ι κ : Type) [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ),
    ContinuousOn (interpFreeEnergy a b) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (interpFreeEnergy a b)
      ((1 / 2) * ∫ g, ∫ g', gibbsPair (interpHam a b t g g')
          (fun σ τ => (hamCov a σ σ - hamCov b σ σ) - (hamCov a σ τ - hamCov b σ τ))
          ∂(stdGaussian κ) ∂(stdGaussian ι)) t

/-- **Guerra's bound** (Guerra 2003, Comm. Math. Phys. 233, Theorem 3; restated in Aronow–Lopatto,
*An `N^{-7/10}` bound ...*, §1.2) for a number `P`, the SK Parisi free energy at `β`:
`p_{N,β} ≤ P` for every `N ≥ 1`. -/
def GuerraBound (β P : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → skPressure N β ≤ P

/-- A coupling profile on a finite additive group (the paper's (10)):
`J ≥ 0`, `J(-x) = J(x)`, `∑_x J(x) = 1`. -/
def IsCouplingProfile {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) : Prop :=
  (∀ x, 0 ≤ J x) ∧ (∀ x, J (-x) = J x) ∧ ∑ x, J x = 1

end KacSpinGlass
