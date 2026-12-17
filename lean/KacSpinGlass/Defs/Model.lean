-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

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

/-- The spin value `σ_x ∈ {-1, 1}` encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The law of a family of i.i.d. standard Gaussian random variables indexed by `ι`. -/
noncomputable def stdGaussian (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The Gaussian Hamiltonian `H_g(σ) = ∑_k a(σ,k) g_k` of a coefficient array `a`. -/
def gaussHam {S ι : Type} [Fintype ι] (a : (S → Bool) → ι → ℝ) (g : ι → ℝ)
    (σ : S → Bool) : ℝ :=
  ∑ k, a σ k * g k

/-- The covariance `C_a(σ,τ) = E[H(σ) H(τ)] = ∑_k a(σ,k) a(τ,k)`. -/
def hamCov {S ι : Type} [Fintype ι] (a : (S → Bool) → ι → ℝ) (σ τ : S → Bool) : ℝ :=
  ∑ k, a σ k * a τ k

/-- `E log ∑_σ exp(H_g(σ))` for i.i.d. standard Gaussian disorder `g`. -/
noncomputable def freeEnergy {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (a : (S → Bool) → ι → ℝ) : ℝ :=
  ∫ g, Real.log (∑ σ, Real.exp (gaussHam a g σ)) ∂(stdGaussian ι)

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

/-- The two-replica Gibbs average `⟨f(σ¹,σ²)⟩` for the Gibbs measure `∝ exp(H(σ))`. -/
noncomputable def gibbsPair {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (f : (S → Bool) → (S → Bool) → ℝ) : ℝ :=
  (∑ σ, ∑ τ, Real.exp (H σ) * Real.exp (H τ) * f σ τ) / (∑ σ, Real.exp (H σ)) ^ 2

/-- **Gaussian interpolation**, the identity (11) of the paper (which cites Talagrand 2011,
*Mean Field Models for Spin Glasses* Vol. I, and Panchenko 2013, *The Sherrington–Kirkpatrick
Model*; in this form, e.g., Panchenko, arXiv:1412.0170, Lemma 1), in unnormalized form: for independent centered Gaussian processes
`X = H_a`, `Y = H_b` on a finite configuration set, `φ(t) = E log ∑_σ exp(√t X_σ + √(1-t) Y_σ)`
is continuous on `[0,1]`, and on `(0,1)` it has derivative
`φ'(t) = ½ E⟨Δ(σ¹,σ¹) - Δ(σ¹,σ²)⟩_t` with `Δ = C_X - C_Y`. -/
def GaussianInterpolation : Prop :=
  ∀ (S ι κ : Type) [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ),
    ContinuousOn (interpFreeEnergy a b) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (interpFreeEnergy a b)
      ((1 / 2) * ∫ g, ∫ g', gibbsPair (interpHam a b t g g')
          (fun σ τ => (hamCov a σ σ - hamCov b σ σ) - (hamCov a σ τ - hamCov b σ τ))
          ∂(stdGaussian κ) ∂(stdGaussian ι)) t

/-- Unordered pairs `i < j` of `N` sites. -/
abbrev SKPairs (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Coefficients `β N^{-1/2} σ_i σ_j` of the zero-field SK Hamiltonian on unordered pairs. -/
noncomputable def skCoeff (N : ℕ) (β : ℝ) : (Fin N → Bool) → SKPairs N → ℝ :=
  fun σ p => β / Real.sqrt N * spin (σ p.1.1) * spin (σ p.1.2)

/-- The zero-field SK expected pressure
`p_{N,β} = N⁻¹ E log ∑_σ exp(β N^{-1/2} ∑_{i<j} g_{ij} σ_i σ_j)`. -/
noncomputable def skPressure (N : ℕ) (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * freeEnergy (skCoeff N β)

/-- **Guerra's bound** (Guerra 2003, Comm. Math. Phys. 233, Theorem 3; restated in Aronow–Lopatto,
*An `N^{-7/10}` bound ...*, §1.2) for a number `P`, the SK Parisi free energy at `β`:
`p_{N,β} ≤ P` for every `N ≥ 1`. -/
def GuerraBound (β P : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → skPressure N β ≤ P

/-- **The Aronow–Lopatto finite-size bound** (Aronow–Lopatto, *An `N^{-7/10}` bound for the
finite-size bias of the Sherrington–Kirkpatrick free energy*, Theorem 1.1) with constant `C`,
for the SK Parisi free energy `P` at `β`: `P - p_{N,β} ≤ C N^{-7/10}` for every `N ≥ 2`. -/
def ALFiniteSizeBound (β P C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → P - skPressure N β ≤ C * (N : ℝ) ^ (-(7 / 10 : ℝ))

/-- A coupling profile on a finite additive group (the paper's (10)):
`J ≥ 0`, `J(-x) = J(x)`, `∑_x J(x) = 1`. -/
def IsCouplingProfile {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) : Prop :=
  (∀ x, 0 ≤ J x) ∧ (∀ x, J (-x) = J x) ∧ ∑ x, J x = 1

/-- The circulant matrix `[J(x-y)]_{x,y}` is positive semidefinite. -/
def IsPosSemidefKernel {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) : Prop :=
  ∀ v : Λ → ℝ, 0 ≤ ∑ x, ∑ y, J (x - y) * v x * v y

/-- Coefficients `β √(J(x-y)/2) σ_x σ_y` of the ordered-pair Kac Hamiltonian (3). -/
noncomputable def kacCoeff {Λ : Type} [AddGroup Λ] (J : Λ → ℝ) (β : ℝ) :
    (Λ → Bool) → Λ × Λ → ℝ :=
  fun σ p => β * Real.sqrt (J (p.1 - p.2) / 2) * spin (σ p.1) * spin (σ p.2)

/-- The expected pressure per site `p_L(β; J) = N⁻¹ E log ∑_σ exp(H_J(σ))`. -/
noncomputable def kacPressure {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) : ℝ :=
  (Fintype.card Λ : ℝ)⁻¹ * freeEnergy (kacCoeff J β)

end KacSpinGlass
