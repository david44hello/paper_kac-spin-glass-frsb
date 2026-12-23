-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-! ## The spin-glass models -/

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-- The spin value `σ_x ∈ {-1, 1}` encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The law of a family of i.i.d. standard Gaussian random variables indexed by `ι`. -/
noncomputable def stdGaussian (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The Gaussian Hamiltonian `H_g(σ) = ∑_k a(σ,k) g_k` of a coefficient array `a`. -/
def gaussHam {S ι : Type} [Fintype ι] (a : (S → Bool) → ι → ℝ) (g : ι → ℝ)
    (σ : S → Bool) : ℝ :=
  ∑ k, a σ k * g k

/-- `E log ∑_σ exp(H_g(σ))` for i.i.d. standard Gaussian disorder `g`. -/
noncomputable def freeEnergy {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (a : (S → Bool) → ι → ℝ) : ℝ :=
  ∫ g, Real.log (∑ σ, Real.exp (gaussHam a g σ)) ∂(stdGaussian ι)

/-- The two-replica Gibbs average `⟨f(σ¹,σ²)⟩` for the Gibbs measure `∝ exp(H(σ))`. -/
noncomputable def gibbsPair {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (f : (S → Bool) → (S → Bool) → ℝ) : ℝ :=
  (∑ σ, ∑ τ, Real.exp (H σ) * Real.exp (H τ) * f σ τ) / (∑ σ, Real.exp (H σ)) ^ 2

/-- Unordered pairs `i < j` of `N` sites. -/
abbrev SKPairs (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Coefficients `β N^{-1/2} σ_i σ_j` of the zero-field SK Hamiltonian on unordered pairs. -/
noncomputable def skCoeff (N : ℕ) (β : ℝ) : (Fin N → Bool) → SKPairs N → ℝ :=
  fun σ p => β / Real.sqrt N * spin (σ p.1.1) * spin (σ p.1.2)

/-- The zero-field SK expected pressure
`p_{N,β} = N⁻¹ E log ∑_σ exp(β N^{-1/2} ∑_{i<j} g_{ij} σ_i σ_j)` for `N ≥ 1`, and `0` for `N = 0`. -/
noncomputable def skPressure (N : ℕ) (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * freeEnergy (skCoeff N β)

/-- Coefficients `β √(J(x-y)/2) σ_x σ_y` of the ordered-pair Kac Hamiltonian (3). -/
noncomputable def kacCoeff {Λ : Type} [AddGroup Λ] (J : Λ → ℝ) (β : ℝ) :
    (Λ → Bool) → Λ × Λ → ℝ :=
  fun σ p => β * Real.sqrt (J (p.1 - p.2) / 2) * spin (σ p.1) * spin (σ p.2)

/-- The expected pressure per site `p_L(β; J) = N⁻¹ E log ∑_σ exp(H_J(σ))`. -/
noncomputable def kacPressure {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) : ℝ :=
  (Fintype.card Λ : ℝ)⁻¹ * freeEnergy (kacCoeff J β)

/-- The circulant matrix `[J(x-y)]_{x,y}` is positive semidefinite. -/
def IsPosSemidefKernel {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) : Prop :=
  ∀ v : Λ → ℝ, 0 ≤ ∑ x, ∑ y, J (x - y) * v x * v y

/-- The periodic torus `Λ_L = (ℤ/Lℤ)^d`. -/
abbrev Torus (d L : ℕ) : Type := Fin d → ZMod L

/-- Reduction `ℤ^d → (ℤ/Lℤ)^d`. -/
def reduceMod (d L : ℕ) (y : Fin d → ℤ) : Torus d L := fun i => (y i : ZMod L)

/-- The cosine transform `K̂(ξ) = ∫ K(x) cos(ξ·x) dx`; for an even real `K` it is the Fourier
transform `∫ K(x) e^{-iξ·x} dx` of the paper's (1). -/
noncomputable def cosTransform {d : ℕ} (K : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ∫ x, K x * Real.cos (∑ i, ξ i * x i)

/-- An admissible interaction profile (Section 1.1): smooth, even, nonnegative, of integral `1`, with nonnegative
Fourier transform, supported in `{|x|_∞ ≤ rK}`. -/
structure Admissible (d : ℕ) (K : (Fin d → ℝ) → ℝ) (rK : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  nonneg : ∀ x, 0 ≤ K x
  even : ∀ x, K (-x) = K x
  support : ∀ x, K x ≠ 0 → ‖x‖ ≤ rK
  integral_eq_one : ∫ x, K x = 1
  cosTransform_nonneg : ∀ ξ, 0 ≤ cosTransform K ξ

/-- `Z_R = ∑_{y ∈ ℤ^d} K(y/R)`. -/
noncomputable def latticeMass {d : ℕ} (K : (Fin d → ℝ) → ℝ) (R : ℝ) : ℝ :=
  ∑' y : Fin d → ℤ, K (fun i => (y i : ℝ) / R)

/-- The lattice profile `J_R(y) = K(y/R) / Z_R` on `ℤ^d`. -/
noncomputable def latticeProfile {d : ℕ} (K : (Fin d → ℝ) → ℝ) (R : ℝ) (y : Fin d → ℤ) : ℝ :=
  K (fun i => (y i : ℝ) / R) / latticeMass K R

/-- The periodization `Π_L f(x) = ∑_{z ∈ ℤ^d} f(x + Lz)` of a function on `ℤ^d`: the sum of
`f` over the integer points that reduce to `x` modulo `L`. -/
noncomputable def periodize {d : ℕ} (L : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Torus d L) : ℝ :=
  ∑' y : {y : Fin d → ℤ // reduceMod d L y = x}, f y

/-- The periodized Kac coupling profile `J_{R,L}` of (2). -/
noncomputable def kacProfile {d : ℕ} (K : (Fin d → ℝ) → ℝ) (R : ℝ) (L : ℕ) : Torus d L → ℝ :=
  periodize L (latticeProfile K R)

/-- The rate exponent `a(d) = 7d / (7d + 10)`. -/
noncomputable def rateExponent (d : ℕ) : ℝ := 7 * d / (7 * d + 10)

/-- The limit `lim_{N → ∞} p_{N,β}` of the zero-field SK pressures. -/
noncomputable def skLimit (β : ℝ) : ℝ := limUnder atTop (fun N : ℕ => skPressure N β)

/-- `⟨f((σ^a)_{a ∈ ι})⟩`: the average of `f` over i.i.d. replicas `σ^a`, `a ∈ ι`, of the Gibbs
measure `∝ exp(H(σ))`. -/
noncomputable def gibbsAvg {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → S → Bool) → ℝ) : ℝ :=
  (∑ σ : ι → S → Bool, (∏ a, Real.exp (H (σ a))) * f σ) / (∑ σ, Real.exp (H σ)) ^ Fintype.card ι

/-- `E⟨f⟩`: the disorder average of `⟨f⟩` for the Kac Hamiltonian with coupling profile `J`. -/
noncomputable def kacMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsAvg (gaussHam (kacCoeff J β) g) ι f ∂(stdGaussian (Λ × Λ))

/-- `E⟨f(σ, τ)⟩` for two temperatures with common disorder: `σ ~ G_{β₁}` and `τ ~ G_{β₂}` are
independent given the disorder `g`. -/
noncomputable def kacCrossMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β₁ β₂ : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) : ℝ :=
  ∫ g, (∑ σ, ∑ τ, Real.exp (gaussHam (kacCoeff J β₁) g σ) *
      Real.exp (gaussHam (kacCoeff J β₂) g τ) * f σ τ) /
    ((∑ σ, Real.exp (gaussHam (kacCoeff J β₁) g σ)) *
      ∑ τ, Real.exp (gaussHam (kacCoeff J β₂) g τ)) ∂(stdGaussian (Λ × Λ))

/-- `E⟨f⟩` for `ι`-indexed replicas of the zero-field SK model on `N` sites. -/
noncomputable def skMoment (N : ℕ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → Fin N → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsAvg (gaussHam (skCoeff N β) g) ι f ∂(stdGaussian (SKPairs N))

/-- The local overlap `R_D(σ, τ) = |D|⁻¹ ∑_{x ∈ D} σ_x τ_x` in a nonempty window `D`, and `0` for an
empty one. The sides of the windows in the theorems tend to infinity, so only finitely many can be empty. -/
noncomputable def overlap {S : Type} (D : Finset S) (σ τ : S → Bool) : ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, spin (σ x) * spin (τ x)

/-- The overlap matrix `(R_D(σ^a, σ^b))_{a,b ∈ ι}` of a family of replicas. -/
noncomputable def overlapMatrix {S ι : Type} (D : Finset S) (σ : ι → S → Bool) : ι → ι → ℝ :=
  fun a b => overlap D (σ a) (σ b)

/-- The cubic window `x₀ + {0, …, s-1}^d` of side `s` on the torus `(ℤ/Lℤ)^d`. -/
def cube {d L : ℕ} (x₀ : Torus d L) (s : ℕ) : Finset (Torus d L) :=
  (Finset.univ : Finset (Fin d → Fin s)).image fun y => x₀ + fun i => ((y i : ℕ) : ZMod L)

end KacSpinGlass

/-! ## The gradient energy of Theorem 1.1 (b) -/

namespace KacSpinGlass

open MeasureTheory

/-- Coordinate displacement on the torus. -/
def torusStep {d L : ℕ} (j : Fin d) : Torus d L :=
  fun i => if i = j then 1 else 0

/-- The spatial generator `R² Δ`. -/
noncomputable def scaledLap {d L : ℕ} (R : ℝ) (f : Torus d L → ℝ) (x : Torus d L) : ℝ :=
  ∑ j : Fin d, R ^ 2 * (f (x + torusStep j) + f (x - torusStep j) - 2 * f x)

section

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

end

section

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

end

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

/-! ## The Parisi equation -/

namespace KacSpinGlass.General

open MeasureTheory Set

/-- `a(t) = ρ([0, t])` (`ρ` is carried by `[0, K]`). -/
noncomputable def distFun (ρ : Measure ℝ) (t : ℝ) : ℝ := ρ.real (Iic t)

/-- The solution of `φ_t = -(φ_xx + a φ_x²)/2`, `φ(K,x) = log (2 cosh x)`, with its derivatives.
The time derivative exists at every `t` that is not an atom of `ρ`; the exceptional set is
countable. The bounds are those of Lemmas 2.1, 2.2 and 2.3 of the overlap paper, in the time `t` of
its (6.8). The constant `2 exp (4K)` is in the proof of Lemma 2.3 and after (6.8). -/
structure ParisiSolution (K : ℝ) (ρ : Measure ℝ) (φ u V φ₃ : ℝ → ℝ → ℝ) : Prop where
  terminal : ∀ x, φ K x = Real.log (2 * Real.cosh x)
  deriv_phi : ∀ t ∈ Icc 0 K, ∀ x, HasDerivAt (φ t) (u t x) x
  deriv_u : ∀ t ∈ Icc 0 K, ∀ x, HasDerivAt (u t) (V t x) x
  deriv_V : ∀ t ∈ Icc 0 K, ∀ x, HasDerivAt (V t) (φ₃ t x) x
  cont_phi : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 K ×ˢ univ)
  cont_u : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 K ×ˢ univ)
  cont_V : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Icc 0 K ×ˢ univ)
  cont_phi₃ : ContinuousOn (fun p : ℝ × ℝ => φ₃ p.1 p.2) (Icc 0 K ×ˢ univ)
  pde_phi : ∀ t ∈ Ioo 0 K, ρ {t} = 0 → ∀ x,
    HasDerivAt (fun s => φ s x) (-(V t x + distFun ρ t * u t x ^ 2) / 2) t
  pde_u : ∀ t ∈ Ioo 0 K, ρ {t} = 0 → ∀ x,
    HasDerivAt (fun s => u s x) (-(φ₃ t x + 2 * distFun ρ t * u t x * V t x) / 2) t
  even_phi : ∀ t ∈ Icc 0 K, ∀ x, φ t (-x) = φ t x
  abs_u_lt : ∀ t ∈ Icc 0 K, ∀ x, |u t x| < 1
  V_pos : ∀ t ∈ Icc 0 K, ∀ x, 0 < V t x
  V_le : ∀ t ∈ Icc 0 K, ∀ x, V t x ≤ 1 - u t x ^ 2
  abs_phi₃_le : ∀ t ∈ Icc 0 K, ∀ x, |φ₃ t x| ≤ 4
  one_sub_u_le : ∀ t ∈ Icc 0 K, ∀ x, 1 - u t x ≤ 2 * Real.exp (4 * K) * Real.exp (-2 * x)

end KacSpinGlass.General

/-! ## The Parisi measure, its diffusion and the cited theorems -/

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

/-- The image of `μ` under `q ↦ β² q`. -/
noncomputable def covMeasure (β : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map fun q => β ^ 2 * q

/-- The Parisi functional `Φ_ν(0, 0) - (1/2) ∫_0^1 β² q ν([0, q]) dq`, AL (2.4). -/
noncomputable def parisiValue (β : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  φ 0 0 - β ^ 2 / 2 * ∫ q in (0 : ℝ)..1, q * ν.real (Iic q)

/-- `μ` is a probability measure on `[0, 1]` that minimizes the Parisi functional, and `φ, u, V, φ₃`
are the solution of its Parisi equation with the first three derivatives in `x`. The field `minimal`
compares `μ` with every `ν` whose equation has such a solution, and by the sources every `ν` has
one. -/
structure IsParisiMeasure (β : ℝ) (μ : Measure ℝ) (φ u V φ₃ : ℝ → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  supp : ∀ᵐ q ∂μ, q ∈ Icc 0 1
  sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃
  minimal : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ᵐ q ∂ν, q ∈ Icc 0 1) →
    ∀ φ' u' V' φ₃' : ℝ → ℝ → ℝ, ParisiSolution (β ^ 2) (covMeasure β ν) φ' u' V' φ₃' →
      parisiValue β μ φ ≤ parisiValue β ν φ'

/-- `q_β`, the largest point of the support. -/
noncomputable def topPoint (μ : Measure ℝ) : ℝ := sSup μ.support

section

variable {Ω : Type} [MeasurableSpace Ω]

/-- `X r x t`, `t ∈ [r, K]`, is the Parisi diffusion `dX = a(t) u(t, X) dt + dB` started from `x` at
time `r`, AL (2.6) and (6.4), with `a(t) = ρ([0, t])`; all of them are driven by the Brownian
motion `B`. -/
def IsParisiFlow (K : ℝ) (ρ : Measure ℝ) (u : ℝ → ℝ → ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (X : ℝ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ r ∈ Icc 0 K, ∀ x, (∀ t, Measurable (X r x t)) ∧ ∀ᵐ ω ∂P, ContinuousOn (fun t => X r x t ω)
    (Icc r K) ∧ ∀ t ∈ Icc r K, X r x t ω = x + (∫ s in r..t, distFun ρ s * u s (X r x s ω)) +
      (B t.toNNReal ω - B r.toNNReal ω)

/-- The Parisi diffusion of `μ` at inverse temperature `β`: a Brownian motion on a probability
space, and the solutions of the diffusion equation driven by it. -/
structure IsParisiDiffusionOf (β : ℝ) (μ : Measure ℝ) (u : ℝ → ℝ → ℝ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (X : ℝ → ℝ → ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  brownian : IsBrownianReal B P
  flow : IsParisiFlow (β ^ 2) (covMeasure β μ) u P B X

/-- `ν_q(z^a) = E[u(t, X_t)^a]` at the time `t = β² q`, the one-group coefficient of AL Lemma
3.2. -/
noncomputable def coefOne (β : ℝ) (u : ℝ → ℝ → ℝ) (P : Measure Ω) (X : ℝ → ℝ → ℝ → Ω → ℝ)
    (a : ℕ) (q : ℝ) : ℝ :=
  ∫ ω, u (β ^ 2 * q) (X 0 0 (β ^ 2 * q) ω) ^ a ∂P

/-- `ν^S_r(z₁^a z₂^b)`, the two-group coefficient of AL Lemma 3.2: two diffusions agree up to the
level `|r|` and are independent afterwards, given their common value; for `r < 0` the second one is
reflected. -/
noncomputable def coefTwo (β : ℝ) (u : ℝ → ℝ → ℝ) (P : Measure Ω) (X : ℝ → ℝ → ℝ → Ω → ℝ)
    (a b : ℕ) (r S : ℝ) : ℝ :=
  (if r < 0 then (-1) ^ b else 1) * ∫ ω,
    (∫ ω', u (β ^ 2 * S) (X (β ^ 2 * |r|) (X 0 0 (β ^ 2 * |r|) ω) (β ^ 2 * S) ω') ^ a ∂P) *
    (∫ ω', u (β ^ 2 * S) (X (β ^ 2 * |r|) (X 0 0 (β ^ 2 * |r|) ω) (β ^ 2 * S) ω') ^ b ∂P) ∂P

end

/-- **The Aronow–Lopatto finite-size bound** (Aronow–Lopatto, *An `N^{-7/10}` bound for the
finite-size bias of the Sherrington–Kirkpatrick free energy*, Theorem 1.1) with constant `C`,
for the SK Parisi free energy `P` at `β`: `P - p_{N,β} ≤ C N^{-7/10}` for every `N ≥ 2`. -/
def ALFiniteSizeBound (β P C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → P - skPressure N β ≤ C * (N : ℝ) ^ (-(7 / 10 : ℝ))

/-- A spin-monomial construction of Aronow–Lopatto, Section 3.1: `ℓ` replicas, a target overlap
matrix `M`, a monomial `P0` of the `ℓ` spins at one site, and its scalar coefficient `c`
(Aronow–Lopatto, Lemma 3.2). -/
structure Construction where
  /-- The number of replicas. -/
  ℓ : ℕ
  /-- The target overlap matrix. -/
  M : Fin ℓ → Fin ℓ → ℝ
  /-- The spin monomial at one site. -/
  P0 : (Fin ℓ → Bool) → ℝ
  /-- The scalar coefficient. -/
  c : ℝ

/-- The window average `A_D = |D|⁻¹ ∑_{x ∈ D} P0(σ¹_x, …, σ^ℓ_x)`. -/
noncomputable def monomialAvg {S : Type} (D : Finset S) (κ : Construction)
    (σ : Fin κ.ℓ → S → Bool) : ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, κ.P0 fun a => σ a x

/-- The indicator of the deviation event `E_D(η, δ)` (Section 4.1): every overlap
`R_D(σ^a, σ^b)`, `a < b`, is within `η` of `M a b`, and `|A_D - c| > δ`. -/
noncomputable def deviation {S : Type} (D : Finset S) (κ : Construction) (η δ : ℝ)
    (σ : Fin κ.ℓ → S → Bool) : ℝ :=
  by classical exact
    if (∀ a b : Fin κ.ℓ, a < b → |overlap D (σ a) (σ b) - κ.M a b| < η) ∧
        δ < |monomialAvg D κ σ - κ.c| then 1 else 0

/-- One group of `k` replicas with mutual overlap `S`, and the product of the first `a` spins
(AL Section 3.1). -/
noncomputable def oneGroup (k a : ℕ) (S c : ℝ) : Construction where
  ℓ := k
  M i j := if i = j then 1 else S
  P0 e := ∏ i : Fin k, if (i : ℕ) < a then spin (e i) else 1
  c := c

/-- Two groups of `k` replicas with overlap `S` inside each group and `r` between them, and the
product of the first `a` spins of the first and the first `b` spins of the second group. -/
noncomputable def twoGroup (k a b : ℕ) (r S c : ℝ) : Construction where
  ℓ := k + k
  M i j := if i = j then 1 else if ((i : ℕ) < k ↔ (j : ℕ) < k) then S else r
  P0 e := ∏ i : Fin (k + k), if (i : ℕ) < a ∨ (k ≤ (i : ℕ) ∧ (i : ℕ) < k + b) then spin (e i) else 1
  c := c

/-- **AL Lemma 3.4**, (3.14), for the SK model without field: the deviation bound for the one-group
and the two-group constructions, uniformly in the overlap levels, the width and the monomial. -/
def ALLemma34 (β : ℝ) (c₁ : ℕ → ℝ → ℝ) (c₂ : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ η ∈ Ioc (0 : ℝ) η₀,
      (∀ a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1,
        skMoment N β (Fin (oneGroup k a S (c₁ a S)).ℓ)
            (deviation Finset.univ (oneGroup k a S (c₁ a S)) η δ)
          ≤ C * Real.exp (-(c₀ * N))) ∧
      (∀ a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
        skMoment N β (Fin (twoGroup k a b r S (c₂ a b r S)).ℓ)
            (deviation Finset.univ (twoGroup k a b r S (c₂ a b r S)) η δ)
          ≤ C * Real.exp (-(c₀ * N)))

/-- **AL Lemma 5.3**, the part (5.3) and (5.5), without field: `J(q) = β² q - E[M artanh M]`, `M = u(t, X_t)` at the
time `t = β² q`, is smaller than `β² ∫ t² μ(dt)` for `0 ≤ q < q_β`, and equal to it for `q_β ≤ q ≤ 1`. -/
def ALLemma53 {Ω : Type} [MeasurableSpace Ω] (β : ℝ) (μ : Measure ℝ) (u : ℝ → ℝ → ℝ)
    (P : Measure Ω) (X : ℝ → ℝ → ℝ → Ω → ℝ) : Prop :=
  let J : ℝ → ℝ := fun q => β ^ 2 * q -
    ∫ ω, u (β ^ 2 * q) (X 0 0 (β ^ 2 * q) ω) * Real.artanh (u (β ^ 2 * q) (X 0 0 (β ^ 2 * q) ω)) ∂P
  (∀ q ∈ Ico 0 (topPoint μ), J q < β ^ 2 * ∫ t, t ^ 2 ∂μ) ∧
    ∀ q ∈ Icc (topPoint μ) 1, J q = β ^ 2 * ∫ t, t ^ 2 ∂μ

/-- **AL Proposition 5.4**, the part used here: the set of all `s ∈ (q_β, 1)` with
`E u(t, X_t)² = s` at the time `t = β² s` is countable (the source also says that it has no
accumulation point inside the interval). -/
def ALProp54 (μ : Measure ℝ) (c₁ : ℕ → ℝ → ℝ) : Prop :=
  {s | s ∈ Ioo (topPoint μ) 1 ∧ c₁ 2 s = s}.Countable

/-- **AL Lemma B.1** for the SK model without field (`p = 2`, `a = β/√2`): `P_β` is differentiable,
with derivative `(β/2) (1 - ∫ q² μ_β(dq))`. -/
def ALLemmaB1 (β : ℝ) (μ : Measure ℝ) : Prop :=
  HasDerivAt skLimit (β / 2 * (1 - ∫ q, q ^ 2 ∂μ)) β

/-- **Lopatto**, *Full replica symmetry breaking in the Sherrington–Kirkpatrick model*, Theorem 1.1,
(1.4) and (1.5): for `β > 1` there are `q_β, c_β ∈ (0, 1)` and a nonnegative function `ρ` on
`[0, q_β]` with `μ_β(ds) = ρ(s) 1_{[0, q_β)}(s) ds + c_β δ_{q_β}(ds)`, and the support of `μ_β` is
`[0, q_β]`. In the source `ρ` is smooth up to the boundary; only its continuity is recorded here. -/
def LopattoTheorem (μ : Measure ℝ) : Prop :=
  ∃ q ∈ Ioo (0 : ℝ) 1, ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 q) ∧
    (∀ s ∈ Icc 0 q, 0 ≤ ρ s) ∧
    μ = (volume.restrict (Ico 0 q)).withDensity (fun s => ENNReal.ofReal (ρ s))
      + ENNReal.ofReal c • Measure.dirac q ∧
    μ.support = Icc 0 q

end KacSpinGlass

/-! ## Overlap arrays, the cascade array and the Gaussian field -/

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

section

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

/-- The law of an i.i.d. sequence depends measurably on the law of its members. -/
theorem measurable_infinitePi_kernel (κ : Kernel α E) [IsMarkovKernel κ] :
    Measurable fun a => Measure.infinitePi fun _ : ℕ => κ a := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  induction s, hs using MeasurableSpace.induction_on_inter
    (h_eq := (generateFrom_squareCylinders (α := fun _ : ℕ => E)).symm)
    (h_inter := isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) with
  | empty => simp
  | basic t ht =>
    obtain ⟨s, f, hf, rfl⟩ := ht
    have hf' : ∀ i ∈ s, MeasurableSet (f i) := fun i _ => hf i (Set.mem_univ i)
    simp only [Measure.infinitePi_pi _ hf']
    exact Finset.measurable_prod _ fun i hi => κ.measurable_coe (hf' i hi)
  | compl t ht ih =>
    simp only [prob_compl_eq_one_sub ht]
    exact measurable_const.sub ih
  | iUnion f hd hm ih =>
    simp only [measure_iUnion hd hm]
    exact Measurable.ennreal_tsum ih

/-- The law of an i.i.d. sequence with the random one-point law `κ a`. -/
noncomputable def iidKernel (κ : Kernel α E) [IsMarkovKernel κ] : Kernel α (ℕ → E) where
  toFun a := Measure.infinitePi fun _ : ℕ => κ a
  measurable' := measurable_infinitePi_kernel κ

/-- The joint law of the environment `a ~ P` and of an i.i.d. sequence from `κ a`. -/
noncomputable def sampleLaw (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] :
    Measure (α × (ℕ → E)) :=
  P ⊗ₘ iidKernel κ

end

/-- An infinite overlap array. -/
abbrev Arr : Type := ℕ → ℕ → ℝ

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The overlap array of a sequence of vectors, with diagonal `1`. -/
noncomputable def gram (v : ℕ → E) : Arr := fun i j => if i = j then 1 else ⟪v i, v j⟫

end

/-- The block of the labels `0, …, n-1` of an infinite array. -/
def block (n : ℕ) (R : Arr) : Fin n → Fin n → ℝ := fun i j => R i j

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A symmetric array `T` with diagonal `K` and entries in `[-K, K]`, whose law does not change
when the labels are permuted. -/
structure IsExchArray (K : ℝ) (P : Measure Ω) (T : Ω → Arr) : Prop where
  meas : Measurable T
  symm : ∀ ω i j, T ω i j = T ω j i
  diag : ∀ ω i, T ω i i = K
  bound : ∀ᵐ ω ∂P, ∀ i j, |T ω i j| ≤ K
  exch : ∀ s : Equiv.Perm ℕ, P.map (fun ω i j => T ω (s i) (s j)) = P.map T

/-- The conclusions of the general theorem: the Ghirlanda–Guerra law of the absolute value of a new
overlap, ultrametricity of the absolute values, and consistent signs. -/
structure HasCascadeLaw (P : Measure Ω) (T : Ω → Arr) (ρ : Measure ℝ) : Prop where
  gg : ∀ n : ℕ, 1 ≤ n → ∀ (Φ : (Fin n → Fin n → ℝ) → ℝ), Measurable Φ → (∃ B, ∀ x, |Φ x| ≤ B) →
    ∀ (h : ℝ → ℝ), Measurable h → (∃ B, ∀ x, |h x| ≤ B) →
      n * ∫ ω, Φ (block n (T ω)) * h |T ω 0 n| ∂P
        = ∫ ω, Φ (block n (T ω)) * ((∫ t, h t ∂ρ) + ∑ j ∈ Finset.Ico 1 n, h |T ω 0 j|) ∂P
  ultra : ∀ᵐ ω ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
    min |T ω i j| |T ω i k| ≤ |T ω j k|
  sign : ∀ᵐ ω ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → T ω i j ≠ 0 → T ω i k ≠ 0 →
    T ω j k ≠ 0 ∧ SignType.sign (T ω j k) = SignType.sign (T ω i j) * SignType.sign (T ω i k)

end

section

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ]

/-- `Y v`, `v ∈ E`, is a centered Gaussian field on `(Γ, γ)` with covariance `β² ⟪v, w⟫`: every
finite linear combination `∑ t_j Y(v_j)` is `N(0, β² ‖∑ t_j v_j‖²)`, in terms of the characteristic
function. The field is jointly measurable, and it is the mean-square limit of fields that are
continuous in `v`. -/
structure IsGaussField (β : ℝ) (γ : Measure Γ) (Y : E → Γ → ℝ) : Prop where
  prob : IsProbabilityMeasure γ
  meas : Measurable fun p : E × Γ => Y p.1 p.2
  charFun : ∀ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ),
    ∫ g, Complex.exp (Complex.I * ((∑ j, t j * Y (v j) g : ℝ) : ℂ)) ∂γ
      = Complex.exp (-((β ^ 2 * ‖∑ j, t j • v j‖ ^ 2 / 2 : ℝ) : ℂ))
  approx : ∃ Y' : ℕ → E → Γ → ℝ, (∀ m, Measurable fun p : E × Γ => Y' m p.1 p.2) ∧
    (∀ m g, Continuous fun v => Y' m v g) ∧
    (∀ m v, ∫ g, (Y' m v g - Y v g) ^ 2 ∂γ ≤ β ^ 2 * ‖v‖ ^ 2) ∧
    ∀ v, Tendsto (fun m => ∫ g, (Y' m v g - Y v g) ^ 2 ∂γ) atTop (𝓝 0)

end

/-- The independent inputs: at step `n` a label `I ≤ n`, a level `ξ`, and the sign of label `n`. -/
abbrev CascadeInput : Type := (n : ℕ) → Fin (n + 1) × ℝ × Bool

/-- The law of the inputs: `I` uniform, `ξ ~ ρ`, fair signs, all independent. -/
noncomputable def cascadeInputLaw (ρ : Measure ℝ) : Measure CascadeInput :=
  Measure.infinitePi fun n =>
    (uniformOn (univ : Set (Fin (n + 1)))).prod (ρ.prod (uniformOn (univ : Set Bool)))

/-- The level `ℓ = max (ξ, max_{j < I} U j I)`. -/
noncomputable def newLevel (U : Arr) (I : ℕ) (ξ : ℝ) : ℝ :=
  (Finset.range I).fold max ξ fun j => U j I

/-- The overlap of the new label with the old label `k`. -/
noncomputable def newRow (U : Arr) (I : ℕ) (ξ : ℝ) (k : ℕ) : ℝ :=
  if k = I then newLevel U I ξ else min (U k I) (newLevel U I ξ)

/-- The nonnegative array of the labels `0, …, n`; all other entries are `K`. -/
noncomputable def cascadeStep (K : ℝ) (w : CascadeInput) : ℕ → Arr
  | 0 => fun _ _ => K
  | n + 1 => fun i j =>
      if i ≤ n ∧ j = n + 1 then newRow (cascadeStep K w n) (w n).1 (w n).2.1 i
      else if i = n + 1 ∧ j ≤ n then newRow (cascadeStep K w n) (w n).1 (w n).2.1 j
      else cascadeStep K w n i j

/-- The nonnegative cascade array. -/
noncomputable def cascadeAbs (K : ℝ) (w : CascadeInput) : Arr :=
  fun i j => cascadeStep K w (max i j) i j

/-- The symmetrized cascade array. -/
noncomputable def cascadeArray (K : ℝ) (w : CascadeInput) : Arr := fun i j =>
  (if (w i).2.2 then 1 else -1) * (if (w j).2.2 then 1 else -1) * cascadeAbs K w i j

/-- The law of the symmetrized cascade array. -/
noncomputable def cascadeLaw (K : ℝ) (ρ : Measure ℝ) : Measure Arr :=
  (cascadeInputLaw ρ).map (cascadeArray K)

/-- The sign `1` or `-1` of a Boolean. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- The array with the labels `i`, `s i = false`, flipped. -/
def flipArr (s : ℕ → Bool) (R : Arr) : Arr := fun i j => sgnB (s i) * sgnB (s j) * R i j

/-- The Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev HilbertSeq : Type := lp (fun _ : ℕ => ℝ) 2

noncomputable instance : MeasurableSpace HilbertSeq := borel _

end KacSpinGlass.Limit

/-! ## The notions of Theorem 1.2 -/

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped RealInnerProductSpace

section

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]

/-- The conclusion of Theorem 1.2 (a), for a sequence of Kac systems with `p` windows. -/
def ConvergesToCascade (μ : Measure ℝ) (J : ∀ n, Λ n → ℝ) (β : ℝ) {p : ℕ}
    (D : ∀ n, Fin p → Finset (Λ n)) : Prop :=
  ∀ (m : ℕ) (T : (Fin p → Fin m → Fin m → ℝ) → ℝ), Continuous T →
    Tendsto (fun n => kacMoment (J n) β (Fin m) fun σ => T fun j => overlapMatrix (D n j) σ) atTop
      (𝓝 (∫ U, T (fun _ => block m U) ∂cascadeLaw 1 μ))

end

/-- `(Q₀, G)` is a directing measure of the cascade array: the overlap array of i.i.d. vectors from
the random law `G ω`, `ω ~ Q₀`, on a Hilbert space is the cascade array. -/
def IsDirectingMeasure {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure ℝ) (Q₀ : Measure Ω₀) (G : Kernel Ω₀ E)
    [IsMarkovKernel G] : Prop :=
  (sampleLaw Q₀ G).map (fun p => gram p.2) = cascadeLaw 1 μ

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem measurable_gram_sequence : Measurable (gram (E := E)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold gram
  by_cases h : i = j
  · simp only [h, if_true]
    exact measurable_const
  · simp only [h, if_false]
    exact (measurable_pi_apply i).inner (measurable_pi_apply j)

/-- The law of the overlap array of i.i.d. vectors from one fixed law. -/
noncomputable def vectorArrayLaw (G : Measure E) [IsProbabilityMeasure G] :
    ProbabilityMeasure Arr :=
  ⟨(Measure.infinitePi fun _ : ℕ => G).map gram,
    (Measure.isProbabilityMeasure_map_iff measurable_gram_sequence.aemeasurable).2 inferInstance⟩

end

/-- Two labels are in the same cluster at the level `q`. -/
def SameCluster (q : ℝ) (R : Arr) (i j : ℕ) : Prop := i = j ∨ q < |R i j|

/-- The two-parameter sampling formula with parameters `(a, 0)`: the probability that the clusters
of `n` labels are the blocks of a given partition, which is described by a map `c` of the labels to
their blocks, `k` of them. It is `a^(k-1) (k-1)! / (n-1)! · ∏ (1-a)(2-a)⋯(n_j - 1 - a)`. -/
noncomputable def samplingFormula (a : ℝ) {n k : ℕ} (c : Fin n → Fin k) : ℝ :=
  a ^ (k - 1) * (k - 1).factorial / (n - 1).factorial *
    ∏ j : Fin k, ∏ i ∈ Finset.range ((Finset.univ.filter fun l => c l = j).card - 1), (i + 1 - a)

section

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The Gibbs measure `∝ exp(H(σ))` on `{-1,1}^S`. -/
noncomputable def gibbsMeasure (H : (S → Bool) → ℝ) : Measure (S → Bool) :=
  ∑ σ, ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) • Measure.dirac σ

instance isProbabilityMeasure_gibbsMeasure (H : (S → Bool) → ℝ) :
    IsProbabilityMeasure (gibbsMeasure H) := by
  have hZ : 0 < ∑ τ, Real.exp (H τ) :=
    Finset.sum_pos (fun τ _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨?_⟩
  simp only [gibbsMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => (div_pos (Real.exp_pos _) hZ).le,
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- The overlap arrays of an infinite sequence of configurations in `p` windows. -/
noncomputable def windowArrays {p : ℕ} (D : Fin p → Finset S) (σ : ℕ → S → Bool) : Fin p → Arr :=
  fun j a b => overlap (D j) (σ a) (σ b)

theorem measurable_windowArrays {p : ℕ} (D : Fin p → Finset S) : Measurable (windowArrays D) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  have h : Measurable fun q : (S → Bool) × (S → Bool) => overlap (D j) q.1 q.2 :=
    measurable_of_countable _
  have h' : Measurable fun σ : ℕ → S → Bool => (σ a, σ b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact h.comp h'

/-- The law of the overlap arrays of i.i.d. replicas from the Gibbs measure of `H`. -/
noncomputable def overlapArrayLaw {p : ℕ} (H : (S → Bool) → ℝ) (D : Fin p → Finset S) :
    ProbabilityMeasure (Fin p → Arr) :=
  ⟨(Measure.infinitePi fun _ : ℕ => gibbsMeasure H).map (windowArrays D),
    (Measure.isProbabilityMeasure_map_iff (measurable_windowArrays D).aemeasurable).2
      inferInstance⟩

end

/-- The `p`-fold repetition `diag_# ν` of an array law. -/
noncomputable def diagLaw (p : ℕ) (ν : ProbabilityMeasure Arr) : ProbabilityMeasure (Fin p → Arr) :=
  ⟨(ν : Measure Arr).map fun R _ => R,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

end KacSpinGlass

/-! ## The quenched spin law of Theorem 1.3 -/

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

section

variable {E : Type} [MeasurableSpace E] {m : ℕ}

/-- The weight `∏_r cosh(y_r(v))`. -/
noncomputable def coshWeight (y : Fin m → E → ℝ) (v : E) : ℝ := ∏ r, Real.cosh (y r v)

omit [MeasurableSpace E] in
theorem coshWeight_pos (y : Fin m → E → ℝ) (v : E) : 0 < coshWeight y v :=
  Finset.prod_pos fun _ _ => Real.cosh_pos _

theorem integral_coshWeight_pos {G : Measure E} [IsProbabilityMeasure G] {y : Fin m → E → ℝ}
    (h : Integrable (coshWeight y) G) : 0 < ∫ v, coshWeight y v ∂G := by
  refine (integral_pos_iff_support_of_nonneg (fun v => (coshWeight_pos y v).le) h).2 ?_
  rw [show Function.support (coshWeight y) = Set.univ from
    Set.eq_univ_of_forall fun v => (coshWeight_pos y v).ne']
  simp

/-- The measure `∏_r cosh(y_r(v)) G(dv) / Z`. If the weight is not integrable the value is `G`. In
the theorems this happens with probability zero (`theorem_1_3_weights`). -/
noncomputable def cavityMeasure (G : Measure E) (y : Fin m → E → ℝ) : Measure E :=
  open Classical in
  if Integrable (coshWeight y) G then
    G.withDensity fun v => ENNReal.ofReal (coshWeight y v / ∫ w, coshWeight y w ∂G)
  else G

instance isProbabilityMeasure_cavityMeasure (G : Measure E) [IsProbabilityMeasure G]
    (y : Fin m → E → ℝ) : IsProbabilityMeasure (cavityMeasure G y) := by
  unfold cavityMeasure
  split_ifs with h
  · have hZ := integral_coshWeight_pos h
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Filter.Eventually.of_forall fun v => (div_pos (coshWeight_pos y v) hZ).le), integral_div,
      div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

/-- The function `∏_r (1/2) exp(e_r y_r(v))`. -/
noncomputable def signWeight (y : Fin m → E → ℝ) (e : Fin m → Bool) (v : E) : ℝ :=
  ∏ r, 1 / 2 * Real.exp (spin (e r) * y r v)

omit [MeasurableSpace E] in
theorem signWeight_nonneg (y : Fin m → E → ℝ) (e : Fin m → Bool) (v : E) :
    0 ≤ signWeight y e v :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem half_exp_spin_le_cosh (b : Bool) (t : ℝ) :
    1 / 2 * Real.exp (spin b * t) ≤ Real.cosh t := by
  have h1 := Real.exp_pos t
  have h2 := Real.exp_pos (-t)
  rw [Real.cosh_eq]
  cases b <;> simp only [spin, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] <;>
    linarith

omit [MeasurableSpace E] in
theorem signWeight_le (y : Fin m → E → ℝ) (e : Fin m → Bool) (v : E) :
    signWeight y e v ≤ coshWeight y v :=
  Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => half_exp_spin_le_cosh _ _

theorem integrable_signWeight {G : Measure E} {y : Fin m → E → ℝ}
    (hy : ∀ r, AEMeasurable (y r) G) (h : Integrable (coshWeight y) G) (e : Fin m → Bool) :
    Integrable (signWeight y e) G := by
  have hm : AEMeasurable (signWeight y e) G := by
    unfold signWeight
    exact Finset.aemeasurable_fun_prod _ fun r _ =>
      (Real.measurable_exp.comp_aemeasurable ((hy r).const_mul _)).const_mul _
  refine h.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (signWeight_nonneg y e v)]
  exact signWeight_le y e v

omit [MeasurableSpace E] in
/-- The sum of a product test against the weights of the signs. -/
theorem sum_prod_mul_signWeight (y : Fin m → E → ℝ) (f : Fin m → Bool → ℝ) (v : E) :
    ∑ e, (∏ r, f r (e r)) * signWeight y e v =
      ∏ r, (f r true * (1 / 2 * Real.exp (y r v)) + f r false * (1 / 2 * Real.exp (-y r v))) := by
  have h := Fintype.prod_sum fun (r : Fin m) (b : Bool) =>
    f r b * (1 / 2 * Real.exp (spin b * y r v))
  simp only [Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false, one_mul,
    neg_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [signWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  cases e r <;> simp [spin]

omit [MeasurableSpace E] in
theorem sum_signWeight (y : Fin m → E → ℝ) (v : E) :
    ∑ e, signWeight y e v = coshWeight y v := by
  have h := sum_prod_mul_signWeight y (fun _ _ => 1) v
  simp only [Finset.prod_const_one, one_mul] at h
  rw [h, coshWeight]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Real.cosh_eq]
  ring

/-- The weight `(1/Z) ∫ ∏_r (1/2) exp(e_r y_r(v)) G(dv)` of the signs `e`. -/
noncomputable def quenchedWeight (G : Measure E) (y : Fin m → E → ℝ) (e : Fin m → Bool) : ℝ :=
  (∫ v, ∏ r, 1 / 2 * Real.exp (spin (e r) * y r v) ∂G) / ∫ w, coshWeight y w ∂G

theorem quenchedWeight_nonneg (G : Measure E) (y : Fin m → E → ℝ) (e : Fin m → Bool) :
    0 ≤ quenchedWeight G y e :=
  div_nonneg (integral_nonneg fun v => signWeight_nonneg y e v)
    (integral_nonneg fun v => (coshWeight_pos y v).le)

theorem sum_quenchedWeight {G : Measure E} [IsProbabilityMeasure G] {y : Fin m → E → ℝ}
    (hy : ∀ r, AEMeasurable (y r) G) (h : Integrable (coshWeight y) G) :
    ∑ e, quenchedWeight G y e = 1 := by
  have h1 := integral_finsetSum Finset.univ fun e _ => integrable_signWeight hy h e
  simp only [sum_signWeight] at h1
  unfold quenchedWeight
  rw [← Finset.sum_div]
  change (∑ e, ∫ v, signWeight y e v ∂G) / _ = 1
  rw [← h1, div_self (integral_coshWeight_pos h).ne']

/-- The law on `{-1,1}^m` with the weights `quenchedWeight`. If the fields are not measurable or the
weight is not integrable the value is the uniform law. In the theorems this happens with probability
zero (`theorem_1_3_weights`). -/
noncomputable def quenchedSpinLaw (G : Measure E) (y : Fin m → E → ℝ) : Measure (Fin m → Bool) :=
  open Classical in
  if (∀ r, AEMeasurable (y r) G) ∧ Integrable (coshWeight y) G then
    ∑ e, ENNReal.ofReal (quenchedWeight G y e) • Measure.dirac e
  else uniformOn Set.univ

instance isProbabilityMeasure_quenchedSpinLaw (G : Measure E) [IsProbabilityMeasure G]
    (y : Fin m → E → ℝ) : IsProbabilityMeasure (quenchedSpinLaw G y) := by
  unfold quenchedSpinLaw
  split_ifs with h
  · refine ⟨?_⟩
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => quenchedWeight_nonneg G y e,
      sum_quenchedWeight h.1 h.2, ENNReal.ofReal_one]
  · infer_instance

end

section

variable {S : Type} [Fintype S] [DecidableEq S] {m : ℕ}

/-- The law of the spins at the sites `A 1, …, A m` under the Gibbs measure of `H`. -/
noncomputable def localSpinLaw (H : (S → Bool) → ℝ) (A : Fin m → S) :
    ProbabilityMeasure (Fin m → Bool) :=
  ⟨(gibbsMeasure H).map fun σ r => σ (A r),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance⟩

/-- The Gibbs measure on the torus as a law on `{-1,1}^{ℤ^d}`, by periodic extension. -/
noncomputable def periodicLaw {d L : ℕ} [NeZero L] (H : (Torus d L → Bool) → ℝ) :
    ProbabilityMeasure ((Fin d → ℤ) → Bool) :=
  ⟨(gibbsMeasure H).map fun σ z => σ (reduceMod d L z),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance⟩

end

/-- The marginal of a law on `{-1,1}^{ℤ^d}` at the sites `a 1, …, a m`. -/
noncomputable def siteMarginal {d m : ℕ} (a : Fin m → Fin d → ℤ)
    (Γ : ProbabilityMeasure ((Fin d → ℤ) → Bool)) : ProbabilityMeasure (Fin m → Bool) :=
  ⟨(Γ : Measure ((Fin d → ℤ) → Bool)).map fun σ r => σ (a r),
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun r => measurable_pi_apply (a r)).aemeasurable).2 inferInstance⟩

/-- The random law `Γ ~ ℒ` on `{-1,1}^{ℤ^d}` has, at any finite list of distinct sites, the
law of the quenched spin law of the directing measure `(Q₀, G)` with independent fields `Y`. -/
def HasQuenchedMarginals {d : ℕ} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
    [MeasurableSpace E] (Q₀ : Measure Ω₀) (G : Kernel Ω₀ E) [IsMarkovKernel G] (γ : Measure Γ)
    (Y : E → Γ → ℝ) (ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin d → ℤ), Function.Injective a →
    ∀ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ,
      ∫ Γ', Ψ (siteMarginal a Γ') ∂ℒ =
        ∫ q, Ψ ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
          ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ))

end KacSpinGlass

/-! ## The infinite-volume-first limit of Corollary 1.5 -/

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

/-- The cubic window `z + {0, …, s-1}^d` of `ℤ^d`. -/
def latticeCube {d : ℕ} (z : Fin d → ℤ) (s : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (z i) (z i + s)

/-- The overlap arrays of an infinite sequence of configurations in `p` finite windows. -/
noncomputable def stateArrays {I : Type} {p : ℕ} (C : Fin p → Finset I) (σ : ℕ → I → Bool) :
    Fin p → Arr :=
  fun j a b => overlap (C j) (σ a) (σ b)

theorem continuous_overlap {I : Type} (C : Finset I) :
    Continuous fun q : (I → Bool) × (I → Bool) => overlap C q.1 q.2 := by
  have hs : Continuous spin := continuous_of_discreteTopology
  unfold overlap
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  exact (hs.comp ((continuous_apply x).comp continuous_fst)).mul
    (hs.comp ((continuous_apply x).comp continuous_snd))

theorem continuous_stateArrays {I : Type} {p : ℕ} (C : Fin p → Finset I) :
    Continuous (stateArrays C) := by
  refine continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => ?_
  have h : Continuous fun σ : ℕ → I → Bool => (σ a, σ b) := by fun_prop
  exact (continuous_overlap (C j)).comp h

/-- The law of the overlap arrays of i.i.d. replicas from the state `Γ`,
`Γ^{⊗∞} ∘ (R_{C_1}, …, R_{C_p})⁻¹`. -/
noncomputable def stateArrayLaw {I : Type} [Countable I] {p : ℕ} (C : Fin p → Finset I)
    (Γ : ProbabilityMeasure (I → Bool)) : ProbabilityMeasure (Fin p → Arr) :=
  ⟨(Measure.infinitePi fun _ : ℕ => (Γ : Measure (I → Bool))).map (stateArrays C),
    (Measure.isProbabilityMeasure_map_iff (continuous_stateArrays C).measurable.aemeasurable).2
      inferInstance⟩

/-- The mean of `f(R_C(σ, τ))` for independent `σ ~ Γ` and `τ ~ Γ'`. -/
noncomputable def pairMean {I : Type} (C : Finset I) (f : ℝ → ℝ)
    (Γ Γ' : ProbabilityMeasure (I → Bool)) : ℝ :=
  ∫ q, f (overlap C q.1 q.2) ∂((Γ : Measure (I → Bool)).prod (Γ' : Measure (I → Bool)))

section

variable {d : ℕ}

/-- `ℒ` is the law of a random state on `ℤ^d` that is a limit in distribution of the periodic Gibbs
measures `G_{L,R,β}` along some sizes `L_k → ∞` at the fixed range `R`. -/
structure IsVolumeLimit (K : (Fin d → ℝ) → ℝ) (R β : ℝ)
    (ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))) : Prop where
  prob : IsProbabilityMeasure ℒ
  lim : ∃ (L : ℕ → ℕ) (_ : ∀ k, NeZero (L k)), Tendsto L atTop atTop ∧
    ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ Γ, Ψ Γ ∂ℒ))

/-- `ℒ` is the law of a random pair of states on `ℤ^d` that is a limit in distribution of the pairs
`(G_{L,R,β₁}, G_{L,R,β₂})` of periodic Gibbs measures with common disorder along some sizes
`L_k → ∞` at the fixed range `R`. -/
structure IsVolumeLimitPair (K : (Fin d → ℝ) → ℝ) (R β₁ β₂ : ℝ)
    (ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
      ProbabilityMeasure ((Fin d → ℤ) → Bool))) : Prop where
  prob : IsProbabilityMeasure ℒ
  lim : ∃ (L : ℕ → ℕ) (_ : ∀ k, NeZero (L k)), Tendsto L atTop atTop ∧
    ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) × ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₁) g),
          periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₂) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ Γ, Ψ Γ ∂ℒ))

end

end KacSpinGlass
