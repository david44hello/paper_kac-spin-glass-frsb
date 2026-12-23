/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Parisi's replica symmetry breaking for Kac spin glasses: the compared statements

Theorems 1.1 to 1.4 and Corollary 1.5 of the paper, for the Gaussian Kac spin glass without field on
the torus `(ℤ/Lℤ)^d`, `d ≥ 1`, at inverse temperatures above `1`. No step of the paper's own proofs
is a hypothesis. Theorems of other authors on the Sherrington–Kirkpatrick (SK) model are hypotheses:
`ALFiniteSizeBound`, `ALLemma34`, `ALLemma53`, `ALProp54`, `ALLemmaB1` and `LopattoTheorem`. "AL"
and "the overlap paper" are Aronow and Lopatto, *Overlap structure of mixed even p-spin models*. The
theorems hold for every minimizer `μ_β` of the Parisi functional with a solution of its equation
(`IsParisiMeasure`). That such a minimizer and solution exist, and that there is only one minimizer,
are facts of others: Section 2 of the overlap paper, and for the uniqueness Auffinger and Chen,
Comm. Math. Phys. 335 (2015), 1429–1444. They are not proved here.
-/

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
def gaussHam {S ι : Type} [Fintype ι] (a : (S → Bool) → ι → ℝ) (g : ι → ℝ) (σ : S → Bool) : ℝ :=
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
noncomputable def skPressure (N : ℕ) (β : ℝ) : ℝ := (N : ℝ)⁻¹ * freeEnergy (skCoeff N β)
/-- Coefficients `β √(J(x-y)/2) σ_x σ_y` of the ordered-pair Kac Hamiltonian (3). -/
noncomputable def kacCoeff {Λ : Type} [AddGroup Λ] (J : Λ → ℝ) (β : ℝ) : (Λ → Bool) → Λ × Λ → ℝ :=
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
/-- The periodization `Π_L f(x) = ∑_{z ∈ ℤ^d} f(x + Lz)` of a function on `ℤ^d`: the sum of `f` over
the integer points that reduce to `x` modulo `L`. -/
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
/-! ## The gradient energy of Theorem 1.1 (b) -/
/-- Coordinate displacement on the torus. -/
def torusStep {d L : ℕ} (j : Fin d) : Torus d L := fun i => if i = j then 1 else 0
/-- The spatial generator `R² Δ`. -/
noncomputable def scaledLap {d L : ℕ} (R : ℝ) (f : Torus d L → ℝ) (x : Torus d L) : ℝ :=
  ∑ j : Fin d, R ^ 2 * (f (x + torusStep j) + f (x - torusStep j) - 2 * f x)
section
variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]
/-- The matrix with entries `B(x-y)` is symmetric positive semidefinite and squares to the matrix
with entries `J(x-y)`. -/
def IsSpatialRoot (J B : Λ → ℝ) : Prop := (∀ x, B (-x) = B x) ∧ IsPosSemidefKernel B ∧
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
noncomputable def spatialEnergy (J B : Torus d L → ℝ) (R β : ℝ) : ℝ := kacPairMean J β fun σ τ =>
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
    (fun σ τ => 1 - spin (σ x) * spin (τ x) * (spin (σ y) * spin (τ y))) ∂(stdGaussian (Λ × Λ))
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
/-- The solution of `φ_t = -(φ_xx + a φ_x²)/2`, `φ(K,x) = log (2 cosh x)`, with its derivatives. The
time derivative exists at every `t` that is not an atom of `ρ`; the exceptional set is countable.
The bounds are those of Lemmas 2.1, 2.2 and 2.3 of the overlap paper, in the time `t` of its (6.8).
The constant `2 exp (4K)` is in the proof of Lemma 2.3 and after (6.8). -/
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
time `r`, AL (2.6) and (6.4), with `a(t) = ρ([0, t])`; all of them are driven by the Brownian motion
`B`. -/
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
finite-size bias of the Sherrington–Kirkpatrick free energy*, Theorem 1.1) with constant `C`, for
the SK Parisi free energy `P` at `β`: `P - p_{N,β} ≤ C N^{-7/10}` for every `N ≥ 2`. -/
def ALFiniteSizeBound (β P C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → P - skPressure N β ≤ C * (N : ℝ) ^ (-(7 / 10 : ℝ))
/-- A spin-monomial construction of Aronow–Lopatto, Section 3.1: `ℓ` replicas, a target overlap
matrix `M`, a monomial `P0` of the `ℓ` spins at one site, and its scalar coefficient `c`
(Aronow–Lopatto, Lemma 3.2). -/
structure Construction where
  ℓ : ℕ
  M : Fin ℓ → Fin ℓ → ℝ
  P0 : (Fin ℓ → Bool) → ℝ
  c : ℝ
/-- The window average `A_D = |D|⁻¹ ∑_{x ∈ D} P0(σ¹_x, …, σ^ℓ_x)`. -/
noncomputable def monomialAvg {S : Type} (D : Finset S) (κ : Construction)
    (σ : Fin κ.ℓ → S → Bool) : ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, κ.P0 fun a => σ a x
/-- The indicator of the deviation event `E_D(η, δ)` (Section 4.1): every overlap `R_D(σ^a, σ^b)`,
`a < b`, is within `η` of `M a b`, and `|A_D - c| > δ`. -/
noncomputable def deviation {S : Type} (D : Finset S) (κ : Construction) (η δ : ℝ)
    (σ : Fin κ.ℓ → S → Bool) : ℝ :=
  by classical exact if (∀ a b : Fin κ.ℓ, a < b → |overlap D (σ a) (σ b) - κ.M a b| < η) ∧
        δ < |monomialAvg D κ σ - κ.c| then 1 else 0
/-- One group of `k` replicas with mutual overlap `S`, and the product of the first `a` spins (AL
Section 3.1). -/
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
    ∀ N : ℕ, N₀ ≤ N → ∀ η ∈ Ioc (0 : ℝ) η₀, (∀ a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1,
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
def ALLemmaB1 (β : ℝ) (μ : Measure ℝ) : Prop := HasDerivAt skLimit (β / 2 * (1 - ∫ q, q ^ 2 ∂μ)) β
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
    Measurable fun a => Measure.infinitePi fun _ : ℕ => κ a := by sorry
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
/-- A symmetric array `T` with diagonal `K` and entries in `[-K, K]`, whose law does not change when
the labels are permuted. -/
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
  ultra : ∀ᵐ ω ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → min |T ω i j| |T ω i k| ≤ |T ω j k|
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
  | n + 1 => fun i j => if i ≤ n ∧ j = n + 1 then newRow (cascadeStep K w n) (w n).1 (w n).2.1 i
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
theorem measurable_gram_sequence : Measurable (gram (E := E)) := by sorry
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
    IsProbabilityMeasure (gibbsMeasure H) := by sorry
/-- The overlap arrays of an infinite sequence of configurations in `p` windows. -/
noncomputable def windowArrays {p : ℕ} (D : Fin p → Finset S) (σ : ℕ → S → Bool) : Fin p → Arr :=
  fun j a b => overlap (D j) (σ a) (σ b)
theorem measurable_windowArrays {p : ℕ} (D : Fin p → Finset S) : Measurable (windowArrays D)
    := by sorry
/-- The law of the overlap arrays of i.i.d. replicas from the Gibbs measure of `H`. -/
noncomputable def overlapArrayLaw {p : ℕ} (H : (S → Bool) → ℝ) (D : Fin p → Finset S) :
    ProbabilityMeasure (Fin p → Arr) :=
  ⟨(Measure.infinitePi fun _ : ℕ => gibbsMeasure H).map (windowArrays D),
    (Measure.isProbabilityMeasure_map_iff (measurable_windowArrays D).aemeasurable).2 inferInstance⟩
end
/-- The `p`-fold repetition `diag_# ν` of an array law. -/
noncomputable def diagLaw (p : ℕ) (ν : ProbabilityMeasure Arr) : ProbabilityMeasure (Fin p → Arr) :=
  ⟨(ν : Measure Arr).map fun R _ => R,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩
/-! ## The quenched spin law of Theorem 1.3 -/
open scoped BoundedContinuousFunction
section
variable {E : Type} [MeasurableSpace E] {m : ℕ}
/-- The weight `∏_r cosh(y_r(v))`. -/
noncomputable def coshWeight (y : Fin m → E → ℝ) (v : E) : ℝ := ∏ r, Real.cosh (y r v)
/-- The measure `∏_r cosh(y_r(v)) G(dv) / Z`. If the weight is not integrable the value is `G`. In
the theorems this happens with probability zero (`theorem_1_3_weights`). -/
noncomputable def cavityMeasure (G : Measure E) (y : Fin m → E → ℝ) : Measure E := open Classical in
  if Integrable (coshWeight y) G then
    G.withDensity fun v => ENNReal.ofReal (coshWeight y v / ∫ w, coshWeight y w ∂G)
  else G
instance isProbabilityMeasure_cavityMeasure (G : Measure E) [IsProbabilityMeasure G]
    (y : Fin m → E → ℝ) : IsProbabilityMeasure (cavityMeasure G y) := by sorry
/-- The weight `(1/Z) ∫ ∏_r (1/2) exp(e_r y_r(v)) G(dv)` of the signs `e`. -/
noncomputable def quenchedWeight (G : Measure E) (y : Fin m → E → ℝ) (e : Fin m → Bool) : ℝ :=
  (∫ v, ∏ r, 1 / 2 * Real.exp (spin (e r) * y r v) ∂G) / ∫ w, coshWeight y w ∂G
/-- The law on `{-1,1}^m` with the weights `quenchedWeight`. If the fields are not measurable or the
weight is not integrable the value is the uniform law. In the theorems this happens with probability
zero (`theorem_1_3_weights`). -/
noncomputable def quenchedSpinLaw (G : Measure E) (y : Fin m → E → ℝ) : Measure (Fin m → Bool) :=
  open Classical in
  if (∀ r, AEMeasurable (y r) G) ∧ Integrable (coshWeight y) G then
    ∑ e, ENNReal.ofReal (quenchedWeight G y e) • Measure.dirac e
  else uniformOn Set.univ
instance isProbabilityMeasure_quenchedSpinLaw (G : Measure E) [IsProbabilityMeasure G]
    (y : Fin m → E → ℝ) : IsProbabilityMeasure (quenchedSpinLaw G y) := by sorry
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
  ⟨(Γ : Measure ((Fin d → ℤ) → Bool)).map fun σ r => σ (a r), (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun r => measurable_pi_apply (a r)).aemeasurable).2 inferInstance⟩
/-- The random law `Γ ~ ℒ` on `{-1,1}^{ℤ^d}` has, at any finite list of distinct sites, the law of
the quenched spin law of the directing measure `(Q₀, G)` with independent fields `Y`. -/
def HasQuenchedMarginals {d : ℕ} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
    [MeasurableSpace E] (Q₀ : Measure Ω₀) (G : Kernel Ω₀ E) [IsMarkovKernel G] (γ : Measure Γ)
    (Y : E → Γ → ℝ) (ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin d → ℤ), Function.Injective a →
    ∀ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ, ∫ Γ', Ψ (siteMarginal a Γ') ∂ℒ =
        ∫ q, Ψ ⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩
          ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ))
/-! ## The infinite-volume-first limit of Corollary 1.5 -/
/-- The cubic window `z + {0, …, s-1}^d` of `ℤ^d`. -/
def latticeCube {d : ℕ} (z : Fin d → ℤ) (s : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (z i) (z i + s)
/-- The overlap arrays of an infinite sequence of configurations in `p` finite windows. -/
noncomputable def stateArrays {I : Type} {p : ℕ} (C : Fin p → Finset I) (σ : ℕ → I → Bool) :
    Fin p → Arr :=
  fun j a b => overlap (C j) (σ a) (σ b)
theorem continuous_stateArrays {I : Type} {p : ℕ} (C : Fin p → Finset I) :
    Continuous (stateArrays C) := by sorry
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
/-! ## Theorem 1.1 -/
/-- Theorem 1.1 (the exponent): `a(d) = 7d/(7d+10) ≥ 7/17` for every `d ≥ 1`. -/
theorem theorem_1_1_exponent {d : ℕ} (hd : 1 ≤ d) : (7 / 17 : ℝ) ≤ rateExponent d := by sorry
/-- Section 1.1 (admissible profiles exist in every dimension). -/
theorem sec_1_1_admissible_exists (d : ℕ) : ∃ (K : (Fin d → ℝ) → ℝ) (rK : ℝ), Admissible d K rK
    := by sorry
/-- Section 1.1 (`P_β := lim_N p_{N,β}`): for every `β` the SK pressures converge, and
`p_{N,β} ≤ lim_N p_{N,β}` for every `N ≥ 1` (by superadditivity of `N p_{N,β}`). -/
theorem sec_1_1_sk_limit (β : ℝ) : Tendsto (fun N : ℕ => skPressure N β) atTop (𝓝 (skLimit β)) ∧
      ∀ N : ℕ, 1 ≤ N → skPressure N β ≤ skLimit β := by sorry
/-- **Theorem 1.1(a)**, (5) (quantitative Kac free energy): for `d ≥ 1` and an admissible `K` there
is `R₁ = R₁(d, K)` such that for every `β > 1` and every constant `Cβ` of the Aronow–Lopatto bound
at `P_β = lim_N p_{N,β}` there is `C` with `0 ≤ P_β - p_{L,R}(β) ≤ C R^{-a(d)}` for all `R ≥ R₁` and
all integers `L ≥ R`. -/
theorem theorem_1_1_a {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        0 ≤ skLimit β - kacPressure (kacProfile K R L) β ∧
        skLimit β - kacPressure (kacProfile K R L) β ≤ C * R ^ (-rateExponent d) := by sorry
/-- **Theorem 1.1(b)**, (6): for `d ≥ 1` and an admissible `K` there is `R₁ = R₁(d, K)` such that
for every `β > 1` and every constant `Cβ` of the Aronow–Lopatto bound there is `C` such that for all
`R ≥ R₁` and all integers `L ≥ R` the symmetric positive semidefinite convolution square root
`B = J^{1/2}` of `J = J_{R,L}` exists, and the gradient energy `E_R = E⟨(F, -A F)⟩` of `F = B q`,
`A = R² Δ`, equals `R² ∑_j E⟨|F(e_j) - F(0)|²⟩` and `N⁻¹ ∑_{x,y} (A J)(x-y) E⟨1 - q_x q_y⟩`, and
satisfies `E_R ≤ C R^{-a(d)/6}`. -/
theorem theorem_1_1_b {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L → let J := kacProfile K R L
        ∃ B : Torus d L → ℝ, IsSpatialRoot J B ∧ spatialEnergy J B R β = originEnergy J B R β ∧
          spatialEnergy J B R β = gradForm J (scaledLap R J) β ∧
          spatialEnergy J B R β ≤ C * R ^ (-(rateExponent d / 6)) := by sorry
/-! ## Theorem 1.2 -/
open scoped NNReal
/-- **The Parisi diffusion exists**: for `β ≠ 0` and a Parisi measure `μ` with the solution of its
equation there are a Brownian motion and a diffusion as in `IsParisiDiffusionOf`. -/
theorem exists_isParisiDiffusionOf {β : ℝ} (hβ : β ≠ 0) {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}
    (hμ : IsParisiMeasure β μ φ u V φ₃) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (X : ℝ → ℝ → ℝ → Ω → ℝ), IsParisiDiffusionOf β μ u P B X := by sorry
open KacSpinGlass.General
/-- **Uniqueness of the limit array**: every exchangeable array with diagonal `1` that has the
Ghirlanda–Guerra law of the absolute value of a new overlap for `μ`, ultrametricity of the absolute values and consistent signs, and whose law
does not change when finitely many labels are flipped, has the law `cascadeLaw 1 μ`. So the
recursion that defines `cascadeLaw` describes the symmetrized Parisi cascade array of `μ`. -/
theorem theorem_1_2_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Arr} (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T μ)
    (hflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T) :
    P.map T = cascadeLaw 1 μ := by sorry
section Theorem12
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1`, `0 < c < a(d)/12`, `R n → ∞` and
`L n / R n ^ (1 + c) → ∞`. The windows are cubes whose sides tend to infinity, all inside one cube of side
`O(R n ^ (1 + c))`. The cited theorems are hypotheses. -/
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
variable {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
  (hX : IsParisiDiffusionOf β μ u P B X)
variable (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
  (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
  (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
  (hLop : LopattoTheorem μ)
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
  {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
  (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
  (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n), ∀ j,
    cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR
/-- **The directing measure of the limit array**: there is a random law on the sphere of radius
`√q_β` of a Hilbert space whose i.i.d. draws have the overlap array of the cascade. The statement is
about `β` and `μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_2_directing :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀) (_ : IsProbabilityMeasure Q₀)
      (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
      (∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = topPoint μ) ∧ IsDirectingMeasure μ Q₀ G := by sorry
/-- **Theorem 1.2 (a), "in particular"**: the limit array is exchangeable; it has the
Ghirlanda–Guerra law of the absolute value of a new overlap, ultrametricity of the absolute values and consistent signs (`HasCascadeLaw`); its
law does not change when finitely many labels are flipped (with these properties it is unique, see
`theorem_1_2_unique`); for `0 < q < q_β` the clusters `|R_ij| > q` are the exchangeable random
partition with parameters `(μ_β([0,q]), 0)`; at `q = 0` there is a single cluster; and the support
of `μ_β` is `[0, q_β]`. Lean proves the law of the partition. That its ranked block frequencies have
the law `PD(μ_β([0,q]), 0)` is a classical theorem, and it is not formalized. The statement is about
`β` and `μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_2_a_limit : IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1) ∧
    HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ ∧
    (∀ s : ℕ → Bool, {i | s i = false}.Finite →
      (cascadeInputLaw μ).map (fun w => flipArr s (cascadeArray 1 w)) = cascadeLaw 1 μ) ∧
    (∀ q ∈ Ioo 0 (topPoint μ), (∀ᵐ U ∂cascadeLaw 1 μ, Equivalence (SameCluster q U)) ∧
      ∀ (n k : ℕ), 1 ≤ n → ∀ c : Fin n → Fin k, Function.Surjective c →
        (cascadeLaw 1 μ).real {U | ∀ i j : Fin n, SameCluster q U i j ↔ c i = c j}
          = samplingFormula (μ.real (Icc 0 q)) c) ∧
    (∀ᵐ U ∂cascadeLaw 1 μ, ∀ i j, SameCluster 0 U i j) ∧
    topPoint μ ∈ Ioo (0 : ℝ) 1 ∧ μ.support = Icc 0 (topPoint μ) := by sorry
include hs hdiam
/-- **Theorem 1.2 (a)**: for every finite number `m` of replicas the overlap arrays in the `p`
windows converge jointly in law to `p` copies of the same array, the cascade array of the Parisi
measure. -/
theorem theorem_1_2_a :
    ConvergesToCascade μ (fun n => kacProfile K (R n) (L n)) β fun n j => cube (x n j) (s n j)
    := by sorry
/-- **Theorem 1.2 (b)**, first part: the random law of the overlap arrays of the `p` windows
converges in distribution, as a random element of the space of probability measures on `Ω^p`, to the
`p`-fold repetition of the quenched law of the cascade array. -/
theorem theorem_1_2_b_quenched {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ (overlapArrayLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g)
        fun j => cube (x n j) (s n j)) ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) := by sorry
/-- **Theorem 1.2 (b)**, non-self-averaging: for every bounded Borel function `ψ` whose
discontinuity set in `[0,1]` is a null set of `μ_β`, the variance over the disorder of `⟨ψ(|R¹²|)⟩`
in each window tends to a third of the variance of `ψ` under `μ_β`. -/
theorem theorem_1_2_b_variance (j : Fin p) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ M, ∀ t, |ψ t| ≤ M)
    (hcont : ∀ᵐ t ∂μ, ContinuousWithinAt ψ (Icc 0 1) t) :
    Tendsto (fun n => variance (fun g =>
        gibbsAvg (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (Fin 2) fun σ =>
          ψ |overlap (cube (x n j) (s n j)) (σ 0) (σ 1)|)
        (stdGaussian (Torus d (L n) × Torus d (L n)))) atTop (𝓝 (1 / 3 * variance ψ μ)) := by sorry
/-- **Theorem 1.2 (b)**, last sentence: the quenched law of `|R¹²|` in a window does not converge
weakly in probability to a deterministic probability measure. -/
theorem theorem_1_2_b_no_deterministic_limit (j : Fin p) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (stdGaussian (Torus d (L n) × Torus d (L n))).real {g | ε ≤
        |gibbsAvg (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (Fin 2) (fun σ =>
          f |overlap (cube (x n j) (s n j)) (σ 0) (σ 1)|) - ∫ t, f t ∂ν|}) atTop (𝓝 0) := by sorry
end Theorem12
/-! ## Theorem 1.3 -/
/-- **The Gaussian field exists**: on every separable real Hilbert space there is a centered
Gaussian field with covariance `β² ⟪v, w⟫` that has all properties asked for in `IsGaussField`. -/
theorem exists_isGaussField (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (β : ℝ) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (γ : Measure Γ) (Y : E → Γ → ℝ), IsGaussField β γ Y
    := by sorry
section Theorem13
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1`, `0 < c < a(d)/12`, `R n → ∞` and
`L n / R n ^ (1 + c) → ∞`. The windows are cubes whose sides tend to infinity, and the windows and the sites
lie inside one cube of side `O(R n ^ (1 + c))`. The cited theorems are hypotheses. -/
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
variable {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
  (hX : IsParisiDiffusionOf β μ u P B X)
variable (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
  (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
  (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
  (hLop : LopattoTheorem μ)
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  (hG : IsDirectingMeasure μ Q₀ G) {γ : Measure Γ} {Y : E → Γ → ℝ} (hY : IsGaussField β γ Y)
include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR
/-- Every directing measure of the limit array lives on the sphere of radius `√q_β`. The statement
is about `β` and `μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem directing_sphere (hG : IsDirectingMeasure μ Q₀ G) :
    ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = topPoint μ := by sorry
/-- **The definitions of the quenched spin law and of the reweighted law are used in their proper
case only**: for almost every value of the directing measure and of the `m` fields the fields are
measurable and the weight `∏_r cosh(Y_r(v))` is integrable. The statement is about `β` and `μ_β`
only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_3_weights (hG : IsDirectingMeasure μ Q₀ G) (hY : IsGaussField β γ Y) (m : ℕ) :
    ∀ᵐ q ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)),
      (∀ r : Fin m, AEMeasurable (fun v => Y v (q.2 r)) (G q.1)) ∧
        Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1) := by sorry
include hG hY
/-- **Theorem 1.3 (a)**: for `m` distinct sites `a n` and `p` growing windows in a common cube of
side `O(R_n^(1+c))`, the pair (law of the spins at the sites, law of the overlap arrays in the
windows) of the random Gibbs measure converges in distribution to the pair (quenched spin law,
quenched array law of the reweighted directing measure). The sites and windows are arbitrary
sequences, so the convergence is uniform over all lists of `m` distinct sites in such cubes. -/
theorem theorem_1_3_a {m : ℕ} (a : ∀ n, Fin m → Torus d (L n))
    (ha : ∀ᶠ n in atTop, Function.Injective (a n)) {p : ℕ} (x : ∀ n, Fin p → Torus d (L n))
    (s : ℕ → Fin p → ℕ) (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n),
      (∀ j, cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) ∧
      ∀ r, a n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ
        (localSpinLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (a n),
          overlapArrayLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g)
            fun j => cube (x n j) (s n j)) ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop
      (𝓝 (∫ q, Ψ (⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩,
          diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
        ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by sorry
/-- **Theorem 1.3 (b)**: there is exactly one law of a random probability measure on `{-1,1}^{ℤ^d}`
whose marginals at finitely many distinct sites are the quenched spin laws of (a), and the Gibbs
measures of the Kac model, extended periodically, converge to it in distribution. -/
theorem theorem_1_3_b :
    ∃ ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ ∧
      (∀ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ' →
        HasQuenchedMarginals Q₀ G γ Y ℒ' → ℒ' = ℒ) ∧
      ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g))
          ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop (𝓝 (∫ Γ', Ψ Γ' ∂ℒ)) := by sorry
end Theorem13
/-! ## Theorem 1.4 -/
section Theorem14
/-! In this section `d ≥ 1`, `K` is an admissible profile, the two inverse temperatures are different and
above `1`, `0 < c < a(d)/12`, `R n → ∞` and `L n / R n ^ (1 + c) → ∞`. The cited theorems are hypotheses. -/
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : Bool → ℝ} (hβ : ∀ a, 1 < β a) (hne : β false ≠ β true) {c : ℝ} (hc : 0 < c)
  (hca : c < rateExponent d / 12)
variable {μ : Bool → Measure ℝ} {φ u V φ₃ : Bool → ℝ → ℝ → ℝ}
  (hμ : ∀ a, IsParisiMeasure (β a) (μ a) (φ a) (u a) (V a) (φ₃ a)) {Ω : Bool → Type}
  [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)} {B : ∀ a, ℝ≥0 → Ω a → ℝ}
  {X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ}
  (hX : ∀ a, IsParisiDiffusionOf (β a) (μ a) (u a) (P a) (B a) (X a))
variable (hAL : ∀ a, ∃ Cβ, ALFiniteSizeBound (β a) (skLimit (β a)) Cβ)
  (h34 : ∀ a, ALLemma34 (β a) (coefOne (β a) (u a) (P a) (X a)) (coefTwo (β a) (u a) (P a) (X a)))
  (h53 : ∀ a, ALLemma53 (β a) (μ a) (u a) (P a) (X a))
  (h54 : ∀ a, ALProp54 (μ a) (coefOne (β a) (u a) (P a) (X a)))
  (hB1 : ∀ a, ALLemmaB1 (β a) (μ a)) (hLop : ∀ a, LopattoTheorem (μ a))
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (x : ∀ n, Torus d (L n))
  (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hsL : ∀ n, s n ≤ L n)
include hd hK hβ hne hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR hs hsL
/-- **Theorem 1.4** (zero-field local temperature chaos): for two different inverse temperatures
above `1` and common disorder, the overlap of a replica at the first and a replica at the second
temperature in cubic windows of any side `s_n → ∞`, `s_n ≤ L_n`, tends to `0` in mean square. -/
theorem theorem_1_4 :
    Tendsto (fun n => kacCrossMoment (kacProfile K (R n) (L n)) (β false) (β true) fun σ τ =>
      overlap (cube (x n) (s n)) σ τ ^ 2) atTop (𝓝 0) := by sorry
end Theorem14
/-! ## Corollary 1.5 -/
section Existence
variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
include hK hR
/-- Limits in distribution of the periodic Gibbs measures exist at every range `R > 0` and every
temperature. -/
theorem exists_isVolumeLimit (β : ℝ) : ∃ ℒ, IsVolumeLimit K R β ℒ := by sorry
/-- The same for two temperatures with common disorder. -/
theorem exists_isVolumeLimitPair (β₁ β₂ : ℝ) : ∃ ℒ, IsVolumeLimitPair K R β₁ β₂ ℒ := by sorry
end Existence
section Joint
/-! In this section `K` is an admissible profile, `R > 0` is fixed and `L k → ∞`. -/
variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
  {𝒟 : Type*} [TopologicalSpace 𝒟] [PolishSpace 𝒟] [MeasurableSpace 𝒟] [BorelSpace 𝒟]
  (L : ℕ → ℕ) [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop)
  (D : ∀ k, (Torus d (L k) × Torus d (L k) → ℝ) → 𝒟) (hD : ∀ k, Measurable (D k))
include hK hR hL hD
/-- A limit in distribution jointly with the disorder gives a limit in distribution of the states.
Here `D k` is a measurable map of the disorder on the torus of side `L k` into a Polish space. -/
theorem isVolumeLimit_of_joint {β : ℝ}
    {ℳ : Measure (𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool))} [IsProbabilityMeasure ℳ]
    (h : ∀ Ψ : 𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ, Tendsto (fun k => ∫ g, Ψ (D k g,
          periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂ℳ))) :
    IsVolumeLimit K R β (ℳ.map Prod.snd) := by sorry
/-- **States sampled from a metastate**: `ν` is the law of the disorder and `κ` a metastate, the
conditional law of the limit state given the disorder. -/
theorem isVolumeLimit_of_metastate {β : ℝ} {ν : Measure 𝒟} [IsProbabilityMeasure ν]
    {κ : Kernel 𝒟 (ProbabilityMeasure ((Fin d → ℤ) → Bool))} [IsMarkovKernel κ]
    (h : ∀ Ψ : 𝒟 × ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ, Tendsto (fun k => ∫ g, Ψ (D k g,
          periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β) g))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂(ν ⊗ₘ κ)))) :
    IsVolumeLimit K R β (κ ∘ₘ ν) := by sorry
/-- The pairs of states at two temperatures, jointly with the common disorder, which `D k` maps into
a Polish space. -/
theorem isVolumeLimitPair_of_joint {β₁ β₂ : ℝ}
    {ℳ : Measure (𝒟 × (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
      ProbabilityMeasure ((Fin d → ℤ) → Bool)))} [IsProbabilityMeasure ℳ]
    (h : ∀ Ψ : 𝒟 × (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
        ProbabilityMeasure ((Fin d → ℤ) → Bool)) →ᵇ ℝ,
      Tendsto (fun k => ∫ g, Ψ (D k g,
          (periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₁) g),
            periodicLaw (gaussHam (kacCoeff (kacProfile K R (L k)) β₂) g)))
        ∂stdGaussian (Torus d (L k) × Torus d (L k))) atTop (𝓝 (∫ z, Ψ z ∂ℳ))) :
    IsVolumeLimitPair K R β₁ β₂ (ℳ.map Prod.snd) := by sorry
end Joint
section Corollary15
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1` and `0 < c < a(d)/12`. For all large `R`
the law `ℒ R` of the random state `Γ_R` is a limit in distribution of the periodic Gibbs measures at the fixed
range `R` (`IsVolumeLimit`). The windows are cubes in `ℤ^d` whose sides tend to infinity, inside one cube of
side `O(R ^ (1 + c))`. The cited theorems are hypotheses. -/
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
variable {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
  (hX : IsParisiDiffusionOf β μ u P B X)
variable (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
  (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
  (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
  (hLop : LopattoTheorem μ)
variable {ℒ : ℝ → Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))}
  (hℒ : ∀ᶠ R in atTop, IsVolumeLimit K R β (ℒ R))
include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hℒ
section Windows
variable {p : ℕ} (z : ℝ → Fin p → Fin d → ℤ) (s : ℝ → Fin p → ℕ)
  (hs : ∀ j, Tendsto (fun R => s R j) atTop atTop) (A₀ : ℝ)
  (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ, ∀ j,
    latticeCube (z R j) (s R j) ⊆ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊)
include hs hdiam
/-- **Corollary 1.5 for Theorem 1.2 (b)**, first part: the random law of the overlap arrays of
i.i.d. replicas from the random state `Γ_R` in the `p` windows converges in distribution to the
`p`-fold repetition of the quenched law of the cascade array. -/
theorem corollary_1_5_quenched {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, Ψ (stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ) ∂ℒ R) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) := by sorry
/-- **Corollary 1.5 for Theorem 1.2 (a)**: the overlap arrays of i.i.d. replicas from the random
state `Γ_R` in the `p` windows converge jointly in law to `p` copies of the same array, the cascade
array of the Parisi measure. -/
theorem corollary_1_5_array (f : (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, ∫ y, f y ∂(stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ :
      Measure (Fin p → Arr)) ∂ℒ R) atTop (𝓝 (∫ U, f (fun _ => U) ∂cascadeLaw 1 μ)) := by sorry
/-- **Corollary 1.5 for Theorem 1.2 (b)**, non-self-averaging: for every bounded Borel function `ψ`
whose discontinuity set in `[0,1]` is a null set of `μ_β`, the variance over the law of the random
state `Γ_R` of `⟨ψ(|R¹²|)⟩` in each window tends to a third of the variance of `ψ` under `μ_β`. -/
theorem corollary_1_5_variance (j : Fin p) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ M, ∀ t, |ψ t| ≤ M) (hcont : ∀ᵐ t ∂μ, ContinuousWithinAt ψ (Icc 0 1) t) :
    Tendsto (fun R => variance (fun Γ =>
        pairMean (latticeCube (z R j) (s R j)) (fun t => ψ |t|) Γ Γ) (ℒ R)) atTop
      (𝓝 (1 / 3 * variance ψ μ)) := by sorry
/-- **Corollary 1.5 for Theorem 1.2 (b)**, last sentence: the quenched law of `|R¹²|` in a window
under the random state `Γ_R` does not converge weakly in probability to a deterministic measure. -/
theorem corollary_1_5_no_deterministic_limit (j : Fin p) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun R => (ℒ R).real {Γ | ε ≤
        |pairMean (latticeCube (z R j) (s R j)) (fun t => f |t|) Γ Γ - ∫ t, f t ∂ν|}) atTop (𝓝 0)
    := by sorry
end Windows
section Spins
variable {Ω₀ Γ₀ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ₀] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  (hG : IsDirectingMeasure μ Q₀ G) {γ : Measure Γ₀} {Y : E → Γ₀ → ℝ} (hY : IsGaussField β γ Y)
include hG hY
/-- **Corollary 1.5 for Theorem 1.3 (a)**: for `m` distinct sites `a R` of `ℤ^d` and `p` growing
windows in a common cube of side `O(R^(1+c))`, the pair (law of the spins at the sites, law of the
overlap arrays in the windows) of the random state `Γ_R` converges in distribution to the pair
(quenched spin law, quenched array law of the reweighted directing measure). -/
theorem corollary_1_5_spins {m : ℕ} (a : ℝ → Fin m → Fin d → ℤ)
    (ha : ∀ᶠ R in atTop, Function.Injective (a R)) {p : ℕ} (z : ℝ → Fin p → Fin d → ℤ)
    (s : ℝ → Fin p → ℕ) (hs : ∀ j, Tendsto (fun R => s R j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ,
      (∀ j, latticeCube (z R j) (s R j) ⊆ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊) ∧
      ∀ r, a R r ∈ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊)
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, Ψ (siteMarginal (a R) Γ,
        stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ) ∂ℒ R) atTop
      (𝓝 (∫ q, Ψ (⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩,
          diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
        ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by sorry
/-- **Corollary 1.5 for Theorem 1.3 (b)**: the random states `Γ_R` converge in distribution as
`R → ∞` to the random state whose marginals at finitely many distinct sites are the quenched spin
laws. -/
theorem corollary_1_5_state :
    ∃ ℒ₀ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ₀ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ₀ ∧
      (∀ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ' →
        HasQuenchedMarginals Q₀ G γ Y ℒ' → ℒ' = ℒ₀) ∧
      ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
        Tendsto (fun R => ∫ Γ, Ψ Γ ∂ℒ R) atTop (𝓝 (∫ Γ, Ψ Γ ∂ℒ₀)) := by sorry
end Spins
end Corollary15
section Chaos15
/-! In this section `d ≥ 1`, `K` is an admissible profile and `0 < c < a(d)/12`. The cited theorems are
hypotheses. -/
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : Bool → ℝ} (hβ : ∀ a, 1 < β a) (hne : β false ≠ β true) {c : ℝ} (hc : 0 < c)
  (hca : c < rateExponent d / 12)
variable {μ : Bool → Measure ℝ} {φ u V φ₃ : Bool → ℝ → ℝ → ℝ}
  (hμ : ∀ a, IsParisiMeasure (β a) (μ a) (φ a) (u a) (V a) (φ₃ a)) {Ω : Bool → Type}
  [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)} {B : ∀ a, ℝ≥0 → Ω a → ℝ}
  {X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ}
  (hX : ∀ a, IsParisiDiffusionOf (β a) (μ a) (u a) (P a) (B a) (X a))
variable (hAL : ∀ a, ∃ Cβ, ALFiniteSizeBound (β a) (skLimit (β a)) Cβ)
  (h34 : ∀ a, ALLemma34 (β a) (coefOne (β a) (u a) (P a) (X a)) (coefTwo (β a) (u a) (P a) (X a)))
  (h53 : ∀ a, ALLemma53 (β a) (μ a) (u a) (P a) (X a))
  (h54 : ∀ a, ALProp54 (μ a) (coefOne (β a) (u a) (P a) (X a)))
  (hB1 : ∀ a, ALLemmaB1 (β a) (μ a)) (hLop : ∀ a, LopattoTheorem (μ a))
include hd hK hβ hne hc hca hμ hX hAL h34 h53 h54 hB1 hLop
/-- **Corollary 1.5 for Theorem 1.4**: for two different inverse temperatures above `1` let the law
`ℒ R` of a random pair of states be a limit in distribution of the pairs of periodic Gibbs measures
with common disorder at the fixed range `R`. Then the overlap of a replica from the first and a
replica from the second state in cubic windows of any side `s_R → ∞` tends to `0` in mean square as
`R → ∞`. -/
theorem corollary_1_5_chaos {ℒ : ℝ → Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
      ProbabilityMeasure ((Fin d → ℤ) → Bool))}
    (hℒ : ∀ᶠ R in atTop, IsVolumeLimitPair K R (β false) (β true) (ℒ R)) (z : ℝ → Fin d → ℤ)
    (s : ℝ → ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun R => ∫ Γ, pairMean (latticeCube (z R) (s R)) (fun t => t ^ 2) Γ.1 Γ.2 ∂ℒ R) atTop
      (𝓝 0) := by sorry
end Chaos15
end KacSpinGlass
