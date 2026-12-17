-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Kac interaction on the periodic torus

`Torus d L = (ℤ/Lℤ)^d`. Points of `ℝ^d` are functions `Fin d → ℝ` with Mathlib's sup norm,
which is the paper's `|·|_∞`. An admissible profile `K` (Section 1.1) is smooth, nonnegative,
even, supported in the sup-norm ball of radius `rK`, has integral `1`, and has nonnegative
Fourier transform; for an even real `K` the Fourier transform `∫ K(x) e^{-iξ·x} dx` equals
the cosine transform `∫ K(x) cos(ξ·x) dx`.

`latticeProfile K R y = K(y/R) / Z_R` on `ℤ^d` with `Z_R = ∑_y K(y/R)`, and
`kacProfile K R L x = ∑_{z ∈ ℤ^d} J_R(x + Lz)` is its periodization (2): the sum of `J_R`
over all integer points reducing to `x` modulo `L`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory
open scoped ContDiff

/-- The periodic torus `Λ_L = (ℤ/Lℤ)^d`. -/
abbrev Torus (d L : ℕ) : Type := Fin d → ZMod L

/-- Reduction `ℤ^d → (ℤ/Lℤ)^d`. -/
def reduceMod (d L : ℕ) (y : Fin d → ℤ) : Torus d L := fun i => (y i : ZMod L)

/-- The cosine transform `K̂(ξ) = ∫ K(x) cos(ξ·x) dx`; for an even real `K` it is the Fourier
transform `∫ K(x) e^{-iξ·x} dx` of the paper's (1). -/
noncomputable def cosTransform {d : ℕ} (K : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ∫ x, K x * Real.cos (∑ i, ξ i * x i)

/-- An admissible interaction profile (Section 1.1), supported in `{|x|_∞ ≤ rK}`. -/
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

/-- The integer box `{z ∈ ℤ^d : |z|_∞ ≤ ρ}`. -/
def latticeBox (d ρ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(ρ : ℤ)) ρ

theorem zero_mem_latticeBox (d ρ : ℕ) : (0 : Fin d → ℤ) ∈ latticeBox d ρ := by
  simp [latticeBox, Fintype.mem_piFinset]

/-- `Osc_ρ f(y) = max_{|z|_∞ ≤ ρ} |f(y+z) - f(y)|` for `f` on `ℤ^d`. -/
noncomputable def oscZ {d : ℕ} (f : (Fin d → ℤ) → ℝ) (ρ : ℕ) (y : Fin d → ℤ) : ℝ :=
  (latticeBox d ρ).sup' ⟨0, zero_mem_latticeBox d ρ⟩ fun z => |f (y + z) - f y|

/-- `ω_ρ(f) = ∑_{y ∈ ℤ^d} Osc_ρ f(y)` (Lemma 2.5). -/
noncomputable def omegaZ {d : ℕ} (f : (Fin d → ℤ) → ℝ) (ρ : ℕ) : ℝ :=
  ∑' y, oscZ f ρ y

/-- `Osc_ρ J(x) = max_{|z|_∞ ≤ ρ} |J(x+z) - J(x)|` on the torus (Definition 2.3); the shifts
`z` are the torus points with an integer representative of sup norm at most `ρ`. -/
noncomputable def oscTorus {d L : ℕ} (J : Torus d L → ℝ) (ρ : ℕ) (x : Torus d L) : ℝ :=
  (latticeBox d ρ).sup' ⟨0, zero_mem_latticeBox d ρ⟩ fun z => |J (x + reduceMod d L z) - J x|

/-- `ω_ρ(J) = ∑_{x ∈ Λ_L} Osc_ρ J(x)` (Definition 2.3). -/
noncomputable def omegaTorus {d L : ℕ} [NeZero L] (J : Torus d L → ℝ) (ρ : ℕ) : ℝ :=
  ∑ x, oscTorus J ρ x

/-- The rate exponent `a(d) = 7d / (7d + 10)`. -/
noncomputable def rateExponent (d : ℕ) : ℝ := 7 * d / (7 * d + 10)

/-- **Poisson summation formula** (Stein–Weiss 1971, *Introduction to Fourier Analysis on
Euclidean Spaces*, Ch. VII, Corollary 2.6) for an even smooth compactly supported `f` on
`ℝ^d`, at frequency `θ`: the series `∑_{m ∈ ℤ^d} f̂(θ + 2πm)` converges absolutely and
`∑_{y ∈ ℤ^d} f(y) e^{-iθ·y} = ∑_{m ∈ ℤ^d} f̂(θ + 2πm)`; for even real `f` both sides are the
cosine forms below. -/
def PoissonSummation : Prop :=
  ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x, f (-x) = f x) → ∀ θ : Fin d → ℝ,
      Summable (fun m : Fin d → ℤ => cosTransform f (θ + fun i => 2 * Real.pi * m i)) ∧
      ∑' y : Fin d → ℤ, f (fun i => (y i : ℝ)) * Real.cos (∑ i, θ i * y i) =
        ∑' m : Fin d → ℤ, cosTransform f (θ + fun i => 2 * Real.pi * m i)

end KacSpinGlass
