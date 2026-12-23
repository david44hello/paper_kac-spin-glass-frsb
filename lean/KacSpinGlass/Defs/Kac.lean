-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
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
