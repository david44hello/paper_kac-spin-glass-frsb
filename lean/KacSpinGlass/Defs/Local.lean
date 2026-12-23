-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.SKLimit
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local statistics of the Kac model

Replica averages, local overlaps on windows, and cubic windows on the torus.

* `gibbsAvg H ι f` is the average `⟨f((σ^a)_{a ∈ ι})⟩` of a function of i.i.d. replicas of the Gibbs
  measure `∝ exp(H(σ))`.
* `kacMoment J β ι f = E⟨f⟩` is its disorder average for the Kac Hamiltonian with coupling profile
  `J`; `skMoment N β ι f` is the same for the zero-field SK model on `N` sites.
* `overlap D σ τ = |D|⁻¹ ∑_{x ∈ D} σ_x τ_x` is the local overlap `R_D(σ, τ)`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory Filter Topology

/-! ## Replica averages -/

/-- `E[∏_j ⟨f_j⟩]`: the disorder average of a product of Gibbs averages (a quenched moment) for
the Kac Hamiltonian with coupling profile `J`. -/
noncomputable def kacQuenchedMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, ∏ j, gibbsAvg (gaussHam (kacCoeff J β) g) ι (f j) ∂(stdGaussian (Λ × Λ))

/-! ## Overlaps and windows -/

/-- The indicator that replicas `σ^a`, `a ∈ ι`, show the spin patterns `e^a` on the sites
`A_1, …, A_m`: `∏_a 1{σ^a_{A_r} = e^a_r for all r}`. -/
noncomputable def spinPattern {S ι : Type} {m : ℕ} (A : Fin m → S) (e : ι → Fin m → Bool)
    (σ : ι → S → Bool) : ℝ :=
  by classical exact if ∀ a r, σ a (A r) = e a r then 1 else 0

/-- The `J`-weighted overlap `(J q)_x = ∑_y J(x - y) σ_y τ_y` with `q_y = σ_y τ_y`. -/
noncomputable def jOverlap {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) (σ τ : Λ → Bool)
    (x : Λ) : ℝ :=
  ∑ y, J (x - y) * (spin (σ y) * spin (τ y))

/-- The window average `φ_D = |D|⁻¹ ∑_{x ∈ D} f(σ¹_x, …, σⁿ_x)` of a single-site function `f` of
the replicas. -/
noncomputable def siteAvg {S ι : Type} (D : Finset S) (f : (ι → Bool) → ℝ) (σ : ι → S → Bool) :
    ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, f fun a => σ a x

/-! ## Zero-field SK limits of local statistics -/

end KacSpinGlass
