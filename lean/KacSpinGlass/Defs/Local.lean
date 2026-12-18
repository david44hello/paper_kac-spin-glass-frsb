-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.SKLimit
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local statistics of the Kac model

Replica averages, local overlaps on windows, cubic windows on the torus, and the zero-field SK
limits of local statistics.

* `gibbsAvg H ι f` is the average `⟨f((σ^a)_{a ∈ ι})⟩` of a function of i.i.d. replicas of the Gibbs
  measure `∝ exp(H(σ))`.
* `kacMoment J β ι f = E⟨f⟩` is its disorder average for the Kac Hamiltonian with coupling profile
  `J`; `skMoment N β ι f` is the same for the zero-field SK model on `N` sites.
* `overlap D σ τ = |D|⁻¹ ∑_{x ∈ D} σ_x τ_x` is the local overlap `R_D(σ, τ)`.
* `skArrayLimit`, `skQuenchedLimit` are the limits as `N → ∞` of the corresponding SK statistics;
  Aronow–Lopatto (Theorems 1.2–1.3) identify them with the moments of the symmetrized Ruelle cascade
  array `R^{μ_β,0}` and its quenched law.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory Filter Topology

/-! ## Replica averages -/

/-- `⟨f((σ^a)_{a ∈ ι})⟩`: the average of `f` over i.i.d. replicas `σ^a`, `a ∈ ι`, of the Gibbs
measure `∝ exp(H(σ))`. -/
noncomputable def gibbsAvg {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → S → Bool) → ℝ) : ℝ :=
  (∑ σ : ι → S → Bool, (∏ a, Real.exp (H (σ a))) * f σ) / (∑ σ, Real.exp (H σ)) ^ Fintype.card ι

/-- `E⟨f⟩`: the disorder average of `⟨f⟩` for the Kac Hamiltonian with coupling profile `J`. -/
noncomputable def kacMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsAvg (gaussHam (kacCoeff J β) g) ι f ∂(stdGaussian (Λ × Λ))

/-- `E[∏_j ⟨f_j⟩]`: the disorder average of a product of Gibbs averages (a quenched moment) for
the Kac Hamiltonian with coupling profile `J`. -/
noncomputable def kacQuenchedMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, ∏ j, gibbsAvg (gaussHam (kacCoeff J β) g) ι (f j) ∂(stdGaussian (Λ × Λ))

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

/-- `E[∏_j ⟨f_j⟩]` for the zero-field SK model on `N` sites. -/
noncomputable def skQuenchedMoment (N : ℕ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Fin N → Bool) → ℝ) : ℝ :=
  ∫ g, ∏ j, gibbsAvg (gaussHam (skCoeff N β) g) ι (f j) ∂(stdGaussian (SKPairs N))

/-! ## Overlaps and windows -/

/-- The local overlap `R_D(σ, τ) = |D|⁻¹ ∑_{x ∈ D} σ_x τ_x`. -/
noncomputable def overlap {S : Type} (D : Finset S) (σ τ : S → Bool) : ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, spin (σ x) * spin (τ x)

/-- The overlap matrix `(R_D(σ^a, σ^b))_{a,b ∈ ι}` of a family of replicas. -/
noncomputable def overlapMatrix {S ι : Type} (D : Finset S) (σ : ι → S → Bool) : ι → ι → ℝ :=
  fun a b => overlap D (σ a) (σ b)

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

/-- The cubic window `x₀ + {0, …, s-1}^d` of side `s` on the torus `(ℤ/Lℤ)^d`. -/
def cube {d L : ℕ} (x₀ : Torus d L) (s : ℕ) : Finset (Torus d L) :=
  (Finset.univ : Finset (Fin d → Fin s)).image fun y => x₀ + fun i => ((y i : ℕ) : ZMod L)

/-! ## Zero-field SK limits of local statistics -/

/-- `lim_N E⟨T((R(σ^a, σ^b))_{a,b ∈ ι})⟩_{SK,N}`: the overlap-array moments of the SK limit. -/
noncomputable def skArrayLimit (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : (ι → ι → ℝ) → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => skMoment N β ι fun σ => T (overlapMatrix Finset.univ σ)

/-- `lim_N E[∏_j ⟨T_j(R)⟩_{SK,N}]`: the quenched overlap-array moments of the SK limit. -/
noncomputable def skQuenchedLimit (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : Fin r → (ι → ι → ℝ) → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    skQuenchedMoment N β r ι fun j σ => T j (overlapMatrix Finset.univ σ)

end KacSpinGlass
