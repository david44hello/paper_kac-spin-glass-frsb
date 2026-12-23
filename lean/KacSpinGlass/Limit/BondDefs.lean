-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Identification
public import KacSpinGlass.Limit.CascadeDefs
public import KacSpinGlass.Limit.TiltDefs

/-!
# Systems with a general matrix of bonds

The cavity step removes a site from the Kac model, and what is left has no translation invariance
any more. So the steps are done for a symmetric matrix `W` of bond variances with row sums at most
`1`: the Hamiltonian is `β ∑_{x,y} √(W x y / 2) g_{xy} σ_x σ_y`, and `W x y = J (x - y)` is the Kac
model.

* `cutSite W U`: all bonds at the site `U` removed (its spin is then free and fair).
* `BondInputs β Cons W D`: the finite-volume inputs for the windows `D k`; as `LocalInputs`, without
  the energy identity.
* `ArraysTo β W D ρ`: the overlap arrays in the windows converge to `cascadeLaw 1 ρ`.
* `HasJointLimit`: joint convergence of the overlaps of `n` replicas in the window and of finitely
  many marks (spins at chosen sites), to the array of i.i.d. vectors of a random law and to
  functions of the vectors.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## One system -/

section Bonds

variable {Λ : Type}

/-- Coefficients `β √(W x y / 2) σ_x σ_y` of the ordered-pair Hamiltonian with bond variances
`W`. -/
noncomputable def bondCoeff (W : Λ → Λ → ℝ) (β : ℝ) : (Λ → Bool) → Λ × Λ → ℝ :=
  fun σ p => β * Real.sqrt (W p.1 p.2 / 2) * spin (σ p.1) * spin (σ p.2)

/-- `E⟨f⟩` for `ι`-indexed replicas of the system with bond variances `W`. -/
noncomputable def bondMoment [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsAvg (gaussHam (bondCoeff W β) g) ι f ∂(stdGaussian (Λ × Λ))

theorem bondMoment_kac [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) :
    bondMoment (fun x y => J (x - y)) β ι f = kacMoment J β ι f := rfl

/-- All bonds at the site `U` removed. -/
def cutSite [DecidableEq Λ] (W : Λ → Λ → ℝ) (U : Λ) : Λ → Λ → ℝ :=
  fun x y => if x = U ∨ y = U then 0 else W x y

/-- Bond variances: nonnegative, symmetric, row sums at most `1`. -/
structure IsBondMatrix [Fintype Λ] (W : Λ → Λ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ W x y
  symm : ∀ x y, W x y = W y x
  row_le : ∀ x, ∑ y, W x y ≤ 1

/-- `f` does not depend on the spins at the site `U`. -/
def SiteFree {ι : Type} (U : Λ) (f : (ι → Λ → Bool) → ℝ) : Prop :=
  ∀ σ τ : ι → Λ → Bool, (∀ a x, x ≠ U → σ a x = τ a x) → f σ = f τ

end Bonds

/-! ## Sequences of systems -/

section Sequences

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- The finite-volume inputs for a sequence of bond matrices `W k` and windows `D k`: the rows of
the sites of the window have sum close to `1`, single bonds are small, the windows grow, the
`W`-weighted overlap at a site of the window is close to the window overlap, and the deviation
events of the constructions in `Cons` have small probability. -/
structure BondInputs (β : ℝ) (Cons : Set Construction) (W : ∀ k, Λ k → Λ k → ℝ)
    (D : ∀ k, Finset (Λ k)) : Prop where
  bonds : ∀ᶠ k in atTop, IsBondMatrix (W k)
  full : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ D k, 1 - ε ≤ ∑ y, W k x y
  range : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x y, W k x y ≤ ε
  window : Tendsto (fun k => ((D k).card : ℝ)) atTop atTop
  cavity : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ D k,
    bondMoment (W k) β (Fin 2) (fun σ =>
      (∑ y, W k x y * (spin (σ 0 y) * spin (σ 1 y)) - overlap (D k) (σ 0) (σ 1)) ^ 2) ≤ ε
  deviation : ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
    Tendsto (fun k => bondMoment (W k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0)

/-- The overlap arrays in the windows `D k` converge to the cascade array of `ρ`. -/
def ArraysTo (β : ℝ) (W : ∀ k, Λ k → Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (ρ : Measure ℝ) : Prop :=
  ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ)) atTop
      (𝓝 (∫ U, T (block n U) ∂cascadeLaw 1 ρ))

/-- Joint limit of the overlaps in the windows `D k` and of the marks `X k r`, `r ∈ M`, which are
functions of one configuration: the vectors are i.i.d. from the random law `G ω`, `ω ~ P`, and the
mark `r` of a replica with vector `v` has the conditional mean `Z r ω v`, independently for
different replicas and marks. -/
def HasJointLimit {M : Type} [Fintype M] (β : ℝ) (W : ∀ k, Λ k → Λ k → ℝ)
    (D : ∀ k, Finset (Λ k)) (X : ∀ k, M → (Λ k → Bool) → ℝ) {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (P : Measure Ω)
    (G : Kernel Ω E) [IsMarkovKernel G] (Z : M → Ω → E → ℝ) : Prop :=
  ∀ (n : ℕ) (A : M → Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ =>
        T (overlapMatrix (D k) σ) * ∏ r, ∏ a ∈ A r, X k r (σ a)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * ∏ r, ∏ a ∈ A r, Z r p.1 (p.2 a) ∂sampleLaw P G))

end Sequences

end KacSpinGlass.Limit
