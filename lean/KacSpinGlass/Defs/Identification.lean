-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Defs.Local
public import Mathlib.Probability.Moments.Variance

/-!
# The finite-volume inputs of the limit arguments

`LocalInputs` collects what Sections 3 and 4 of the paper prove about the Kac model in finite
volume, for a sequence of Gaussian ordered-pair systems with coupling profiles `J k` on finite
abelian groups and windows `D k`. `sec_4_3_inputs` in `Paper/Statements.lean` proves these inputs
for the Kac model. The proofs of Theorems 1.2 to 1.4 in the folder `Limit` start from them.

`SKDeviationBound` is Lemma 3.4 of Aronow and Lopatto (*Overlap structure of mixed even p-spin
models*) for a set of constructions. `ChaosIdentification` is the general form of temperature chaos
for such systems. It is the last step in the proof of Theorem 1.4, and it is proved in
`Limit/TwoTempCross.lean` and `Paper/Theorem14.lean`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology

/-- **The SK deviation bound** (Aronow–Lopatto, *Overlap structure of mixed even p-spin models*,
Lemma 3.4, (3.14)), for a set `Cons` of constructions with their coefficients, at zero field with
`ξ(q) = β² q² / 2`: for every construction and `δ > 0` there are `η₀ > 0`, `C₁`, `c₀ > 0` and `M₀`
with `E[G_{SK,N}^{⊗ℓ}(E(η, δ))] ≤ C₁ e^{-c₀ N}` for all `0 < η ≤ η₀` and `N ≥ M₀`. -/
def SKDeviationBound (β : ℝ) (Cons : Set Construction) : Prop :=
  ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C₁ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ,
    ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ N : ℕ, M₀ ≤ N →
      skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C₁ * Real.exp (-(c₀ * N))

/-- The finite-volume inputs of the limit arguments (Section 4), for a sequence of Gaussian
ordered-pair systems with coupling profiles `J k` on finite abelian groups `Λ k`, windows `D k`,
inverse temperature `β`, second moment `q2` and constructions `Cons`:
* eventually `J k` is a positive semidefinite coupling profile; its maximum tends to `0`;
  `|D k| → ∞`;
* (energy identity, Lemma 4.2) `E⟨R_D(σ¹,σ²)²⟩ → q2`;
* (cavity covariance synchronization, Proposition 3.2 and Corollary 3.5)
  `E⟨((J q)_x - R_D(σ¹,σ²))²⟩ → 0` uniformly in `x ∈ D`, where `(J q)_x = ∑_y J(x-y) σ¹_y σ²_y`;
* (deviation suppression, Lemma 4.1) `E⟨1_{E_D(η, δ)}⟩ → 0` for every construction in `Cons`,
  every `δ > 0` and all small `η > 0`. -/
structure LocalInputs (β q2 : ℝ) (Cons : Set Construction) {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) : Prop where
  profile : ∀ᶠ k in atTop, IsCouplingProfile (J k) ∧ IsPosSemidefKernel (J k)
  range : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z, J k z ≤ ε
  window : Tendsto (fun k => ((D k).card : ℝ)) atTop atTop
  energy : Tendsto (fun k => kacMoment (J k) β (Fin 2) fun σ => overlap (D k) (σ 0) (σ 1) ^ 2)
    atTop (𝓝 q2)
  cavity : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ D k,
    kacMoment (J k) β (Fin 2) (fun σ =>
      (∑ y, J k (x - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap (D k) (σ 0) (σ 1)) ^ 2) ≤ ε
  deviation : ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
    Tendsto (fun k => kacMoment (J k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0)

/-- **Temperature chaos for sequences of systems** (Section 6 and Appendix B): for two inverse
temperatures with common disorder, if both satisfy the finite-volume inputs on the same windows
and the coupling profile varies little across each window
(`∑_y |J(w - y) - J(x - y)| → 0` uniformly in `w, x ∈ D`), then the cross-temperature overlap
`E⟨R_D(σ, τ)²⟩` tends to `0`. -/
def ChaosIdentification (β₁ β₂ q2₁ q2₂ : ℝ) (Cons₁ Cons₂ : Set Construction) : Prop :=
  ∀ (Λ : ℕ → Type) [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)), LocalInputs β₁ q2₁ Cons₁ J D →
    LocalInputs β₂ q2₂ Cons₂ J D →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w ∈ D k, ∀ x ∈ D k,
      ∑ y, |J k (w - y) - J k (x - y)| ≤ ε) →
    Tendsto (fun k => kacCrossMoment (J k) β₁ β₂ fun σ τ => overlap (D k) σ τ ^ 2) atTop (𝓝 0)

end KacSpinGlass
