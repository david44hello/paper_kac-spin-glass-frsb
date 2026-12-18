-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import Mathlib.Probability.Moments.Variance

/-!
# Inputs of the identification step

The paper identifies the limiting local overlap arrays, quenched spin laws and cross-temperature
overlaps of the Kac model by verifying, for the Kac model, the finite-volume inputs of the
reconstruction argument of Aronow–Lopatto (*Overlap structure of mixed even p-spin models*,
Sections 4–9 and Appendix B), applied to subsequential limits together with the Dovbysh–Sudakov
representation (Dovbysh–Sudakov 1982; Panchenko 2013, Theorem 1.7) and, for quenched spin laws,
the uniqueness theorem of Arguin–Chatterjee (2013, Theorem 1.2 and Proposition 1.3).

This file states those finite-volume inputs (`LocalInputs`) for a sequence of Gaussian
ordered-pair systems with coupling profiles `J k` on finite abelian groups and windows `D k`, and
the identification step itself as three named propositions (`ArrayIdentification`,
`SpinIdentification`, `ChaosIdentification`). The identification step is the paper's own
limit-object argument (Sections 4.3, 5.1 and 6 and Appendix B: passage to subsequential limits,
the Dovbysh–Sudakov representation, the auxiliary-replica cavity limits, and the reconstruction
arguments adapted from Aronow–Lopatto, Sections 4–9); it is not formalized here, and theorems that
use it take it as an explicit hypothesis. The cited mean-field inputs are `SKDeviationBound`
(Aronow–Lopatto, Lemma 3.4) and `SKArrayConvergence` (Aronow–Lopatto, Theorem 1.2).
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology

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

/-- **The SK deviation bound** (Aronow–Lopatto, *Overlap structure of mixed even p-spin models*,
Lemma 3.4, (3.14)), for a set `Cons` of constructions with their coefficients, at zero field with
`ξ(q) = β² q² / 2`: for every construction and `δ > 0` there are `η₀ > 0`, `C₁`, `c₀ > 0` and `M₀`
with `E[G_{SK,N}^{⊗ℓ}(E(η, δ))] ≤ C₁ e^{-c₀ N}` for all `0 < η ≤ η₀` and `N ≥ M₀`. -/
def SKDeviationBound (β : ℝ) (Cons : Set Construction) : Prop :=
  ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C₁ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ,
    ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ N : ℕ, M₀ ≤ N →
      skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C₁ * Real.exp (-(c₀ * N))

/-- **Convergence of the SK overlap array** (Aronow–Lopatto, *Overlap structure of mixed even
p-spin models*, Theorem 1.2, at zero field with `ξ(q) = β² q² / 2`): the annealed overlap-array
moments of the zero-field SK model converge for every continuous test (to those of the symmetrized
Ruelle cascade array `R^{μ_β,0}`). -/
def SKArrayConvergence (β : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : (ι → ι → ℝ) → ℝ), Continuous T →
    ∃ v : ℝ, Tendsto (fun N : ℕ => skMoment N β ι fun σ => T (overlapMatrix Finset.univ σ))
      atTop (𝓝 v)

/-- The finite-volume inputs of the identification step (Section 4), for a sequence of Gaussian
ordered-pair systems with coupling profiles `J k` on finite abelian groups `Λ k`, windows `D k`,
inverse temperature `β`, second moment `q2` and constructions `Cons`:
* eventually `J k` is a positive semidefinite coupling profile; its maximum tends to `0`; `|D k| → ∞`;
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

/-- **The identification step for overlap arrays**, the paper's argument of Section 4.3 (not
formalized here): Dovbysh–Sudakov, the one-site auxiliary-replica cavity limit of Appendix B with
Aronow–Lopatto Appendix B.4, and the reconstruction argument of Aronow–Lopatto Proposition 4.6,
Propositions 5.4–5.6, Proposition 6.1, Proposition 7.1 and Lemmas 7.2–7.3 applied to the limit
objects, in sequence form: for every sequence of systems with the finite-volume inputs `LocalInputs`, the
overlap-array moments of the windows converge to those of the zero-field SK limit. -/
def ArrayIdentification (β q2 : ℝ) (Cons : Set Construction) : Prop :=
  ∀ (Λ : ℕ → Type) [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)), LocalInputs β q2 Cons J D →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : (ι → ι → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => kacMoment (J k) β ι fun σ => T (overlapMatrix (D k) σ)) atTop
        (𝓝 (skArrayLimit β ι T))

/-- The joint moments `law m a b e T` of a limiting quenched spin law and overlap-array law on `m`
sites: the moment `E[∏_{i<a} μ([m]; e^i) · Q̂(T)]`-type value of the pattern indicators of `a`
replicas and a test `T` of the overlap matrix of `b` further replicas. -/
abbrev SpinLaw : Type :=
  (m a b : ℕ) → (Fin a → Fin m → Bool) → ((Fin b → Fin b → ℝ) → ℝ) → ℝ

/-- **The identification step for quenched spin laws**, the paper's argument of Section 5.1 (not
formalized here): the `m`-site cavity limit of Appendix B, a second one-site deletion,
Aronow–Lopatto Proposition 6.1 on the sphere, Section 7 and Section 8.1, and the uniqueness theorem
of Arguin–Chatterjee, in sequence form: for every sequence of systems with the finite-volume inputs
and every sequence of `m` distinct sites of the windows, the joint spin-pattern and overlap-array
moments converge to those of `law`, the joint law of the paper's quenched spin law
`μ^{quench}_{SK(β);[m]}` and overlap law `Q̂^{RPC}_{[m]}` of (8). -/
def SpinIdentification (β q2 : ℝ) (Cons : Set Construction) (law : SpinLaw) : Prop :=
  ∀ (Λ : ℕ → Type) [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)), LocalInputs β q2 Cons J D →
    ∀ (m : ℕ) (A : ∀ k, Fin m → Λ k), (∀ k, Function.Injective (A k)) →
    (∀ k r, A k r ∈ D k) →
    ∀ (a b : ℕ) (e : Fin a → Fin m → Bool) (T : (Fin b → Fin b → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => kacMoment (J k) β (Fin a ⊕ Fin b) fun σ =>
          spinPattern (A k) e (fun i => σ (Sum.inl i)) *
            T (overlapMatrix (D k) fun j => σ (Sum.inr j))) atTop
        (𝓝 (law m a b e T))

/-- **The identification step for two temperatures**, the paper's argument of Section 6 and
Appendix B (not formalized here): the two-array cavity representation and field laws of
Lemmas 6.1–6.2, the marked vanishing tests, and the orthogonal sign reflection, adapting
Aronow–Lopatto Section 9, in sequence form: for two inverse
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
