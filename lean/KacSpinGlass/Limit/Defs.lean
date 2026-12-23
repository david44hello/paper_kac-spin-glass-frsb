-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure

/-!
# Limit objects of the identification step

`E` is a separable real Hilbert space; a *vector* is a point of its unit ball.

* `iidKernel κ` draws an i.i.d. sequence of vectors from the random law `κ a`; `sampleLaw P κ` is
  the joint law of the environment `a ~ P` and of the sequence.
* `gram v` is the overlap array of a sequence of vectors: `⟪v i, v j⟫` off the diagonal and `1` on
  the diagonal, as for spin configurations.
* `IsGaussField β γ Y`: `Y v`, `v ∈ E`, is a centered Gaussian field with covariance `β² ⟪v, w⟫`.
* `tiltKernel G a Y` is the cavity reweighting `Ĝ(dv) = a(v) cosh(Y(v)) G(dv) / Z` of a random
  law `G`; `cavityLaw` is the joint law of the environment, the field and i.i.d. vectors from `Ĝ`.
* `IsSpinSystem`: what the finite systems give for the limit: the site identity, and the bounds for
  the conditional spin moments of one group and of two groups of replicas.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Independent draws from a random law -/

section Sampling

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

instance (κ : Kernel α E) [IsMarkovKernel κ] : IsMarkovKernel (iidKernel κ) :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => κ a))⟩

instance (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α E) [IsMarkovKernel κ] :
    IsProbabilityMeasure (sampleLaw P κ) :=
  inferInstanceAs (IsProbabilityMeasure (P ⊗ₘ iidKernel κ))

end Sampling

/-! ## Overlap arrays -/

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Gram

/-! ## The Gaussian field and the cavity reweighting -/

section Field

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ]

/-- The normalization `Z = ∫ a(v) cosh(y(v)) G(dv)`. -/
noncomputable def tiltZ (G : Measure E) (a y : E → ℝ) : ℝ := ∫ v, a v * Real.cosh (y v) ∂G

/-- The reweighted law `a(v) cosh(y(v)) G(dv) / Z`. If `Z` is infinite, it is `G` by convention;
for the laws used here this happens on a null set only. -/
noncomputable def tiltMeasure (G : Measure E) (a y : E → ℝ) : Measure E :=
  open Classical in
  if Integrable (fun v => a v * Real.cosh (y v)) G then
    G.withDensity fun v => ENNReal.ofReal (a v * Real.cosh (y v) / tiltZ G a y)
  else G

/-- The radial factor `a(v) = exp (β² (1 - ‖v‖²) / 2)`. -/
noncomputable def radial (β : ℝ) (v : E) : ℝ := Real.exp (β ^ 2 * (1 - ‖v‖ ^ 2) / 2)

end Field

/-! ## What the finite systems give for the limit -/

section Spin

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The limit of the cavity spins: given the environment and the vectors, the added spins are
independent with means `M a (v i)`. `c₁ a S` is the coefficient of a product of `a` spins of one
group of replicas with mutual overlap `S`; `c₂ a b r S` is the coefficient of a product of `a` spins
of a first and `b` spins of a second group, with overlap `S` inside each group and `r` between
them. The tests `Φ` are arbitrary bounded measurable functions of the whole overlap array. -/
structure IsSpinSystem (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] (M : α → E → ℝ)
    (c₁ : ℕ → ℝ → ℝ) (c₂ : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop where
  ball : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ≤ 1
  meas : Measurable fun p : α × E => M p.1 p.2
  bound : ∀ a v, |M a v| ≤ 1
  /-- The mean of an added spin is a limit of continuous functions of the vector. -/
  approx : ∀ ε : ℝ, 0 < ε → ∃ ψ : α → E → ℝ, (Measurable fun p : α × E => ψ p.1 p.2) ∧
    (∀ a v, |ψ a v| ≤ 1) ∧ (∀ a, Continuous (ψ a)) ∧
    ∫ a, ∫ v, |M a v - ψ a v| ∂κ a ∂P ≤ ε
  /-- The site identity. -/
  site : ∀ (Φ : Arr → ℝ), Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) → ∀ i j : ℕ, i ≠ j →
    ∫ p, Φ (gram p.2) * (M p.1 (p.2 i) * M p.1 (p.2 j)) ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * ⟪p.2 i, p.2 j⟫ ∂sampleLaw P κ
  /-- One group of `k` replicas, with labels `t`. -/
  one : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (t : Fin k → ℕ), Function.Injective t →
    ∀ (Φ : Arr → ℝ), Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → ∀ i j : Fin k, i ≠ j → |R (t i) (t j) - S| < η) →
      |∫ p, Φ (gram p.2) * ((∏ i : Fin k, if (i : ℕ) < a then M p.1 (p.2 (t i)) else 1) - c₁ a S)
          ∂sampleLaw P κ| ≤ δ * ∫ p, Φ (gram p.2) ∂sampleLaw P κ
  /-- Two groups of `k` replicas, with labels `t 0` and `t 1`. -/
  two : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (t : Fin 2 × Fin k → ℕ), Function.Injective t →
    ∀ (Φ : Arr → ℝ), Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → (∀ g, ∀ i j : Fin k, i ≠ j → |R (t (g, i)) (t (g, j)) - S| < η) ∧
        ∀ i j : Fin k, |R (t (0, i)) (t (1, j)) - r| < η) →
      |∫ p, Φ (gram p.2) *
          ((∏ i : Fin k, if (i : ℕ) < a then M p.1 (p.2 (t (0, i))) else 1) *
            (∏ i : Fin k, if (i : ℕ) < b then M p.1 (p.2 (t (1, i))) else 1) - c₂ a b r S)
          ∂sampleLaw P κ| ≤ δ * ∫ p, Φ (gram p.2) ∂sampleLaw P κ
  /-- The coefficients are continuous in the overlap levels. -/
  cont_one : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Set.Icc 0 1)
  cont_two : ∀ a b : ℕ, 1 ≤ a + b →
    ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1}

end Spin

/-! ## Arrays with the overlap identities (input and output of the general theorem) -/

section Overlap

variable {Ω : Type*} [MeasurableSpace Ω]

end Overlap

end KacSpinGlass.Limit
