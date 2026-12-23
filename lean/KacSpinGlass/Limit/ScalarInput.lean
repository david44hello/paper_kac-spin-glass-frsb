-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.OverlapVanish
public import KacSpinGlass.General.ScalarStatements
public import KacSpinGlass.General.B4
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The scalar facts that the identification of the limit uses

`μ` is the Parisi measure at inverse temperature `β` and zero field, `Q` the largest point of its
support, and `ρ` its image under `q ↦ β² q`. The structure `ScalarInput` lists every property of the
scalar Parisi diffusion that enters the proof, and nothing else:

* `nu q`: the law of the magnetization `u(q, X_q)`; its moments are the coefficients `c₁`;
* the radial function `β² q - E[M artanh M]`, `M ~ nu q`, is smaller than `β² ∫ t² dμ` for `q < Q`
  and equal to it for `q ≥ Q`;
* `pair S r`, `S ≥ Q`: the joint law of the two fields `X¹_S, X²_S` of two diffusions that agree up
  to the level `|r|` and are then independent, reflected in the second coordinate for `r < 0`; the
  moments of their magnetizations are the coefficients `c₂`;
* the two integration-by-parts identities for `pair S r`, and Proposition C.2 for the functions
  `C S θ`.

This file only states the structure.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General

/-- The image `ρ` of `μ` under `q ↦ β² q`. -/
noncomputable def covTime (β : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map fun q => β ^ 2 * q

/-- The scalar facts. `C S θ t` stands for `E[u(t, X_t) sinh(θ X_{β² S})]` at the covariance time
`t ∈ [0, β² S]`. -/
structure ScalarInput (β Q : ℝ) (μ : Measure ℝ) (c₁ : ℕ → ℝ → ℝ) (c₂ : ℕ → ℕ → ℝ → ℝ → ℝ)
    (nu : ℝ → Measure ℝ) (pair : ℝ → ℝ → Measure (ℝ × ℝ)) (C : ℝ → ℝ → ℝ → ℝ) : Prop where
  beta_pos : 0 < β
  top_mem : Q ∈ Ioc (0 : ℝ) 1
  prob : IsProbabilityMeasure μ
  supp : ∀ᵐ t ∂μ, t ∈ Icc 0 Q
  -- one magnetization
  nu_prob : ∀ q ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (nu q)
  nu_mem : ∀ q ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂nu q, |z| < 1
  nu_moment : ∀ a : ℕ, 1 ≤ a → ∀ q ∈ Icc (0 : ℝ) 1, ∫ z, z ^ a ∂nu q = c₁ a q
  nu_artanh : ∃ B : ℝ, ∀ q ∈ Icc (0 : ℝ) 1, Integrable (fun z => (z * Real.artanh z) ^ 2) (nu q) ∧
    ∫ z, (z * Real.artanh z) ^ 2 ∂nu q ≤ B
  radial_lt : ∀ q ∈ Ico (0 : ℝ) Q,
    β ^ 2 * q - ∫ z, z * Real.artanh z ∂nu q < β ^ 2 * ∫ t, t ^ 2 ∂μ
  radial_eq : ∀ q ∈ Icc Q 1,
    β ^ 2 * q - ∫ z, z * Real.artanh z ∂nu q = β ^ 2 * ∫ t, t ^ 2 ∂μ
  countable_fixed : {S | S ∈ Icc Q 1 ∧ c₁ 2 S = S}.Countable
  -- two fields at one level `S ≥ Q`
  pair_prob : ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S → IsProbabilityMeasure (pair S r)
  pair_moment : ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S → ∀ a b : ℕ, 1 ≤ a + b →
    ∫ p, Real.tanh p.1 ^ a * Real.tanh p.2 ^ b ∂pair S r = c₂ a b r S
  pair_fst : ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S → ∀ a : ℕ, 1 ≤ a →
    ∫ p, Real.tanh p.1 ^ a ∂pair S r = c₁ a S
  pair_diag : ∀ S ∈ Icc Q 1, ∀ᵐ p ∂pair S S, p.1 = p.2
  pair_exp : ∀ c : ℝ, ∃ B : ℝ, ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S →
    Integrable (fun p : ℝ × ℝ => Real.exp (c * (|p.1| + |p.2|))) (pair S r) ∧
      ∫ p, Real.exp (c * (|p.1| + |p.2|)) ∂pair S r ≤ B
  -- the two scalar identities, `ρ = covTime β μ`
  cross : ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S → ∀ θ : ℝ, 0 < θ →
    ∫ p, Real.sinh (θ * p.1) * Real.tanh p.2 ∂pair S r = oddExt (C S θ) (β ^ 2 * r)
  crossW : ∀ S ∈ Icc Q 1, ∀ r, |r| ≤ S → ∀ θ : ℝ, 0 < θ →
    ∫ p, (p.1 * Real.sinh (θ * p.2) - β ^ 2 * r * (θ * Real.cosh (θ * p.2))) ∂pair S r
      = SignType.sign r * scalarK (β ^ 2 * S) (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ)
          (C S θ) (β ^ 2 * |r|)
  -- Proposition C.2 and Lemma 6.3 on `[0, β² S]`, for the normalized functions
  top_pos : ∀ S ∈ Icc Q 1, ∀ θ : ℝ, 0 < θ → 0 < C S θ (β ^ 2 * S)
  family : ∀ S ∈ Icc Q 1,
    ScalarFamily (β ^ 2 * S) fun θ t => C S θ t / C S θ (β ^ 2 * S)
  theoremA : ∀ S ∈ Icc Q 1, ∀ b ∈ Ioc 0 (β ^ 2 * S),
    TheoremAOn (fun θ t => C S θ t / C S θ (β ^ 2 * S)) b (β ^ 2 * S)
  cont_theta : ∀ S ∈ Icc Q 1, ∀ t ∈ Icc 0 (β ^ 2 * S), ContinuousOn (fun θ => C S θ t) (Ioi 0)

end KacSpinGlass.Limit
