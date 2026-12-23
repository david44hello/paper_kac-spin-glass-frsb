-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondLimitGroup
public import KacSpinGlass.Limit.CavityLimitSystem

/-!
# The cavity limit of systems with a general matrix of bonds is a spin system

`bondLim_isSpinSystem`: for a cavity limit of systems whose constructions contain the one-group and
the two-group constructions with the coefficients `c₁`, `c₂`, the reweighted random law with the
spin means `tanh Y` satisfies `IsSpinSystem`. The approximation of the spin means by continuous
functions of the vector is a property of the Gaussian field alone; it is a hypothesis here.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The spin system -/

section System

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  [IsProbabilityMeasure γ] {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

/-- One group of replicas in the limit. -/
theorem bondLim_one (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY)
    {k a : ℕ} {S c : ℝ} (hc : oneGroup k a S c ∈ Cons) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin k → ℕ, Function.Injective t →
      ∀ Φ : Arr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → ∀ i j : Fin k, i ≠ j → |R (t i) (t j) - S| < η) →
        |∫ p, Φ (gram p.2) *
            ((∏ i : Fin k, if (i : ℕ) < a then Real.tanh (Y (p.2 (t i)) p.1.2) else 1) - c)
            ∂cavityLaw G Q γ (isTiltWeight_radial β) hY| ≤
          δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  obtain ⟨η, hη, H⟩ := bondLim_construction (oneGroup k a S c) h hψ hlim hc
    (oneGroup_P0 k a S c) hδ
  refine ⟨η, hη, fun t ht Φ hΦ hB h0 hcut => ?_⟩
  have h1 := H t ht Φ hΦ hB h0 fun R hR i j hij => oneGroup_close (hcut R hR) i j hij
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [tanhProd]
  rw [← prod_oneSet a fun i => Real.tanh (Y (p.2 (t i)) p.1.2)]
  rfl

/-- Two groups of replicas in the limit. -/
theorem bondLim_two (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY)
    {k a b : ℕ} (ha : a ≤ k) {r S c : ℝ} (hc : twoGroup k a b r S c ∈ Cons) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin 2 × Fin k → ℕ, Function.Injective t →
      ∀ Φ : Arr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → (∀ g, ∀ i j : Fin k, i ≠ j → |R (t (g, i)) (t (g, j)) - S| < η) ∧
          ∀ i j : Fin k, |R (t (0, i)) (t (1, j)) - r| < η) →
        |∫ p, Φ (gram p.2) *
            ((∏ i : Fin k, if (i : ℕ) < a then Real.tanh (Y (p.2 (t (0, i))) p.1.2) else 1) *
              (∏ i : Fin k, if (i : ℕ) < b then Real.tanh (Y (p.2 (t (1, i))) p.1.2) else 1) - c)
            ∂cavityLaw G Q γ (isTiltWeight_radial β) hY| ≤
          δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  obtain ⟨η, hη, H⟩ := bondLim_construction (twoGroup k a b r S c) h hψ hlim hc
    (twoGroup_P0 k a b r S c) hδ
  refine ⟨η, hη, fun t ht Φ hΦ hB h0 hcut => ?_⟩
  have h1 := H (fun i => t (groupIdx k i)) (ht.comp (groupIdx_injective k)) Φ hΦ hB h0
    fun R hR i j hij => twoGroup_close (hcut R hR).1 (hcut R hR).2 i j hij
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [tanhProd]
  rw [← prod_twoSet ha fun q => Real.tanh (Y (p.2 (t q)) p.1.2)]
  rfl

/-- **The cavity limit is a spin system.** `happrox` is the field `approx` of `IsSpinSystem`. -/
theorem bondLim_isSpinSystem (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY)
    (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Set.Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Set.Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ φ : Ω₀ × Γ → E → ℝ,
      (Measurable fun p : (Ω₀ × Γ) × E => φ p.1 p.2) ∧ (∀ q v, |φ q v| ≤ 1) ∧
      (∀ q, Continuous (φ q)) ∧
      ∫ q, ∫ v, |Real.tanh (Y v q.2) - φ q v|
        ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY q ∂Q.prod γ ≤ ε) :
    haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY
    IsSpinSystem (Q.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY)
      (fun q v => Real.tanh (Y v q.2)) c₁ c₂ := by
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY
  exact
    { ball := climit_tiltKernel_ball _ hY hG
      meas := continuous_tanh_real.measurable.comp (hY.comp
        (show Measurable fun p : (Ω₀ × Γ) × E => (p.2, p.1.2) by fun_prop))
      bound := fun q v => (Real.abs_tanh_lt_one _).le
      approx := happrox
      site := fun Φ hΦ ⟨_, hB⟩ i j hij => bondLim_site h hψ hlim hG hΦ hB hij
      one := fun k a ha hak S hS δ hδ => bondLim_one h hψ hlim (hone k a ha hak S hS) hδ
      two := fun k a b hab ha hb r S hr hS δ hδ =>
        bondLim_two h hψ hlim ha (htwo k a b hab ha hb r S hr hS) hδ
      cont_one := hc₁
      cont_two := hc₂ }

end System

end KacSpinGlass.Limit
