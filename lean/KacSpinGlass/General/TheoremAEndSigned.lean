-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.TheoremAEnd
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The end of Proposition C.2 (Step 6) for one finite signed measure

The hypothesis is the exact output of Steps 1 to 5, with Mathlib's integral `∫ᵛ` against a signed
measure and with the total variation `lam.variation`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

theorem integrable_toSignedMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) : μ.toSignedMeasure.Integrable f := by
  rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]

/-- A signed measure is the difference of its two Jordan parts, under the integral. -/
theorem signedIntegral_eq_sub (lam : SignedMeasure ℝ) {f : ℝ → ℝ}
    (h1 : Integrable f lam.toJordanDecomposition.posPart)
    (h2 : Integrable f lam.toJordanDecomposition.negPart) :
    ∫ᵛ t, f t ∂<•lam = ∫ t, f t ∂lam.toJordanDecomposition.posPart
      - ∫ t, f t ∂lam.toJordanDecomposition.negPart := by
  conv_lhs => rw [← lam.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure
      (integrable_toSignedMeasure h1) (integrable_toSignedMeasure h2),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

/-- **The end of Proposition C.2.** Let `0 < b` and let `C θ`, `θ > 0`, be continuous on `[b, K]`.
Assume the output of Steps 1 to 5: for every left end `b' ∈ [b, K]` and every `ε ∈ (0, b')` there
are a continuous strictly positive `g` on `[b', K]` and a constant `M` such that every finite signed
measure `lam` on `[b', K]` that annihilates all `C θ` satisfies
`|∫ exp(-2θt) g(t) lam(dt)| ≤ M ‖lam‖ exp(-2θ(b' + ε))` for all `θ > 0`.
Then every finite signed measure on `[b, K]` that annihilates all `C θ` is zero. -/
theorem signedMeasure_eq_zero_of_annihilates {b K : ℝ} (hb : 0 < b) {C : ℝ → ℝ → ℝ}
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc b K))
    (hsteps : ∀ b' ∈ Icc b K, ∀ ε ∈ Ioo 0 b', ∃ g : ℝ → ℝ, ∃ M : ℝ,
      ContinuousOn g (Icc b' K) ∧ (∀ t ∈ Icc b' K, 0 < g t) ∧
      ∀ lam : SignedMeasure ℝ, (∀ᵐ t ∂lam.variation, t ∈ Icc b' K) →
        (∀ θ : ℝ, 0 < θ → ∫ᵛ t, C θ t ∂<•lam = 0) →
        ∀ θ : ℝ, 0 < θ → |∫ᵛ t, Real.exp (-2 * θ * t) * g t ∂<•lam|
          ≤ M * lam.variation.real univ * Real.exp (-2 * θ * (b' + ε)))
    (lam : SignedMeasure ℝ) (hlam : ∀ᵐ t ∂lam.variation, t ∈ Icc b K)
    (hann : ∀ θ : ℝ, 0 < θ → ∫ᵛ t, C θ t ∂<•lam = 0) : lam = 0 := by
  have hpairs : ∀ b' ∈ Icc b K, LaplaceBound C b' K := by
    intro b' hb' ε hε
    obtain ⟨g, M, hg, hgpos, hbd⟩ := hsteps b' hb' ε hε
    refine ⟨g, max M 0, hg, hgpos, ?_⟩
    intro μ ν _ _ hμ hν hμν θ hθ
    have hle : (μ.toSignedMeasure - ν.toSignedMeasure).variation ≤ μ + ν := by
      simpa using VectorMeasure.variation_sub_le (μ := μ.toSignedMeasure) (ν := ν.toSignedMeasure)
    have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc b' K) →
        ∫ᵛ t, f t ∂<•(μ.toSignedMeasure - ν.toSignedMeasure) = ∫ t, f t ∂μ - ∫ t, f t ∂ν := by
      intro f hf
      rw [VectorMeasure.integral_sub_vectorMeasure
          (integrable_toSignedMeasure (integrable_of_continuousOn_Icc hμ hf))
          (integrable_toSignedMeasure (integrable_of_continuousOn_Icc hν hf)),
        VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    have hsupp : ∀ᵐ t ∂(μ.toSignedMeasure - ν.toSignedMeasure).variation, t ∈ Icc b' K :=
      (Measure.absolutelyContinuous_of_le hle).ae_le (ae_add_measure_iff.2 ⟨hμ, hν⟩)
    have hCb : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc b' K) := fun θ hθ =>
      (hC θ hθ).mono (Icc_subset_Icc_left hb'.1)
    have h := hbd _ hsupp (fun θ hθ => by rw [hint (hCb θ hθ), hμν θ hθ, sub_self]) θ hθ
    rw [hint (by fun_prop)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have hV : (μ.toSignedMeasure - ν.toSignedMeasure).variation.real univ
        ≤ μ.real univ + ν.real univ := by
      rw [← measureReal_add_apply]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hle univ)
    exact mul_le_mul (le_max_left _ _) hV measureReal_nonneg (le_max_right _ _)
  set j := lam.toJordanDecomposition with hj
  have hvar : lam.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  rw [hvar, ae_add_measure_iff] at hlam
  have heq : j.posPart = j.negPart :=
    eq_of_annihilates hb hC hpairs hlam.1 hlam.2 fun θ hθ => by
      have h := hann θ hθ
      rw [signedIntegral_eq_sub lam (integrable_of_continuousOn_Icc hlam.1 (hC θ hθ))
        (integrable_of_continuousOn_Icc hlam.2 (hC θ hθ))] at h
      exact sub_eq_zero.1 h
  rw [← lam.toSignedMeasure_toJordanDecomposition, ← hj, JordanDecomposition.toSignedMeasure]
  simp only [heq, sub_self]

end KacSpinGlass.General
