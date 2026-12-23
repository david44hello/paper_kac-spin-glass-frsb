-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Paper.Theorem14
public import KacSpinGlass.Limit.VolumeTransfer

/-!
# Corollary 1.5 for Theorem 1.4: temperature chaos in the infinite-volume-first limit
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal BoundedContinuousFunction

section Chaos15
/-! In this section `d ≥ 1`, `K` is an admissible profile and `0 < c < a(d)/12`. The cited theorems are
hypotheses. -/

-- the model
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : Bool → ℝ} (hβ : ∀ a, 1 < β a) (hne : β false ≠ β true) {c : ℝ} (hc : 0 < c)
  (hca : c < rateExponent d / 12)
-- the Parisi measures and their diffusions
variable {μ : Bool → Measure ℝ} {φ u V φ₃ : Bool → ℝ → ℝ → ℝ}
  (hμ : ∀ a, IsParisiMeasure (β a) (μ a) (φ a) (u a) (V a) (φ₃ a)) {Ω : Bool → Type}
  [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)} {B : ∀ a, ℝ≥0 → Ω a → ℝ}
  {X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ}
  (hX : ∀ a, IsParisiDiffusionOf (β a) (μ a) (u a) (P a) (B a) (X a))
-- cited theorems
variable (hAL : ∀ a, ∃ Cβ, ALFiniteSizeBound (β a) (skLimit (β a)) Cβ)
  (h34 : ∀ a, ALLemma34 (β a) (coefOne (β a) (u a) (P a) (X a)) (coefTwo (β a) (u a) (P a) (X a)))
  (h53 : ∀ a, ALLemma53 (β a) (μ a) (u a) (P a) (X a))
  (h54 : ∀ a, ALProp54 (μ a) (coefOne (β a) (u a) (P a) (X a)))
  (hB1 : ∀ a, ALLemmaB1 (β a) (μ a)) (hLop : ∀ a, LopattoTheorem (μ a))

include hd hK hβ hne hc hca hμ hX hAL h34 h53 h54 hB1 hLop

/-- **Corollary 1.5 for Theorem 1.4**: for two different inverse temperatures above `1` let the law
`ℒ R` of a random pair of states be a limit in distribution of the pairs of periodic Gibbs measures
with common disorder at the fixed range `R`. Then the overlap of a replica from the first and a
replica from the second state in cubic windows of any side `s_R → ∞` tends to `0` in mean square as
`R → ∞`. -/
theorem corollary_1_5_chaos {ℒ : ℝ → Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool) ×
      ProbabilityMeasure ((Fin d → ℤ) → Bool))}
    (hℒ : ∀ᶠ R in atTop, IsVolumeLimitPair K R (β false) (β true) (ℒ R)) (z : ℝ → Fin d → ℤ)
    (s : ℝ → ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun R => ∫ Γ, pairMean (latticeCube (z R) (s R)) (fun t => t ^ 2) Γ.1 Γ.2 ∂ℒ R) atTop
      (𝓝 0) := by
  -- `t ↦ t²` agrees on overlaps with a bounded function
  let f : ℝ → ℝ := fun t => min (t ^ 2) 1
  have hf : ∀ t, |f t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (le_min (sq_nonneg t) zero_le_one)]
    exact min_le_right _ _
  have hfov : ∀ {I : Type} (C : Finset I) (σ τ : I → Bool), f (overlap C σ τ) = overlap C σ τ ^ 2 :=
    fun C σ τ => min_eq_left ((sq_le_one_iff_abs_le_one _).2 (ident_abs_overlap_le C σ τ))
  have hpm : ∀ R Γ Γ', pairMean (latticeCube (z R) (s R)) (fun t => t ^ 2) Γ Γ' =
      pairMean (latticeCube (z R) (s R)) f Γ Γ' := fun R Γ Γ' =>
    integral_congr_ae (Eventually.of_forall fun q => (hfov _ _ _).symm)
  simp only [hpm]
  refine tendsto_of_volume_limits (c := c) (fun R L _ =>
    ∫ g, pairMean (latticeCube (z R) (s R)) f
      (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) (β false)) g))
      (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) (β true)) g))
      ∂stdGaussian (Torus d L × Torus d L)) _ s _ ?_ ?_
  · filter_upwards [hℒ] with R hR
    obtain ⟨L, hL, h1, h2⟩ := hR.lim
    exact ⟨L, hL, h1, h2 (BoundedContinuousFunction.ofNormedAddCommGroup _
      (continuous_pairMean (latticeCube (z R) (s R)) f) 1 fun Γ => abs_pairMean_le _ hf Γ.1 Γ.2)⟩
  · intro L _ R hR hLR hM
    have h := theorem_1_4 hd hK hβ hne hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
      (fun n => reduceMod d (L n) (z (R n))) (fun n => s (R n)) (hs.comp hR) hM
    refine h.congr fun n => ?_
    rw [integral_pairMean_periodicLaw _ _ _ _ (hM n) f]
    simp only [hfov]

end Chaos15

end KacSpinGlass
