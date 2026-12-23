-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeLimit
public import KacSpinGlass.Limit.CoefBridge
public import KacSpinGlass.Limit.WindowLimit

/-!
# Theorem 1.2(a): the assembly
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal

/-- The one-group and two-group constructions with given coefficients. -/
def groupCons (c₁ : ℕ → ℝ → ℝ) (c₂ : ℕ → ℕ → ℝ → ℝ → ℝ) : Set Construction :=
  {κ | (∃ k a S, 1 ≤ a ∧ a ≤ k ∧ S ∈ Icc (0 : ℝ) 1 ∧ κ = oneGroup k a S (c₁ a S)) ∨
    ∃ k a b r S, 1 ≤ a + b ∧ a ≤ k ∧ b ≤ k ∧ |r| ≤ S ∧ S ≤ 1 ∧ κ = twoGroup k a b r S (c₂ a b r S)}

theorem skDeviationBound_of_lemma34 {β : ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (h : ALLemma34 β c₁ c₂) : SKDeviationBound β (groupCons c₁ c₂) := by
  rintro κ (⟨k, a, S, ha, hak, hS, rfl⟩ | ⟨k, a, b, r, S, hab, hak, hbk, hr, hS, rfl⟩) δ hδ
  · obtain ⟨η₀, hη₀, C, c₀, hc₀, N₀, hN⟩ := h k (ha.trans hak) δ hδ
    exact ⟨η₀, hη₀, C, c₀, hc₀, N₀, fun η hη N hNN => (hN N hNN η hη).1 a ha hak S hS⟩
  · obtain ⟨η₀, hη₀, C, c₀, hc₀, N₀, hN⟩ := h k (by omega) δ hδ
    exact ⟨η₀, hη₀, C, c₀, hc₀, N₀, fun η hη N hNN =>
      (hN N hNN η hη).2 a b hab hak hbk r S hr hS⟩

theorem thm_1_2_a_cascade {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12)
    {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
    (hX : IsParisiDiffusionOf β μ u P B X)
    (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
    (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
    (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
    (hsupp : LopattoSupport μ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (m : ℕ) (T : (Fin p → Fin m → Fin m → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) atTop
      (𝓝 (∫ U, T (fun _ => block m U) ∂cascadeLaw 1 μ)) := by
  obtain ⟨Cβ, hAL⟩ := hAL
  have hp := hμ.prob
  obtain ⟨nu, pair, C, hscal⟩ := exists_scalarInput_flow (one_pos.trans hβ) hμ hX h53 h54 hsupp
  refine tendsto_windows hd hc L R hR (monomial_sync_closed hd hK hβ hc hca Cβ hAL L R hR hLR)
    (fun A₁ hA₁ m T hT => ?_) x s hs A₀ hdiam m T hT
  have hin := sec_4_3_inputs_proof window_sync_closed deviation_closed energy_closed hd hK hβ hc hca
    Cβ hAL (∫ q, q ^ 2 ∂μ) hB1 _ (skDeviationBound_of_lemma34 h34) L R hR hLR A₁ hA₁
  exact tendsto_cascade hscal rfl
    (fun k a ha hak S hS => Or.inl ⟨k, a, S, ha, hak, hS, rfl⟩)
    (fun k a b hab hak hbk r S hr hS => Or.inr ⟨k, a, b, r, S, hab, hak, hbk, hr, hS, rfl⟩)
    (fun a _ => continuousOn_coefOne hμ.sol hX a)
    (fun a b _ => continuousOn_coefTwo (covMeasure_ae_mem hμ.supp) hμ.sol hX a b) hin m hT

end KacSpinGlass
