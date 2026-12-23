-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ScalarLaw
public import KacSpinGlass.Limit.ScalarTemperature
public import KacSpinGlass.Paper.Theorem12
public import KacSpinGlass.Limit.TwoTempCross
public import KacSpinGlass.Limit.TypedSystem
public import KacSpinGlass.Proofs.Assembly

/-!
# Theorem 1.4: zero-field local temperature chaos
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal

theorem _root_.KacSpinGlass.Limit.ChaosInputs.comp {β q2 : Bool → ℝ}
    {Cons : Bool → Set Construction} {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ChaosInputs β q2 Cons (fun k => J (ψ k)) (fun k => D (ψ k)) (fun k => x (ψ k)) where
  inputs a := by
    have h1 := h.inputs a
    exact
      { profile := hψ.eventually h1.profile
        range := fun ε hε => hψ.eventually (h1.range ε hε)
        window := h1.window.comp hψ
        energy := h1.energy.comp hψ
        cavity := fun ε hε => hψ.eventually (h1.cavity ε hε)
        deviation := fun κ hκ δ hδ => by
          obtain ⟨η₀, hη₀, h2⟩ := h1.deviation κ hκ δ hδ
          exact ⟨η₀, hη₀, fun η hη => (h2 η hη).comp hψ⟩ }
  vary ε hε := hψ.eventually (h.vary ε hε)
  site := hψ.eventually h.site

/-- **The cross overlap of two temperatures vanishes** for every sequence of systems with the
finite-volume inputs at both temperatures. -/
theorem chaos_cross_overlap {β Q q2 : Bool → ℝ} {μ : Bool → Measure ℝ}
    {Cons : Bool → Set Construction} {c₁ : Bool → ℕ → ℝ → ℝ} {c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ}
    {nu : Bool → ℝ → Measure ℝ} {pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)}
    {C : Bool → ℝ → ℝ → ℝ → ℝ} (hs : ChaosScalars β Q q2 μ Cons c₁ c₂ nu pair C)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
    (hdet : ∀ q ∈ Ioc (0 : ℝ) 1, ∃ p : ℕ, 1 ≤ p ∧ c₁ false p q ≠ c₁ true p q)
    {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x) :
    Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ => overlap (D k) σ τ ^ 2)
      atTop (𝓝 0) := by
  refine h.cross_overlap (tendsto_of_subseq_tendsto fun ns hns => ?_)
  obtain ⟨z, hz⟩ := exists_gaussField HilbertSeq 1
  obtain ⟨φ, hφ, Ω₀, _, Q₀, _, G, _, hG, hlim⟩ := (h.comp hns).exists_typedLimit hz
  obtain ⟨S, _, P, X, U, M, hT, hconv⟩ :=
    exists_twoTemp hs ((h.comp hns).comp hφ.tendsto_atTop) hG hz hlim
  have h0 := hT.cross_eq_zero (fun a => (hs.scal a).beta_pos) hQ (fun a => (hs.scal a).prob)
    hsupp (fun a => (hs.scal a).supp) hdet
  refine ⟨φ, ?_⟩
  have h1 : ∫ s, X s (false, 0) (true, 0) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h0.mono fun s hs => by simp [hs])]
    simp
  rw [h1] at hconv
  exact hconv

section Theorem14
/-! In this section `d ≥ 1`, `K` is an admissible profile, the two inverse temperatures are different and
above `1`, `0 < c < a(d)/12`, `R n → ∞` and `L n / R n ^ (1 + c) → ∞`. The cited theorems are hypotheses. -/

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
-- the sequence of tori and windows
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (x : ∀ n, Torus d (L n))
  (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hsL : ∀ n, s n ≤ L n)

include hd hK hβ hne hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR hs hsL

/-- **Theorem 1.4** (zero-field local temperature chaos): for two different inverse temperatures
above `1` and common disorder, the overlap of a replica at the first and a replica at the second
temperature in cubic windows of any side `s_n → ∞`, `s_n ≤ L_n`, tends to `0` in mean square. -/
theorem theorem_1_4 :
    Tendsto (fun n => kacCrossMoment (kacProfile K (R n) (L n)) (β false) (β true) fun σ τ =>
      overlap (cube (x n) (s n)) σ τ ^ 2) atTop (𝓝 0) := by
  classical
  have hprob : ∀ a, IsProbabilityMeasure (μ a) := fun a => (hμ a).prob
  choose Cβ hAL using hAL
  choose nu pair C hscal using fun a =>
    exists_scalarInput_flow (one_pos.trans (hβ a)) (hμ a) (hX a) (h53 a) (h54 a)
      (hLop a).lopattoSupport
  have hS : ChaosScalars β (fun a => topPoint (μ a)) (fun a => ∫ q, q ^ 2 ∂μ a) μ
      (fun a => groupCons (coefOne (β a) (u a) (P a) (X a)) (coefTwo (β a) (u a) (P a) (X a)))
      (fun a => coefOne (β a) (u a) (P a) (X a)) (fun a => coefTwo (β a) (u a) (P a) (X a))
      nu pair C :=
    { scal := hscal
      energy := fun _ => rfl
      one := fun b k a ha hak S hS => Or.inl ⟨k, a, S, ha, hak, hS, rfl⟩
      two := fun b k a b' hab hak hbk r S hr hS =>
        Or.inr ⟨k, a, b', r, S, hab, hak, hbk, hr, hS, rfl⟩
      cont_one := fun b a _ => continuousOn_coefOne (hμ b).sol (hX b) a
      cont_two := fun b a b' _ =>
        continuousOn_coefTwo (covMeasure_ae_mem (hμ b).supp) (hμ b).sol (hX b) a b' }
  refine thm_1_4_proof kacCrossMoment_translate window_sync_closed monomial_sync_closed
    deviation_closed energy_closed hd hK (hβ false) (hβ true) hne hc hca (Cβ false) (Cβ true)
        (hAL false) (hAL true)
    _ _ (hB1 false) (hB1 true) _ _ (skDeviationBound_of_lemma34 (h34 false))
    (skDeviationBound_of_lemma34 (h34 true)) ?_ L R hR hLR x s hs hsL
  intro Λ _ _ _ J D h₁ h₂ hvar
  have hD : ∀ᶠ k in atTop, (D k).Nonempty := LocalInputs.nonempty h₁
  let y : ∀ k, Λ k := fun k => if h : (D k).Nonempty then h.choose else 0
  have hy : ∀ᶠ k in atTop, y k ∈ D k := by
    filter_upwards [hD] with k hk
    simp only [y, hk, dite_true]
    exact hk.choose_spec
  refine chaos_cross_overlap hS (fun a => (hLop a).lopattoSupport.1)
    (fun a => (hLop a).lopattoSupport.2) (fun q hq => exists_moment_ne hμ hX
      (lemma93_of_parisi (fun a => one_pos.trans (hβ a)) hμ hX) hne hq)
    (x := y) ⟨fun a => ?_, hvar, hy⟩
  cases a
  · exact h₁
  · exact h₂

end Theorem14

end KacSpinGlass
