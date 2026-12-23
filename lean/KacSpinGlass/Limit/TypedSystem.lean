-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedMoments
public import KacSpinGlass.Limit.TypedParts
public import KacSpinGlass.Limit.TypedSystemCross
public import KacSpinGlass.Limit.TypedSystemIBP
public import KacSpinGlass.Limit.TypedSystemMoments

/-!
# Two temperatures: the properties of the limit system

`exists_twoTemp`: the environment, the field, the samples of all labels, and an independent fair
sign for each label. The arrays are the Gram arrays of the two coordinates of the samples, and the
magnetizations are `tanh (β z)`, all multiplied by the signs of their labels. With these signs the
joint law of the arrays and of the magnetizations does not change when a label is flipped; the other
properties hold for every fixed choice of the signs.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

section System

variable {β Q q2 : Bool → ℝ} {μ : Bool → Measure ℝ} {Cons : Bool → Set Construction}
  {c₁ : Bool → ℕ → ℝ → ℝ} {c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ} {nu : Bool → ℝ → Measure ℝ}
  {pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)} {C : Bool → ℝ → ℝ → ℝ → ℝ}
  (hs : ChaosScalars β Q q2 μ Cons c₁ c₂ nu pair C)
  {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x)
  {Ω₀ Γ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {G : Bool → Kernel Ω₀ (HilbertSeq × HilbertSeq)}
  [∀ a, IsMarkovKernel (G a)] (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) {γ : Measure Γ}
  {z : HilbertSeq → Γ → ℝ} (hz : IsGaussField 1 γ z) (hlim : IsTypedLimit β J D x G Q₀ γ z)

include hs h hG hz hlim

/-- The signed limit system has all properties of `TwoTemp`. -/
theorem tsgn_twoTemp :
    TwoTemp β μ Q c₁ (tsgnLaw G β z hz.meas Q₀ γ) (fun s => (tsgnXU s).1)
      (fun s => (tsgnXU s).2) (tsgnM β z) := by
  have := hz.prob
  exact
    { prob := inferInstance
      measX := measurable_fst.comp measurable_tsgnXU
      measU := measurable_snd.comp measurable_tsgnXU
      measM := measurable_tsgnM hz.meas
      symmX := fun s l l' => (tsgnXU_symm s l l').1
      symmU := fun s l l' => (tsgnXU_symm s l l').2
      diagX := fun s l => (tsgnXU_diag s l).1
      diagU := fun s l => (tsgnXU_diag s l).2
      kerX := (tsgn_ker hz.meas hG).mono fun s hs => hs.1
      kerU := (tsgn_ker hz.meas hG).mono fun s hs => hs.2
      bound := abs_tsgnM_lt β z
      expY := fun c I => by
        simp only [artanh_tsgnM]
        exact tsgn_exp hz hG c I
      exch := tsgn_exch hz.meas
      flip := tsgn_flip hz.meas
      same := tsgn_same hs h hG hz hlim
      exchArr := tsgn_exchArr hs h hG hz hlim
      cascade := tsgn_cascade hs h hG hz hlim
      site := fun Φ hΦ hB l l' hl => tsgn_site hs h hG hz hlim hΦ hB hl
      square := fun Φ hΦ hB l => tsgn_square hs h hG hz hlim hΦ hB l
      pairs := tsgn_pairs hs h hG hz hlim
      group := fun a k hk q hq δ hδ => tsgn_group hs h hG hz hlim a hk hq hδ
      ibp := fun I l₀ hl₀ N hN F hF hB hI g hg hgb => by
        simp only [artanh_tsgnM]
        exact tsgn_ibp hs h hG hz hlim I hl₀ hN hF hB hI hg hgb }

/-- **The limit system has all properties of `TwoTemp`.** -/
theorem exists_twoTemp :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (X U : S → TArr) (M : S → TLabel → ℝ),
      TwoTemp β μ Q c₁ P X U M ∧
      Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ =>
        jOverlap (J k) σ τ (x k) ^ 2) atTop (𝓝 (∫ s, X s (false, 0) (true, 0) ^ 2 ∂P)) :=
  ⟨TSys Ω₀ Γ HilbertSeq, inferInstance, tsgnLaw G β z hz.meas Q₀ γ, fun s => (tsgnXU s).1,
    fun s => (tsgnXU s).2, tsgnM β z, tsgn_twoTemp hs h hG hz hlim,
    tsgn_cross_tendsto h hG hz hlim⟩

end System

end KacSpinGlass.Limit
