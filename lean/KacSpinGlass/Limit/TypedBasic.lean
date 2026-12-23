-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeLimit
public import KacSpinGlass.Limit.TypedBasicCascade
public import KacSpinGlass.Limit.TypedBasicSite
public import KacSpinGlass.Limit.TypedLimit

/-!
# Two temperatures: spheres, equal types, and the correlation of two spins

For the typed limit system of `ChaosInputs` and `ChaosScalars`:

* `typed_sphere`: the vectors of type `a` lie on the sphere of radius `√(Q a)`, and `Q a` is a fixed
  point of the second scalar moment;
* `typed_same`: the array of the labels of type `a` has the law of the cascade array, and both
  arrays agree there;
* `typed_site`: the correlation of the spins of two labels is the entry of the second array.

The labels of one type form a one-temperature cavity limit (`TypedBasic.isCavityLimit_type`), so the
one-temperature theorems apply to them.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set TypedBasic
open scoped RealInnerProductSpace

/-- The scalar facts for both temperatures. -/
structure ChaosScalars (β Q q2 : Bool → ℝ) (μ : Bool → Measure ℝ) (Cons : Bool → Set Construction)
    (c₁ : Bool → ℕ → ℝ → ℝ) (c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ) (nu : Bool → ℝ → Measure ℝ)
    (pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)) (C : Bool → ℝ → ℝ → ℝ → ℝ) : Prop where
  scal : ∀ a, ScalarInput (β a) (Q a) (μ a) (c₁ a) (c₂ a) (nu a) (pair a) (C a)
  energy : ∀ a, q2 a = ∫ t, t ^ 2 ∂μ a
  one : ∀ b, ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ b a S) ∈ Cons b
  two : ∀ c, ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
    twoGroup k a b r S (c₂ c a b r S) ∈ Cons c
  cont_one : ∀ b, ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ b a) (Icc 0 1)
  cont_two : ∀ c, ∀ a b : ℕ, 1 ≤ a + b →
    ContinuousOn (fun q : ℝ × ℝ => c₂ c a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1}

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

/-- The labels of type `a` are a spin system with the coefficients of the type `a`. -/
theorem typed_isSpinSystem (a : Bool) :
    IsSpinSystem (Q₀.prod γ) (typeKernel β G hz.meas a)
      (fun p v => Real.tanh (β a * z v p.2)) (c₁ a) (c₂ a) :=
  type_isSpinSystem h hG hz hlim a (hs.one a) (hs.two a) (hs.cont_one a) (hs.cont_two a)

/-- For almost every environment the vectors of type `a` lie on the sphere of radius `√(Q a)`, and
`Q a` is a fixed point of the second scalar moment. -/
theorem typed_sphere (a : Bool) :
    (∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, ‖w.1‖ ^ 2 = Q a) ∧ c₁ a 2 (Q a) = Q a := by
  have hspin := typed_isSpinSystem hs h hG hz hlim a
  refine ⟨?_, type_fixed hz a hspin
    (type_sphere h hG hz hlim a (hs.scal a) (hs.energy a) hspin)⟩
  filter_upwards [type_sphere_fst h hG hz hlim a (hs.scal a) (hs.energy a) hspin] with ω hω
  rw [fstKernel_apply] at hω
  exact ae_of_ae_map measurable_fst.aemeasurable hω

/-- The mean of a function of the array of the type `a` is its mean under the cascade law. -/
theorem typedMean_cascade (a : Bool) (n : ℕ) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    typedMean β G Q₀ γ z (fun _ v => T (block n (sameType a (tgram Prod.fst v))))
      = ∫ U, T (block n U) ∂cascadeLaw 1 (μ a) := by
  have hγ := hz.prob
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → HilbertSeq) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hTm : Measurable fun U : Arr => T (block n U) := (hT.comp (continuous_block n)).measurable
  have hi := integrable_typeTest (β := β) (Q₀ := Q₀) (γ := γ) (z := z) hG a ∅ hT hz.meas
  simp only [Finset.prod_empty, mul_one] at hi
  have h1 := typedMean_type a hz.meas (hTm.comp hg) hi
  rw [← type_law h hG hz hlim a (hs.scal a) (hs.energy a) (typed_isSpinSystem hs h hG hz hlim a),
    integral_map hg.aemeasurable hTm.aestronglyMeasurable]
  refine Eq.trans ?_ h1
  congr 1
  funext _ v
  have h2 : sameType a (tgram Prod.fst v) = gram (typeVec a v) := by
    funext i j
    exact tgram_fst_type a v i j
  rw [h2]
  rfl

/-- Within a type the array is exchangeable and has the cascade law, and the two arrays agree. -/
theorem typed_same (a : Bool) :
    (∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      typedMean β G Q₀ γ z (fun _ v => T (block n (sameType a (tgram Prod.fst v))))
        = ∫ U, T (block n U) ∂cascadeLaw 1 (μ a)) ∧
    IsExchArray 1 (cascadeInputLaw (μ a)) (cascadeArray 1) ∧
    HasCascadeLaw (cascadeInputLaw (μ a)) (cascadeArray 1) (μ a) ∧
    ∀ i j : ℕ, typedMean β G Q₀ γ z (fun _ v =>
      |tgram Prod.fst v (a, i) (a, j) - tgram Prod.snd v (a, i) (a, j)|) = 0 := by
  have hc := type_cascade_facts h hG hz hlim a (hs.scal a) (hs.energy a)
    (typed_isSpinSystem hs h hG hz hlim a)
  exact ⟨fun n T hT => typedMean_cascade hs h hG hz hlim a n hT, hc.1, hc.2,
    typedMean_gap h hlim a⟩

set_option linter.unusedSectionVars false in
/-- **The correlation of the spins of two labels** is the entry of the second array. -/
theorem typed_site {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    {l l' : TLabel} (hl : l ≠ l') :
    typedMean β G Q₀ γ z (fun q v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        (typedMag β z q v l * typedMag β z q v l'))
      = typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        tgram Prod.snd v l l' := by
  have hγ := hz.prob
  obtain ⟨B, hB⟩ := hB
  exact typedMean_site_all h hG hz.meas hlim hΦ hB hl

end System

end KacSpinGlass.Limit
