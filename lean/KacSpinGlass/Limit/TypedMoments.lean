-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedMomentsFacts

/-!
# Two temperatures: conditional spin moments for labels of the same type

* `typed_pairs`: given both arrays, the mixed moment of order `(p, q)` of the magnetizations of two
  labels of type `a` is `c₂ a p q r (Q a)`, where `r` is their overlap.
* `typed_group`: one group of labels of type `a` with mutual overlaps close to `q`, after a choice
  of signs.

The bound for one or two groups of labels of one type in the limit is `tmom_construction`, the
estimate that uses groups of near labels is `tmom_pairs_abs`.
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

/-- An integrable function of the environment and the samples has the mean `typedMean`. -/
theorem tmom_mean_test [IsProbabilityMeasure γ] {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ}
    (hB : ∀ R, |Φ R| ≤ B)
    {W : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq)) → ℝ}
    (hW : AEStronglyMeasurable W (tmomLaw β G Q₀ γ hz.meas)) {K : ℝ}
    (hK : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, |W p| ≤ K) :
    typedMean β G Q₀ γ z (fun w v => Φ (tgram Prod.fst v, tgram Prod.snd v) * W (w, v)) =
      ∫ p, Φ (tmomArr p.2) * W p ∂tmomLaw β G Q₀ γ hz.meas :=
  tmom_mean_eq (hz := hz.meas) (f := fun w v => Φ (tmomArr v) * W (w, v))
    (tmom_integrable_test tmom_measurable_arr_snd hW hK hΦ hB)

include hs h hG hz hlim

/-- The integral form of `typed_pairs`, with the coefficient made constant outside `[-Q, Q]`. -/
theorem tmom_pairs_integral [IsProbabilityMeasure γ] {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) (a : Bool) {i j : ℕ} (hij : i ≠ j) {p q : ℕ} (hpq : 1 ≤ p + q)
    {c : ℝ → ℝ} (hc : c = clamp (-Q a) (Q a) fun r => c₂ a p q r (Q a)) (hcc : Continuous c)
    (hcb : ∃ K, ∀ r, |c r| ≤ K) :
    ∫ w, Φ (tmomArr w.2) * (typedMag β z w.1 w.2 (a, i) ^ p * typedMag β z w.1 w.2 (a, j) ^ q -
      c ((tmomArr w.2).1 (a, i) (a, j))) ∂tmomLaw β G Q₀ γ hz.meas = 0 := by
  refine tmom_pairs_abs (k := max p q) (tmom_oneTypeMag hs h hG hz hlim a) tmom_measurable_arr_snd
    hcc hcb (le_max_left _ _) (le_max_right _ _) (tmom_ae_row_le hs h hG hz hlim a hij)
    (tmom_ae_nearGroups hs h hG hz hlim a hij _) (fun r₀ hr₀ δ hδ => ?_) hΦ hB
  rw [hc, clamp_of_mem _ hr₀]
  exact tmom_twoGroupBound hs h hG hz hlim a hpq (le_max_left _ _) (le_max_right _ _)
    (abs_le.2 hr₀) hδ

theorem typed_pairs {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    (a : Bool) {i j : ℕ} (hij : i ≠ j) {p q : ℕ} (hpq : 1 ≤ p + q) :
    typedMean β G Q₀ γ z (fun ω v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        (typedMag β z ω v (a, i) ^ p * typedMag β z ω v (a, j) ^ q))
      = typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        c₂ a p q (tgram Prod.fst v (a, i) (a, j)) (Q a) := by
  have hγ := hz.prob
  obtain ⟨B, hB⟩ := hB
  have hQ := (hs.scal a).top_mem
  have hQQ : -Q a ≤ Q a := by linarith [hQ.1]
  have hcon : ContinuousOn (fun r => c₂ a p q r (Q a)) (Icc (-Q a) (Q a)) :=
    (hs.cont_two a p q hpq).comp (f := fun r : ℝ => (r, Q a)) (by fun_prop) fun _ hr =>
      ⟨abs_le.2 hr, hQ.2⟩
  obtain ⟨K, hK⟩ := clamp_bdd hQQ hcon
  have hcc := continuous_clamp hQQ hcon
  have key := tmom_pairs_integral hs h hG hz hlim hΦ hB a hij hpq rfl hcc ⟨K, hK⟩
  have hMm : Measurable fun w : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) ×
      (HilbertSeq × HilbertSeq)) =>
      typedMag β z w.1 w.2 (a, i) ^ p * typedMag β z w.1 w.2 (a, j) ^ q :=
    ((tmom_measurable_mag hz.meas β (a, i)).pow_const p).mul
      ((tmom_measurable_mag hz.meas β (a, j)).pow_const q)
  have hMb (w : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq))) :
      |typedMag β z w.1 w.2 (a, i) ^ p * typedMag β z w.1 w.2 (a, j) ^ q| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
      (pow_le_one₀ (abs_nonneg _) (tmom_abs_mag_le _ _ _ _ _))).trans
        (pow_le_one₀ (abs_nonneg _) (tmom_abs_mag_le _ _ _ _ _))
  have hcm : Measurable fun w : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) ×
      (HilbertSeq × HilbertSeq)) =>
      clamp (-Q a) (Q a) (fun r => c₂ a p q r (Q a)) ((tmomArr w.2).1 (a, i) (a, j)) :=
    hcc.measurable.comp ((tmom_measurable_entry _ _).1.comp tmom_measurable_arr_snd)
  have hce : ∀ᵐ w ∂tmomLaw β G Q₀ γ hz.meas,
      clamp (-Q a) (Q a) (fun r => c₂ a p q r (Q a)) ((tmomArr w.2).1 (a, i) (a, j)) =
        c₂ a p q ((tmomArr w.2).1 (a, i) (a, j)) (Q a) :=
    (tmom_ae_row_le hs h hG hz hlim a hij).mono fun w hw => clamp_of_mem _ (abs_le.1 hw)
  have e1 := tmom_mean_test (β := β) (G := G) (Q₀ := Q₀) hz hΦ hB hMm.aestronglyMeasurable
    (ae_of_all _ hMb)
  have e2 := tmom_mean_test (β := β) (G := G) (Q₀ := Q₀) hz hΦ hB
    (W := fun w => c₂ a p q ((tmomArr w.2).1 (a, i) (a, j)) (Q a))
    (hcm.aestronglyMeasurable.congr hce) (hce.mono fun w hw => hw ▸ hK _)
  have i1 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz.meas) tmom_measurable_arr_snd
    hMm.aestronglyMeasurable (ae_of_all _ hMb) hΦ hB
  have i2 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz.meas) tmom_measurable_arr_snd
    hcm.aestronglyMeasurable (ae_of_all _ fun w => hK _) hΦ hB
  simp only [mul_sub] at key
  rw [integral_sub i1 i2, sub_eq_zero] at key
  refine e1.trans (key.trans (Eq.trans ?_ e2.symm))
  exact integral_congr_ae (hce.mono fun w hw => by simp only [hw])

theorem typed_group (a : Bool) {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin k → ℕ, Function.Injective t → ∀ e : Fin k → Bool,
      ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → ∀ i j, i ≠ j →
        |spin (e i) * spin (e j) * R.1 (a, t i) (a, t j) - q| < η) →
      |typedMean β G Q₀ γ z fun ω v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
          ((∏ i, spin (e i) * typedMag β z ω v (a, t i)) - c₁ a k q)|
        ≤ δ * typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) := by
  have hγ := hz.prob
  obtain ⟨η, hη, H⟩ := tmom_construction h hz.meas hlim (tmom_ae_same hs h hG hz hlim) a
    (hs.one a k k hk le_rfl q hq) (oneGroup_P0 k k q (c₁ a k q)) hδ
  refine ⟨η, hη, fun t ht e Φ hΦ ⟨B, hB⟩ h0 hcut => ?_⟩
  have h1 := H t ht e Φ hΦ ⟨B, hB⟩ h0 fun R hR i j hij => by
    have hM : (oneGroup k k q (c₁ a k q)).M i j = q := oneGroup_M (k := k) hij.ne
    rw [hM]
    exact hcut R hR i j hij.ne
  have hΦB (R : TArr × TArr) : |Φ R| ≤ B := (abs_of_nonneg (h0 R)).trans_le (hB R)
  have hprod (w : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq))) :
      tmomProd β z a (oneSet k k) t e w = ∏ i, spin (e i) * typedMag β z w.1 w.2 (a, t i) := by
    refine (prod_oneSet k fun i => spin (e i) * typedMag β z w.1 w.2 (a, t i)).trans ?_
    exact Finset.prod_congr rfl fun i _ => ite_eq_left i.2
  have hWm := (tmom_measurable_prod (Ω₀ := Ω₀) hz.meas β a (oneSet k k) t e).sub_const (c₁ a k q)
  have e1 := tmom_mean_test (β := β) (G := G) (Q₀ := Q₀) hz hΦ hΦB hWm.aestronglyMeasurable
    (K := 1 + |c₁ a k q|) (ae_of_all _ fun w => (abs_sub _ _).trans
      (add_le_add (tmomProd_abs_le β z a _ t e w) le_rfl))
  have e2 := tmom_mean_test (β := β) (G := G) (Q₀ := Q₀) hz hΦ hΦB (W := fun _ => 1) (K := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  simp only [hprod, mul_one] at e1 e2
  rw [e1, e2]
  simp only [← hprod]
  exact h1

end System

end KacSpinGlass.Limit
