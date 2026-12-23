-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedBasic
public import KacSpinGlass.Limit.TypedPartsFormula
public import KacSpinGlass.Limit.TypedPartsLaw

/-!
# Two temperatures: Gaussian integration by parts

`typed_ibp_of_sphere`: the formula for a pair of random laws on the unit ball, whose first
coordinates lie on the spheres of radius `√(Q a)`, reweighted with a common Gaussian field.
`typed_ibp`: the formula for the typed limit system.

Both sides are integrals with the density `typedW` over the environment, the field and the samples
of the labels of `I`. The field is integrated first, and `parts_field_ibp` is the formula for a
fixed environment and fixed samples. The quotients `D / Z` in it are the means over one further
sample of each type.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

section General

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {z : E → Γ → ℝ} {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)]
  {β Q : Bool → ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ}
  {I : Finset TLabel} {F : TArr × TArr → ℝ} {g : (I → ℝ) → ℝ} {C c B : ℝ}

/-! ## Exponential bounds -/

theorem sideBound_nonneg (hB : 0 ≤ B) (hC : 0 ≤ C) (l₀ : I) : 0 ≤ sideBound β l₀ B C :=
  mul_nonneg hB (mul_nonneg (mul_nonneg (covBound_nonneg l₀) hC) (by positivity))

theorem isEnvTest_field (h : IsFieldLaw 1 γ z) (hF : Measurable F) (hB : ∀ R, |F R| ≤ B)
    (hg : IsPartsTest g C c) (l₀ : I) : IsEnvTest β z (fun l : I => l.1.1)
      (ibpFieldSide (Ω₀ := Ω₀) β z F g l₀) (B * C) (1 + c) where
  meas := measurable_ibpFieldSide h.meas hF hg.diff l₀
  C_nonneg := mul_nonneg ((abs_nonneg _).trans (hB 0)) hg.C_nonneg
  c_nonneg := by linarith [hg.c_nonneg]
  bound q u _ := abs_ibpFieldSide_le hB hg l₀ (q, u)

theorem isEnvTest_mean (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hF : Measurable F) (hB : ∀ R, |F R| ≤ B) (hg : IsPartsTest g C c) (l₀ : I) :
    IsEnvTest β z (fun l : I => l.1.1) (ibpMeanSide G β z F g l₀) (sideBound β l₀ B C) c where
  meas := measurable_ibpMeanSide h.meas hF hg.diff l₀
  C_nonneg := sideBound_nonneg ((abs_nonneg _).trans (hB 0)) hg.C_nonneg l₀
  c_nonneg := hg.c_nonneg
  bound q _ hu := abs_ibpMeanSide_le hG hB hg l₀ q hu

/-- The right side as a function of the samples of the labels of `I` and of the further labels. -/
theorem isEnvTest_full (h : IsFieldLaw 1 γ z) (hF : Measurable F) (hB : ∀ R, |F R| ≤ B)
    (hg : IsPartsTest g C c) (l₀ : I) (N : Bool → ℕ) :
    IsEnvTest β z (fun l => (splitLabel I N l).1)
      (fun p : (Ω₀ × Γ) × (I ⊕ Bool → E × E) =>
        ibpFullSide β z F g l₀ p.1 (fun l => p.2 (.inl l)) fun b => p.2 (.inr b))
      (sideBound β l₀ B C) c where
  meas := by
    have h1 : Measurable fun p : (Ω₀ × Γ) × (I ⊕ Bool → E × E) =>
        (p.1, ((fun l : I => p.2 (.inl l)), fun b : Bool => p.2 (.inr b))) :=
      measurable_fst.prodMk ((Measurable.of_eval fun l =>
        (measurable_pi_apply _).comp measurable_snd).prodMk (Measurable.of_eval fun b =>
          (measurable_pi_apply _).comp measurable_snd))
    exact (measurable_ibpFullSide h.meas hF hg.diff l₀).comp h1
  C_nonneg := sideBound_nonneg ((abs_nonneg _).trans (hB 0)) hg.C_nonneg l₀
  c_nonneg := hg.c_nonneg
  bound q u hu := by
    refine (abs_ibpFullSide_le hB hg l₀ q (fun l => hu (.inl l)) fun b => hu (.inr b)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hg.c_nonneg))
        (sideBound_nonneg ((abs_nonneg _).trans (hB 0)) hg.C_nonneg l₀))
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-! ## The formula with the further samples integrated out -/

/-- The formula for a fixed environment and fixed samples. -/
theorem integral_weighted_ibp (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hg : IsPartsTest g C c) (l₀ : I) (ω : Ω₀) {v : ℕ → (E × E) × (E × E)}
    (hv : ∀ l, ‖(tsample v l).1‖ ≤ 1) :
    ∫ y, weighted G β z (fun l : I => (l : TLabel)) (ibpFieldSide β z F g l₀) ((ω, y), v) ∂γ
      = ∫ y, weighted G β z (fun l : I => (l : TLabel)) (ibpMeanSide G β z F g l₀) ((ω, y), v)
          ∂γ := by
  have key := parts_field_ibp (μ := fun l : I => firstLaw (G l.1.1) ω)
    (a := fun l : I => radial (β l.1.1)) (b := fun l : I => β l.1.1) (f := g)
    (v := fun l : I => (tsample v l).1) h (fun l => ae_firstLaw (hG l.1.1 ω))
    (fun l => isTiltWeight_radial _) hg (fun l => hv l) l₀
  simp only [weighted, ibpFieldSide, ibpMeanSide, typedW]
  simp only [mul_left_comm _ (labelFun I F _), integral_const_mul]
  exact congrArg _ key

theorem integral_fieldSide (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hF : Measurable F) (hB : ∀ R, |F R| ≤ B) (hg : IsPartsTest g C c) (l₀ : I) :
    ∫ q, ∫ v, ibpFieldSide β z F g l₀ (q, fun l => tsample v l) ∂tiltLaw β G z q ∂(Q₀.prod γ)
      = ∫ q, ∫ v, ibpMeanSide G β z F g l₀ (q, fun l => tsample v l) ∂tiltLaw β G z q
          ∂(Q₀.prod γ) := by
  have ht : Function.Injective fun l : I => (l : TLabel) := Subtype.val_injective
  refine (integral_tiltLaw_env h hG ht (isEnvTest_field h hF hB hg l₀)).trans
    (Eq.trans ?_ (integral_tiltLaw_env h hG ht (isEnvTest_mean h hG hF hB hg l₀)).symm)
  exact integral_congr_ae ((ae_base_first hG).mono fun p hp =>
    integral_weighted_ibp h hG hg l₀ p.1 hp)

/-- The further samples can be integrated out. -/
theorem integral_fullSide (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hF : Measurable F) (hB : ∀ R, |F R| ≤ B) (hg : IsPartsTest g C c) (l₀ : I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) :
    ∫ q, ∫ v, ibpFullSide β z F g l₀ q (fun l => tsample v l) (fun b => tsample v (b, N b))
        ∂tiltLaw β G z q ∂(Q₀.prod γ)
      = ∫ q, ∫ v, ibpMeanSide G β z F g l₀ (q, fun l => tsample v l) ∂tiltLaw β G z q
          ∂(Q₀.prod γ) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_goodEnv (β := β) h hG, ae_integrable_tiltLaw (G := G) (Q₀ := Q₀) h hG
    (splitLabel_injective hN) (isEnvTest_full h hF hB hg l₀ N)] with q hq hi
  have h1 := integral_typedLaw_split (fun b => typedTilt (G b) (β b) z q) hN
    (H := ibpFullSide β z F g l₀ q)
    ((measurable_ibpFullSide h.meas hF hg.diff l₀).comp measurable_prodMk_left) hi
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [ae_tiltLaw (β := β) (z := z) (p := fun _ (w : E × E) => ‖w.1‖ ≤ 1)
    fun b => hG b q.1] with v hv
  exact integral_ibpFullSide h.meas hG hq l₀ (hv l₀)

/-! ## The bracket of the statement -/

theorem sum_card_types (x : Bool → ℝ) :
    ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * x b = ∑ l : I, x l.1.1 := by
  rw [Finset.sum_coe_sort I fun l => x l.1, ← Finset.sum_fiberwise I (fun l => l.1) fun l => x l.1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun l hl => congrArg x (Finset.mem_filter.1 hl).2, Finset.sum_const,
    nsmul_eq_mul]

theorem fderiv_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (y s : ι → ℝ) :
    fderiv ℝ f y s = ∑ l, s l * fderiv ℝ f y (Pi.single l 1) := by
  conv_lhs => rw [← Finset.univ_sum_single s, _root_.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Pi.single l (s l) : ι → ℝ) = s l • Pi.single l 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

theorem diagQ_tgram {v : ℕ → (E × E) × (E × E)} {l₀ : TLabel}
    (hv : ‖(tsample v l₀).1‖ ^ 2 = Q l₀.1) (l : TLabel) :
    diagQ Q (tgram Prod.fst v) l₀ l = ⟪(tsample v l₀).1, (tsample v l).1⟫ := by
  by_cases hl : l₀ = l
  · rw [diagQ, ite_eq_left hl, ← hl, real_inner_self_eq_norm_sq, hv]
  · rw [diagQ, ite_eq_right hl, tgram, ite_eq_right hl]

theorem bracket_eq_fullSide (hI : OnBlock I F) {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) (q : Ω₀ × Γ) {v : ℕ → (E × E) × (E × E)}
    (hv : ‖(tsample v l₀).1‖ ^ 2 = Q l₀.1) :
    F (tgram Prod.fst v, tgram Prod.snd v) *
        ((∑ l : I, β l₀.1 * β l.1.1 * diagQ Q (tgram Prod.fst v) l₀ l *
            (fderiv ℝ g (fun l => β l.1.1 * z (tsample v l).1 q.2) (Pi.single l 1)
              + g (fun l => β l.1.1 * z (tsample v l).1 q.2) * typedMag β z q v l))
          - g (fun l => β l.1.1 * z (tsample v l).1 q.2) *
            ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) *
              (β l₀.1 * β b * tgram Prod.fst v l₀ (b, N b) * typedMag β z q v (b, N b)))
      = ibpFullSide β z F g ⟨l₀, hl₀⟩ q (fun l => tsample v l) fun b => tsample v (b, N b) := by
  have h1 : ∀ b, tgram Prod.fst v l₀ (b, N b)
      = ⟪(tsample v l₀).1, (tsample v (b, N b)).1⟫ := fun b => by
    rw [tgram, ite_eq_right fun h : l₀ = (b, N b) => hN b (h ▸ hl₀)]
  rw [labelFun_eq hI, ibpFullSide, partsTerm, fderiv_eq_sum, sum_card_types fun b =>
    β l₀.1 * β b * tgram Prod.fst v l₀ (b, N b) * typedMag β z q v (b, N b)]
  simp only [diagQ_tgram hv, h1, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
    typedMag, furtherTerm]
  rw [add_sub_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ (Finset.sum_congr rfl fun l _ => by ring) rfl)

/-! ## The formula -/

/-- **Gaussian integration by parts** for a pair of random laws whose first coordinates lie on
spheres, reweighted with a common field at two temperatures. -/
theorem typed_ibp_of_sphere (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hsph : ∀ a, ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, ‖w.1‖ ^ 2 = Q a) (h : IsFieldLaw 1 γ z)
    {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) (hF : Measurable F)
    (hB : ∃ B, ∀ R, |F R| ≤ B) (hI : OnBlock I F) (hg : IsPartsTest g C c) :
    typedMean β G Q₀ γ z (fun q v => F (tgram Prod.fst v, tgram Prod.snd v) *
        (β l₀.1 * z (tsample v l₀).1 q.2 *
          g fun l => β l.1.1 * z (tsample v l).1 q.2))
      = typedMean β G Q₀ γ z fun q v => F (tgram Prod.fst v, tgram Prod.snd v) *
        ((∑ l : I, β l₀.1 * β l.1.1 * diagQ Q (tgram Prod.fst v) l₀ l *
            (fderiv ℝ g (fun l => β l.1.1 * z (tsample v l).1 q.2) (Pi.single l 1)
              + g (fun l => β l.1.1 * z (tsample v l).1 q.2) * typedMag β z q v l))
          - g (fun l => β l.1.1 * z (tsample v l).1 q.2) *
            ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) *
              (β l₀.1 * β b * tgram Prod.fst v l₀ (b, N b) * typedMag β z q v (b, N b))) := by
  have := h.prob
  obtain ⟨B, hB⟩ := hB
  have e1 := integral_fieldSide (Q₀ := Q₀) (β := β) h hG hF hB hg ⟨l₀, hl₀⟩
  have e2 := integral_fullSide (Q₀ := Q₀) (β := β) h hG hF hB hg ⟨l₀, hl₀⟩ hN
  have hs : ∀ᵐ q ∂Q₀.prod γ, ∀ a, ∀ᵐ w ∂G a q.1, ‖w.1‖ ^ 2 = Q a :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 hsph)
  rw [typedMean_eq, typedMean_eq]
  refine Eq.trans ?_ ((e1.trans e2.symm).trans (integral_congr_ae ?_))
  · simp only [labelFun_eq hI]
    rfl
  · filter_upwards [hs] with q hq
    refine integral_congr_ae ?_
    filter_upwards [ae_tiltLaw (β := β) (z := z) (p := fun a (w : E × E) => ‖w.1‖ ^ 2 = Q a) hq]
      with v hv
    exact (bracket_eq_fullSide hI hl₀ hN q (hv l₀)).symm

end General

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

theorem typed_ibp (I : Finset TLabel) {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hB : ∃ B, ∀ R, |F R| ≤ B) (hI : OnBlock I F) {g : (I → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgb : ∃ C c : ℝ, ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) :
    typedMean β G Q₀ γ z (fun q v => F (tgram Prod.fst v, tgram Prod.snd v) *
        (β l₀.1 * z (tsample v l₀).1 q.2 *
          g fun l => β l.1.1 * z (tsample v l).1 q.2))
      = typedMean β G Q₀ γ z fun q v => F (tgram Prod.fst v, tgram Prod.snd v) *
        ((∑ l : I, β l₀.1 * β l.1.1 * diagQ Q (tgram Prod.fst v) l₀ l *
            (fderiv ℝ g (fun l => β l.1.1 * z (tsample v l).1 q.2) (Pi.single l 1)
              + g (fun l => β l.1.1 * z (tsample v l).1 q.2) * typedMag β z q v l))
          - g (fun l => β l.1.1 * z (tsample v l).1 q.2) *
            ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) *
              (β l₀.1 * β b * tgram Prod.fst v l₀ (b, N b) * typedMag β z q v (b, N b))) := by
  obtain ⟨C', c', hb⟩ := hgb
  exact typed_ibp_of_sphere (fun a ω => (hG a ω).mono fun _ hw => hw.1)
    (fun a => (typed_sphere hs h hG hz hlim a).1) hz.law hl₀ hN hF hB hI
    (isPartsTest_of_bound hg hb)

end System

end KacSpinGlass.Limit
