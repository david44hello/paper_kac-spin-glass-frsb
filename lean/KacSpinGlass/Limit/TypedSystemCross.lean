-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeFacts
public import KacSpinGlass.Limit.TypedBasic
public import KacSpinGlass.Limit.TypedSystemArrays

/-!
# The signed limit system: equal types, and the convergence of the cross overlap

* `tsgn_same`: for labels of the same type the two arrays agree.
* `tsgn_exchArr`, `tsgn_cascade`: the array of the labels of one type is exchangeable and has the
  cascade law.
* `typedMoment_cross`: a moment of one replica of each type is `kacCrossMoment`.
* `tsgn_cross_tendsto`: the mean square of the cross overlap converges to that of the limit system.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! ## One replica of each type -/

section Finite

/-- One replica of each type, as a pair. -/
def crossEquiv (S : Type) : (Bool × Fin 1 → S) ≃ S × S where
  toFun σ := (σ (false, 0), σ (true, 0))
  invFun p l := if l.1 then p.2 else p.1
  left_inv σ := by
    funext l
    obtain ⟨a, i⟩ := l
    rw [Subsingleton.elim i 0]
    cases a <;> rfl
  right_inv p := rfl

theorem typedAvg_cross {S : Type} [Fintype S] [DecidableEq S]
    (H : Bool × Fin 1 → (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) :
    typedAvg H (fun σ => f (σ (false, 0)) (σ (true, 0))) =
      (∑ σ, ∑ τ, Real.exp (H (false, 0) σ) * Real.exp (H (true, 0) τ) * f σ τ) /
        ((∑ σ, Real.exp (H (false, 0) σ)) * ∑ τ, Real.exp (H (true, 0) τ)) := by
  have hp (w : Bool × Fin 1 → ℝ) : ∏ l, w l = w (false, 0) * w (true, 0) := by
    rw [Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_one, Fin.prod_univ_one, mul_comm]
  unfold typedAvg
  simp_rw [hp]
  congr 1
  rw [← Fintype.sum_prod_type' fun σ τ =>
    Real.exp (H (false, 0) σ) * Real.exp (H (true, 0) τ) * f σ τ]
  exact (crossEquiv (S → Bool)).sum_comp fun p =>
    Real.exp (H (false, 0) p.1) * Real.exp (H (true, 0) p.2) * f p.1 p.2

theorem typedMoment_cross {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : Bool → ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    typedMoment (fun y y' => J (y - y')) (fun l : Bool × Fin 1 => β l.1)
        (fun σ => f (σ (false, 0)) (σ (true, 0))) =
      kacCrossMoment J (β false) (β true) f := by
  unfold typedMoment kacCrossMoment
  simp_rw [typedAvg_cross]
  rfl

end Finite

/-! ## The limit system -/

theorem measurable_sameType_fst (a : Bool) :
    Measurable fun R : TArr × TArr => sameType a R.1 := by
  unfold sameType
  fun_prop

theorem measurable_tsgn_sameType {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (a : Bool) :
    Measurable fun s : TSys Ω₀ Γ E => sameType a (tsgnXU s).1 :=
  (measurable_sameType_fst a).comp measurable_tsgnXU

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

include h hG hz hlim

/-- **The mean square of the cross overlap** converges to that of the limit system. -/
theorem tsgn_cross_tendsto :
    Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ =>
        jOverlap (J k) σ τ (x k) ^ 2) atTop
      (𝓝 (∫ s, (tsgnXU s).1 (false, 0) (true, 0) ^ 2 ∂tsgnLaw G β z hz.meas Q₀ γ)) := by
  have := hz.prob
  have hR : Measurable fun R : TArr × TArr => R.1 (false, 0) (true, 0) ^ 2 := by fun_prop
  have hi : Integrable (fun s : TSys Ω₀ Γ HilbertSeq => (tsgnXU s).1 (false, 0) (true, 0) ^ 2)
      (tsgnLaw G β z hz.meas Q₀ γ) := by
    refine Integrable.of_bound (hR.comp measurable_tsgnXU).aestronglyMeasurable 1 ?_
    filter_upwards [tsgn_abs_le hz.meas hG] with s hs
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hs _ _).1
  have h1 (e : TLabel → Bool) (q : Ω₀ × Γ)
      (v : ℕ → (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq)) :
      (tsgnXU (e, (q, v))).1 (false, 0) (true, 0) ^ 2 =
        tgram Prod.fst v (false, 0) (true, 0) ^ 2 := by
    rw [← sq_abs, ← sq_abs (tgram Prod.fst v (false, 0) (true, 0))]
    exact congrArg (· ^ 2) (abs_signArr e _ _ _)
  rw [tsgn_integral hz.meas hi]
  simp_rw [h1]
  rw [integral_const, probReal_univ, one_smul]
  have h2 := hlim 1 ∅ (fun R => R.1 (false, 0) (true, 0) ^ 2) (by fun_prop)
  simp only [Finset.prod_empty, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [LocalInputs.nonempty (h.inputs false)] with k hk
  have hc : ((D k).card : ℝ) ≠ 0 := by exact_mod_cast hk.card_pos.ne'
  unfold typedWindow
  simp only [Finset.prod_empty, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact typedMoment_cross (J k) β fun σ τ => jOverlap (J k) σ τ (x k) ^ 2

include hs

/-- **For equal types the two arrays agree.** -/
theorem tsgn_same : ∀ᵐ s ∂tsgnLaw G β z hz.meas Q₀ γ, ∀ (a : Bool) (i j : ℕ),
    (tsgnXU s).2 (a, i) (a, j) = (tsgnXU s).1 (a, i) (a, j) := by
  have := hz.prob
  have h1 : ∀ᵐ p ∂tsysLaw G β z hz.meas Q₀ γ, ∀ (a : Bool) (i j : ℕ),
      tgram Prod.fst p.2 (a, i) (a, j) = tgram Prod.snd p.2 (a, i) (a, j) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hm : Measurable fun R : TArr × TArr => |R.1 (a, i) (a, j) - R.2 (a, i) (a, j)| := by
      fun_prop
    have hi : Integrable (fun p : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) ×
        (HilbertSeq × HilbertSeq)) => |tgram Prod.fst p.2 (a, i) (a, j) -
          tgram Prod.snd p.2 (a, i) (a, j)|) (tsysLaw G β z hz.meas Q₀ γ) := by
      refine Integrable.of_bound (hm.comp measurable_tgrams_snd).aestronglyMeasurable (1 + 1) ?_
      filter_upwards [tsysLaw_ball hz.meas hG] with p hp
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (tgram_abs_le (fun l => (hp l).1) _ _)
        (tgram_abs_le (fun l => (hp l).2) _ _))
    have h2 := (typed_same hs h hG hz hlim a).2.2.2 i j
    rw [typedMean_eq_integral G β z hz.meas Q₀ γ (f := fun _ v =>
      |tgram Prod.fst v (a, i) (a, j) - tgram Prod.snd v (a, i) (a, j)|) hi,
      integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _) hi] at h2
    filter_upwards [h2] with p hp
    exact sub_eq_zero.1 (abs_eq_zero.1 hp)
  filter_upwards [tsgn_ae hz.meas h1] with s hs a i j
  simp only [tsgnXU, signPair, signArr, tgrams]
  rw [hs a i j]

/-- The array of the labels of one type has the law of the cascade array. -/
theorem tsgn_map_sameType (a : Bool) :
    (tsgnLaw G β z hz.meas Q₀ γ).map (fun s => sameType a (tsgnXU s).1) =
      cascadeLaw 1 (μ a) := by
  have := hz.prob
  have := (hs.scal a).prob
  have hP : IsProbabilityMeasure (cascadeLaw 1 (μ a)) := by unfold cascadeLaw; infer_instance
  refine arr_ext fun n T hT ⟨B, hB⟩ => ?_
  have hT' : Measurable fun R : Arr => T (block n R) := (hT.comp (continuous_block n)).measurable
  rw [integral_map (measurable_tsgn_sameType a).aemeasurable hT'.aestronglyMeasurable]
  exact (tsgn_integral_arrays hz.meas hlim (Φ := fun R => T (block n (sameType a R.1)))
    (hT'.comp (measurable_sameType_fst a)) ⟨B, fun R => hB _⟩).trans
      ((typed_same hs h hG hz hlim a).1 n T hT)

theorem tsgn_exchArr (a : Bool) :
    IsExchArray 1 (tsgnLaw G β z hz.meas Q₀ γ) fun s => sameType a (tsgnXU s).1 :=
  (typed_same hs h hG hz hlim a).2.1.transfer (measurable_tsgn_sameType a)
    (tsgn_map_sameType hs h hG hz hlim a).symm (fun s _ _ => (tsgnXU_symm s _ _).1)
    fun s _ => (tsgnXU_diag s _).1

theorem tsgn_cascade (a : Bool) :
    HasCascadeLaw (tsgnLaw G β z hz.meas Q₀ γ) (fun s => sameType a (tsgnXU s).1) (μ a) := by
  have h1 := typed_same hs h hG hz hlim a
  exact h1.2.2.1.transfer h1.2.1.meas (tsgn_exchArr hs h hG hz hlim a).meas
    (tsgn_map_sameType hs h hG hz hlim a).symm

end System

end KacSpinGlass.Limit
