-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedSystemSigned

/-!
# The signed limit system: means, the law of the arrays, positivity, exponential moments

* `tsgn_integral`: an integral is the mean over the signs of `typedMean`; `tsgn_integral_congr`,
  `tsgn_integral_abs_le`: comparisons that hold for every choice of signs.
* `tsgn_map_arrays`, `tsgn_integral_arrays`: the arrays have the law of the arrays without signs.
* `tsgn_ker`: they are positive semidefinite; `tsgn_abs_le`: their entries are at most `1`.
* `tsgn_exp`: exponential moments of the fields.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Positive semidefinite arrays -/

section Kernels

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isTKer_signArr (e : TLabel → Bool) {R : TArr} (hR : IsTKer R) :
    IsTKer (signArr e R) := by
  intro I c
  refine (hR I fun l => c l * spin (e l)).trans_eq ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  unfold signArr
  ring

/-- The Gram array of vectors of the unit ball, with the diagonal raised to `1`. -/
theorem isTKer_tgram {f : V → E} {v : ℕ → V × V} (hv : ∀ l, ‖f (tsample v l)‖ ≤ 1) :
    IsTKer (tgram f v) := by
  intro I c
  have h1 (l l' : TLabel) : c l * c l' * tgram f v l l' =
      ⟪c l • f (tsample v l), c l' • f (tsample v l')⟫ +
        if l = l' then c l ^ 2 * (1 - ‖f (tsample v l)‖ ^ 2) else 0 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    unfold tgram
    split_ifs with h
    · subst h
      rw [real_inner_self_eq_norm_sq]
      ring
    · ring
  simp_rw [h1, Finset.sum_add_distrib, ← inner_sum, ← sum_inner]
  refine add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun l' _ => ?_)
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hv l)))
  · exact le_rfl

theorem tgram_abs_le {f : V → E} {v : ℕ → V × V} (hv : ∀ l, ‖f (tsample v l)‖ ≤ 1)
    (l l' : TLabel) : |tgram f v l l'| ≤ 1 := by
  unfold tgram
  split_ifs
  · simp
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hv l) (hv l') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end Kernels

section Means

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]

/-! ## Means -/

/-- **An integral is the mean over the signs of `typedMean`.** -/
theorem tsgn_integral {f : TSys Ω₀ Γ E → ℝ} (hf : Integrable f (tsgnLaw G β z hz Q₀ γ)) :
    ∫ s, f s ∂tsgnLaw G β z hz Q₀ γ =
      ∫ e, typedMean β G Q₀ γ z (fun q v => f (e, (q, v))) ∂tcoinLaw := by
  unfold tsgnLaw at hf ⊢
  rw [integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with e he
  exact (typedMean_eq_integral G β z hz Q₀ γ (f := fun q v => f (e, (q, v))) he).symm

theorem tsgn_integrable_mean {f : TSys Ω₀ Γ E → ℝ}
    (hf : Integrable f (tsgnLaw G β z hz Q₀ γ)) :
    Integrable (fun e => typedMean β G Q₀ γ z fun q v => f (e, (q, v))) tcoinLaw := by
  unfold tsgnLaw at hf
  refine hf.integral_prod_left.congr ?_
  filter_upwards [hf.prod_right_ae] with e he
  exact (typedMean_eq_integral G β z hz Q₀ γ (f := fun q v => f (e, (q, v))) he).symm

theorem tsgn_integral_congr {f g : TSys Ω₀ Γ E → ℝ} (hf : Integrable f (tsgnLaw G β z hz Q₀ γ))
    (hg : Integrable g (tsgnLaw G β z hz Q₀ γ))
    (h : ∀ e, typedMean β G Q₀ γ z (fun q v => f (e, (q, v))) =
      typedMean β G Q₀ γ z fun q v => g (e, (q, v))) :
    ∫ s, f s ∂tsgnLaw G β z hz Q₀ γ = ∫ s, g s ∂tsgnLaw G β z hz Q₀ γ := by
  rw [tsgn_integral hz hf, tsgn_integral hz hg]
  simp_rw [h]

theorem tsgn_integral_abs_le {f g : TSys Ω₀ Γ E → ℝ} {δ : ℝ}
    (hf : Integrable f (tsgnLaw G β z hz Q₀ γ)) (hg : Integrable g (tsgnLaw G β z hz Q₀ γ))
    (h : ∀ e, |typedMean β G Q₀ γ z (fun q v => f (e, (q, v)))| ≤
      δ * typedMean β G Q₀ γ z fun q v => g (e, (q, v))) :
    |∫ s, f s ∂tsgnLaw G β z hz Q₀ γ| ≤ δ * ∫ s, g s ∂tsgnLaw G β z hz Q₀ γ := by
  rw [tsgn_integral hz hf, tsgn_integral hz hg, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (tsgn_integrable_mean hz hf).abs
    ((tsgn_integrable_mean hz hg).const_mul δ) h)

/-! ## Bounds and positivity -/

theorem tsgn_ae {p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) → Prop}
    (h : ∀ᵐ q ∂tsysLaw G β z hz Q₀ γ, p q) : ∀ᵐ s ∂tsgnLaw G β z hz Q₀ γ, p s.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

theorem tsgn_ker (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) :
    ∀ᵐ s ∂tsgnLaw G β z hz Q₀ γ, IsTKer (tsgnXU s).1 ∧ IsTKer (tsgnXU s).2 := by
  filter_upwards [tsgn_ae hz (tsysLaw_ball hz hG)] with s hs
  exact ⟨isTKer_signArr _ (isTKer_tgram fun l => (hs l).1),
    isTKer_signArr _ (isTKer_tgram fun l => (hs l).2)⟩

theorem tsgn_abs_le (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) :
    ∀ᵐ s ∂tsgnLaw G β z hz Q₀ γ, ∀ l l', |(tsgnXU s).1 l l'| ≤ 1 ∧ |(tsgnXU s).2 l l'| ≤ 1 := by
  filter_upwards [tsgn_ae hz (tsysLaw_ball hz hG)] with s hs l l'
  simp only [tsgnXU, signPair, abs_signArr]
  exact ⟨tgram_abs_le (fun l => (hs l).1) l l', tgram_abs_le (fun l => (hs l).2) l l'⟩

/-! ## The law of the arrays -/

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}

/-- **The arrays with signs have the law of the arrays without signs.** -/
theorem tsgn_map_arrays (hlim : IsTypedLimit β J D x G Q₀ γ z) :
    (tsgnLaw G β z hz Q₀ γ).map tsgnXU = (tsysLaw G β z hz Q₀ γ).map fun p => tgrams p.2 := by
  ext A hA
  rw [Measure.map_apply measurable_tsgnXU hA, tsgnLaw,
    Measure.prod_apply (measurable_tsgnXU hA)]
  have h1 (e : TLabel → Bool) : tsysLaw G β z hz Q₀ γ (Prod.mk e ⁻¹' (tsgnXU ⁻¹' A)) =
      (tsysLaw G β z hz Q₀ γ).map (fun p => tgrams p.2) A := by
    conv_rhs => rw [← tsysLaw_flip hz hlim e]
    rw [Measure.map_map (measurable_signPair e) measurable_tgrams_snd,
      Measure.map_apply ((measurable_signPair e).comp measurable_tgrams_snd) hA]
    rfl
  simp_rw [h1]
  simp

/-- The mean of a function of the arrays, with and without signs. -/
theorem tsgn_integral_arrays (hlim : IsTypedLimit β J D x G Q₀ γ z) {Φ : TArr × TArr → ℝ}
    (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B) :
    ∫ s, Φ (tsgnXU s) ∂tsgnLaw G β z hz Q₀ γ =
      typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) := by
  rw [typedMean_tgrams hz hΦ hB, ← tsgn_map_arrays hz hlim,
    integral_map measurable_tsgnXU.aemeasurable hΦ.aestronglyMeasurable]

include hz in
/-- For every choice of signs the mean of a function of the arrays is the same. -/
theorem typedMean_signPair (hlim : IsTypedLimit β J D x G Q₀ γ z) {Φ : TArr × TArr → ℝ}
    (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B) (e : TLabel → Bool) :
    typedMean β G Q₀ γ z (fun _ v => Φ (signPair e (tgram Prod.fst v, tgram Prod.snd v))) =
      typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) := by
  obtain ⟨B, hB⟩ := hB
  rw [typedMean_tgrams hz hΦ ⟨B, hB⟩, typedMean_tgrams (Φ := fun R => Φ (signPair e R)) hz
    (hΦ.comp (measurable_signPair e)) ⟨B, fun R => hB _⟩]
  conv_rhs => rw [← tsysLaw_flip hz hlim e]
  rw [integral_map (measurable_signPair e).aemeasurable hΦ.aestronglyMeasurable]

end Means

/-! ## Exponential moments -/

section Exp

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ}

/-- **Exponential moments** of the fields with signs. -/
theorem tsgn_exp (hz : IsGaussField 1 γ z)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) (c : ℝ) (I : Finset TLabel) :
    Integrable (fun s => Real.exp (c * ∑ l ∈ I, |tsgnY β z s l|))
      (tsgnLaw G β z hz.meas Q₀ γ) := by
  have := hz.prob
  simp_rw [abs_tsgnY]
  exact (tsys_exp_sum (G := G) (β := β) (Q₀ := Q₀) hz
    (fun a ω => (hG a ω).mono fun w hw => hw.1) I c).comp_snd tcoinLaw

end Exp

end KacSpinGlass.Limit
