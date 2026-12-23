-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitIdent

/-!
# The site identity of the cavity limit

`cavityLimit_site`: `∫ Φ(R) tanh Y(v_i) tanh Y(v_j) = ∫ Φ(R) ⟪v_i, v_j⟫` for `i ≠ j` and all bounded
measurable functions `Φ` of the overlap array `R`. For the finite systems the average of the product
of two spins over the window is the overlap.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The site identity -/

section Site

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_tanh_env (hY : Measurable fun p : E × Γ => Y p.1 p.2) (i : ℕ) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => Real.tanh (Y (p.2 i) p.1.2) :=
  continuous_tanh_real.measurable.comp (hY.comp
    (show Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => (p.2 i, p.1.2) by fun_prop))

omit [IsProbabilityMeasure Q] in
/-- The site identity for continuous functions of a finite block. -/
theorem site_block (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {i j : Fin n} (hij : i ≠ j) :
    ∫ p, T (block n (gram p.2)) *
        (Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2))
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY =
      ∫ p, T (block n (gram p.2)) * gram p.2 i j
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  have h1 := hlim n {i, j} T hT
  simp_rw [Finset.prod_pair hij] at h1
  have h2 := cavityLimit_law h hψ hlim (T := fun M => T M * M i j) (by fun_prop)
  refine tendsto_nhds_unique h1 (h2.congr fun l => ?_)
  rw [windowMoment_eq]
  simp_rw [spinAvg_pair _ hij]

/-- An equality of means for all functions of finite blocks extends to all bounded measurable
functions of the array. -/
theorem integral_eq_zero_of_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → Arr} {W : Ω → ℝ} {C : ℝ} (hX : Measurable X)
    (hW : AEStronglyMeasurable W P) (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : (Fin n → Fin n → ℝ) → ℝ, Continuous T →
      ∫ ω, T (block n (X ω)) * W ω ∂P = 0)
    {Φ : Arr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) :
    ∫ ω, Φ (X ω) * W ω ∂P = 0 := by
  have key : ∀ Ψ : Arr → ℝ, Measurable Ψ → (∀ R, 0 ≤ Ψ R) → (∀ R, Ψ R ≤ 2 * B) →
      ∫ ω, Ψ (X ω) * W ω ∂P = 0 := by
    intro Ψ hΨ h0 h1
    refine le_antisymm (integral_nonpos_of_blocks hX hW hC
      (fun n hn T hT _ _ => (h n hn T hT).le) hΨ h0 h1) ?_
    have h2 := integral_nonpos_of_blocks (W := fun ω => -W ω) (C := C) hX hW.neg
      (hC.mono fun ω hω => by rwa [abs_neg]) (N := N) (fun n hn T hT _ _ => by
        simp_rw [mul_neg]
        rw [integral_neg, h n hn T hT, neg_zero]) hΨ h0 h1
    simp_rw [mul_neg] at h2
    rw [integral_neg] at h2
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 := key (fun R => Φ R + B) (hΦ.add_const B)
    (fun R => by linarith [(abs_le.mp (hB R)).1]) (fun R => by linarith [(abs_le.mp (hB R)).2])
  have h2 := key (fun _ => B) measurable_const (fun _ => hB0) (fun _ => by linarith)
  have hi1 := climit_integrable_test hX hW hC hΦ hB
  have hi2 := climit_integrable_test hX hW hC (Φ := fun _ => B) measurable_const (fun _ => le_rfl)
  simp_rw [add_mul] at h1
  rw [integral_add hi1 hi2, h2, add_zero] at h1
  exact h1

variable [SecondCountableTopology E]

/-- **The site identity.** -/
theorem cavityLimit_site [IsProbabilityMeasure γ] (h : LocalInputs β q2 Cons J D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsCavityLimit J D β ψ G Q γ hY) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    {Φ : Arr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) {i j : ℕ} (hij : i ≠ j) :
    ∫ p, Φ (gram p.2) * (Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2))
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY =
      ∫ p, Φ (gram p.2) * ⟪p.2 i, p.2 j⟫ ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  set P := cavityLaw G Q γ (isTiltWeight_radial (E := E) β) hY
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hW1 : AEStronglyMeasurable (fun p : (Ω₀ × Γ) × (ℕ → E) =>
      Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2)) P :=
    ((measurable_tanh_env hY i).mul (measurable_tanh_env hY j)).aestronglyMeasurable
  have hW2 : AEStronglyMeasurable (fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 i j) P :=
    ((show Measurable fun R : Arr => R i j by fun_prop).comp hg).aestronglyMeasurable
  have hC1 : ∀ᵐ p ∂P, |Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2)| ≤ 1 :=
    ae_of_all _ fun p => by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
  have hC2 : ∀ᵐ p ∂P, |gram p.2 i j| ≤ 1 :=
    (cavityLaw_ball (isTiltWeight_radial β) hY hG).mono fun p hp => gram_abs_le hp i j
  have hC : ∀ᵐ p ∂P, |Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2) -
      gram p.2 i j| ≤ 1 + 1 := by
    filter_upwards [hC1, hC2] with p h1 h2 using (abs_sub _ _).trans (add_le_add h1 h2)
  have key := integral_eq_zero_of_blocks (P := P) hg (hW1.sub hW2) hC (N := max i j + 1)
    (fun n hn T hT => ?_) hΦ hB
  · simp only [Pi.sub_apply, mul_sub] at key
    rw [integral_sub (climit_integrable_test hg hW1 hC1 hΦ hB)
        (climit_integrable_test hg hW2 hC2 hΦ hB),
      sub_eq_zero] at key
    simpa [gram, hij] using key
  · have hi : i < n := (le_max_left i j).trans_lt hn
    have hj : j < n := (le_max_right i j).trans_lt hn
    have h1 := site_block h hψ hlim (hT.comp continuous_clampM) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (fun h => hij (congrArg Fin.val h))
    obtain ⟨B', -, hB'⟩ := exists_clamp_bound hT
    have hT' : Measurable fun R => T (clampM (block n R)) :=
      (hT.comp (continuous_clampM.comp (continuous_block n))).measurable
    have h2 : ∫ p, T (block n (gram p.2)) * ((fun p : (Ω₀ × Γ) × (ℕ → E) =>
        Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2)) p -
          (fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 i j) p) ∂P =
        ∫ p, T (clampM (block n (gram p.2))) * (Real.tanh (Y (p.2 i) p.1.2) *
          Real.tanh (Y (p.2 j) p.1.2)) - T (clampM (block n (gram p.2))) * gram p.2 i j ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [cavityLaw_ball (isTiltWeight_radial β) hY hG] with p hp
      have h3 : clampM (block n (gram p.2)) = block n (gram p.2) :=
        clampM_eq fun i j => gram_abs_le hp i j
      rw [h3, mul_sub]
    refine h2.trans ?_
    rw [integral_sub (climit_integrable_test hg hW1 hC1 hT' fun R => hB' _)
      (climit_integrable_test hg hW2 hC2 hT' fun R => hB' _), sub_eq_zero]
    exact h1

end Site

end KacSpinGlass.Limit
