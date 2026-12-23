-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondLimitCavity
public import KacSpinGlass.Limit.CavityLimitSpin

/-!
# First consequences of the cavity limit of systems with a general matrix of bonds

For a cavity limit (`IsBondCavityLimit`) of systems with the finite-volume inputs:

* `bondLim_law`: the overlap arrays of the systems converge in law to the overlap array of the
  vectors.
* `bondLim_flip`: the law of the overlap array does not change when some vectors are replaced by
  their negatives.
* `bondLim_site`: `∫ Φ(R) tanh Y(v_i) tanh Y(v_j) = ∫ Φ(R) ⟪v_i, v_j⟫` for `i ≠ j` and all bounded
  measurable functions `Φ` of the overlap array `R`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Rewriting the finite systems -/

section Finite

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ}

/-- The average over the sites goes inside the moment. -/
theorem bondWindow_eq {n : ℕ} (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    bondWindow W D β n A T k =
      bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ) * spinAvg (D k) A σ := by
  unfold bondWindow
  rw [← bondLim_moment_sum, ← bondLim_moment_const_mul]
  congr 1
  funext σ
  rw [← Finset.mul_sum, spinAvg]
  ring

theorem bondWindow_empty {k : ℕ} (hD : (D k).Nonempty) {n : ℕ} (T : (Fin n → Fin n → ℝ) → ℝ) :
    bondWindow W D β n ∅ T k =
      bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ) := by
  rw [bondWindow_eq]
  simp_rw [spinAvg_empty hD, mul_one]

end Finite

/-! ## Flipping replicas -/

section Flip

theorem bondLim_ham_even {Λ : Type} [Fintype Λ] (W : Λ → Λ → ℝ) (β : ℝ) (g : Λ × Λ → ℝ)
    (σ : Λ → Bool) :
    gaussHam (bondCoeff W β) g (fun x => !σ x) = gaussHam (bondCoeff W β) g σ := by
  unfold gaussHam bondCoeff
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [spin_not]
  ring

/-- The Hamiltonian is even, so reversing some replicas does not change the moments. -/
theorem bondLim_moment_flipRep {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Bool) (f : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f (flipRep s σ)) = bondMoment W β ι f := by
  unfold bondMoment
  simp_rw [gibbsAvg_flipRep (bondLim_ham_even W β _) s f]

end Flip

/-! ## Consequences for the limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

omit [IsProbabilityMeasure Q] in
/-- **The overlap arrays converge in law** to the overlap array of the vectors. -/
theorem bondLim_law (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    Tendsto (fun l => bondMoment (W (ψ l)) β (Fin n)
        fun σ => T (overlapMatrix (D (ψ l)) σ)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY)) := by
  have h1 := hlim n ∅ T hT
  simp only [Finset.prod_empty, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hψ.eventually (bondLim_nonempty h)] with l hl using bondWindow_empty hl T

variable [SecondCountableTopology E]

/-- **Symmetry**: replacing the vectors `v i` with `s i = false` by `-v i` does not change the law
of the overlap array. (`spin true = 1`, `spin false = -1`.) -/
theorem bondLim_flip [IsProbabilityMeasure γ] (h : BondInputs β Cons W D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsBondCavityLimit W D β ψ G Q γ hY) (s : ℕ → Bool) :
    (cavityLaw G Q γ (isTiltWeight_radial β) hY).map
        (fun p i j => spin (s i) * spin (s j) * gram p.2 i j) =
      (cavityLaw G Q γ (isTiltWeight_radial β) hY).map fun p => gram p.2 := by
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hc : Continuous fun (R : Arr) i j => spin (s i) * spin (s j) * R i j := by fun_prop
  have hs : Measurable fun (p : (Ω₀ × Γ) × (ℕ → E)) i j =>
      spin (s i) * spin (s j) * gram p.2 i j := hc.measurable.comp hg
  refine arr_ext fun n T hT _ => ?_
  have hTb : AEStronglyMeasurable (fun R => T (block n R))
      ((cavityLaw G Q γ (isTiltWeight_radial β) hY).map
        fun p i j => spin (s i) * spin (s j) * gram p.2 i j) :=
    (hT.comp (continuous_block n)).measurable.aestronglyMeasurable
  have hTb' : AEStronglyMeasurable (fun R => T (block n R))
      ((cavityLaw G Q γ (isTiltWeight_radial β) hY).map fun p => gram p.2) :=
    (hT.comp (continuous_block n)).measurable.aestronglyMeasurable
  rw [integral_map hs.aemeasurable hTb, integral_map hg.aemeasurable hTb']
  let s' : Fin n → Bool := fun a => s a
  have h1 := bondLim_law h hψ hlim
    (T := fun M => T fun a b => spin (s' a) * spin (s' b) * M a b) (hT.comp (by fun_prop))
  refine tendsto_nhds_unique h1 ((bondLim_law h hψ hlim hT).congr fun l => ?_)
  rw [← bondLim_moment_flipRep _ _ s' fun σ => T (overlapMatrix (D (ψ l)) σ)]
  congr 1
  funext σ
  congr 1
  funext a b
  exact overlapMatrix_flipRep _ s' σ a b

end Limit

/-! ## The site identity -/

section Site

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

omit [IsProbabilityMeasure Q] in
/-- The site identity for continuous functions of a finite block. -/
theorem bondLim_site_block (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {i j : Fin n} (hij : i ≠ j) :
    ∫ p, T (block n (gram p.2)) *
        (Real.tanh (Y (p.2 i) p.1.2) * Real.tanh (Y (p.2 j) p.1.2))
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY =
      ∫ p, T (block n (gram p.2)) * gram p.2 i j
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  have h1 := hlim n {i, j} T hT
  simp_rw [Finset.prod_pair hij] at h1
  have h2 := bondLim_law h hψ hlim (T := fun M => T M * M i j) (by fun_prop)
  refine tendsto_nhds_unique h1 (h2.congr fun l => ?_)
  rw [bondWindow_eq]
  simp_rw [spinAvg_pair _ hij]

variable [SecondCountableTopology E]

/-- **The site identity.** -/
theorem bondLim_site [IsProbabilityMeasure γ] (h : BondInputs β Cons W D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsBondCavityLimit W D β ψ G Q γ hY) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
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
    have h1 := bondLim_site_block h hψ hlim (hT.comp continuous_clampM) (i := ⟨i, hi⟩)
      (j := ⟨j, hj⟩) (fun h => hij (congrArg Fin.val h))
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
