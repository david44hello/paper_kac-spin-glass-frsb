-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimit

/-!
# First consequences of the cavity limit

For a cavity limit (`IsCavityLimit`) of systems with the finite-volume inputs:

* `cavityLimit_law`: the overlap arrays of the systems converge in law to the overlap array of the
  vectors.
* `cavityLimit_energy`: `∫ ⟪v 0, v 1⟫² = q2`.
* `cavityLimit_flip`: the law of the overlap array does not change when some vectors are replaced
  by their negatives.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Rewriting the finite systems -/

section Finite

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ}

/-- The window average of a monomial of the spins at one site. -/
noncomputable def spinAvg {S : Type} (D : Finset S) {n : ℕ} (A : Finset (Fin n))
    (σ : Fin n → S → Bool) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ U ∈ D, ∏ a ∈ A, spin (σ a U)

/-- The average over the sites goes inside the moment. -/
theorem windowMoment_eq {n : ℕ} (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    windowMoment J D β n A T k =
      kacMoment (J k) β (Fin n) fun σ => T (overlapMatrix (D k) σ) * spinAvg (D k) A σ := by
  unfold windowMoment
  rw [← ident_kacMoment_sum, ← ident_kacMoment_const_mul]
  congr 1
  funext σ
  rw [← Finset.mul_sum, spinAvg]
  ring

theorem spinAvg_empty {S : Type} {D : Finset S} (hD : D.Nonempty) {n : ℕ}
    (σ : Fin n → S → Bool) : spinAvg D ∅ σ = 1 := by
  have h : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  simp [spinAvg, h]

theorem windowMoment_empty {k : ℕ} (hD : (D k).Nonempty) {n : ℕ} (T : (Fin n → Fin n → ℝ) → ℝ) :
    windowMoment J D β n ∅ T k =
      kacMoment (J k) β (Fin n) fun σ => T (overlapMatrix (D k) σ) := by
  rw [windowMoment_eq]
  simp_rw [spinAvg_empty hD, mul_one]

theorem spinAvg_pair {S : Type} (D : Finset S) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (σ : Fin n → S → Bool) : spinAvg D {i, j} σ = overlapMatrix D σ i j := by
  unfold spinAvg overlapMatrix overlap
  simp_rw [Finset.prod_pair hij]

end Finite

/-! ## Flipping replicas -/

section Flip

variable {S : Type}

/-- The configurations with the spins of the replicas `a` with `s a = false` reversed. -/
def flipRep {ι : Type} (s : ι → Bool) (σ : ι → S → Bool) : ι → S → Bool :=
  fun a x => if s a then σ a x else !σ a x

theorem flipRep_flipRep {ι : Type} (s : ι → Bool) (σ : ι → S → Bool) :
    flipRep s (flipRep s σ) = σ := by
  funext a x
  unfold flipRep
  split_ifs <;> simp

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

theorem spin_flipRep {ι : Type} (s : ι → Bool) (σ : ι → S → Bool) (a : ι) (x : S) :
    spin (flipRep s σ a x) = spin (s a) * spin (σ a x) := by
  unfold flipRep
  cases s a <;> cases σ a x <;> simp [spin]

theorem overlapMatrix_flipRep {ι : Type} (D : Finset S) (s : ι → Bool) (σ : ι → S → Bool)
    (a b : ι) : overlapMatrix D (flipRep s σ) a b =
      spin (s a) * spin (s b) * overlapMatrix D σ a b := by
  unfold overlapMatrix overlap
  simp_rw [spin_flipRep]
  rw [← mul_assoc, mul_comm (spin (s a) * spin (s b)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- For an even Hamiltonian the Gibbs average does not change when some replicas are reversed. -/
theorem gibbsAvg_flipRep [Fintype S] [DecidableEq S] {H : (S → Bool) → ℝ}
    (hH : ∀ σ, H (fun x => !σ x) = H σ) {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Bool)
    (f : (ι → S → Bool) → ℝ) : gibbsAvg H ι (fun σ => f (flipRep s σ)) = gibbsAvg H ι f := by
  let e : (ι → S → Bool) ≃ (ι → S → Bool) :=
    ⟨flipRep s, flipRep s, flipRep_flipRep s, flipRep_flipRep s⟩
  have h1 (σ : ι → S → Bool) (a : ι) : H (flipRep s σ a) = H (σ a) := by
    unfold flipRep
    cases s a
    · simpa using hH (σ a)
    · simp
  unfold gibbsAvg
  congr 1
  rw [← e.sum_comp fun σ => (∏ a, Real.exp (H (σ a))) * f σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = (∏ a, Real.exp (H (flipRep s σ a))) * f (flipRep s σ)
  simp_rw [h1]

theorem kacHam_even {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) (β : ℝ) (g : Λ × Λ → ℝ)
    (σ : Λ → Bool) :
    gaussHam (kacCoeff J β) g (fun x => !σ x) = gaussHam (kacCoeff J β) g σ := by
  unfold gaussHam kacCoeff
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [spin_not]
  ring

/-- The Kac Hamiltonian is even, so reversing some replicas does not change the moments. -/
theorem kacMoment_flipRep {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Bool) (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => f (flipRep s σ)) = kacMoment J β ι f := by
  unfold kacMoment
  simp_rw [gibbsAvg_flipRep (kacHam_even J β _) s f]

end Flip

/-! ## Consequences for the limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

omit [IsProbabilityMeasure Q] in
/-- **The overlap arrays converge in law** to the overlap array of the vectors. -/
theorem cavityLimit_law (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    Tendsto (fun l => kacMoment (J (ψ l)) β (Fin n)
        fun σ => T (overlapMatrix (D (ψ l)) σ)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY)) := by
  have h1 := hlim n ∅ T hT
  simp only [Finset.prod_empty, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hψ.eventually (LocalInputs.nonempty h)] with l hl using windowMoment_empty hl T

omit [IsProbabilityMeasure Q] in
/-- **The energy identity** for the limit. -/
theorem cavityLimit_energy (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY) :
    ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂cavityLaw G Q γ (isTiltWeight_radial β) hY = q2 := by
  have h1 := cavityLimit_law h hψ hlim (n := 2) (T := fun M => M 0 1 ^ 2) (by fun_prop)
  have h2 := h.energy.comp hψ
  have h3 := tendsto_nhds_unique h1 h2
  simpa [block, gram] using h3

variable [SecondCountableTopology E]

/-- **Symmetry**: replacing the vectors `v i` with `s i = false` by `-v i` does not change the law
of the overlap array. (`spin true = 1`, `spin false = -1`.) -/
theorem cavityLimit_flip [IsProbabilityMeasure γ] (h : LocalInputs β q2 Cons J D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsCavityLimit J D β ψ G Q γ hY) (s : ℕ → Bool) :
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
  have h1 := cavityLimit_law h hψ hlim
    (T := fun M => T fun a b => spin (s' a) * spin (s' b) * M a b) (hT.comp (by fun_prop))
  refine tendsto_nhds_unique h1 ((cavityLimit_law h hψ hlim hT).congr fun l => ?_)
  rw [← kacMoment_flipRep _ _ s' fun σ => T (overlapMatrix (D (ψ l)) σ)]
  congr 1
  funext σ
  congr 1
  funext a b
  exact overlapMatrix_flipRep _ s' σ a b

end Limit

end KacSpinGlass.Limit
