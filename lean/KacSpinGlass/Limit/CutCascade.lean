-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ArrayNorm
public import KacSpinGlass.Limit.BondCut
public import KacSpinGlass.Limit.BondLimit
public import KacSpinGlass.Limit.CascadeFacts
public import KacSpinGlass.Limit.JointStep
public import KacSpinGlass.Limit.QuenchedTests

/-!
# Removing a site does not change the limit of the overlap arrays

If the overlap arrays of a sequence of systems converge to the cascade array, then so do those of
the systems with the bonds at one site of the window removed (`BondInputs.cut_arraysTo`).

Proof. Let `G` be the random law of a limit of the reduced systems along a subsequence. Restoring
the site gives the full systems (`BondInputs.restore_arrays`), so the reweighted law `Ĝ` has the
cascade array, whose vectors lie on the sphere `‖v‖² = Q`; hence `Ĝ` and `G` live on this sphere
(`BondInputs.cut_sphere`). A second cavity step at a uniform site of the reduced systems shows that
`G` has the array of the reweighted law `Ĝ'` of a cavity system, which is then on the same sphere
and has the cascade law. By uniqueness its law is the one of the cascade
(`BondInputs.arraysTo_of_sphere`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## Limits of arrays -/

section Limits

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {R : Ω → Arr} {R' : Ω' → Arr}

/-- Two limits of the same sequence of arrays have the same law. -/
theorem map_eq_of_tendsto_blocks (hR : Measurable R) (hR' : Measurable R')
    {F : ∀ n : ℕ, ((Fin n → Fin n → ℝ) → ℝ) → ℕ → ℝ}
    (h : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (F n T) atTop (𝓝 (∫ ω, T (block n (R ω)) ∂P)))
    (h' : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (F n T) atTop (𝓝 (∫ ω, T (block n (R' ω)) ∂P'))) :
    P.map R = P'.map R' := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hR.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P') hR'.aemeasurable).2 inferInstance
  refine arr_ext fun n T hT _ => ?_
  have hTm : Measurable fun U : Arr => T (block n U) := hT.measurable.comp (measurable_blockArr n)
  rw [integral_map hR.aemeasurable hTm.aestronglyMeasurable,
    integral_map hR'.aemeasurable hTm.aestronglyMeasurable]
  exact tendsto_nhds_unique (h n T hT) (h' n T hT)

omit [IsProbabilityMeasure P] in
/-- An integral over the array depends only on its law. -/
theorem integral_block_of_map_eq (hR : Measurable R) {ρ : Measure Arr} (h : P.map R = ρ) (n : ℕ)
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    ∫ ω, T (block n (R ω)) ∂P = ∫ U, T (block n U) ∂ρ := by
  have hTm : Measurable fun U : Arr => T (block n U) := hT.measurable.comp (measurable_blockArr n)
  rw [← h, integral_map hR.aemeasurable hTm.aestronglyMeasurable]

end Limits

theorem measurable_gram_vec {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : α × (ℕ → E) => gram p.2 :=
  measurable_gram_vectors.comp measurable_snd

theorem isProbabilityMeasure_cascadeLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] (K : ℝ) :
    IsProbabilityMeasure (cascadeLaw K μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_cascadeArray.aemeasurable).2 inferInstance

/-! ## Systems along a subsequence -/

section Sequences

variable {β Q : ℝ} {μ : Measure ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
  [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}

theorem ArraysTo.comp (h : ArraysTo β W D μ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ArraysTo β (fun k => W (ψ k)) (fun k => D (ψ k)) μ :=
  fun n T hT => (h n T hT).comp hψ

theorem BondInputs.nonempty (h : BondInputs β Cons W D) : ∀ᶠ k in atTop, (D k).Nonempty := by
  filter_upwards [h.window.eventually_gt_atTop 0] with k hk
  exact Finset.card_pos.1 (by exact_mod_cast hk)

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- The limit of the arrays of the full systems is the array of the reweighted law. -/
theorem BondInputs.restore_arrays (h : BondInputs β Cons W D) {x : ∀ k, Λ k}
    (hx : ∀ᶠ k in atTop, x k ∈ D k) (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hlim : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => bondMoment (cutSite (W k) (x k)) β (Fin n) fun σ =>
        T (overlapMatrix ((D k).erase (x k)) σ)) atTop
        (𝓝 (∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G))) (hY : IsGaussField β γ Y) (n : ℕ)
    (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas)) := by
  have hjoint : HasJointLimit (M := Empty) β (fun k => cutSite (W k) (x k))
      (fun k => (D k).erase (x k)) (fun _ r _ => r.elim) Q₀ G (fun r _ _ => r.elim) :=
    fun n A T hT => by simpa using hlim n T hT
  have key := hjoint.step h hx (fun _ r => r.elim) (Eventually.of_forall fun _ r => r.elim) hG
    (fun r => r.elim) (fun r => r.elim) hY n (fun _ => ∅) T hT
  simpa [cavityLaw] using key

/-- **The random law of a limit of the reduced systems lives on the sphere of the full ones.** -/
theorem BondInputs.cut_sphere [IsProbabilityMeasure μ] {Ω₁ E₁ : Type} [MeasurableSpace Ω₁]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [SecondCountableTopology E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] {Q₁ : Measure Ω₁} [IsProbabilityMeasure Q₁]
    {G₁ : Kernel Ω₁ E₁} [IsMarkovKernel G₁] (hdir : IsDirectingMeasure μ Q₁ G₁)
    (hsph : ∀ᵐ ω ∂Q₁, ∀ᵐ v ∂G₁ ω, ‖v‖ ^ 2 = Q) (h : BondInputs β Cons W D)
    (hfull : ArraysTo β W D μ) {x : ∀ k, Λ k} (hx : ∀ᶠ k in atTop, x k ∈ D k)
    (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hlim : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => bondMoment (cutSite (W k) (x k)) β (Fin n) fun σ =>
        T (overlapMatrix ((D k).erase (x k)) σ)) atTop
        (𝓝 (∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G))) (hY : IsGaussField β γ Y) :
    ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q := by
  have hγ := hY.prob
  have hκ := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY.meas
  have hc := isProbabilityMeasure_cascadeLaw (μ := μ) 1
  have hlaw : (sampleLaw (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas
      hY.meas)).map (fun p => gram p.2) = (cascadeLaw 1 μ).map id :=
    map_eq_of_tendsto_blocks measurable_gram_vec measurable_id
      (h.restore_arrays hx hG hlim hY) hfull
  rw [Measure.map_id] at hlaw
  exact sphere_of_tilt hY hG (sphere_of_arrayLaw (hdir.trans hlaw.symm) hsph)

end Sequences

/-! ## The second cavity step -/

section Second

variable {β Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
  {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}
  {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}
  {Ω₀ E : Type*} [MeasurableSpace Ω₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]

/-- **A limit on the sphere is the cascade.** If the arrays of systems with the finite-volume inputs
converge to those of a random law on the sphere `‖v‖² = Q`, then the limit is the cascade array. -/
theorem BondInputs.arraysTo_of_sphere (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    (h : BondInputs β Cons W D)
    (hlim : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ)) atTop
        (𝓝 (∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G)))
    (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) : ArraysTo β W D μ := by
  obtain ⟨Y, hY⟩ := exists_gaussField HilbertSeq β
  have hμ := hs.prob
  have hγ := hY.prob
  obtain ⟨φ, hφ, Ω₁, _, Q₁, _, G', _, hball, hlim', hflip, hspin⟩ :=
    exists_bond_cavitySystem h hY hone htwo hc₁ hc₂
  have hκ := isMarkovKernel_tiltKernel G' (isTiltWeight_radial (E := HilbertSeq) β) hY.meas
  have hprob : IsProbabilityMeasure (cavityLaw G' Q₁ gaussSeq (isTiltWeight_radial β) hY.meas) :=
    inferInstanceAs (IsProbabilityMeasure (sampleLaw _ _))
  have hlaw : (sampleLaw Q₀ G).map (fun p => gram p.2)
      = (cavityLaw G' Q₁ gaussSeq (isTiltWeight_radial β) hY.meas).map fun p => gram p.2 :=
    map_eq_of_tendsto_blocks measurable_gram_vec measurable_gram_vec
      (fun n T hT => (hlim n T hT).comp hφ.tendsto_atTop) hlim'
  obtain ⟨hex, hcas⟩ := hasCascadeLaw_of_sphere hY (Eventually.of_forall hball) hs hspin
    (sphere_of_arrayLaw hlaw hsph)
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
    hs.supp.mono fun t ht => ⟨ht.1, ht.2.trans hs.top_mem.2⟩
  have hcasc := hlaw.trans (cascade_unique zero_le_one hsupp hex hcas hflip)
  intro n T hT
  rw [← integral_block_of_map_eq measurable_gram_vec hcasc n hT]
  exact hlim n T hT

end Second

/-! ## The reduced systems -/

/-- **Removing a site of the window does not change the limit of the overlap arrays.** -/
theorem BondInputs.cut_arraysTo {β Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ}
    {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)}
    {C : ℝ → ℝ → ℝ → ℝ} (hs : ScalarInput β Q μ c₁ c₂ nu pair C) {Cons : Set Construction}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    {Ω₁ E : Type} [MeasurableSpace Ω₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Q₁ : Measure Ω₁}
    [IsProbabilityMeasure Q₁] {G₁ : Kernel Ω₁ E} [IsMarkovKernel G₁]
    (hdir : IsDirectingMeasure μ Q₁ G₁) (hsph : ∀ᵐ ω ∂Q₁, ∀ᵐ v ∂G₁ ω, ‖v‖ ^ 2 = Q)
    {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ}
    {D : ∀ k, Finset (Λ k)} (h : BondInputs β Cons W D) (hlim : ArraysTo β W D μ) {x : ∀ k, Λ k}
    (hx : ∀ᶠ k in atTop, x k ∈ D k) :
    ArraysTo β (fun k => cutSite (W k) (x k)) (fun k => (D k).erase (x k)) μ := by
  obtain ⟨Y, hY⟩ := exists_gaussField HilbertSeq β
  have hμ := hs.prob
  have hcut := h.cut hx
  intro n T hT
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, Ω₀, _, Q₀, _, G, _, hball, hred⟩ := exists_bond_arrayLimit
    (hcut.comp hns).nonempty (fun k => cutSite (W (ns k)) (x (ns k))) β
  have hθ : Tendsto (fun l => ns (φ l)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hGsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q :=
    (h.comp hθ).cut_sphere hdir hsph (hlim.comp hθ) (x := fun l => x (ns (φ l)))
      (hθ.eventually hx) (Eventually.of_forall hball) hred hY
  exact ⟨φ, (hcut.comp hθ).arraysTo_of_sphere hs hone htwo hc₁ hc₂ hred hGsph n T hT⟩

end KacSpinGlass.Limit
