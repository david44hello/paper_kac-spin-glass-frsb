-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Limit.CascadeLimit

/-!
# The cascade array has the cascade law, and it has a directing measure

The overlap arrays of a sequence of systems with the finite-volume inputs `LocalInputs` have a limit
which is the overlap array of i.i.d. vectors from a random law on a sphere of a Hilbert space, with
the Ghirlanda–Guerra law of a new overlap, ultrametricity and consistent signs. By uniqueness its
law is `cascadeLaw 1 μ`. So the array of the explicit recursion has all these properties.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! ## The properties depend only on the law of the array -/

section Transfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {T : Ω → Arr} {T' : Ω' → Arr} {K : ℝ} {ρ : Measure ℝ}

theorem ae_transfer (hT : Measurable T) (hT' : Measurable T') (h : P.map T = P'.map T')
    {p : Arr → Prop} (hp : MeasurableSet {R | p R}) (hP : ∀ᵐ ω ∂P, p (T ω)) :
    ∀ᵐ ω ∂P', p (T' ω) := by
  have h1 := (ae_map_iff hT.aemeasurable hp).2 hP
  rw [h] at h1
  exact (ae_map_iff hT'.aemeasurable hp).1 h1

theorem integral_arr_transfer (hT : Measurable T) (hT' : Measurable T') (h : P.map T = P'.map T')
    {F : Arr → ℝ} (hF : Measurable F) : ∫ ω, F (T ω) ∂P = ∫ ω, F (T' ω) ∂P' := by
  rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable, h,
    integral_map hT'.aemeasurable hF.aestronglyMeasurable]

theorem measurable_entry (i j : ℕ) : Measurable fun R : Arr => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem measurable_abs_entry (i j : ℕ) : Measurable fun R : Arr => |R i j| := by
  fun_prop

theorem measurableSet_bound (K : ℝ) : MeasurableSet {R : Arr | ∀ i j, |R i j| ≤ K} := by
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun j =>
    measurableSet_le (measurable_abs_entry i j) measurable_const

theorem measurableSet_ultra : MeasurableSet {R : Arr | ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
    min |R i j| |R i k| ≤ |R j k|} := by
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun k => .iInter fun _ => .iInter fun _ =>
    .iInter fun _ => measurableSet_le ((measurable_abs_entry i j).min (measurable_abs_entry i k))
      (measurable_abs_entry j k)

theorem measurableSet_sign : MeasurableSet {R : Arr | ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
    R i j ≠ 0 → R i k ≠ 0 →
      R j k ≠ 0 ∧ SignType.sign (R j k) = SignType.sign (R i j) * SignType.sign (R i k)} := by
  letI : MeasurableSpace SignType := ⊤
  haveI : MeasurableSingletonClass SignType := ⟨fun _ => trivial⟩
  have hsign : Measurable (SignType.sign : ℝ → SignType) := by
    refine measurable_to_countable' fun s => ?_
    cases s
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {SignType.zero} = {0} := by
        ext x
        exact sign_eq_zero_iff
      rw [this]
      exact measurableSet_singleton 0
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {SignType.neg} = Iio 0 := by
        ext x
        exact sign_eq_neg_one_iff
      rw [this]
      exact measurableSet_Iio
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {SignType.pos} = Ioi 0 := by
        ext x
        exact sign_eq_one_iff
      rw [this]
      exact measurableSet_Ioi
  have h0 : ∀ i j : ℕ, MeasurableSet {R : Arr | R i j ≠ 0} := fun i j =>
    (measurable_entry i j) (measurableSet_singleton (0 : ℝ)).compl
  have hs : ∀ i j : ℕ, Measurable fun R : Arr => SignType.sign (R i j) := fun i j =>
    hsign.comp (measurable_entry i j)
  have hm : Measurable fun q : SignType × SignType => q.1 * q.2 := measurable_of_countable _
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun j => .iInter fun k => .iInter fun _ => .iInter fun _ =>
    .iInter fun _ => ?_
  have h1 : MeasurableSet {R : Arr | R j k ≠ 0 ∧
      SignType.sign (R j k) = SignType.sign (R i j) * SignType.sign (R i k)} :=
    (h0 j k).inter (measurableSet_eq_fun (hs j k) (hm.comp ((hs i j).prodMk (hs i k))))
  have h2 := ((h0 i j).compl.union ((h0 i k).compl.union h1))
  convert h2 using 1
  ext R
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
  tauto

/-- The Ghirlanda–Guerra law, ultrametricity and the signs depend only on the law of the array. -/
theorem HasCascadeLaw.transfer (hT : Measurable T) (hT' : Measurable T') (h : P.map T = P'.map T')
    (hc : HasCascadeLaw P T ρ) : HasCascadeLaw P' T' ρ where
  gg n hn Φ hΦ hb g hg hgb := by
    have h1 : Measurable fun R : Arr => Φ (block n R) * g |R 0 n| :=
      (hΦ.comp (measurable_blockArr n)).mul (hg.comp (measurable_abs_entry 0 n))
    have h2 : Measurable fun R : Arr =>
        Φ (block n R) * ((∫ t, g t ∂ρ) + ∑ j ∈ Finset.Ico 1 n, g |R 0 j|) :=
      (hΦ.comp (measurable_blockArr n)).mul (measurable_const.add
        (Finset.measurable_fun_sum _ fun j _ => hg.comp (measurable_abs_entry 0 j)))
    rw [← integral_arr_transfer hT hT' h h1, ← integral_arr_transfer hT hT' h h2]
    exact hc.gg n hn Φ hΦ hb g hg hgb
  ultra := ae_transfer hT hT' h measurableSet_ultra hc.ultra
  sign := ae_transfer hT hT' h measurableSet_sign hc.sign

/-- Exchangeability depends only on the law of the array. -/
theorem IsExchArray.transfer (hT : IsExchArray K P T) (hT' : Measurable T')
    (h : P.map T = P'.map T') (hsymm : ∀ ω i j, T' ω i j = T' ω j i) (hdiag : ∀ ω i, T' ω i i = K) :
    IsExchArray K P' T' where
  meas := hT'
  symm := hsymm
  diag := hdiag
  bound := ae_transfer hT.meas hT' h (measurableSet_bound K) hT.bound
  exch s := by
    have hs := measurable_relabel s
    have h1 := congrArg (Measure.map fun (R : Arr) i j => R (s i) (s j)) h
    rw [Measure.map_map hs hT.meas, Measure.map_map hs hT'] at h1
    exact h1.symm.trans ((hT.exch s).trans h)

end Transfer

/-! ## The cascade array -/

variable {β q2 Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
  {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

/-- For the scalar input of a sequence of systems with the finite-volume inputs the cascade array
has a directing measure on the sphere of radius `√Q`, it is exchangeable, and it has the
Ghirlanda–Guerra law of a new overlap, ultrametricity and consistent signs. -/
theorem cascade_facts (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hq2 : q2 = ∫ t, t ^ 2 ∂μ)
    {Cons : Set Construction}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D) :
    (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀) (_ : IsProbabilityMeasure Q₀)
        (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
        (∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) ∧ IsDirectingMeasure μ Q₀ G) ∧
      IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1) ∧
      HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ := by
  obtain ⟨Y, hY⟩ := exists_gaussField HilbertSeq β
  have hμ := hs.prob
  have hγ := hY.prob
  obtain ⟨φ, -, Ω₀, _, Q₀, _, G, _, hball, -, hen, hflip, hspin⟩ :=
    exists_cavitySystem dovbyshSudakov_hilbertSeq hY hone htwo hc₁ hc₂ h strictMono_id
  obtain ⟨hex, hcas, -⟩ := hasCascadeLaw_of_cavity hY (Eventually.of_forall hball) hs hspin
    (hen.trans hq2)
  have hsph := Assembly.ae_tilt_sq_norm_eq hY (Eventually.of_forall hball) hs hspin (hen.trans hq2)
  have hκ := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := HilbertSeq) β) hY.meas
  have hprob : IsProbabilityMeasure (cavityLaw G Q₀ gaussSeq (isTiltWeight_radial β) hY.meas) :=
    inferInstanceAs (IsProbabilityMeasure (sampleLaw _ _))
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
    hs.supp.mono fun t ht => ⟨ht.1, ht.2.trans hs.top_mem.2⟩
  have hlaw := cascade_unique zero_le_one hsupp hex hcas hflip
  have hsign := isSignArray_cascade (K := 1) hsupp
  refine ⟨⟨Ω₀ × (ℕ → ℝ), inferInstance, Q₀.prod gaussSeq, inferInstance,
    tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas, hκ, hsph, hlaw⟩, ?_, ?_⟩
  · exact hex.transfer measurable_cascadeArray hlaw hsign.symm hsign.diag
  · exact hcas.transfer hex.meas measurable_cascadeArray hlaw

end KacSpinGlass.Limit
