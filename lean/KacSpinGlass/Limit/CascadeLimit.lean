-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitSystem
public import KacSpinGlass.Limit.Assembly
public import KacSpinGlass.Limit.DovbyshSudakov
public import KacSpinGlass.Limit.CascadeUnique
public import KacSpinGlass.Limit.GaussField

/-!
# The limit of the overlap arrays is the cascade array

For every sequence of systems with the finite-volume inputs `LocalInputs`, whose coefficients are
those of the scalar input of `μ`, the overlap arrays converge to `cascadeLaw 1 μ`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

section System

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ]

/-- Along every subsequence there is a further subsequence along which the systems converge to a
cavity system on the Hilbert space, which is a spin system with the coefficients `c₁`, `c₂`. -/
theorem exists_cavitySystem (hDS : DovbyshSudakov E) {β q2 : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}
    (hY : IsGaussField β γ Y) {Cons : Set Construction} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀)
      (_ : IsProbabilityMeasure Q₀) (G : Kernel Ω₀ E) (_ : IsMarkovKernel G),
      (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧
      (∀ (m : ℕ) (T : (Fin m → Fin m → ℝ) → ℝ), Continuous T →
        Tendsto (fun l => kacMoment (J (ψ (φ l))) β (Fin m) fun σ =>
          T (overlapMatrix (D (ψ (φ l))) σ)) atTop
          (𝓝 (∫ p, T (block m (gram p.2)) ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas))) ∧
      (∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas = q2) ∧
      (∀ s : ℕ → Bool, {i | s i = false}.Finite →
        (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas).map (fun p => flipArr s (gram p.2))
          = (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas).map fun p => gram p.2) ∧
      haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂ := by
  have hγ := hY.prob
  obtain ⟨φ, hφ, Ω₀, m₁, Q₀, m₂, G, m₃, hG, hlim⟩ := exists_cavityLimit hDS h hY hψ
  have hψφ := (hψ.comp hφ).tendsto_atTop
  refine ⟨φ, hφ, Ω₀, m₁, Q₀, m₂, G, m₃, hG, fun m T hT => cavityLimit_law h hψφ hlim hT,
    cavityLimit_energy h hψφ hlim, fun s _ => cavityLimit_flip h hψφ hlim s, ?_⟩
  exact cavityLimit_isSpinSystem h hψφ hlim (Eventually.of_forall hG) hc₁ hc₂ hone htwo
    fun ε hε => tanh_approx hY (isTiltWeight_radial β) ε hε

end System

variable {β q2 Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
  {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

/-- The limit along every subsequence is the cascade array, so the whole sequence converges. -/
theorem tendsto_cascade (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hq2 : q2 = ∫ t, t ^ 2 ∂μ)
    {Cons : Set Construction}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D) (m : ℕ)
    {T : (Fin m → Fin m → ℝ) → ℝ} (hT : Continuous T) :
    Tendsto (fun k => kacMoment (J k) β (Fin m) fun σ => T (overlapMatrix (D k) σ)) atTop
      (𝓝 (∫ U, T (block m U) ∂cascadeLaw 1 μ)) := by
  obtain ⟨Y, hY⟩ := exists_gaussField HilbertSeq β
  have hμ := hs.prob
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, -, hψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, -, Ω₀, _, Q₀, _, G, _, hball, hlim, hen, hflip, hspin⟩ :=
    exists_cavitySystem dovbyshSudakov_hilbertSeq hY hone htwo hc₁ hc₂ h hψ
  refine ⟨ψ ∘ φ, ?_⟩
  obtain ⟨hex, hcas, -⟩ := hasCascadeLaw_of_cavity hY (Eventually.of_forall hball) hs hspin
    (hen.trans hq2)
  have hγ := hY.prob
  have hprob : IsProbabilityMeasure (cavityLaw G Q₀ gaussSeq (isTiltWeight_radial β) hY.meas) := by
    have := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := HilbertSeq) β) hY.meas
    exact inferInstanceAs (IsProbabilityMeasure (sampleLaw _ _))
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
    hs.supp.mono fun t ht => ⟨ht.1, ht.2.trans hs.top_mem.2⟩
  have hlaw := cascade_unique zero_le_one hsupp hex hcas hflip
  have hTm : Measurable fun U : Arr => T (block m U) := hT.measurable.comp (measurable_blockArr m)
  have := hlim m T hT
  rw [← integral_map (f := fun U : Arr => T (block m U)) hex.meas.aemeasurable
    hTm.aestronglyMeasurable, hlaw] at this
  exact this

end KacSpinGlass.Limit
