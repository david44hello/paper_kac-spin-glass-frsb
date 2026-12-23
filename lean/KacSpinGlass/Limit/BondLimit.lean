-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.BondLimitSystem
public import KacSpinGlass.Limit.DovbyshSudakov
public import KacSpinGlass.Limit.SignLaw
public import KacSpinGlass.Limit.TiltTanh

/-!
# Limits of systems with a general matrix of bonds

* `exists_bond_arrayLimit`: along a subsequence the overlap arrays converge to the array of i.i.d.
  vectors from a random law on the unit ball of the Hilbert space.
* `exists_bond_cavitySystem`: for systems with the finite-volume inputs `BondInputs` this array is
  that of a cavity system, which is a spin system and is invariant under flips.

Both use the Dovbysh–Sudakov theorem for the Hilbert space `HilbertSeq`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace BoundedContinuousFunction

variable {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
  [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}

/-- If the means of bounded continuous functions of the overlap arrays converge to those of the
array of the vectors of a random law on the unit ball, then so do the means of all continuous
functions. -/
theorem bondLim_tendsto_clamp {Ω₀ : Type} [MeasurableSpace Ω₀] {Q₀ : Measure Ω₀}
    [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ HilbertSeq} [IsMarkovKernel G]
    (hG : ∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {φ : ℕ → ℕ} {n : ℕ}
    (hlim : ∀ F : (Fin n → Fin n → ℝ) →ᵇ ℝ,
      Tendsto (fun l => bondMoment (W (φ l)) β (Fin n) fun σ => F (overlapMatrix (D (φ l)) σ)) atTop
        (𝓝 (∫ R, F (block n R) ∂(sampleLaw Q₀ G).map fun p => gram p.2)))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    Tendsto (fun l => bondMoment (W (φ l)) β (Fin n) fun σ => T (overlapMatrix (D (φ l)) σ)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G)) := by
  obtain ⟨B, -, hB⟩ := exists_clamp_bound hT
  have hT' : Continuous fun M => T (clampM M) := hT.comp continuous_clampM
  have h1 := hlim (BoundedContinuousFunction.ofNormedAddCommGroup _ hT' B hB)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
  have hg : Measurable fun p : Ω₀ × (ℕ → HilbertSeq) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hm : AEStronglyMeasurable (fun R : Arr => T (clampM (block n R)))
      ((sampleLaw Q₀ G).map fun p => gram p.2) :=
    (hT'.comp (continuous_block n)).measurable.aestronglyMeasurable
  rw [integral_map hg.aemeasurable hm] at h1
  have h2 : ∫ p, T (clampM (block n (gram p.2))) ∂sampleLaw Q₀ G =
      ∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G := by
    refine integral_congr_ae ?_
    filter_upwards [sampleLaw_ae_all (P := Q₀) (κ := G) (p := fun _ v => ‖v‖ ≤ 1)
      (measurableSet_le measurable_snd.norm measurable_const) (ae_of_all _ hG)] with p hp
    exact congrArg T (clampM_eq fun i j => gram_abs_le hp i j)
  rw [h2] at h1
  refine h1.congr fun l => congrArg _ (funext fun σ => congrArg T ?_)
  exact clampM_eq fun a b => ident_abs_overlap_le (D (φ l)) (σ a) (σ b)

/-- Along a subsequence the overlap arrays converge to the array of i.i.d. vectors from a random law
on the unit ball of the Hilbert space. -/
theorem exists_bond_arrayLimit (hD : ∀ᶠ k in atTop, (D k).Nonempty) (W : ∀ k, Λ k → Λ k → ℝ)
    (β : ℝ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀)
      (_ : IsProbabilityMeasure Q₀) (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
      (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧
      ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
        Tendsto (fun l => bondMoment (W (φ l)) β (Fin n) fun σ =>
          T (overlapMatrix (D (φ l)) σ)) atTop
          (𝓝 (∫ p, T (block n (gram p.2)) ∂sampleLaw Q₀ G)) := by
  obtain ⟨φ, hφ, L, hL, hlim⟩ := bondLim_exists_array hD W β
  obtain ⟨Ω₀, mΩ, Q₀, hQ, G, hGm, hG, rfl⟩ := dovbyshSudakov_hilbertSeq L hL
  exact ⟨φ, hφ, Ω₀, mΩ, Q₀, hQ, G, hGm, hG, fun n T hT =>
    bondLim_tendsto_clamp hG (hlim (Fin n) (fun a => a) Fin.val_injective) hT⟩

/-- Along a subsequence the systems converge to a cavity system on the Hilbert space, which is a
spin system with the coefficients `c₁`, `c₂`, and whose array does not change in law when finitely
many labels are flipped. -/
theorem exists_bond_cavitySystem (h : BondInputs β Cons W D) {Γ : Type} [MeasurableSpace Γ]
    {γ : Measure Γ} {Y : HilbertSeq → Γ → ℝ} (hY : IsGaussField β γ Y) {c₁ : ℕ → ℝ → ℝ}
    {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1}) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀)
      (_ : IsProbabilityMeasure Q₀) (G : Kernel Ω₀ HilbertSeq) (_ : IsMarkovKernel G),
      (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧
      (∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
        Tendsto (fun l => bondMoment (W (φ l)) β (Fin n) fun σ =>
          T (overlapMatrix (D (φ l)) σ)) atTop
          (𝓝 (∫ p, T (block n (gram p.2)) ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas))) ∧
      (∀ s : ℕ → Bool, {i | s i = false}.Finite →
        (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas).map (fun p => flipArr s (gram p.2))
          = (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas).map fun p => gram p.2) ∧
      haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂ := by
  have hγ := hY.prob
  obtain ⟨φ, hφ, Ω₀, mΩ, Q₀, hQ, G, hGm, hG, hlim⟩ :=
    bondLim_exists_cavityLimit dovbyshSudakov_hilbertSeq h hY
  have hφ' := hφ.tendsto_atTop
  refine ⟨φ, hφ, Ω₀, mΩ, Q₀, hQ, G, hGm, hG, fun n T hT => bondLim_law h hφ' hlim hT,
    fun s _ => bondLim_flip h hφ' hlim s, ?_⟩
  exact bondLim_isSpinSystem h hφ' hlim (Eventually.of_forall hG) hc₁ hc₂ hone htwo
    fun ε hε => tanh_approx hY (isTiltWeight_radial β) ε hε

end KacSpinGlass.Limit
