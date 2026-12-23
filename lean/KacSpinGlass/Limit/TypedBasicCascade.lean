-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ArrayNorm
public import KacSpinGlass.Limit.CascadeFacts
public import KacSpinGlass.Limit.SpinMoments
public import KacSpinGlass.Limit.TypedBasicSame

/-!
# The labels of one type: spin system, sphere and cascade law

The one-temperature theorems for the cavity limit `isCavityLimit_type` of the labels of type `a`:
the reweighted first coordinate is a spin system (`type_isSpinSystem`), its vectors lie on the
sphere of radius `√Q` (`type_sphere`), and the array has the cascade law (`type_law`).
-/

@[expose] public section

namespace KacSpinGlass.Limit.TypedBasic

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

section System

variable {β q2 : Bool → ℝ} {Cons : Bool → Set Construction}
  {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x)
  {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {G : Bool → Kernel Ω₀ (E × E)}
  [∀ a, IsMarkovKernel (G a)] (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) {γ : Measure Γ}
  {z : E → Γ → ℝ} (hz : IsGaussField 1 γ z) (hlim : IsTypedLimit β J D x G Q₀ γ z) (a : Bool)

/-- The reweighted law of the first coordinate of type `a`, as a one-temperature kernel. -/
noncomputable abbrev typeKernel (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E))
    [∀ a, IsMarkovKernel (G a)] {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (a : Bool) : Kernel (Ω₀ × Γ) E :=
  tiltKernel (fstKernel (G a)) (radial (β a)) (fun v g => β a * z v g)
    (isTiltWeight_radial (β a)).meas (measurable_const_field (β a) hz)

omit [CompleteSpace E] [SecondCountableTopology E] in
instance isMarkovKernel_typeKernel (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    IsMarkovKernel (typeKernel β G hz a) :=
  isMarkovKernel_tiltKernel (fstKernel (G a)) (isTiltWeight_radial (β a))
    (Y := fun v g => β a * z v g) (measurable_const_field (β a) hz)

omit [CompleteSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Q₀] in
theorem typeLaw_eq_sampleLaw (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    typeLaw β G Q₀ γ hz a = sampleLaw (Q₀.prod γ) (typeKernel β G hz a) := rfl

include h hG hz hlim

omit [CompleteSpace E] in
/-- The energy of the labels of type `a`. -/
theorem type_energy : ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂typeLaw β G Q₀ γ hz.meas a = q2 a :=
  cavityLimit_energy (h.inputs a) tendsto_id (isCavityLimit_type h hG hz hlim a)

omit [CompleteSpace E] in
/-- Reversing some vectors of type `a` does not change the law of their array. -/
theorem type_flip (s : ℕ → Bool) :
    (typeLaw β G Q₀ γ hz.meas a).map (fun p => flipArr s (gram p.2)) =
      (typeLaw β G Q₀ γ hz.meas a).map fun p => gram p.2 := by
  have hγ := hz.prob
  exact cavityLimit_flip (h.inputs a) tendsto_id (isCavityLimit_type h hG hz hlim a) s

variable {Q : Bool → ℝ} {μ : Bool → Measure ℝ}
  {c₁ : Bool → ℕ → ℝ → ℝ} {c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ} {nu : Bool → ℝ → Measure ℝ}
  {pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)} {C : Bool → ℝ → ℝ → ℝ → ℝ}

omit [CompleteSpace E] in
/-- **The labels of type `a` are a spin system** with the coefficients of the type `a`. -/
theorem type_isSpinSystem
    (hone : ∀ k b : ℕ, 1 ≤ b → b ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k b S (c₁ a b S) ∈ Cons a)
    (htwo : ∀ k b b' : ℕ, 1 ≤ b + b' → b ≤ k → b' ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k b b' r S (c₂ a b b' r S) ∈ Cons a)
    (hc₁ : ∀ b : ℕ, 1 ≤ b → ContinuousOn (c₁ a b) (Icc 0 1))
    (hc₂ : ∀ b b' : ℕ, 1 ≤ b + b' →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b b' q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1}) :
    IsSpinSystem (Q₀.prod γ) (typeKernel β G hz.meas a)
      (fun p v => Real.tanh (β a * z v p.2)) (c₁ a) (c₂ a) := by
  have hγ := hz.prob
  exact cavityLimit_isSpinSystem (h.inputs a) tendsto_id (isCavityLimit_type h hG hz hlim a)
    (fstKernel_ball hG a) hc₁ hc₂ hone htwo
    fun ε hε => tanh_approx (hz.const_mul (β a)) (isTiltWeight_radial (β a)) ε hε

omit h hG hlim [CompleteSpace E] in
/-- The squared norm is a fixed point of the second scalar moment. -/
theorem type_fixed
    (hspin : IsSpinSystem (Q₀.prod γ) (typeKernel β G hz.meas a)
      (fun p v => Real.tanh (β a * z v p.2)) (c₁ a) (c₂ a))
    (hsph : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂typeKernel β G hz.meas a q, ‖v‖ ^ 2 = Q a) :
    c₁ a 2 (Q a) = Q a := by
  have hγ := hz.prob
  have h1 : ∀ᵐ p ∂sampleLaw (Q₀.prod γ) (typeKernel β G hz.meas a), ∀ i, ‖p.2 i‖ ^ 2 = Q a :=
    sampleLaw_ae_all (p := fun _ v => ‖v‖ ^ 2 = Q a)
      (measurableSet_eq_fun (by fun_prop) measurable_const) hsph
  obtain ⟨p, hp1, hp2⟩ := (h1.and (Limit.norm_fixed hspin)).exists
  have h3 := hp2 0
  rwa [hp1 0] at h3

variable (hs : ScalarInput (β a) (Q a) (μ a) (c₁ a) (c₂ a) (nu a) (pair a) (C a))
  (hen : q2 a = ∫ t, t ^ 2 ∂μ a)
  (hspin : IsSpinSystem (Q₀.prod γ) (typeKernel β G hz.meas a)
    (fun p v => Real.tanh (β a * z v p.2)) (c₁ a) (c₂ a))

include hs hen hspin

/-- **The vectors of type `a` lie on a sphere**, for the reweighted law. -/
theorem type_sphere :
    ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂typeKernel β G hz.meas a q, ‖v‖ ^ 2 = Q a :=
  Assembly.ae_tilt_sq_norm_eq (hz.const_mul (β a)) (fstKernel_ball hG a) hs hspin
    ((type_energy h hG hz hlim a).trans hen)

/-- The vectors of type `a` lie on a sphere, for the law itself. -/
theorem type_sphere_fst : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂fstKernel (G a) ω, ‖v‖ ^ 2 = Q a :=
  sphere_of_tilt (hz.const_mul (β a)) (fstKernel_ball hG a)
    (type_sphere h hG hz hlim a hs hen hspin)

/-- The array of type `a` is exchangeable, with the Ghirlanda–Guerra law, ultrametricity and
consistent signs. -/
theorem type_hasCascadeLaw :
    IsExchArray 1 (typeLaw β G Q₀ γ hz.meas a) (fun p => gram p.2) ∧
      HasCascadeLaw (typeLaw β G Q₀ γ hz.meas a) (fun p => gram p.2) (μ a) := by
  obtain ⟨h1, h2, -⟩ := hasCascadeLaw_of_cavity (hz.const_mul (β a)) (fstKernel_ball hG a) hs hspin
    ((type_energy h hG hz hlim a).trans hen)
  exact ⟨h1, h2⟩

/-- **The array of type `a` has the law of the cascade array.** -/
theorem type_law :
    (typeLaw β G Q₀ γ hz.meas a).map (fun p => gram p.2) = cascadeLaw 1 (μ a) := by
  have hγ := hz.prob
  have hμ := hs.prob
  obtain ⟨hex, hcas⟩ := type_hasCascadeLaw h hG hz hlim a hs hen hspin
  exact cascade_unique zero_le_one
    (hs.supp.mono fun t ht => ⟨ht.1, ht.2.trans hs.top_mem.2⟩) hex hcas
    fun s _ => type_flip h hG hz hlim a s

/-- The cascade array is exchangeable and has the cascade law. -/
theorem type_cascade_facts :
    IsExchArray 1 (cascadeInputLaw (μ a)) (cascadeArray 1) ∧
      HasCascadeLaw (cascadeInputLaw (μ a)) (cascadeArray 1) (μ a) := by
  have hμ := hs.prob
  obtain ⟨hex, hcas⟩ := type_hasCascadeLaw h hG hz hlim a hs hen hspin
  have hlaw := type_law h hG hz hlim a hs hen hspin
  have hsign := isSignArray_cascade (K := 1) (ρ := μ a)
    (hs.supp.mono fun t ht => ⟨ht.1, ht.2.trans hs.top_mem.2⟩)
  exact ⟨hex.transfer measurable_cascadeArray hlaw hsign.symm hsign.diag,
    hcas.transfer hex.meas measurable_cascadeArray hlaw⟩

end System

end KacSpinGlass.Limit.TypedBasic
