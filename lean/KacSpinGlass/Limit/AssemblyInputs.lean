-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsPair
public import KacSpinGlass.Limit.TiltIBP
public import KacSpinGlass.Limit.TiltTanh
public import KacSpinGlass.Limit.TiltSphere
public import KacSpinGlass.Limit.ScalarInput
public import KacSpinGlass.General.Cascade

/-!
# The theorems on spin systems and on the cavity reweighting in the form of the assembly

The conditional spin moments and the facts on the reweighted laws, restated with the hypotheses
and the shape in which the assembly on the spheres uses them, and the laws conditioned on a set.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped RealInnerProductSpace

section SpinSystems

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ] {M : α → E → ℝ}
  {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}

theorem norm_measurable (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ≤ 1) :
    ∃ N : Arr → ℕ → ℝ, Measurable N ∧
      ∀ᵐ p ∂sampleLaw P κ, ∀ i, N (gram p.2) i = ‖p.2 i‖ ^ 2 :=
  Limit.norm_measurable h

theorem sphere_mass_measurable (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ≤ 1) (S : ℝ) :
    ∃ w : Arr → ℝ, Measurable w ∧
      ∀ᵐ p ∂sampleLaw P κ, w (gram p.2) = (κ p.1).real {x | ‖x‖ ^ 2 = S} :=
  Limit.sphere_mass_measurable h S

theorem moment_single (h : IsSpinSystem P κ M c₁ c₂) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hb : ∃ B, ∀ R, |Φ R| ≤ B) (i k : ℕ) (hk : 1 ≤ k) :
    ∫ p, Φ (gram p.2) * M p.1 (p.2 i) ^ k ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * c₁ k (‖p.2 i‖ ^ 2) ∂sampleLaw P κ :=
  Limit.moment_single h hΦ hb i hk

theorem norm_fixed (h : IsSpinSystem P κ M c₁ c₂) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ i, c₁ 2 (‖p.2 i‖ ^ 2) = ‖p.2 i‖ ^ 2 :=
  Limit.norm_fixed h

theorem moment_pair (h : IsSpinSystem P κ M c₁ c₂) {S : ℝ} (hS : S ∈ Icc (0 : ℝ) 1) {i j : ℕ}
    (hij : i ≠ j) (k l : ℕ) (hkl : 1 ≤ k + l) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hb : ∃ B, ∀ R, |Φ R| ≤ B) :
    ∫ p, Φ (gram p.2) * {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 i) *
        {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 j) * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l)
        ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 i) *
        {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 j) * c₂ k l ⟪p.2 i, p.2 j⟫ S ∂sampleLaw P κ := by
  have hs : ∀ p : α × (ℕ → E), Φ (gram p.2) * {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 i) *
      {x : E | ‖x‖ ^ 2 = S}.indicator 1 (p.2 j) = Φ (gram p.2) * onSphere S i j p := by
    intro p
    by_cases h1 : ‖p.2 i‖ ^ 2 = S <;> by_cases h2 : ‖p.2 j‖ ^ 2 = S <;>
      simp [onSphere, indicator, h1, h2]
  simp only [hs]
  exact Limit.moment_pair h hΦ hb hS hij hkl

end SpinSystems

section CavityReweighting

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
  {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ}

theorem exp_moment (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a)
    (hY : IsGaussField β γ Y) (c : ℝ) (i : ℕ) :
    Integrable (fun p : (Ω₀ × Γ) × (ℕ → E) => Real.exp (c * |Y (p.2 i) p.1.2|))
      (cavityLaw G Q γ ha hY.meas) :=
  Limit.exp_moment hY hG ha i c

theorem cavity_ibp (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a)
    (hY : IsGaussField β γ Y) {n : ℕ} (i j : Fin n) {F : (Fin n → E) → ℝ} (hF : Measurable F)
    (hFb : ∃ B, ∀ x, |F x| ≤ B) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hgr : ∃ C c : ℝ, ∀ x, |f x| + |f' x| ≤ C * Real.exp (c * |x|)) :
    ∫ p, F (fun l => p.2 l) * (Y (p.2 i) p.1.2 * f (Y (p.2 j) p.1.2)) ∂cavityLaw G Q γ ha hY.meas
      = β ^ 2 * ∫ p, F (fun l => p.2 l) * (⟪p.2 i, p.2 j⟫ * f' (Y (p.2 j) p.1.2)
          + f (Y (p.2 j) p.1.2) *
            ∑ l : Fin n, ⟪p.2 i, p.2 l⟫ * Real.tanh (Y (p.2 l) p.1.2)
          - n * (f (Y (p.2 j) p.1.2) * (⟪p.2 i, p.2 n⟫ * Real.tanh (Y (p.2 n) p.1.2))))
          ∂cavityLaw G Q γ ha hY.meas := by
  have hd : deriv f = f' := funext fun x => (hf x).deriv
  have hc : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hf x).differentiableAt, by rw [hd]; exact hf'⟩
  obtain ⟨C, c, hC⟩ := hgr
  rw [Limit.cavity_ibp hY hG ha i j hF hFb hc (fun x => by rw [hd]; exact hC x), hd]
  simp only [mul_assoc]

/-- The environment law conditioned on a positive mass of `B`. -/
noncomputable def condEnv (G : Kernel Ω₀ E) (Q : Measure Ω₀) (B : Set E) : Measure Ω₀ :=
  ProbabilityTheory.cond Q {ω | G ω B ≠ 0}

/-- The random law conditioned on `B`; it is `G ω` where `G ω B = 0`. -/
noncomputable def condKernel (G : Kernel Ω₀ E) [IsMarkovKernel G] {B : Set E}
    (hB : MeasurableSet B) : Kernel Ω₀ E :=
  open Classical in
  Kernel.piecewise (s := {ω | G ω B ≠ 0})
    ((G.measurable_coe hB (measurableSet_singleton 0)).compl)
    (Kernel.withDensity G fun ω v => B.indicator (fun _ => (G ω B)⁻¹) v) G

instance isMarkovKernel_condKernel {B : Set E} (hB : MeasurableSet B) :
    IsMarkovKernel (condKernel G hB) := by
  classical
  refine ⟨fun ω => ?_⟩
  change IsProbabilityMeasure (if G ω B ≠ 0 then
    Kernel.withDensity G (fun ω v => B.indicator (fun _ => (G ω B)⁻¹) v) ω else G ω)
  split_ifs with h
  · refine ⟨?_⟩
    have hm : Measurable (Function.uncurry fun (ω : Ω₀) (v : E) =>
        B.indicator (fun _ => (G ω B)⁻¹) v) := by
      have : (Function.uncurry fun (ω : Ω₀) (v : E) => B.indicator (fun _ => (G ω B)⁻¹) v)
          = (Prod.snd ⁻¹' B).indicator fun p : Ω₀ × E => (G p.1 B)⁻¹ := by
        funext p
        by_cases hp : p.2 ∈ B <;> simp [Function.uncurry, hp]
      rw [this]
      exact (((G.measurable_coe hB).comp measurable_fst).inv).indicator (measurable_snd hB)
    rw [Kernel.withDensity_apply _ hm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_indicator_const hB,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  · infer_instance

theorem isProbabilityMeasure_condEnv {B : Set E} (hB : MeasurableSet B)
    (h : Q {ω | G ω B ≠ 0} ≠ 0) : IsProbabilityMeasure (condEnv G Q B) :=
  cond_isProbabilityMeasure h

theorem tilt_null_iff (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a)
    (hY : IsGaussField β γ Y) {B : Set E} (hB : MeasurableSet B) :
    ∀ᵐ q ∂Q.prod γ, tiltKernel G a Y ha.meas hY.meas q B = 0 ↔ G q.1 B = 0 := by
  have := isMarkovKernel_tiltKernel G ha hY.meas
  refine Eventually.of_forall fun q => ?_
  have h := tiltKernel_pos_iff (B := B) (G := G) ha hY.meas q
  rw [measureReal_def, ENNReal.toReal_pos_iff] at h
  constructor
  · intro h0
    by_contra h1
    exact (h.2 (pos_iff_ne_zero.2 h1)).1.ne' h0
  · intro h0
    by_contra h1
    exact (h.1 ⟨pos_iff_ne_zero.2 h1, measure_lt_top _ _⟩).ne' h0

end CavityReweighting

end KacSpinGlass.Limit.Assembly
