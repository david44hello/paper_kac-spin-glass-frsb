-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.General.OverlapVanish
public import KacSpinGlass.General.CameronMartin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proposition C.2: the objects and the statements of the steps of its proof

A probability measure `ρ` on `[0, K]`; `a(t) = ρ([0,t])`; `A(t) = ∫_t^K a`; the solution `φ` of the
Parisi equation with `u = φ_x`, `V = φ_xx`, `φ₃ = φ_xxx`, given by the structure `ParisiSolution`;
and a Brownian motion `B`.

`Step1Formula` and `Step1` are proved in `General/A1.lean`, `Step5` and `StepsOneToFive` in
`General/TheoremA.lean`. `theoremA_of_steps` shows that `Step5` is what Step 6 needs.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

/-- `A(t) = ∫_t^K a(s) ds`. -/
noncomputable def tailInt (ρ : Measure ℝ) (K t : ℝ) : ℝ := ∫ s in t..K, distFun ρ s

/-- `D(w) = exp (φ(K, w_K) - ∫_{[0,K]} φ(s, w_s) ρ(ds))`, the density (6.9). -/
noncomputable def pathDensity (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : ℝ :=
  Real.exp (φ K (w K) - ∫ s, φ s (w s) ∂ρ)

section Paths

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The path `s ↦ θ s + B_s` with a real time variable. -/
noncomputable def driftPath (B : ℝ≥0 → Ω → ℝ) (θ : ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  θ * s + B s.toNNReal ω

/-- `C_f(t) = E[u(t, X_t) f(X_K)]`, with the path law written through its density `D`. -/
noncomputable def scalarC (K : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, pathDensity K ρ φ (driftPath B 0 ω) * u t (driftPath B 0 ω t) * f (driftPath B 0 ω K) ∂P

end Paths

/-- `c₁(t) = 2 exp (2(K - t) - 2A(t))`. -/
noncomputable def cOne (K : ℝ) (ρ : Measure ℝ) (t : ℝ) : ℝ :=
  2 * Real.exp (2 * (K - t) - 2 * tailInt ρ K t)

/-- Step 1, the formula. It needs only one Gaussian variable `g ~ N(0,1)`:
with `Y_s = x + ∫_t^s a + √(s-t) g` and `v = 1 - u`,
`v(t,x) = E v(K, Y_K) + ∫_t^K a(s) E[(vV)(s, Y_s)] ds`. -/
def Step1Formula (K : ℝ) (ρ : Measure ℝ) (u V : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 K, ∀ x,
    1 - u t x = ∫ g, (1 - u K (x + (∫ q in t..K, distFun ρ q) + √(K - t) * g)) ∂gaussianReal 0 1
      + ∫ s in t..K, distFun ρ s * ∫ g,
          (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
            * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂gaussianReal 0 1

/-- Step 1: `|v(t,x) - c₁(t) e^{-2x}| ≤ C₂ e^{-4x}`, `C₂ = (2 + 2K C_K²) e^{8K}`. -/
def Step1 (K : ℝ) (ρ : Measure ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 K, ∀ x,
    |1 - u t x - cOne K ρ t * Real.exp (-2 * x)|
      ≤ (2 + 2 * K * (2 * Real.exp (4 * K)) ^ 2) * Real.exp (8 * K) * Real.exp (-4 * x)

section Steps

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Step 5, equation (6), at the left end `b`: exactly the input of Step 6. -/
def Step5 (K : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (b : ℝ) : Prop :=
  LaplaceBound (fun θ => scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) b K

/-- Steps 1 to 5 together, for all data. -/
def StepsOneToFive : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (K : ℝ) (ρ : Measure ℝ), 0 < K → IsProbabilityMeasure ρ → (∀ᵐ t ∂ρ, t ∈ Icc 0 K) →
    ∀ φ u V φ₃ : ℝ → ℝ → ℝ, ParisiSolution K ρ φ u V φ₃ →
      (∀ θ : ℝ, 0 < θ →
        ContinuousOn (scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) (Icc 0 K)) ∧
      ∀ b ∈ Ioc 0 K, Step5 K ρ φ u P B b

/-- Steps 1 to 5 imply Proposition C.2 on every `[b, K]`, `0 < b ≤ K`, which is the
hypothesis `TheoremAOn` of Theorem C.1, Step 5. -/
theorem theoremA_of_steps (hsteps : StepsOneToFive) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {K : ℝ} {ρ : Measure ℝ}
    (hK : 0 < K) (hρ : IsProbabilityMeasure ρ) (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    {φ u V φ₃ : ℝ → ℝ → ℝ} (hφ : ParisiSolution K ρ φ u V φ₃) {b : ℝ} (hb : b ∈ Ioc 0 K) :
    TheoremAOn (fun θ => scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) b K := by
  obtain ⟨hcont, h5⟩ := hsteps Ω P B hB K ρ hK hρ hsupp φ u V φ₃ hφ
  exact theoremAOn_of_laplaceBound hb.1
    (fun θ hθ => (hcont θ hθ).mono (Icc_subset_Icc_left hb.1.le))
    fun b' hb' => h5 b' ⟨hb.1.trans_le hb'.1, hb'.2⟩

end Steps

end KacSpinGlass.General
