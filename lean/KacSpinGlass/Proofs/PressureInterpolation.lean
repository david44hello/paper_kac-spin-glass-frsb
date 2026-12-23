-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.Interpolation
public import KacSpinGlass.Proofs.PressureRate
public import KacSpinGlass.Proofs.Poisson

/-!
# Section 2 with the Gaussian interpolation identity and Poisson summation discharged

The comparison results of Section 2 and the two-sided pressure rate, with the Gaussian
interpolation identity (11) supplied by `eq_11_gaussian_interpolation_proof` and the Poisson
summation formula by `lemma_2_1_poisson_summation_proof`.
-/

@[expose] public section
namespace KacSpinGlass

/-- The exact SK upper comparison, with the Gaussian interpolation step discharged. -/
theorem prop_2_2_proof {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J) (β P : ℝ) (hG : GuerraBound β P) :
    kacPressure J β ≤ skPressure (Fintype.card Λ) β ∧ skPressure (Fintype.card Λ) β ≤ P :=
  prop_2_2_of_interp eq_11_gaussian_interpolation_proof J hJ hpsd β P hG

/-- The quantitative block lower bound, with the Gaussian interpolation step discharged. -/
theorem prop_2_4_proof {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (J : Torus d L → ℝ)
    (hJ : IsCouplingProfile J) {β P C : ℝ} (hβ : 1 < β) (hC : 0 ≤ C)
    (hAL : ALFiniteSizeBound β P C) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    P - kacPressure J β ≤
      C * (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ)) + β ^ 2 / 4 * omegaTorus J (4 * ℓ) :=
  prop_2_4_of_interp eq_11_gaussian_interpolation_proof hd J hJ hβ hC hAL ℓ hℓ hℓL

/-- Torus positivity, with Poisson summation discharged. -/
theorem lemma_2_1_psd_proof {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (L : ℕ) [NeZero L] :
    R ^ d ≤ latticeMass K R ∧ IsPosSemidefKernel (kacProfile K R L) ∧
      ∀ v : Torus d L → ℝ,
        ∑ x, ∑ y, kacProfile K R L (x - y) * v x * v y ≤ ∑ x, v x ^ 2 :=
  lemma_2_1_psd_of_poisson lemma_2_1_poisson_summation_proof hK hR L

end KacSpinGlass
