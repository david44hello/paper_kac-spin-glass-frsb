-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.LowerComparison
public import KacSpinGlass.Proofs.Analysis
public import KacSpinGlass.Proofs.Exponents
public import KacSpinGlass.Proofs.Oscillation
public import KacSpinGlass.Proofs.TorusPositivity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Two-sided Kac pressure rate

The scale is chosen before fixing temperature. The oscillation and block
bias estimates then give a bound uniform over all tori with `L ≥ R`.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

private theorem bias_const_nonneg {β P C : ℝ} (hG : GuerraBound β P)
    (hAL : ALFiniteSizeBound β P C) : 0 ≤ C := by
  have h := (sub_nonneg.mpr (hG 2 (by decide))).trans (hAL 2 le_rfl)
  exact nonneg_of_mul_nonneg_left h (by positivity)

/-- The support and smoothness assumptions furnish a global Lipschitz constant. -/
theorem Admissible.exists_lipschitz {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) : ∃ Lip, LipschitzWith Lip K := by
  have hs : HasCompactSupport K := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) rK) fun x hx => ?_
    by_contra hne
    apply hx
    simpa [Metric.mem_closedBall] using hK.support x hne
  exact ContDiff.lipschitzWith_of_hasCompactSupport hs hK.smooth (by simp)

/-- The quantitative Kac pressure estimate with a common range threshold
for all inverse temperatures satisfying the stated SK bounds. -/
theorem theorem_1_1_a_of_interp (hGI : GaussianInterpolation) (hP : PoissonSummation) {d : ℕ}
    (hd : 1 ≤ d)
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β P Cβ : ℝ, 1 < β → GuerraBound β P → ALFiniteSizeBound β P Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        0 ≤ P - kacPressure (kacProfile K R L) β ∧
        P - kacPressure (kacProfile K R L) β ≤ C * R ^ (-rateExponent d) := by
  obtain ⟨R₁, h₁, hscale⟩ := theorem_1_1_a_scale_proof hd
  obtain ⟨Lip, hLip⟩ := hK.exists_lipschitz
  refine ⟨R₁, h₁, ?_⟩
  intro β P Cβ hβ hG hAL
  have hC := bias_const_nonneg hG hAL
  refine ⟨Cβ + 4 * β ^ 2 * (2 * rK + 3) ^ d * Lip, ?_⟩
  intro R hR L _ hL
  have hR1 := h₁.trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨hZ, hpsd, _⟩ := lemma_2_1_psd_of_poisson hP hK hR0 L
  have hZ0 := (pow_pos hR0 d).trans_le hZ
  have hJ := sec_1_1_kacProfile_coupling_proof hK hR0 hZ0 L
  have hu := prop_2_2_of_interp hGI _ hJ hpsd β P hG
  refine ⟨sub_nonneg.mpr (hu.1.trans hu.2), ?_⟩
  let ℓ := ⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊
  obtain ⟨hℓ, hsmall, hbias, hratio⟩ := hscale R hR
  have hsize : (ℓ : ℝ) ≤ R / 4 := hsmall
  have hℓL : ℓ ≤ L := by exact_mod_cast (show (ℓ : ℝ) ≤ L by linarith only [hsize, hR0, hL])
  have hρ : ((4 * ℓ : ℕ) : ℝ) ≤ R := by push_cast; linarith only [hsize]
  have hZ' : R ^ d / 2 ≤ latticeMass K R := (half_le_self (pow_pos hR0 d).le).trans hZ
  obtain ⟨ho, ho'⟩ := lemma_2_5_proof hK Lip hLip hR1 hZ' _ hρ L
  have hr := Oscillation_rK_nonneg hK hZ0
  apply (prop_2_4_of_interp hGI hd _ hJ hβ hC hAL ℓ hℓ hℓL).trans
  calc
    _ ≤ Cβ * R ^ (-rateExponent d) +
        β ^ 2 / 4 * (2 * (2 * rK + 3) ^ d * Lip * ((4 * ℓ : ℕ) : ℝ) / R) :=
      add_le_add (mul_le_mul_of_nonneg_left hbias hC)
        (mul_le_mul_of_nonneg_left (ho.trans ho') (by positivity))
    _ = Cβ * R ^ (-rateExponent d) +
        (2 * β ^ 2 * (2 * rK + 3) ^ d * Lip) * ((ℓ : ℝ) / R) := by push_cast; ring
    _ ≤ Cβ * R ^ (-rateExponent d) +
        (2 * β ^ 2 * (2 * rK + 3) ^ d * Lip) * (2 * R ^ (-rateExponent d)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (by positivity))
    _ = _ := by ring
end KacSpinGlass
