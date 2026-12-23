-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.SKLimit
public import KacSpinGlass.Proofs.SKLimit
public import KacSpinGlass.Proofs.Poisson
public import KacSpinGlass.Proofs.PressureRate

/-!
# Pressure convergence to the SK thermodynamic limit

The power-law rate takes the finite-size bias estimate for the SK model as
input. Qualitative convergence needs no such input. First choose a block
size large enough for the limiting SK pressure to approximate every larger
block pressure, then take the range large enough to control oscillation.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

open Filter Topology

/-- The thermodynamic limit exists and bounds the pressure from above
at every positive system size. -/
theorem sec_1_1_sk_limit_proof (β : ℝ) :
    Tendsto (fun N : ℕ => skPressure N β) atTop (𝓝 (skLimit β)) ∧
      ∀ N : ℕ, 1 ≤ N → skPressure N β ≤ skLimit β :=
  SK.limit β

/-- The two-sided rate with only the SK bias estimate as input. -/
theorem theorem_1_1_a_proof {d : ℕ} (hd : 1 ≤ d)
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        0 ≤ skLimit β - kacPressure (kacProfile K R L) β ∧
        skLimit β - kacPressure (kacProfile K R L) β ≤ C * R ^ (-rateExponent d) := by
  obtain ⟨R₁, h₁, h⟩ :=
    theorem_1_1_a_of_interp eq_11_gaussian_interpolation_proof lemma_2_1_poisson_summation_proof hd
        hK
  exact ⟨R₁, h₁, fun β Cβ hβ hAL => h β (skLimit β) Cβ hβ (SK.limit β).2 hAL⟩

private theorem uniform_block_lower {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {J : Torus d L → ℝ} (hJ : IsCouplingProfile J) {β Q : ℝ}
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) (hQ : ∀ N ≥ ℓ, Q ≤ skPressure N β) :
    Q - kacPressure J β ≤ β ^ 2 / 4 * omegaTorus J (4 * ℓ) := by
  obtain ⟨n, e, hsize, hnear⟩ := Block.partition hℓ hℓL d
  have hmin (b) : ℓ ≤ n b := (Nat.le_self_pow (by omega) ℓ).trans (hsize b)
  have hn (b) : 0 < n b := hℓ.trans_le (hmin b)
  have hgap := Block.gap_ge e hn hnear J hJ β
  have hcomp := Block.freeEnergy_ge _ _ eq_11_gaussian_interpolation_proof _ hgap
  have hb : Fintype.card (Torus d L) * Q ≤ freeEnergy (Block.coeff n e β) := by
    rw [Block.size_eq e, Finset.sum_mul, Block.energy_eq]
    refine Finset.sum_le_sum fun b _ => ?_
    exact (le_inv_mul_iff₀ (Nat.cast_pos.mpr (hn b) : (0 : ℝ) < n b)).mp (hQ _ (hmin b))
  have hN : (0 : ℝ) < Fintype.card (Torus d L) := by positivity
  unfold kacPressure
  rw [sub_le_comm, ← div_eq_inv_mul, le_div_iff₀ hN]
  linarith only [hcomp, hb]

/-- Convergence with no assumed rate, uniform over all `L ≥ R` and valid
at every fixed real inverse temperature. -/
theorem theorem_1_1_a_convergence_proof {d : ℕ} (hd : 1 ≤ d)
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) (β : ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      0 ≤ skLimit β - kacPressure (kacProfile K R L) β ∧
      skLimit β - kacPressure (kacProfile K R L) β ≤ ε := by
  obtain ⟨ht, hg⟩ := sec_1_1_sk_limit_proof β
  have hclose : ∀ᶠ n : ℕ in atTop, skLimit β - ε/2 ≤ skPressure n β :=
    (ht.eventually (lt_mem_nhds (show skLimit β - ε/2 < skLimit β by linarith))).mono
      fun _ h => le_of_lt h
  obtain ⟨ℓ, hblock⟩ := eventually_atTop.1 (hclose.and (eventually_ge_atTop 1))
  have hℓ : 0 < ℓ := (hblock _ le_rfl).2
  obtain ⟨Lip, hLip⟩ := hK.exists_lipschitz
  let B : ℝ := β ^ 2 / 4 * (2 * (2 * rK + 3) ^ d * Lip * ((4 * ℓ : ℕ) : ℝ))
  have hρ1 : (1 : ℝ) ≤ ((4 * ℓ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4 * ℓ by omega)
  refine ⟨max ((4 * ℓ : ℕ) : ℝ) (B / (ε/2)), hρ1.trans (le_max_left _ _), ?_⟩
  intro R hR L _ hL
  obtain ⟨hρ, hB⟩ := max_le_iff.mp hR
  have hR1 := hρ1.trans hρ
  have hR0 := zero_lt_one.trans_le hR1
  obtain ⟨hZ, hpsd, _⟩ := lemma_2_1_psd_of_poisson lemma_2_1_poisson_summation_proof hK hR0 L
  have hJ := sec_1_1_kacProfile_coupling_proof hK hR0 ((pow_pos hR0 d).trans_le hZ) L
  have hu := prop_2_2_of_interp eq_11_gaussian_interpolation_proof _ hJ hpsd β (skLimit β) hg
  refine ⟨sub_nonneg.mpr (hu.1.trans hu.2), ?_⟩
  have hℓL : ℓ ≤ L := by
    have : 4 * ℓ ≤ L := by exact_mod_cast hρ.trans hL
    omega
  have hb := uniform_block_lower hd hJ ℓ hℓ hℓL (fun n hn => (hblock n hn).1)
  have hZ' : R ^ d / 2 ≤ latticeMass K R := (half_le_self (pow_pos hR0 d).le).trans hZ
  obtain ⟨ho, ho'⟩ := lemma_2_5_proof hK Lip hLip hR1 hZ' _ hρ L
  have hsmall : β ^ 2 / 4 * omegaTorus (kacProfile K R L) (4 * ℓ) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (ho.trans ho') (by positivity : 0 ≤ β ^ 2 / 4)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hR0, mul_comm (ε/2)]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp hB
  linarith only [hb, hsmall]
end KacSpinGlass
