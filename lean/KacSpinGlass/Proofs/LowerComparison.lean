-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.BlockEnergy
public import KacSpinGlass.Proofs.BlockBound
public import KacSpinGlass.Proofs.BlockInterpolation

/-!
# The quantitative Franz–Toninelli lower comparison

Use the SK normalization on unordered pairs in each block. In the covariance
gap the diagonal correction cancels separately on every block. After
interpolation, the finite-size bound applies to each block at its own size.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Block

variable {B : Type} [Fintype B] {n : B → ℕ}
  {d L ℓ ρ : ℕ} [NeZero L] (e : (Σ b, Fin (n b)) ≃ Torus d L)

include e in
theorem size_eq : (Fintype.card (Torus d L) : ℝ) = ∑ b, (n b : ℝ) := by
  simpa using sum_sites e (fun _ => 1)

private theorem sk_gap {N : ℕ} (h : 0 < N) (β : ℝ) (σ τ : Fin N → Bool) :
    hamCov (skCoeff N β) σ σ - hamCov (skCoeff N β) σ τ =
      β ^ 2 / 2 * (N - (∑ i, spin (σ i) * spin (τ i)) ^ 2 / (N : ℝ)) := by
  rw [upperComparison_skCov_sq, upperComparison_skCov_sq]
  simp only [upperComparison_spin_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

theorem block_gap (hn : ∀ b, 0 < n b) (β : ℝ) (σ τ : Torus d L → Bool) :
    hamCov (coeff n e β) σ σ - hamCov (coeff n e β) σ τ =
      β ^ 2 / 2 * (Fintype.card (Torus d L) -
        ∑ b, (∑ i : Fin (n b), spin (σ (e ⟨b,i⟩)) * spin (τ (e ⟨b,i⟩))) ^ 2 / (n b : ℝ)) := by
  rw [size_eq e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold hamCov
  rw [Fintype.sum_sigma, Fintype.sum_sigma (α := fun b => SKPairs (n b)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ =>
    sk_gap (hn b) β (fun i => σ (e ⟨b,i⟩)) (fun i => τ (e ⟨b,i⟩))

theorem gap_ge (hn : ∀ b, 0 < n b) (hnear : Near n e ρ) (J : Torus d L → ℝ)
    (hJ : IsCouplingProfile J) (β : ℝ) (σ τ : Torus d L → Bool) :
    -(β ^ 2 / 2) * (Fintype.card (Torus d L) : ℝ) * omegaTorus J ρ ≤
      (hamCov (kacCoeff J β) σ σ - hamCov (coeff n e β) σ σ) -
      (hamCov (kacCoeff J β) σ τ - hamCov (coeff n e β) σ τ) := by
  let q := fun x => spin (σ x) * spin (τ x)
  have hq (x) : |q x| ≤ 1 := by
    unfold q
    cases σ x <;> cases τ x <;> simp [spin]
  have hd : hamCov (kacCoeff J β) σ σ = β ^ 2 / 2 * Fintype.card (Torus d L) := by
    rw [upperComparison_kacCov J hJ.1]
    simp [upperComparison_spin_mul_self, sum_rows, hJ.2.2]
  have h := mul_le_mul_of_nonneg_left (quadratic e hn hnear J hJ q hq) (sq_nonneg β)
  unfold q at h
  rw [hd, upperComparison_kacCov J hJ.1]
  linarith only [h, block_gap e hn β σ τ]

variable [DecidableEq B]

private theorem sk_bias {β P C : ℝ} (hC : 0 ≤ C) (hAL : ALFiniteSizeBound β P C)
    (hℓ : 0 < ℓ) (N : ℕ) (hN : 2 ≤ N) (hsize : ℓ ^ d ≤ N) :
    N * (P - C * (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ))) ≤ freeEnergy (skCoeff N β) := by
  have hscale : (N : ℝ) ^ (-(7 / 10 : ℝ)) ≤ (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ)) := by
    rw [show -(7 * d / 10 : ℝ) = d * (-(7 / 10 : ℝ)) by ring,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hsize) (by norm_num)
  have h := (hAL N hN).trans (mul_le_mul_of_nonneg_left hscale hC)
  unfold skPressure at h
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [← le_div_iff₀' hn, div_eq_inv_mul (freeEnergy _)]
  exact sub_le_comm.mp h

theorem energy_ge {β P C : ℝ} (hC : 0 ≤ C) (hAL : ALFiniteSizeBound β P C)
    (hℓ : 2 ≤ ℓ) (hsize : ∀ b, ℓ ^ d ≤ n b) (hn : ∀ b, 2 ≤ n b) :
    Fintype.card (Torus d L) * (P - C * (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ))) ≤
      freeEnergy (coeff n e β) := by
  rw [size_eq e, Finset.sum_mul, energy_eq]
  exact Finset.sum_le_sum fun b _ => sk_bias hC hAL (by omega) _ (hn b) (hsize b)

end Block

/-- Lower pressure bound by comparison with independent block SK systems. -/
theorem prop_2_4_of_interp (hGI : GaussianInterpolation) {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    (J : Torus d L → ℝ) (hJ : IsCouplingProfile J) {β P C : ℝ} (_hβ : 1 < β) (hC : 0 ≤ C)
    (hAL : ALFiniteSizeBound β P C) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    P - kacPressure J β ≤
      C * (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ)) + β ^ 2 / 4 * omegaTorus J (4 * ℓ) := by
  obtain ⟨n, e, hsize, hnear⟩ := Block.partition (by omega : 0 < ℓ) hℓL d
  have hn (b) : 2 ≤ n b := hℓ.trans ((Nat.le_self_pow (by omega) ℓ).trans (hsize b))
  have hgap := Block.gap_ge e (fun b => lt_of_lt_of_le (by decide : 0 < 2) (hn b)) hnear J hJ β
  have hcomp := Block.freeEnergy_ge (kacCoeff J β) (Block.coeff n e β) hGI _ hgap
  have hb := Block.energy_ge e hC hAL hℓ hsize hn
  have hN : (0 : ℝ) < Fintype.card (Torus d L) := by positivity
  unfold kacPressure
  rw [sub_le_comm, ← div_eq_inv_mul, le_div_iff₀ hN]
  linarith only [hcomp, hb]
end KacSpinGlass
