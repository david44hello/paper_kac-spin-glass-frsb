-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.Interpolation
public import KacSpinGlass.Proofs.BlockInterpolation
public import Mathlib.Analysis.Subadditive

/-!
# Thermodynamic limit of the zero-field SK pressure

Splitting the sites into two nonempty sets gives a superadditive expected
log partition function by Gaussian interpolation. Interpolating against
the zero Hamiltonian gives a linear upper bound. Fekete's lemma supplies
the limiting pressure and the finite-size upper comparison at that limit.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

open Filter Topology
namespace SK

private theorem gap {N : ℕ} (h : 0 < N) (β : ℝ) (σ τ : Fin N → Bool) :
    hamCov (skCoeff N β) σ σ - hamCov (skCoeff N β) σ τ =
      β ^ 2 / 2 * (N - (∑ i, spin (σ i) * spin (τ i)) ^ 2 / (N : ℝ)) := by
  rw [upperComparison_skCov_sq, upperComparison_skCov_sq]
  simp only [upperComparison_spin_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

private theorem zero_field (N : ℕ) :
    freeEnergy (fun (_ : Fin N → Bool) (_ : Unit) => (0 : ℝ)) = N * Real.log 2 := by
  have := upperComparison_isProbabilityMeasure Unit
  simp [freeEnergy, gaussHam, Real.log_pow]

theorem upper (N : ℕ) (β : ℝ) : skPressure N β ≤ Real.log 2 + β ^ 2 / 4 := by
  by_cases h : N = 0
  · simp only [h, skPressure, Nat.cast_zero, inv_zero, zero_mul]
    positivity
  have hn : (0 : ℝ) < N := by positivity
  let a := fun (_ : Fin N → Bool) (_ : Unit) => (0 : ℝ)
  have hgap (σ τ : Fin N → Bool) : -(β ^ 2 / 2) * N ≤
      (hamCov a σ σ - hamCov (skCoeff N β) σ σ) -
      (hamCov a σ τ - hamCov (skCoeff N β) σ τ) := by
    have hz (u v) : hamCov a u v = 0 := by simp [hamCov, a]
    rw [hz, hz]
    have he := gap (Nat.pos_of_ne_zero h) β σ τ
    have ht : 0 ≤ β ^ 2 / 2 * ((∑ i, spin (σ i) * spin (τ i)) ^ 2 / (N : ℝ)) := by positivity
    linarith only [he, ht]
  have he := Block.freeEnergy_ge a (skCoeff N β) eq_11_gaussian_interpolation_proof _ hgap
  unfold a at he
  rw [zero_field] at he
  rw [skPressure, inv_mul_le_iff₀ hn]
  linarith only [he]

private theorem two_means (X Y : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (X + Y) ^ 2 / ((m : ℝ) + n) ≤ X ^ 2 / m + Y ^ 2 / n := by
  field_simp
  nlinarith only [sq_nonneg (X * n - Y * m)]

private theorem join (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (β : ℝ) :
    freeEnergy (skCoeff m β) + freeEnergy (skCoeff n β) ≤ freeEnergy (skCoeff (m+n) β) := by
  let size : Bool → ℕ := fun b => cond b m n
  have hsize (b) : 0 < size b := by cases b; exact hn; exact hm
  let e : (Σ b, Fin (size b)) ≃ Fin (m+n) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, size])
  let A := skCoeff (m+n) β
  let B := Block.coeff size e β
  have hc (σ τ : Fin (m+n) → Bool) :
      0 ≤ (hamCov A σ σ - hamCov B σ σ) - (hamCov A σ τ - hamCov B σ τ) := by
    let q := fun i => spin (σ i) * spin (τ i)
    let Q := fun b => ∑ i : Fin (size b), q (e ⟨b, i⟩)
    have hsum : ∑ i, q i = Q true + Q false := by
      rw [← e.sum_comp q, Fintype.sum_sigma, Fintype.sum_bool]
    have hblocks :
        hamCov B σ σ - hamCov B σ τ =
          ∑ b, β ^ 2 / 2 * (size b - Q b ^ 2 / (size b : ℝ)) := by
      unfold hamCov
      rw [Fintype.sum_sigma, Fintype.sum_sigma (α := fun b => SKPairs (size b)),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => gap (hsize b) β
        (fun i => σ (e ⟨b,i⟩)) (fun i => τ (e ⟨b,i⟩))
    have htotal : hamCov A σ σ - hamCov A σ τ =
        β ^ 2 / 2 * ((m : ℝ) + n - (Q true + Q false) ^ 2 / ((m : ℝ) + n)) := by
      rw [← hsum, ← Nat.cast_add]
      exact gap (by omega) β σ τ
    rw [Fintype.sum_bool] at hblocks
    change hamCov B σ σ - hamCov B σ τ =
      β ^ 2 / 2 * (m - Q true ^ 2 / (m : ℝ)) +
      β ^ 2 / 2 * (n - Q false ^ 2 / (n : ℝ)) at hblocks
    have hq := mul_le_mul_of_nonneg_left (two_means (Q true) (Q false) hm hn) (sq_nonneg β)
    linarith only [hq, htotal, hblocks]
  have h := Block.freeEnergy_ge A B eq_11_gaussian_interpolation_proof 0 hc
  rw [zero_div, sub_nonneg] at h
  unfold B at h
  rw [Block.energy_eq, Fintype.sum_bool] at h
  exact h

theorem subadditive (β : ℝ) : Subadditive (fun n => -freeEnergy (skCoeff n β)) := by
  have hz : freeEnergy (skCoeff 0 β) = 0 := by
    have h (g : SKPairs 0 → ℝ) (σ : Fin 0 → Bool) : gaussHam (skCoeff 0 β) g σ = 0 := by
      exact Finset.sum_eq_zero fun p _ => Fin.elim0 p.val.1
    simp [freeEnergy, h]
  intro m n
  by_cases hm : m = 0
  · subst m
    rw [Nat.zero_add]
    simp [hz]
  by_cases hn : n = 0
  · subst n
    simp [hz]
  linarith only [join m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) β]

theorem limit (β : ℝ) :
    Tendsto (fun N => skPressure N β) atTop
      (𝓝 (limUnder atTop (fun N => skPressure N β))) ∧
    GuerraBound β (limUnder atTop (fun N => skPressure N β)) := by
  let F := fun n => -freeEnergy (skCoeff n β)
  have hF : Subadditive F := subadditive β
  have he (n : ℕ) : F n / n = -skPressure n β := by simp [F, skPressure, div_eq_inv_mul]
  have hb : BddBelow (Set.range (fun n => F n / (n : ℝ))) := by
    refine ⟨-(Real.log 2 + β ^ 2 / 4), ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [he]
    exact neg_le_neg (upper n β)
  have ht : Tendsto (fun N => skPressure N β) atTop (𝓝 (-hF.lim)) := by
    simpa only [he, neg_neg] using (hF.tendsto_lim hb).neg
  rw [ht.limUnder_eq]
  refine ⟨ht, fun n hn => ?_⟩
  have h := hF.lim_le_div hb (by omega : n ≠ 0)
  rw [he] at h
  linarith

end SK
end KacSpinGlass
