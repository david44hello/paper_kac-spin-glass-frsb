-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferInequality
public import KacSpinGlass.Proofs.CavitySync
public import KacSpinGlass.Proofs.SwapComparison

/-!
# From replica covariance bounds to the tilted comparison
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open MeasureTheory Spatial

variable {Λ ι κ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [Fintype κ] {k : ℕ}

noncomputable def replicas (a : (Λ → Bool) → ι → ℝ) (k : ℕ) (s : Tuple Λ k) (i : ι) :=
  ∑ j, a (s j) i

omit [Fintype Λ] [DecidableEq Λ] in
theorem ham_replicas (a : (Λ → Bool) → ι → ℝ) (g : ι → ℝ) (s : Tuple Λ k) :
    ham (replicas a k) 0 g s = ∑ i, gaussHam a g (s i) := by
  simp only [ham, replicas, Pi.zero_apply, zero_add, Finset.sum_mul, gaussHam]
  rw [Finset.sum_comm]

theorem normalizer (a : (Λ → Bool) → ι → ℝ) (g : ι → ℝ) (k : ℕ) :
    Z (ham (replicas a k) 0 g) = (Response.Z (gaussHam a g)) ^ k := by
  simp only [Z, ham_replicas, Real.exp_sum]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun x => Real.exp (gaussHam a g x))]
  simp [Response.Z]

theorem energy_replicas (a : (Λ → Bool) → ι → ℝ) (k : ℕ) :
    energy (replicas a k) 0 = (k : ℝ) * freeEnergy a := by
  simp only [energy, logPart, normalizer, Real.log_pow, integral_const_mul]
  rfl

theorem replica_prob (a : (Λ → Bool) → ι → ℝ) (s : Tuple Λ k) :
    (∫ g, prob (ham (replicas a k) 0 g) s ∂stdGaussian ι) = mass a s := by
  simp only [mass, weight, Response.prob, prob, ham_replicas, normalizer,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]

omit [Fintype Λ] [DecidableEq Λ] in
theorem replica_cov (a : (Λ → Bool) → ι → ℝ) (s t : Tuple Λ k) :
    cov (replicas a k) s t = ∑ i, ∑ j, hamCov a (s i) (t j) := by
  simp only [cov, replicas, Finset.sum_mul]
  simp only [Finset.mul_sum, hamCov]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A uniform lower bound on the two-sample covariance difference and
an upper bound in expectation for pairs of replicas under `a` suffice. -/
theorem transfer (a : (Λ → Bool) → ι → ℝ) (b : (Λ → Bool) → κ → ℝ)
    (F : Tuple Λ k → ℝ) {D E : ℝ}
    (hlo : ∀ x y, -(hamCov a x y - hamCov b x y) / 2 ≤ D)
    (hhi : ∀ i j : Fin k, ∑ s : Tuple Λ k, mass a s *
      ((hamCov a (s i) (s j) - hamCov b (s i) (s j)) / 2) ≤ E) :
    (k : ℝ) * freeEnergy a + expectation a F ≤
      energy (replicas b k) F + k ^ 2 * (D + E) := by
  let V := fun s : Tuple Λ k => (cov (replicas a k) s s - cov (replicas b k) s s) / 2
  have hd (s t : Tuple Λ k) : -(cov (replicas a k) s t - cov (replicas b k) s t) / 2 ≤
      (k : ℝ) ^ 2 * D := by
    simp only [replica_cov, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hlo (s i) (t j)).trans_eq (by simp [sq, mul_assoc])
  have he : (∑ s, mass a s * V s) ≤ (k : ℝ) ^ 2 * E := by
    simp only [V, replica_cov, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (i) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhi i j)
    refine (Finset.sum_le_sum (g := fun _ => ∑ _j : Fin k, E) fun i _ => ?_).trans_eq ?_
    · rw [Finset.sum_comm]; exact h i
    · simp [sq, mul_assoc]
  have h := (energy_lower (replicas a k) (fun s => F s - V s)).trans
    (compare (replicas a k) (replicas b k) F hd)
  simp only [energy_replicas, replica_prob, mul_sub, Finset.sum_sub_distrib] at h
  unfold expectation
  linarith only [he, h]

/-- Tilting an event with exponentially small SK probability costs a
bounded amount in the expected log partition function. -/
theorem sk_tilt (β : ℝ) (κ : Construction) (η δ C c : ℝ) (N : ℕ)
    (hsk : skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C * Real.exp (-(c * N))) :
    energy (replicas (skCoeff N β) κ.ℓ) (fun s => c * N * deviation Finset.univ κ η δ s) ≤
      (κ.ℓ : ℝ) * freeEnergy (skCoeff N β) + C := by
  refine (energy_upper _ _).trans ?_
  rw [energy_replicas]
  apply add_le_add le_rfl
  simp only [replica_prob]
  let a := skCoeff N β
  let F : Tuple (Fin N) κ.ℓ → ℝ := deviation Finset.univ κ η δ
  have hf (s) : Real.exp (c * N * F s) - 1 ≤ F s * Real.exp (c*N) := by
    unfold F deviation
    split <;> simp
  unfold skMoment at hsk
  rw [mass_avg] at hsk
  refine (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hf s) (mass_nn a s)).trans ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hsk (Real.exp_pos (c*N)).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end KacSpinGlass.Transfer
