-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferGeometry

/-!
# Expected covariance cost from uniform cavity synchronization
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Spatial

variable {d L W : ℕ} [NeZero L] {B T : Type} [Fintype B] [DecidableEq B]
    [Fintype T] (e : Layout (Torus d L) B T (W ^ d))

variable {J : Torus d L → ℝ} {β u : ℝ}

def Close (J : Torus d L → ℝ) (W : ℕ) (β u : ℝ) : Prop :=
  ∀ o : Torus d L, ∀ x ∈ cube o W,
    (kacPairMean J β fun σ τ =>
      (smoothOverlap J σ τ x - overlap (cube o W) σ τ) ^ 2) ≤ u ^ 2

omit [DecidableEq B] [Fintype B] [Fintype T] [NeZero L] in
theorem avg_eq (b : B) (o : Torus d L)
    (ho : ∀ f : Torus d L → ℝ, ∑ i, f (loc e b i) = ∑ x ∈ cube o W, f x)
    (hl : W ≤ L) (σ τ : Torus d L → Bool) :
    average e (fun x => spin (σ x) * spin (τ x)) b = overlap (cube o W) σ τ := by
  rw [average, ho (fun x => spin (σ x) * spin (τ x)), overlap, card_cube _ hl]

private theorem spin_abs (a b : Bool) : |spin a * spin b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [spin]

private theorem field_bound (hj : IsCouplingProfile J) (q : Torus d L → ℝ)
    (hq : ∀ x, |q x| ≤ 1) (x : Torus d L) : |field J q x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (y) : |J (x-y) * q y| ≤ J (x-y) := by
    rw [abs_mul, abs_of_nonneg (hj.1 _)]
    exact mul_le_of_le_one_right (hj.1 _) (hq y)
  exact (Finset.sum_le_sum fun _ _ => h _).trans_eq (FiniteAlgebra_row_sum J hj.2.2 x)

omit [DecidableEq B] [Fintype B] [Fintype T] in
private theorem close_site (hj : IsCouplingProfile J) (hW : 0 < W) (hl : W ≤ L)
    (he : Regular e W) (hu : 0 < u) (hc : Close J W β u)
    (b : B) (x : Fin (W ^ d)) {k : ℕ} (i j : Fin k) :
    let a := kacCoeff J β
    let z := loc e b x
    let q := fun (s : Tuple (Torus d L) k) y => spin (s i y) * spin (s j y)
    ∑ s, mass a s * (q s z * (field J (q s) z - average e (q s) b)) ≤ u := by
  intro a z q
  have hd (s : Tuple (Torus d L) k) : |q s z| ≤ 1 := spin_abs _ _
  let g := fun σ τ => smoothOverlap J σ τ z -
    average e (fun y => spin (σ y) * spin (τ y)) b
  have hh : ∑ s : Tuple (Torus d L) k, mass a s * g (s i) (s j) ^ 2 ≤ u ^ 2 := by
    by_cases h : i = j
    · have hdiag (σ : Torus d L → Bool) : g σ σ = 0 := by
        have hV : (0 : ℝ) < ((W ^ d : ℕ) : ℝ) := by positivity
        simp only [g, smoothOverlap, upperComparison_spin_mul_self, mul_one,
          FiniteAlgebra_row_sum J hj.2.2, average, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel₀ hV.ne', sub_self]
      subst j
      simpa only [hdiag, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] using
        (sq_nonneg u)
    obtain ⟨o, ho⟩ := he b
    have hz : z ∈ cube o W := by
      by_contra hn
      let F := fun y : Torus d L => if y = z then (1 : ℝ) else 0
      have hsum : ∑ i, F (loc e b i) = 0 := by
        rw [ho]
        exact Finset.sum_eq_zero fun y hy => by
          have hne : y ≠ z := fun h => hn (h ▸ hy)
          simp [F, hne]
      have h₁ := Finset.single_le_sum (f := fun i => F (loc e b i))
        (fun i _ => by unfold F; split <;> norm_num) (Finset.mem_univ x)
      rw [hsum] at h₁
      norm_num [F,z] at h₁
    rw [mass_pair a (fun σ τ => g σ τ ^ 2) h]
    simp only [g, avg_eq e b o ho hl]
    exact hc o z hz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * u)
  rw [Finset.mul_sum]
  have H (s : Tuple (Torus d L) k) :
      2*u * (mass a s * (q s z * (field J (q s) z - average e (q s) b))) ≤
        mass a s * (g (s i) (s j) ^ 2 + u ^ 2) := by
    have hh' : q s z * g (s i) (s j) ≤ |g (s i) (s j)| := by
      exact (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hd s))
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mass_nn _ _)
    refine (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 2*u)).trans ?_
    nlinarith only [sq_nonneg (|g (s i) (s j)| - u), sq_abs (g (s i) (s j))]
  refine (Finset.sum_le_sum fun s _ => H s).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass_sum, one_mul]
  linarith only [hh]

omit [DecidableEq B] in
theorem hi_cost (hj : IsCouplingProfile J) (hW : 0 < W) (hl : W ≤ L)
    (he : Regular e W) (hu : 0 < u) (hc : Close J W β u) {k : ℕ} (i j : Fin k) :
    let a := kacCoeff J β
    ∑ s : Tuple (Torus d L) k, mass a s *
      ((hamCov a (s i) (s j) - hamCov (block e β) (s i) (s j)) / 2) ≤
      β ^ 2 / 4 * (Fintype.card B * (W : ℝ) ^ d * u + Fintype.card T + Fintype.card B) := by
  intro a
  let q := fun (s : Tuple (Torus d L) k) y => spin (s i y) * spin (s j y)
  let f := fun s z => q s z * field J (q s) z
  let g := fun s b x => q s (loc e b x) * (field J (q s) (loc e b x) - average e (q s) b)
  have heq (s) : form J (q s) - blocks e (q s) =
      (∑ b, ∑ x, g s b x) + ∑ t, f s (e (.inr t)) := by
    rw [form, sites e, blocks_eq, add_sub_right_comm]
    simp only [g, f, mul_sub, Finset.sum_sub_distrib]
  have hb : (∑ s, mass a s * ∑ b, ∑ x, g s b x) ≤ Fintype.card B * (W : ℝ) ^ d * u := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (b : B) : ∑ s, ∑ x, mass a s * g s b x ≤ ∑ _x : Fin (W ^ d), u := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => close_site e hj hW hl he hu hc b x i j
    exact (Finset.sum_le_sum fun b _ => h b).trans_eq (by simp [mul_assoc])
  have hr : (∑ s, mass a s * ∑ t, f s (e (.inr t))) ≤ (Fintype.card T : ℝ) := by
    have h (s z) : f s z ≤ 1 := by
      unfold f
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (spin_abs _ _)).trans
        (field_bound hj (q s) (fun _ => spin_abs _ _) z)
    refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => h s (e (.inr t))) (mass_nn a s)).trans_eq ?_
    rw [← Finset.sum_mul, mass_sum]
    simp
  have h := add_le_add hb hr
  unfold a q at *
  simp only [cov_change e hj hW, heq, mul_left_comm (mass _ _) (β ^ 2 / 4), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass_sum, one_mul]
  exact add_le_add h le_rfl

end KacSpinGlass.Transfer
