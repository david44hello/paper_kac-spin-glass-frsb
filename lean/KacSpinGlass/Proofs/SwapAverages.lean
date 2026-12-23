-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapLimit

/-!
# From approximate permutation invariance to synchronization

Test a transposition against the product of one site value and the
difference of the two averages. Its effect on each average is bounded by
four divided by the number of sites. Averaging the resulting inequality
over the two sites gives a mean-square estimate even for overlapping windows.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] {k : ℕ}

omit [Fintype Λ] [DecidableEq Λ] in
private theorem average_le {D : Finset Λ} (hn : D.Nonempty)
    (p : Λ → ℝ) (c : ℝ) (h : ∀ x ∈ D, p x ≤ c) :
    (D.card : ℝ)⁻¹ * ∑ x ∈ D, p x ≤ c := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h)
      (by positivity : 0 ≤ (D.card : ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn.card_pos).ne']

omit [Fintype Λ] [DecidableEq Λ] in
private theorem average_gap_bound {D E : Finset Λ} (hd : D.Nonempty) (he : E.Nonempty)
    (p : Λ → ℝ) (c : ℝ) (h : ∀ x ∈ D, ∀ y ∈ E, p x - p y ≤ c) :
    (D.card : ℝ)⁻¹ * (∑ x ∈ D, p x) - (E.card : ℝ)⁻¹ * (∑ y ∈ E, p y) ≤ c := by
  rw [sub_le_iff_le_add]
  apply average_le hd
  intro x hx
  have hu := average_le he (fun y => -p y) (c - p x)
    (fun y hy => by linarith only [h x hx y hy])
  rw [Finset.sum_neg_distrib, mul_neg] at hu
  linarith

omit [Fintype Λ] [DecidableEq Λ] in
private theorem avg_abs {D : Finset Λ} (hd : D.Nonempty) (f : (Fin k → Bool) → ℝ)
    (hf : ∀ v, |f v| ≤ 1) (s : Tuple Λ k) : |siteAvg D f s| ≤ 1 := by
  unfold siteAvg
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (D.card : ℝ)⁻¹)).trans
    (average_le hd _ _ fun _ _ => hf _)

private theorem site_swap (D : Finset Λ) (f : (Fin k → Bool) → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (x y : Λ) (s : Tuple Λ k) :
    |siteAvg D f (fun i => swapSpin x y (s i)) - siteAvg D f s| ≤ 4 / D.card := by
  let F := fun z => f fun i => s i z
  have hu := FiniteAlgebra_swap_sum F x y
  have h : |F x - F y| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))
  unfold siteAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ)⁻¹), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_univ_sum_of_nonneg (fun z => abs_nonneg
      (F (Equiv.swap x y z) - F z))).trans ?_
  rw [hu]
  linarith

theorem exp_sub (a : (Λ → Bool) → ι → ℝ) (f g : Tuple Λ k → ℝ) {C : ℝ}
    (h : ∀ s, f s - g s ≤ C) : expectation a f - expectation a g ≤ C := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  have hh (s) : mass a s * f s - mass a s * g s ≤ mass a s * C := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (h s) (mass_nn _ _)
  exact (Finset.sum_le_sum fun s _ => hh s).trans_eq (by rw [← Finset.sum_mul, mass_sum, one_mul])

private theorem expected_average (a : (Λ → Bool) → ι → ℝ) (D : Finset Λ)
    (f : (Fin k → Bool) → ℝ) (G : Tuple Λ k → ℝ) :
    expectation a (fun s => siteAvg D f s * G s) =
      (D.card : ℝ)⁻¹ * ∑ x ∈ D, expectation a (fun s => f (fun i => s i x) * G s) := by
  simp only [expectation, siteAvg, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem synchronize (a : (Λ → Bool) → ι → ℝ) (f : (Fin k → Bool) → ℝ) (hf : ∀ v, |f v| ≤ 1)
    {D E : Finset Λ} (hd : D.Nonempty) (he : E.Nonempty) {ε : ℝ}
    (hs : ∀ x ∈ D, ∀ y ∈ E, ∀ F : Tuple Λ k → ℝ, (∀ s, |F s| ≤ 1) →
      |expectation a (fun s => F (fun i => swapSpin x y (s i))) - expectation a F| ≤ ε) :
    expectation a (fun s => (siteAvg D f s - siteAvg E f s) ^ 2) ≤
      2 * ε + (4 / D.card + 4 / E.card) := by
  let G := fun s => siteAvg D f s - siteAvg E f s
  let F := fun (x : Λ) (s : Tuple Λ k) => f (fun i => s i x) * G s
  have hf' (x) (s) : |F x s / 2| ≤ 1 := by
    unfold F
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans ?_
    exact (abs_sub _ _).trans ((add_le_add (avg_abs hd f hf s)
      (avg_abs he f hf s)).trans_eq (by norm_num))
  have hex : expectation a (fun s => (siteAvg D f s - siteAvg E f s) ^ 2) =
      (D.card : ℝ)⁻¹ * (∑ x ∈ D, expectation a (F x)) -
      (E.card : ℝ)⁻¹ * (∑ y ∈ E, expectation a (F y)) := by
    unfold F
    rw [← expected_average a D f G, ← expected_average a E f G]
    unfold expectation G
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hex]
  refine average_gap_bound hd he (fun x => expectation a (F x)) _ ?_
  intro x hx y hy
  let π : Tuple Λ k → Tuple Λ k := fun s i => swapSpin x y (s i)
  have h₁ : expectation a (F x) - expectation a (fun s => F x (π s)) ≤ 2 * ε := by
    have h := hs x hx y hy (fun s => F x s / 2) (hf' x)
    have div (H : Tuple Λ k → ℝ) :
        expectation a (fun s => H s / 2) = expectation a H / 2 := by
      simp only [expectation, Finset.sum_div, mul_div_assoc]
    rw [div (fun s => F x (π s)), div (F x)] at h
    linarith only [abs_le.mp h]
  have h₂ : expectation a (fun s => F x (π s)) - expectation a (F y) ≤
      4 / D.card + 4 / E.card := by
    apply exp_sub
    intro s
    have hxy : (fun i => π s i x) = fun i => s i y := by simp [π, swapSpin]
    unfold F
    rw [hxy, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans ?_
    unfold G π
    rw [show ∀ a b c d : ℝ, a - b - (c - d) = a - c - (b - d) by intros; ring]
    exact (abs_sub _ _).trans (add_le_add (site_swap D f hf x y s) (site_swap E f hf x y s))
  linarith only [h₁, h₂]

end KacSpinGlass.Spatial
