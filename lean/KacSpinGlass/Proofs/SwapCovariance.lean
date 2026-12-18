-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapComparison
public import KacSpinGlass.Proofs.CavitySync
public import KacSpinGlass.Proofs.Translation

/-!
# Covariance response to a two-site transposition

Swapping sites in the Kac Hamiltonian changes its covariance by a
bounded multiple of the difference of two cavity covariances plus a
term controlled by the largest entry of the coupling.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

omit [AddCommGroup Λ] in
private theorem swap_sum (q f : Λ → ℝ) (x y : Λ) :
    ∑ z, (q (Equiv.swap x y z) - q z) * f z = (q y - q x) * (f x - f y) := by
  by_cases h : x = y
  · subst y; simp
  rw [Fintype.sum_eq_add x y h]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · rintro z ⟨hx, hy⟩
    rw [Equiv.swap_apply_of_ne_of_ne hx hy, sub_self, zero_mul]

private theorem swap_form {J : Λ → ℝ} (hj : IsCouplingProfile J) (q : Λ → ℝ) (x y : Λ) :
    let u := fun z => q (Equiv.swap x y z)
    let F := fun z => ∑ t, J (z-t) * q t
    (∑ z, ∑ t, J (z-t) * u z * u t) - (∑ z, ∑ t, J (z-t) * q z * q t) =
      2 * (q y - q x) * (F x - F y) + 2 * (q y - q x) ^ 2 * (J 0 - J (x-y)) := by
  intro u F
  let U := fun z => ∑ t, J (z-t) * u t
  have he (z t : Λ) : J (z-t) = J (t-z) := by rw [← hj.2.1 (z-t), neg_sub]
  have hu (z) : U z - F z = (q y - q x) * (J (z-x) - J (z-y)) := by
    exact Eq.trans (by
      unfold U F
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by unfold u; ring)
      (swap_sum q (fun t => J (z-t)) x y)
  have h₁ : (∑ z, ∑ t, J (z-t) * u z * u t) - (∑ z, ∑ t, J (z-t) * q z * u t) =
      (q y - q x) * (U x - U y) := by
    refine Eq.trans ?_ (swap_sum q U x y)
    simp only [U, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold u; ring
  have h₂ : (∑ z, ∑ t, J (z-t) * q z * u t) - (∑ z, ∑ t, J (z-t) * q z * q t) =
      (q y - q x) * (F x - F y) := by
    refine Eq.trans ?_ (swap_sum q F x y)
    simp only [F, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
    rw [he z t]
    unfold u; ring
  have hx := hu x
  have hy := hu y
  rw [sub_self] at hx
  rw [sub_self, he y x] at hy
  linear_combination h₁ + h₂ + (q y - q x) * hx - (q y - q x) * hy

def swapSpin (x y : Λ) : (Λ → Bool) ≃ (Λ → Bool) where
  toFun σ i := σ (Equiv.swap x y i)
  invFun σ i := σ (Equiv.swap x y i)
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

noncomputable def swapped (J : Λ → ℝ) (β : ℝ) (x y : Λ) :=
  fun σ => kacCoeff J β (swapSpin x y σ)

theorem swap_delta {J : Λ → ℝ} (hj : IsCouplingProfile J) (β : ℝ) (x y : Λ)
    (σ τ : Λ → Bool) :
    let u := spin (σ y) * spin (τ y) - spin (σ x) * spin (τ x)
    delta (swapped J β x y) (kacCoeff J β) σ τ =
      β ^ 2 / 2 * (u * (smoothOverlap J σ τ x - smoothOverlap J σ τ y) +
        u ^ 2 * (J 0 - J (x-y))) := by
  intro u
  change (hamCov (kacCoeff J β) (swapSpin x y σ) (swapSpin x y τ) -
    hamCov (kacCoeff J β) σ τ) / 2 = _
  rw [upperComparison_kacCov J hj.1, upperComparison_kacCov J hj.1, ← mul_sub]
  have h := swap_form hj (fun z => spin (σ z) * spin (τ z)) x y
  simp only [swapSpin, Equiv.coe_fn_mk, smoothOverlap, u]
  dsimp only at h
  rw [h]
  ring

theorem swap_diag {J : Λ → ℝ} (hj : IsCouplingProfile J) (β : ℝ) (x y : Λ)
    (σ : Λ → Bool) :
    delta (swapped J β x y) (kacCoeff J β) σ σ = 0 := by
  rw [swap_delta hj]
  simp only [← sq, upperComparison_spin_sq, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, mul_zero]

theorem swap_est {J : Λ → ℝ} (hj : IsCouplingProfile J) (β : ℝ) (x y : Λ)
    (σ τ : Λ → Bool) {m : ℝ} (hm : ∀ z, J z ≤ m) :
    |delta (swapped J β x y) (kacCoeff J β) σ τ| ≤
      β ^ 2 * (|smoothOverlap J σ τ x - smoothOverlap J σ τ y| + 2 * m) := by
  let u := spin (σ y) * spin (τ y) - spin (σ x) * spin (τ x)
  have hu : |u| ≤ 2 := by unfold u spin; split_ifs <;> norm_num
  have hu' : |u ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg u]
  have hm' : |J 0 - J (x-y)| ≤ m := by
    rw [abs_le]
    constructor <;> linarith [hm 0, hm (x-y), hj.1 0, hj.1 (x-y)]
  rw [swap_delta hj]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ β ^ 2 / 2)).trans ?_
  rw [abs_mul, abs_mul (u ^ 2)]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (mul_le_mul hu' hm' (abs_nonneg _) (by norm_num))) (by positivity : 0 ≤ β ^ 2 / 2)).trans_eq
    (by ring)

theorem swap_uniform {J : Λ → ℝ} (hj : IsCouplingProfile J) (β : ℝ) (x y : Λ)
    (σ τ : Λ → Bool) :
    |delta (swapped J β x y) (kacCoeff J β) σ τ| ≤ 4 * β ^ 2 := by
  have hm (z) : J z ≤ 1 := (Finset.single_le_sum (f := J) (fun i _ => hj.1 i)
    (Finset.mem_univ z)).trans_eq hj.2.2
  have hq (z) : |smoothOverlap J σ τ z| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hspin (v : Bool) : |spin v| = 1 := by cases v <;> norm_num [spin]
    simp only [abs_mul, hspin, abs_of_nonneg (hj.1 _), mul_one, upperComparison_rowSum, hj.2.2,
      le_refl]
  refine (swap_est hj β x y σ τ hm).trans ?_
  rw [mul_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [abs_sub (smoothOverlap J σ τ x) (smoothOverlap J σ τ y), hq x, hq y]

theorem swapped_expect (J : Λ → ℝ) (β : ℝ) (x y : Λ) {k : ℕ} (f : Tuple Λ k → ℝ) :
    expectation (swapped J β x y) f =
    expectation (kacCoeff J β) (fun s => f (fun i => swapSpin x y (s i))) := by
  unfold expectation
  rw [← mass_avg, ← mass_avg]
  exact integral_congr_ae (ae_of_all _ fun g =>
    (kacShift_gibbsAvg_comp_equiv (swapSpin x y) _ _ (fun σ => by
      change gaussHam (kacCoeff J β) g (swapSpin x y (swapSpin x y σ)) = _
      simp [swapSpin]) _ f).symm)

end KacSpinGlass.Spatial
