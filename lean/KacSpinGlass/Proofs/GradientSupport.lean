-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.GaussianResponse
public import KacSpinGlass.Proofs.UpperComparison

/-!
# Supporting plane in the Gaussian coefficients

The relative entropy inequality on the finite configuration set gives
a supporting plane at each fixed realization of the disorder. Averaging
and using Gaussian integration by parts gives the covariance expression.
For the Kac Hamiltonian the coefficientwise square roots can vanish.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Response

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]

private theorem support_finite (A B : (S → Bool) → ℝ) :
    ∑ σ, prob A σ * (B σ - A σ) ≤ Real.log (Z B) - Real.log (Z A) := by
  have hp (σ : S → Bool) :
      prob A σ * (B σ - A σ) ≤ prob B σ - prob A σ +
        prob A σ * (Real.log (Z B) - Real.log (Z A)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (prob_pos B σ) (prob_pos A σ))
    rw [Real.log_div (prob_pos B σ).ne' (prob_pos A σ).ne'] at h
    have hl (H : (S → Bool) → ℝ) : Real.log (prob H σ) = H σ - Real.log (Z H) := by
      rw [prob, Real.log_div (Real.exp_pos _).ne' (Z_pos H).ne', Real.log_exp]
    rw [hl, hl, le_sub_iff_add_le, le_div_iff₀ (prob_pos A σ)] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hp σ)
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    prob_sum, sub_self, zero_add, one_mul] using hs

theorem support (a b : (S → Bool) → ι → ℝ) :
    ∫ g, gibbsPair (gaussHam a g) (covTest a (b - a)) ∂stdGaussian ι ≤
      freeEnergy b - freeEnergy a := by
  rw [← slope_eq]
  change _ ≤ (∫ g, Block.logZ b g ∂stdGaussian ι) - ∫ g, Block.logZ a g ∂stdGaussian ι
  rw [← integral_sub (Block.logZ_integrable b) (Block.logZ_integrable a)]
  refine integral_mono (slope_int a (b - a))
    ((Block.logZ_integrable b).sub (Block.logZ_integrable a)) fun g => ?_
  have hh (σ : S → Bool) : gaussHam (b - a) g σ = gaussHam b g σ - gaussHam a g σ := by
    simp only [gaussHam, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  unfold slope
  simp_rw [hh]
  exact support_finite _ _

private theorem bond_coef (J H : ℝ) (hJ : 0 ≤ J) (hH : 0 ≤ H) (β u v : ℝ)
    (hu : u ^ 2 = 1) :
    (β * Real.sqrt (H / 2) * u - β * Real.sqrt (J / 2) * u) *
      (β * Real.sqrt (J / 2) * u - β * Real.sqrt (J / 2) * v) =
    β ^ 2 / 4 * (H - J - (Real.sqrt H - Real.sqrt J) ^ 2) * (1 - u * v) := by
  have he : (Real.sqrt (H / 2) - Real.sqrt (J / 2)) * Real.sqrt (J / 2) =
      (H - J - (Real.sqrt H - Real.sqrt J) ^ 2) / 4 := by
    rw [Real.sqrt_div hH, Real.sqrt_div hJ, ← sub_div, div_mul_div_comm, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [Real.sq_sqrt hH, Real.sq_sqrt hJ]
  calc
    _ = β ^ 2 * ((Real.sqrt (H / 2) - Real.sqrt (J / 2)) * Real.sqrt (J / 2)) *
        (u ^ 2 - u * v) := by ring
    _ = _ := by rw [he, hu]; ring

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]

def test (x y : Λ) (σ τ : Λ → Bool) : ℝ :=
  1 - spin (σ x) * spin (τ x) * (spin (σ y) * spin (τ y))

omit [AddCommGroup Λ] [Fintype Λ] in
theorem test_range (x y : Λ) (σ τ : Λ → Bool) : 0 ≤ test x y σ τ ∧ test x y σ τ ≤ 2 := by
  unfold test
  cases σ x <;> cases τ x <;> cases σ y <;> cases τ y <;> norm_num [spin]

theorem kac_response (J H : Λ → ℝ) (hJ : IsCouplingProfile J) (hH : IsCouplingProfile H)
    (β : ℝ) (σ τ : Λ → Bool) :
    covTest (kacCoeff J β) (kacCoeff H β - kacCoeff J β) σ τ =
      ∑ x, ∑ y, β ^ 2 / 4 * (H (x-y) - J (x-y) -
         (Real.sqrt (H (x-y)) - Real.sqrt (J (x-y))) ^ 2) * test x y σ τ := by
  rw [covTest, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hs : (spin (σ x) * spin (σ y)) ^ 2 = 1 := by simp [mul_pow, upperComparison_spin_sq]
  simpa only [Pi.sub_apply, kacCoeff, test, mul_assoc, mul_left_comm, mul_comm] using
    bond_coef _ _ (hJ.1 (x - y)) (hH.1 (x - y)) β _ (spin (τ x) * spin (τ y)) hs

theorem pair_range [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (x y : Λ) :
    let A := ∫ g, gibbsPair (gaussHam (kacCoeff J β) g) (test x y) ∂stdGaussian (Λ × Λ)
    0 ≤ A ∧ A ≤ 2 := by
  have : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := upperComparison_isProbabilityMeasure _
  have hH (H : (Λ → Bool) → ℝ) :
      0 ≤ gibbsPair H (test x y) ∧ gibbsPair H (test x y) ≤ 2 := by
    rw [pair_eq]
    have hn (σ τ : Λ → Bool) := mul_nonneg (prob_pos H σ).le (prob_pos H τ).le
    constructor
    · exact Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ =>
        mul_nonneg (hn σ τ) (test_range x y σ τ).1
    · calc
        _ ≤ ∑ σ, ∑ τ, prob H σ * prob H τ * 2 := Finset.sum_le_sum fun σ _ =>
          Finset.sum_le_sum fun τ _ =>
            mul_le_mul_of_nonneg_left (test_range x y σ τ).2 (hn σ τ)
        _ = 2 := by simp only [← Finset.sum_mul, ← Finset.mul_sum, prob_sum, mul_one, one_mul]
  refine ⟨integral_nonneg fun g => (hH _).1, ?_⟩
  have h := integral_mono (pair_int (kacCoeff J β) (test x y)) (integrable_const (2 : ℝ))
    (fun g => (hH _).2)
  rwa [integral_const, probReal_univ, one_smul] at h

omit [AddCommGroup Λ] in
theorem linear_pair [DecidableEq Λ] (a : (Λ → Bool) → ι → ℝ) (W : Λ → Λ → ℝ) :
    (∫ g, gibbsPair (gaussHam a g) (fun σ τ => ∑ x, ∑ y, W x y * test x y σ τ)
      ∂stdGaussian ι) =
    ∑ x, ∑ y, W x y * ∫ g, gibbsPair (gaussHam a g) (test x y) ∂stdGaussian ι := by
  have lin (H : (Λ → Bool) → ℝ) (I : Type) [Fintype I]
      (f : I → (Λ → Bool) → (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => ∑ i, f i σ τ) = ∑ i, gibbsPair H (f i) := by
    simp only [pair_eq, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have he (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => ∑ x, ∑ y, W x y * test x y σ τ) =
        ∑ x, ∑ y, W x y * gibbsPair H (test x y) := by
    rw [lin H Λ (fun x σ τ => ∑ y, W x y * test x y σ τ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lin H Λ (fun y σ τ => W x y * test x y σ τ)]
    simp only [pair_eq, Finset.mul_sum, mul_left_comm, mul_assoc]
  have hi (x y) := (pair_int a (test x y)).const_mul (W x y)
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul]

end Response
end KacSpinGlass
