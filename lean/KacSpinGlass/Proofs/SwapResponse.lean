-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapCalculus

/-!
# Gaussian integration by parts for the replica mass
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory Response

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}

private theorem coord_deriv [DecidableEq ι] (a : (S → Bool) → ι → ℝ)
    (s : Tuple S k) (j : ι) (g : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y => weight (gaussHam a (Function.update g j y)) s)
      (changeWeight (gaussHam a (Function.update g j x)) (fun σ => a σ j) s) x := by
  refine weight_deriv (H := fun y => gaussHam a (Function.update g j y)) s fun σ => ?_
  have he (y : ℝ) : gaussHam a (Function.update g j y) σ =
      (∑ i ∈ Finset.univ.erase j, a σ i * g i) + a σ j * y := by
    unfold gaussHam
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp_rw [he]
  simpa using ((hasDerivAt_id' x).const_mul (a σ j)).const_add
    (∑ i ∈ Finset.univ.erase j, a σ i * g i)

private theorem coord_int (a : (S → Bool) → ι → ℝ) (s : Tuple S k) (j : ι) :
    Integrable (fun g => g j * weight (gaussHam a g) s) (stdGaussian ι) :=
  (coord j).mul_bdd (weight_int a s).aestronglyMeasurable (ae_of_all _ fun _ => by
    rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le _ _)

private theorem coord_response (a : (S → Bool) → ι → ℝ) (s : Tuple S k) (j : ι) :
    (∫ g, g j * weight (gaussHam a g) s ∂stdGaussian ι) =
      ∑ i, ∑ τ, mass a (Fin.cons τ s : Tuple S (k+1)) * (a (s i) j - a τ j) := by
  classical
  let D := fun g => changeWeight (gaussHam a g) (fun σ => a σ j) s
  have h (i : Fin k) (τ : S → Bool) :=
    (weight_int a (Fin.cons τ s : Tuple S (k+1))).mul_const (a (s i) j - a τ j)
  have hD : Integrable D (stdGaussian ι) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun τ _ => h i τ
  rw [GaussianParts.product j _ D (coord_deriv a s j) (weight_int a s) hD (coord_int a s j)]
  unfold D changeWeight
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun τ _ => h i τ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun τ _ => h i τ)]
  simp only [mass, integral_mul_const]

noncomputable def dot (a b : (S → Bool) → ι → ℝ) (σ τ : S → Bool) :=
  ∑ j, b σ j * a τ j

private theorem weighted_int (a b : (S → Bool) → ι → ℝ) (s : Tuple S k) (σ : S → Bool) :
    Integrable (fun g => weight (gaussHam a g) s * gaussHam b g σ) (stdGaussian ι) :=
  (integrable_finsetSum _ fun i _ => (coord i).const_mul (b σ i)).bdd_mul
    (weight_int a s).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le _ _)

private theorem weighted (a b : (S → Bool) → ι → ℝ) (s : Tuple S k) (σ : S → Bool) :
    (∫ g, weight (gaussHam a g) s * gaussHam b g σ ∂stdGaussian ι) =
      ∑ i, ∑ τ, mass a (Fin.cons τ s : Tuple S (k+1)) * (dot a b σ (s i) - dot a b σ τ) := by
  have he (g : ι → ℝ) :
      weight (gaussHam a g) s * gaussHam b g σ =
      ∑ j, b σ j * (g j * weight (gaussHam a g) s) := by
    simp only [gaussHam, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (coord_int a s j).const_mul _)]
  simp only [integral_const_mul, coord_response, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [dot, dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The mixed difference of a covariance kernel. -/
def mixed (D : (S → Bool) → (S → Bool) → ℝ) (x y u v : S → Bool) :=
  (D x u - D x v) - (D y u - D y v)

noncomputable def response (a : (S → Bool) → ι → ℝ)
    (D : (S → Bool) → (S → Bool) → ℝ) (s : Tuple S k) : ℝ :=
  ∑ i : Fin k, ∑ τ : S → Bool, ∑ j : Fin (k+1), ∑ ν : S → Bool,
    mass a (Fin.cons ν (Fin.cons τ s) : Tuple S (k+2)) *
      mixed D (s i) τ ((Fin.cons τ s : Tuple S (k+1)) j) ν

theorem change_integral (a b : (S → Bool) → ι → ℝ) (s : Tuple S k) :
    (∫ g, changeWeight (gaussHam a g) (gaussHam b g) s ∂stdGaussian ι) =
      response a (dot a b) s := by
  have h (i : Fin k) (τ : S → Bool) :
      Integrable (fun g => weight (gaussHam a g) (Fin.cons τ s : Tuple S (k+1)) * gaussHam b g
          (s i) -
        weight (gaussHam a g) (Fin.cons τ s : Tuple S (k+1)) * gaussHam b g τ) (stdGaussian ι) :=
    (weighted_int a b (Fin.cons τ s : Tuple S (k+1)) (s i)).sub
      (weighted_int a b (Fin.cons τ s : Tuple S (k+1)) τ)
  unfold changeWeight response
  simp only [mul_sub]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun τ _ => h i τ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun τ _ => h i τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_sub (weighted_int _ _ _ _) (weighted_int _ _ _ _), weighted, weighted]
  simp only [mixed, mul_sub, Finset.sum_sub_distrib]

end KacSpinGlass.Spatial
