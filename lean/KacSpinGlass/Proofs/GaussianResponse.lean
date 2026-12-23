-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.GaussianParts
public import KacSpinGlass.Proofs.BlockEnergy
public import Mathlib.Tactic.FieldSimp

/-!
# Response of a finite Gaussian Gibbs ensemble

Differentiating a single configuration probability in a disorder coordinate
gives its probability times a centered coefficient. Gaussian integration
by parts converts any expected linear response into a two-replica average.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Response

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]

noncomputable def Z (H : (S → Bool) → ℝ) := ∑ σ, Real.exp (H σ)

theorem Z_pos (H : (S → Bool) → ℝ) : 0 < Z H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

noncomputable def prob (H : (S → Bool) → ℝ) (σ : S → Bool) := Real.exp (H σ) / Z H

theorem prob_pos (H : (S → Bool) → ℝ) (σ : S → Bool) : 0 < prob H σ :=
  div_pos (Real.exp_pos _) (Z_pos H)

theorem prob_sum (H : (S → Bool) → ℝ) : ∑ σ, prob H σ = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (Z_pos H).ne'

theorem prob_bound (H : (S → Bool) → ℝ) (σ : S → Bool) : ‖prob H σ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (prob_pos H σ), ← prob_sum H]
  exact Finset.single_le_sum (f := prob H) (fun τ _ => (prob_pos H τ).le) (Finset.mem_univ σ)

theorem coord (i : ι) : Integrable (fun g : ι → ℝ => g i) (stdGaussian ι) :=
  ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp
    measurable_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable (by simp))

theorem prob_meas (a : (S → Bool) → ι → ℝ) (σ : S → Bool) :
    Measurable (fun g => prob (gaussHam a g) σ) := by
  unfold prob Z gaussHam
  fun_prop

theorem prob_int (a : (S → Bool) → ι → ℝ) (σ : S → Bool) :
    Integrable (fun g => prob (gaussHam a g) σ) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  exact (integrable_const (1 : ℝ)).mono' (prob_meas a σ).aestronglyMeasurable
    (ae_of_all _ fun _ => prob_bound _ σ)

theorem pair_eq (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) :
    gibbsPair H f = ∑ σ, ∑ τ, prob H σ * prob H τ * f σ τ := by
  unfold gibbsPair prob Z
  simp only [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_int (a : (S → Bool) → ι → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) :
    Integrable (fun g => gibbsPair (gaussHam a g) f) (stdGaussian ι) := by
  simp_rw [pair_eq]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    ((prob_int a σ).mul_bdd (prob_meas a τ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound _ τ)).mul_const (f σ τ)

variable (a b : (S → Bool) → ι → ℝ)

noncomputable def dprob (σ : S → Bool) (i : ι) (g : ι → ℝ) :=
  ∑ τ, prob (gaussHam a g) σ * prob (gaussHam a g) τ * (a σ i - a τ i)

theorem dprob_int (σ : S → Bool) (i : ι) : Integrable (dprob a σ i) (stdGaussian ι) := by
  exact integrable_finsetSum _ fun τ _ =>
    ((prob_int a σ).mul_bdd (prob_meas a τ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound _ τ)).mul_const (a σ i - a τ i)

theorem dprob_eq (σ : S → Bool) (i : ι) (g : ι → ℝ) :
    dprob a σ i g =
    (Real.exp (gaussHam a g σ) * a σ i * Z (gaussHam a g) -
      Real.exp (gaussHam a g σ) * ∑ τ, Real.exp (gaussHam a g τ) * a τ i) /
      Z (gaussHam a g) ^ 2 := by
  let H := gaussHam a g
  have hz := (Z_pos H).ne'
  change (∑ τ, prob H σ * prob H τ * (a σ i - a τ i)) =
    (Real.exp (H σ) * a σ i * Z H - Real.exp (H σ) * ∑ τ, Real.exp (H τ) * a τ i) / Z H ^ 2
  rw [eq_div_iff (pow_ne_zero 2 hz), Finset.sum_mul]
  conv_rhs => lhs; rhs; unfold Z
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold prob
  field_simp

theorem dprob_deriv [DecidableEq ι] (σ : S → Bool) (i : ι) (g : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y => prob (gaussHam a (Function.update g i y)) σ)
      (dprob a σ i (Function.update g i x)) x := by
  have hd (τ : S → Bool) : HasDerivAt (fun y => gaussHam a (Function.update g i y) τ)
      (a τ i) x := by
    have he (y : ℝ) : gaussHam a (Function.update g i y) τ =
        (∑ j ∈ Finset.univ.erase i, a τ j * g j) + a τ i * y := by
      unfold gaussHam
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj =>
          by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp_rw [he]
    simpa using ((hasDerivAt_id' x).const_mul (a τ i)).const_add
      (∑ j ∈ Finset.univ.erase i, a τ j * g j)
  rw [dprob_eq]
  exact (hd σ).exp.div (HasDerivAt.fun_sum (u := Finset.univ)
    fun τ _ => (hd τ).exp) (Z_pos _).ne'

noncomputable def slope (g : ι → ℝ) :=
  ∑ σ, prob (gaussHam a g) σ * gaussHam b g σ

noncomputable def covTest (σ τ : S → Bool) := ∑ i, b σ i * (a σ i - a τ i)

theorem slope_int : Integrable (slope a b) (stdGaussian ι) := by
  exact integrable_finsetSum _ fun σ _ =>
    (integrable_finsetSum _ fun i _ => (coord i).const_mul (b σ i)).bdd_mul
      (prob_meas a σ).aestronglyMeasurable (ae_of_all _ fun _ => prob_bound _ σ)

theorem slope_eq :
    ∫ g, slope a b g ∂stdGaussian ι =
      ∫ g, gibbsPair (gaussHam a g) (covTest a b) ∂stdGaussian ι := by
  classical
  have hcoord (σ : S → Bool) (i : ι) :
      Integrable (fun g => g i * prob (gaussHam a g) σ) (stdGaussian ι) :=
    (coord i).mul_bdd (prob_meas a σ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound _ σ)
  have hleft (g : ι → ℝ) : slope a b g =
      ∑ σ, ∑ i, b σ i * (g i * prob (gaussHam a g) σ) := by
    simp only [slope, gaussHam, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hright (g : ι → ℝ) : gibbsPair (gaussHam a g) (covTest a b) =
      ∑ σ, ∑ i, b σ i * dprob a σ i g := by
    simp only [pair_eq, covTest, dprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hleft, hright]
  have hl (σ : S → Bool) (i : ι) := (hcoord σ i).const_mul (b σ i)
  have hr (σ : S → Bool) (i : ι) := (dprob_int a σ i).const_mul (b σ i)
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun i _ => hl σ i)),
    integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun i _ => hr σ i))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun i _ => hl σ i), integral_finsetSum _ (fun i _ => hr σ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (b σ i * ·) (GaussianParts.product i _ _ (dprob_deriv a σ i)
    (prob_int a σ) (dprob_int a σ i) (hcoord σ i))

end Response
end KacSpinGlass
