-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.UpperComparison
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A lower comparison from Gaussian interpolation

A pointwise lower bound on the covariance gap survives the Gibbs average
and both disorder averages. The mean value theorem then compares the two
free energies. The test on the finite set of pairs is automatically bounded.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Block

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ)

private theorem avg_ge (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ)
    (c : ℝ) (hc : ∀ σ τ, c ≤ f σ τ) : c ≤ gibbsPair H f := by
  have hZ : 0 < ∑ σ, Real.exp (H σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold gibbsPair
  rw [le_div_iff₀ (pow_pos hZ 2), sq, Finset.sum_mul_sum, mul_comm c]
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left (hc σ τ) (by positivity)

private theorem avg_bound (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) :
    ‖gibbsPair H f‖ ≤ ∑ σ, ∑ τ, |f σ τ| := by
  have hf (σ τ) : |f σ τ| ≤ ∑ x, ∑ y, |f x y| :=
    (Finset.single_le_sum (f := fun y => |f σ y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ τ)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, |f x y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ σ))
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨avg_ge H f _ (fun σ τ => (abs_le.mp (hf σ τ)).1), ?_⟩
  have hu := avg_ge H (fun σ τ => -f σ τ) (-(∑ σ, ∑ τ, |f σ τ|))
    (fun σ τ => neg_le_neg (abs_le.mp (hf σ τ)).2)
  simpa only [gibbsPair, mul_neg, Finset.sum_neg_distrib, neg_div, neg_le_neg_iff] using hu

private theorem disorder_avg_ge (t : ℝ) (f : (S → Bool) → (S → Bool) → ℝ)
    (c : ℝ) (hc : ∀ σ τ, c ≤ f σ τ) :
    c ≤ ∫ g, ∫ g', gibbsPair (interpHam a b t g g') f ∂stdGaussian κ ∂stdGaussian ι := by
  have := upperComparison_isProbabilityMeasure ι
  have := upperComparison_isProbabilityMeasure κ
  let F := fun z : (ι → ℝ) × (κ → ℝ) => gibbsPair (interpHam a b t z.1 z.2) f
  let μ := (stdGaussian ι).prod (stdGaussian κ)
  have hi : Integrable F μ := by
    refine (integrable_const (μ := μ) (∑ σ, ∑ τ, |f σ τ|)).mono' ?_
      (ae_of_all _ fun _ => avg_bound _ f)
    unfold F gibbsPair interpHam gaussHam
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  have h := integral_mono (integrable_const c) hi (fun z => avg_ge _ f c hc)
  rw [integral_const, probReal_univ, one_smul, integral_prod _ hi] at h
  exact h

theorem freeEnergy_ge (hGI : GaussianInterpolation) (c : ℝ)
    (hc : ∀ σ τ, c ≤ (hamCov a σ σ - hamCov b σ σ) - (hamCov a σ τ - hamCov b σ τ)) :
    c / 2 ≤ freeEnergy a - freeEnergy b := by
  let f := fun σ τ => (hamCov a σ σ - hamCov b σ σ) - (hamCov a σ τ - hamCov b σ τ)
  let D := fun t => (1 / 2 : ℝ) *
    ∫ g, ∫ g', gibbsPair (interpHam a b t g g') f ∂stdGaussian κ ∂stdGaussian ι
  obtain ⟨hcont, hderiv⟩ := hGI S ι κ a b
  obtain ⟨t, _, heq⟩ := exists_hasDerivAt_eq_slope _ D zero_lt_one hcont hderiv
  rw [upperComparison_interp_one, upperComparison_interp_zero, sub_zero, div_one] at heq
  rw [← heq, show c / 2 = (1 / 2 : ℝ) * c by ring]
  exact mul_le_mul_of_nonneg_left (disorder_avg_ge a b t f c hc) (by norm_num : (0 : ℝ) ≤ 1 / 2)

end Block
end KacSpinGlass
