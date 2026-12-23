-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Proofs.Interpolation

/-!
# Replica weights and their Gaussian averages

Two extra replicas absorb the two normalizing factors that appear when
differentiating a replica weight and integrating by parts.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory Response
open scoped BigOperators

abbrev Tuple (S : Type) (k : ℕ) := Fin k → S → Bool

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}

noncomputable def weight (H : (S → Bool) → ℝ) (s : Tuple S k) : ℝ :=
  ∏ i, prob H (s i)

theorem weight_pos (H : (S → Bool) → ℝ) (s : Tuple S k) : 0 < weight H s :=
  Finset.prod_pos fun _ _ => prob_pos _ _

theorem weight_cons (H : (S → Bool) → ℝ) (s : Tuple S k) (τ : S → Bool) :
    weight H (Fin.cons τ s : Tuple S (k+1)) = prob H τ * weight H s := by
  simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem weight_sum (H : (S → Bool) → ℝ) (k : ℕ) : ∑ s : Tuple S k, weight H s = 1 := by
  rw [show ∑ s : Tuple S k, weight H s = ∏ _i : Fin k, ∑ τ, prob H τ from
    (Fintype.prod_sum (fun _i : Fin k => prob H)).symm]
  simp [prob_sum]

theorem weight_le (H : (S → Bool) → ℝ) (s : Tuple S k) : weight H s ≤ 1 :=
  (Finset.single_le_sum (f := weight H) (fun _ _ => (weight_pos _ _).le)
    (Finset.mem_univ s)).trans_eq (weight_sum H k)

theorem weight_avg (H : (S → Bool) → ℝ) (f : Tuple S k → ℝ) :
    gibbsAvg H (Fin k) f = ∑ s, weight H s * f s := by
  simp only [gibbsAvg, weight, prob, Z, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Finset.sum_div, div_mul_eq_mul_div]

theorem weight_int (a : (S → Bool) → ι → ℝ) (s : Tuple S k) :
    Integrable (fun g => weight (gaussHam a g) s) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have hm : Measurable (fun g => weight (gaussHam a g) s) :=
    Finset.measurable_prod _ fun _ _ => prob_meas a _
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le _ _)

noncomputable def mass (a : (S → Bool) → ι → ℝ) (s : Tuple S k) : ℝ :=
  ∫ g, weight (gaussHam a g) s ∂stdGaussian ι

theorem mass_nn (a : (S → Bool) → ι → ℝ) (s : Tuple S k) : 0 ≤ mass a s :=
  integral_nonneg fun _ => (weight_pos _ _).le

theorem mass_cons (a : (S → Bool) → ι → ℝ) (s : Tuple S k) :
    ∑ τ, mass a (Fin.cons τ s : Tuple S (k+1)) = mass a s := by
  unfold mass
  rw [← integral_finsetSum _ (fun _ _ => weight_int _ _)]
  simp only [weight_cons, ← Finset.sum_mul, prob_sum, one_mul]

theorem mass_sum (a : (S → Bool) → ι → ℝ) (k : ℕ) : ∑ s : Tuple S k, mass a s = 1 := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  unfold mass
  rw [← integral_finsetSum _ (fun _ _ => weight_int _ _)]
  simp only [weight_sum, integral_const, probReal_univ, one_smul]

theorem mass_avg (a : (S → Bool) → ι → ℝ) (f : Tuple S k → ℝ) :
    (∫ g, gibbsAvg (gaussHam a g) (Fin k) f ∂stdGaussian ι) = ∑ s, mass a s * f s := by
  simp_rw [weight_avg]
  rw [integral_finsetSum _ (fun s _ => (weight_int a s).mul_const _)]
  simp only [integral_mul_const, mass]

theorem sum_cons (f : Tuple S (k+1) → ℝ) :
    ∑ s : Tuple S k, ∑ τ, f (Fin.cons τ s) = ∑ v, f v := by
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p : (S → Bool) × Tuple S k =>
    f (Fin.cons p.1 p.2))).symm.trans (Equiv.sum_comp (Fin.consEquiv _) f)

private theorem one_coordinate (H : (S → Bool) → ℝ) (f : (S → Bool) → ℝ) (i : Fin k) :
    ∑ s : Tuple S k, weight H s * f (s i) = ∑ τ, prob H τ * f τ := by
  let g := fun j (τ : S → Bool) => prob H τ * (if j = i then f τ else 1)
  have he (s : Tuple S k) : ∏ j, g j (s j) = weight H s * f (s i) := by
    unfold g weight
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj, prob_sum]
  · simp

theorem two_coordinates (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ)
    {i j : Fin k} (hne : i ≠ j) :
    ∑ s : Tuple S k, weight H s * f (s i) (s j) = gibbsPair H f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [← sum_cons, Finset.sum_comm]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hne rfl).elim
    · rename_i j
      simp only [weight_cons, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
      rw [pair_eq]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [one_coordinate H (f τ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rename_i i
      simp only [weight_cons, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
      rw [pair_eq, Finset.sum_comm (f := fun σ τ => prob H σ * prob H τ * f σ τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [one_coordinate H (fun σ => f σ τ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rename_i i j
      simp only [weight_cons, Fin.cons_succ, mul_assoc, ← Finset.mul_sum,
        ih (show i ≠ j by exact fun h => hne (congrArg Fin.succ h)), ← Finset.sum_mul,
        prob_sum, one_mul]

noncomputable def pair (a : (S → Bool) → ι → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) : ℝ :=
  ∫ g, gibbsPair (gaussHam a g) f ∂stdGaussian ι

theorem mass_pair (a : (S → Bool) → ι → ℝ) (f : (S → Bool) → (S → Bool) → ℝ)
    {i j : Fin k} (hne : i ≠ j) :
    ∑ s : Tuple S k, mass a s * f (s i) (s j) = pair a f := by
  unfold pair mass
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun s _ => (weight_int a s).mul_const _)]
  simp only [two_coordinates _ f hne]

end KacSpinGlass.Spatial
