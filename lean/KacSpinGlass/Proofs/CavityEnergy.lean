-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Proofs.Spatial
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From the smoothed gradient to the increments of the cavity covariance
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

/-- The `Fin 2` replica representation agrees with the pair average. -/
theorem moment_pair (J : Λ → ℝ) (β : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    (kacMoment J β (Fin 2) fun σ => f (σ 0) (σ 1)) = kacPairMean J β f := by
  have h (H : (Λ → Bool) → ℝ) :
      (gibbsAvg H (Fin 2) fun σ => f (σ 0) (σ 1)) = gibbsPair H f := by
    simp only [gibbsAvg, gibbsPair, Fintype.card_fin, Fin.prod_univ_two]
    congr 1
    let g := fun p : (Λ → Bool) × (Λ → Bool) =>
      Real.exp (H p.1) * Real.exp (H p.2) * f p.1 p.2
    exact (Equiv.sum_comp (finTwoArrowEquiv _) g).trans (Fintype.sum_prod_type g)
  simp only [kacMoment, kacPairMean, h]

theorem avg_mono (J : Λ → ℝ) (β : ℝ) {f g : (Λ → Bool) → (Λ → Bool) → ℝ}
    (h : ∀ σ τ, f σ τ ≤ g σ τ) : kacPairMean J β f ≤ kacPairMean J β g := by
  refine integral_mono (Response.pair_int (kacCoeff J β) f) (Response.pair_int _ g) fun x => ?_
  simp only [Response.pair_eq]
  exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left (h σ τ)
      (mul_nonneg (Response.prob_pos _ σ).le (Response.prob_pos _ τ).le)

theorem avg_sum {ι : Type} (S : Finset ι) (J : Λ → ℝ) (β : ℝ)
    (f : ι → (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacPairMean J β (fun σ τ => ∑ i ∈ S, f i σ τ) = ∑ i ∈ S, kacPairMean J β (f i) := by
  have h (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => ∑ i ∈ S, f i σ τ) = ∑ i ∈ S, gibbsPair H (f i) := by
    simp only [Response.pair_eq, Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [kacPairMean, h]
  exact integral_finsetSum _ fun i _ => Response.pair_int _ _

theorem avg_scale (J : Λ → ℝ) (β c : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacPairMean J β (fun σ τ => c * f σ τ) = c * kacPairMean J β f := by
  have h (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => c * f σ τ) = c * gibbsPair H f := by
    simp only [Response.pair_eq, Finset.mul_sum, mul_left_comm]
  simp only [kacPairMean, h, integral_const_mul]

theorem avg_add (J : Λ → ℝ) (β : ℝ) (f g : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacPairMean J β (fun σ τ => f σ τ + g σ τ) = kacPairMean J β f + kacPairMean J β g := by
  have h (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => f σ τ + g σ τ) = gibbsPair H f + gibbsPair H g := by
    simp only [Response.pair_eq, mul_add, Finset.sum_add_distrib]
  simp only [kacPairMean, h]
  exact integral_add (Response.pair_int _ _) (Response.pair_int _ _)

theorem avg_const (J : Λ → ℝ) (β c : ℝ) :
    kacPairMean J β (fun _ _ => c) = c := by
  have : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := upperComparison_isProbabilityMeasure _
  simp only [kacPairMean, Response.pair_eq, ← Finset.sum_mul, ← Finset.mul_sum,
    Response.prob_sum, one_mul, mul_one, integral_const, probReal_univ, one_smul]

omit [DecidableEq Λ] in
private theorem contraction {J B : Λ → ℝ} (hJ : IsCouplingProfile J)
    (hb : IsSpatialRoot J B) (v : Λ → ℝ) :
    ∑ x, (∑ y, B (x-y) * v y) ^ 2 ≤ ∑ y, v y ^ 2 := by
  refine le_trans (le_of_eq ?_) (TorusPositivity_le_sq J hJ.1 hJ.2.2 v)
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hb.2.2 y z, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hb.1 (x-y), neg_sub]
  ring

omit [DecidableEq Λ] in
private theorem twice {J B : Λ → ℝ} (hb : IsSpatialRoot J B) (σ τ : Λ → Bool) (x : Λ) :
    ∑ y, B (x-y) * smoothOverlap B σ τ y = smoothOverlap J σ τ x := by
  simp only [smoothOverlap, Finset.mul_sum, ← mul_assoc (B _) (B _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, hb.2.2]

/-- An oriented increment of a smoothed field. -/
noncomputable def increment (B : Λ → ℝ) (e x : Λ) (σ τ : Λ → Bool) :=
  (smoothOverlap B σ τ (x+e) - smoothOverlap B σ τ x) ^ 2

omit [DecidableEq Λ] in
private theorem sum_le {J B : Λ → ℝ} (hJ : IsCouplingProfile J)
    (hb : IsSpatialRoot J B) (e : Λ) (σ τ : Λ → Bool) :
    ∑ x, increment J e x σ τ ≤ ∑ x, increment B e x σ τ := by
  refine le_trans (le_of_eq ?_) (contraction hJ hb
    (fun y => smoothOverlap B σ τ (y+e) - smoothOverlap B σ τ y))
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [increment, mul_sub, Finset.sum_sub_distrib, twice hb]
  rw [← twice hb σ τ (x+e)]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight e).symm _ _ fun y => by
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem stationary (J B : Λ → ℝ) (β : ℝ) (e x : Λ) :
    kacPairMean J β (increment B e x) = kacPairMean J β (increment B e 0) := by
  have ht (σ τ : Λ → Bool) (z : Λ) :
      smoothOverlap B (fun y => σ (y+x)) (fun y => τ (y+x)) z =
        smoothOverlap B σ τ (x+z) := by
    refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun y => ?_
    simp [add_comm x z]
  refine Eq.trans ?_ (mean_translate J β (increment B e 0) x)
  unfold increment
  simp only [zero_add, add_zero, ht]

theorem inc_le {J B : Λ → ℝ} (hJ : IsCouplingProfile J)
    (hb : IsSpatialRoot J B) (β : ℝ) (e x : Λ) :
    kacPairMean J β (increment J e x) ≤ kacPairMean J β (increment B e 0) := by
  have h := avg_mono J β (f := fun σ τ => ∑ z, increment J e z σ τ)
    (g := fun σ τ => ∑ z, increment B e z σ τ) (sum_le hJ hb e)
  rw [avg_sum _ _ _ (increment J e), avg_sum _ _ _ (increment B e)] at h
  have he (A : Λ → ℝ) : ∑ z, kacPairMean J β (increment A e z) =
      (Fintype.card Λ : ℝ) * kacPairMean J β (increment A e 0) := by
    rw [Finset.sum_congr rfl (fun z _ => stationary J A β e z), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [he, he] at h
  rw [stationary]
  exact le_of_mul_le_mul_left h (by positivity)

variable {d L : ℕ} [NeZero L]

theorem inc_rate {J B : Torus d L → ℝ} (hJ : IsCouplingProfile J) (hb : IsSpatialRoot J B)
    {β R : ℝ} (hR : 0 < R) (j : Fin d) (x : Torus d L) :
    kacPairMean J β (increment J (torusStep j) x) ≤ originEnergy J B R β / R ^ 2 := by
  refine (inc_le hJ hb β _ _).trans ?_
  have h0 (i : Fin d) : 0 ≤ kacPairMean J β (increment B (torusStep i) 0) := by
    rw [← avg_const J β 0]
    exact avg_mono _ _ fun _ _ => sq_nonneg _
  have he : originEnergy J B R β =
      R ^ 2 * ∑ i : Fin d, kacPairMean J β (increment B (torusStep i) 0) := by
    unfold originEnergy increment
    simp only [zero_add]
  rw [he, mul_div_cancel_left₀ _ (pow_pos hR 2).ne']
  exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)

end KacSpinGlass.Spatial
