-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityCont
public import KacSpinGlass.Limit.TypedCavity

/-!
# The Gaussian average of the cavity ratio for two temperatures

The two displayed replicas have different types, and each auxiliary replica has the type of its
displayed one.

* `chaosCross_gauss_block`: if the fields of different types are uncorrelated, then the mean of the
  cavity ratio of the product of the two spins is `0`: the fields of the first type may change their
  sign together, and the ratio is odd in them.
* `chaosCross_gauss_small`: for bounded variances the mean is at most `ε` plus a constant times the
  sum of the squares of the covariances of different types.
* `chaosCross_cov_gram`: the covariance of the cavity fields is a Gram matrix.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-! ## Fields of two types -/

section Split

variable {κ Λ : Type} [Fintype Λ] (t : κ → Fin 2)

/-- The matrix with all entries between different types replaced by `0`. -/
def chaosCrossBlock (C : κ → κ → ℝ) : κ → κ → ℝ := fun i j => if t i = t j then C i j else 0

/-- Coefficient vectors with separate disorder for the two types, and a sign for each type. -/
def chaosCrossSplit (s : Fin 2 → ℝ) (a : κ → Λ → ℝ) : κ → Λ × Fin 2 → ℝ :=
  fun i p => if t i = p.2 then s p.2 * a i p.1 else 0

theorem chaosCross_gram_split {s : Fin 2 → ℝ} (hs : ∀ u, s u * s u = 1) (a : κ → Λ → ℝ) :
    gramOf (chaosCrossSplit t s a) = Matrix.of (chaosCrossBlock t (gramOf a)) := by
  ext i j
  simp only [gramOf, Matrix.of_apply, chaosCrossSplit, chaosCrossBlock, Fintype.sum_prod_type]
  have h (y : Λ) : (∑ u : Fin 2, (if t i = u then s u * a i y else 0) *
      if t j = u then s u * a j y else 0) = if t i = t j then a i y * a j y else 0 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hij : t i = t j
    · rw [ite_eq_left hij.symm, ite_eq_left hij]
      linear_combination (a i y * a j y) * hs (t i)
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]
  simp_rw [h]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

theorem chaosCross_split_field (s : Fin 2 → ℝ) (a : κ → Λ → ℝ) (g : Λ × Fin 2 → ℝ) (i : κ) :
    ∑ p, chaosCrossSplit t s a i p * g p =
      s (t i) * ∑ p, chaosCrossSplit t (fun _ => 1) a i p * g p := by
  simp only [chaosCrossSplit, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, one_mul, Finset.mul_sum, mul_assoc]

end Split

/-! ## The mean for uncorrelated types -/

section Block

variable (m : ℕ)

/-- The type of a displayed or an auxiliary replica. -/
def chaosCrossType : Fin 2 ⊕ Fin 2 × Fin m → Fin 2 := Sum.elim id Prod.fst

/-- The signs that flip the first type. -/
def chaosCrossSign : Fin 2 → ℝ := ![-1, 1]

theorem chaosCross_sign_sq (u : Fin 2) : chaosCrossSign u * chaosCrossSign u = 1 := by
  fin_cases u <;> simp [chaosCrossSign]

theorem chaosCross_cosh_sign (u : Fin 2) (x : ℝ) :
    Real.cosh (chaosCrossSign u * x) = Real.cosh x := by
  fin_cases u <;> simp [chaosCrossSign]

/-- The cavity ratio is odd in the fields of the first type. -/
theorem chaosCross_cavFun_flip (x : Fin 2 ⊕ Fin 2 × Fin m → ℝ) :
    typedCavFun m Finset.univ (fun i => chaosCrossSign (chaosCrossType m i) * x i) =
      -typedCavFun m Finset.univ x := by
  simp only [typedCavFun, chaosCross_cosh_sign, Finset.compl_univ, Finset.prod_empty, mul_one,
    ← neg_div]
  congr 1
  simp [chaosCrossType, chaosCrossSign, Fin.prod_univ_two]

theorem chaosCross_cavFun_measurable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    Measurable (typedCavFun m A) := by
  unfold typedCavFun
  fun_prop

/-- **The mean of the cavity ratio is `0`** if the fields of different types are uncorrelated. -/
theorem chaosCross_gauss_block {Λ : Type} [Fintype Λ] (a : Fin 2 ⊕ Fin 2 × Fin m → Λ → ℝ) :
    typedGauss m Finset.univ (Matrix.of (chaosCrossBlock (chaosCrossType m) (gramOf a))) = 0 := by
  have h (s : Fin 2 → ℝ) (hs : ∀ u, s u * s u = 1) :
      typedGauss m Finset.univ (Matrix.of (chaosCrossBlock (chaosCrossType m) (gramOf a))) =
        ∫ g, typedCavFun m Finset.univ (fun i => s (chaosCrossType m i) *
          ∑ p, chaosCrossSplit (chaosCrossType m) (fun _ => 1) a i p * g p)
            ∂stdGaussian (Λ × Fin 2) := by
    rw [← chaosCross_gram_split _ hs]
    refine (integral_linear_family (chaosCrossSplit (chaosCrossType m) s a)
      (chaosCross_cavFun_measurable m Finset.univ)).symm.trans ?_
    simp_rw [chaosCross_split_field (chaosCrossType m) s a]
  have h₁ := h (fun _ => 1) fun _ => one_mul 1
  have h₂ := h chaosCrossSign chaosCross_sign_sq
  simp only [chaosCross_cavFun_flip, integral_neg] at h₂
  simp only [one_mul] at h₁
  linarith

end Block

/-! ## Small correlations between the types -/

section Small

variable (m : ℕ)

theorem chaosCross_gauss_unif (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M ∈ covSet (Fin 2 ⊕ Fin 2 × Fin m) B,
      ∀ M' ∈ covSet (Fin 2 ⊕ Fin 2 × Fin m) B,
      |typedGauss m Finset.univ (Matrix.of M) - typedGauss m Finset.univ (Matrix.of M')| ≤
        ε + K * ∑ i, ∑ j, (M i j - M' i j) ^ 2 := by
  have hc : ContinuousOn (fun M : Fin 2 ⊕ Fin 2 × Fin m → Fin 2 ⊕ Fin 2 × Fin m → ℝ =>
      typedGauss m Finset.univ (Matrix.of M)) (covSet (Fin 2 ⊕ Fin 2 × Fin m) B) :=
    typedGauss_continuousOn m Finset.univ (B ^ 2)
  obtain ⟨K, hK₀, hK⟩ := unif_quadratic_on (covSet_compact B) hc hε
  refine ⟨K, hK₀, fun M hM M' hM' => (hK M hM M' hM').trans ?_⟩
  have := mul_le_mul_of_nonneg_left (ident_dist_sq_le2 M M') hK₀
  linarith

/-- The mean of the cavity ratio is small if the correlations between the types are small. -/
theorem chaosCross_gauss_small (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Λ : Type) [Fintype Λ] (a : Fin 2 ⊕ Fin 2 × Fin m → Λ → ℝ),
      (∀ i, gramOf a i i ≤ B ^ 2) →
      |typedGauss m Finset.univ (gramOf a)| ≤ ε + K * ∑ i, ∑ j,
        if chaosCrossType m i = chaosCrossType m j then 0 else gramOf a i j ^ 2 := by
  obtain ⟨K, hK₀, hK⟩ := chaosCross_gauss_unif m B hε
  refine ⟨K, hK₀, fun Λ _ a ha => ?_⟩
  have h₁ : (fun i j => gramOf a i j) ∈ covSet (Fin 2 ⊕ Fin 2 × Fin m) B :=
    ⟨gramOf_posSemidef a, ha⟩
  have h₂ : chaosCrossBlock (chaosCrossType m) (gramOf a) ∈ covSet (Fin 2 ⊕ Fin 2 × Fin m) B := by
    refine ⟨?_, fun i => ?_⟩
    · rw [← chaosCross_gram_split (chaosCrossType m) (s := fun _ => 1) (fun _ => one_mul 1) a]
      exact gramOf_posSemidef _
    · simpa [chaosCrossBlock] using ha i
  have h := hK _ h₁ _ h₂
  rw [chaosCross_gauss_block, sub_zero] at h
  refine h.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold chaosCrossBlock
  split_ifs <;> simp

end Small

/-! ## The covariance of the cavity fields -/

section Cov

variable {Λ κ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ}

theorem chaosCross_cov_eq (W : Λ → Λ → ℝ) (U : Λ) (b : κ → ℝ) (τ : κ → Λ → Bool) (i j : κ) :
    cutCov W U b τ i j = b i * b j * bondOverlap W U (τ i) (τ j) := rfl

theorem chaosCross_cov_gram (hW : IsBondMatrix W) (U : Λ) (b : κ → ℝ) (τ : κ → Λ → Bool) :
    cutCov W U b τ =
      gramOf fun i y => if y = U then 0 else Real.sqrt (W U y) * (b i * spin (τ i y)) := by
  ext i j
  rw [chaosCross_cov_eq, bondOverlap, gramOf, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · linear_combination
      (-(b i * b j * (spin (τ i y) * spin (τ j y)))) * Real.mul_self_sqrt (hW.nonneg U y)

theorem chaosCross_cov_diag (hW : IsBondMatrix W) (U : Λ) {b : κ → ℝ} {B : ℝ}
    (hb : ∀ i, |b i| ≤ B) (τ : κ → Λ → Bool) (i : κ) : cutCov W U b τ i i ≤ B ^ 2 := by
  rw [chaosCross_cov_eq, ← sq]
  refine (mul_le_of_le_one_right (sq_nonneg _) (bondOverlap_self_le U hW (τ i))).trans ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2

end Cov

end KacSpinGlass.Limit
