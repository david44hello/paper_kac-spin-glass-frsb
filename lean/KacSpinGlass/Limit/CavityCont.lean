-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityGauss
public import KacSpinGlass.Proofs.IdentificationArray
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# The Gaussian average of the cavity ratio

* `cavGauss_eq`: the mean of `cavFun` for any random vector with the Gaussian characteristic
  function is `cavGauss`.
* `cavGauss_abs_le`: a bound that depends only on `n` and on the largest variance.
* `cavGauss_continuousOn_le`, `cavGauss_continuousOn`: continuity in the covariance matrix, by the
  coupling `x = √C g` with a standard Gaussian vector `g` and dominated convergence.
* `cavGauss_unif`: the uniform version on the compact set of the positive semidefinite matrices
  with bounded diagonal.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The cavity ratio -/

section Ratio

variable {n m : ℕ} (A : Finset (Fin n))

/-- The numerator of the cavity ratio, as one product. -/
noncomputable def cavNum {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι → ℝ) : ℝ :=
  ∏ a, if a ∈ A then Real.sinh (x a) else Real.cosh (x a)

theorem cavNum_eq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι → ℝ) :
    cavNum A x = (∏ a ∈ A, Real.sinh (x a)) * ∏ a ∈ Aᶜ, Real.cosh (x a) := by
  rw [cavNum, ← Finset.prod_mul_prod_compl A]
  congr 1
  · exact Finset.prod_congr rfl fun a ha => by rw [ite_eq_left ha]
  · exact Finset.prod_congr rfl fun a ha => by rw [ite_eq_right (Finset.mem_compl.mp ha)]

theorem abs_sinh_le (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs]
  exact (Real.sinh_lt_cosh _).le

theorem cavNum_abs_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι → ℝ) :
    |cavNum A x| ≤ ∏ a, Real.cosh (x a) := by
  rw [cavNum, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ?_
  split_ifs
  · exact abs_sinh_le _
  · rw [abs_of_pos (Real.cosh_pos _)]

/-- The empirical normalization of the auxiliary replicas. -/
noncomputable def cavDen (m : ℕ) (y : Fin m → ℝ) : ℝ := (1 / (m : ℝ)) * ∑ j, Real.cosh (y j)

theorem cavDen_ge (hm : 1 ≤ m) (y : Fin m → ℝ) : 1 ≤ cavDen m y := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (m : ℝ) ≤ ∑ j, Real.cosh (y j) := by
    calc (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => Real.one_le_cosh _
  rw [cavDen, one_div, ← div_eq_inv_mul, le_div_iff₀ hm0, one_mul]
  exact h

theorem cavFun_eq (x : Fin n ⊕ Fin m → ℝ) :
    cavFun n m A x = cavNum A (fun a => x (.inl a)) / cavDen m (fun j => x (.inr j)) ^ n := by
  rw [cavNum_eq]
  rfl

theorem cavFun_zero (x : Fin n ⊕ Fin 0 → ℝ) (hn : n ≠ 0) : cavFun n 0 A x = 0 := by
  simp [cavFun, hn]

theorem cavFun_abs_le (x : Fin n ⊕ Fin m → ℝ) :
    |cavFun n m A x| ≤ ∏ a, Real.cosh (x (.inl a)) := by
  have hp : 0 ≤ ∏ a, Real.cosh (x (.inl a)) := Finset.prod_nonneg fun a _ => (Real.cosh_pos _).le
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : A = ∅ := by ext i; exact i.elim0
      simp [cavFun]
    · rw [cavFun_zero A x hn.ne', abs_zero]
      exact hp
  · have hd : 1 ≤ cavDen m (fun j => x (.inr j)) ^ n := one_le_pow₀ (cavDen_ge hm _)
    rw [cavFun_eq, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
    exact (div_le_self (abs_nonneg _) hd).trans (cavNum_abs_le _ _)

theorem cavFun_continuous : Continuous (cavFun n m A) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold cavFun
      simp only [pow_zero, div_one]
      fun_prop
    · exact continuous_const.congr fun x => (cavFun_zero A x hn.ne').symm
  · have h (x : Fin n ⊕ Fin m → ℝ) : cavDen m (fun j => x (.inr j)) ^ n ≠ 0 :=
      (zero_lt_one.trans_le (one_le_pow₀ (cavDen_ge hm _))).ne'
    unfold cavFun
    exact Continuous.div (by fun_prop) (by fun_prop) h

theorem cavFun_measurable : Measurable (cavFun n m A) := (cavFun_continuous A).measurable

end Ratio

/-! ## Representations of the Gaussian average -/

section Mean

variable {n m : ℕ} (A : Finset (Fin n))

/-- **The mean of the cavity ratio** for a random vector with characteristic function
`exp (-½ ∑ t_i t_j C_ij)`. -/
theorem cavGauss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n ⊕ Fin m → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} (hC : C.PosSemidef)
    (h : ∀ t : Fin n ⊕ Fin m → ℝ,
      ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * X i ω : ℝ) : ℂ)) ∂P =
        Complex.exp (-(((∑ i, ∑ j, t i * t j * C i j) / 2 : ℝ) : ℂ))) :
    ∫ ω, cavFun n m A (fun i => X i ω) ∂P = cavGauss n m A C :=
  gaussLaw_integral hX hC h (cavFun_measurable A)

/-- The mean of the cavity ratio for linear functions of the disorder. -/
theorem cavGauss_gram {κ : Type} [Fintype κ] (a : Fin n ⊕ Fin m → κ → ℝ) :
    ∫ g, cavFun n m A (fun i => ∑ k, a i k * g k) ∂stdGaussian κ = cavGauss n m A (gramOf a) :=
  integral_linear_family a (cavFun_measurable A)

end Mean

/-! ## The square root of the covariance matrix -/

section Root

variable {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The rows of the positive square root of a covariance matrix. -/
noncomputable def rootCoeff (C : Matrix κ κ ℝ) : κ → κ → ℝ := fun i k => CFC.sqrt C i k

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gramOf_root {C : Matrix κ κ ℝ} (hC : C.PosSemidef) : gramOf (rootCoeff C) = C := by
  have hs : (CFC.sqrt C).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have h := CFC.sqrt_mul_sqrt_self C hC.nonneg
  ext i j
  conv_rhs => rw [← h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hs.apply k j
  simp only [star_trivial] at this
  simp only [rootCoeff, this]

theorem root_sq_sum {C : Matrix κ κ ℝ} (hC : C.PosSemidef) (i : κ) :
    ∑ k, rootCoeff C i k ^ 2 = C i i := by
  conv_rhs => rw [← gramOf_root hC]
  exact Finset.sum_congr rfl fun k _ => sq _

theorem root_abs_le {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {β : ℝ} {i : κ} (hi : C i i ≤ β ^ 2)
    (k : κ) : |rootCoeff C i k| ≤ |β| := by
  rw [← sq_le_sq]
  refine le_trans ?_ ((root_sq_sum hC i).le.trans hi)
  exact Finset.single_le_sum (f := fun k => rootCoeff C i k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem root_continuousOn_norm (i k : κ) :
    ContinuousOn (fun C : Matrix κ κ ℝ => rootCoeff C i k) {C | C.PosSemidef} := by
  have h : ContinuousOn (CFC.sqrt : Matrix κ κ ℝ → Matrix κ κ ℝ) {C | 0 ≤ C} :=
    CFC.continuousOn_sqrt
  have h₁ : {C : Matrix κ κ ℝ | C.PosSemidef} = {C | 0 ≤ C} := by
    ext C
    exact Matrix.nonneg_iff_posSemidef.symm
  rw [h₁]
  exact ((continuous_apply k).comp (continuous_apply i)).comp_continuousOn h

/-- The square root is continuous, for the topology of the entries. -/
theorem root_continuousOn (i k : κ) :
    ContinuousOn (fun C : Matrix κ κ ℝ => rootCoeff C i k) {C | C.PosSemidef} :=
  root_continuousOn_norm i k

/-- Entries of a positive semidefinite matrix are bounded by the largest diagonal entry. -/
theorem posSemidef_entry_le {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {β : ℝ}
    (hd : ∀ i, C i i ≤ β ^ 2) (i j : κ) : |C i j| ≤ β ^ 2 := by
  conv_lhs => rw [← gramOf_root hC]
  simp only [gramOf, Matrix.of_apply]
  calc |∑ k, rootCoeff C i k * rootCoeff C j k|
      ≤ ∑ k, |rootCoeff C i k * rootCoeff C j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (rootCoeff C i k ^ 2 + rootCoeff C j k ^ 2) / 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, ← sq_abs (rootCoeff C i k), ← sq_abs (rootCoeff C j k)]
        nlinarith [sq_nonneg (|rootCoeff C i k| - |rootCoeff C j k|)]
    _ = (C i i + C j j) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, root_sq_sum hC, root_sq_sum hC]
    _ ≤ β ^ 2 := by linarith [hd i, hd j]

end Root

/-! ## Bound and continuity -/

section Continuity

variable {n m : ℕ} (A : Finset (Fin n))

theorem cavGauss_root {C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} (hC : C.PosSemidef) :
    cavGauss n m A C =
      ∫ g, cavFun n m A (fun i => ∑ k, rootCoeff C i k * g k) ∂stdGaussian (Fin n ⊕ Fin m) := by
  rw [cavGauss_gram, gramOf_root hC]

/-- **The bound of the Gaussian average** does not depend on the number `m` of auxiliary
replicas. -/
theorem cavGauss_abs_le {β : ℝ} {C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hC : C.PosSemidef) (hd : ∀ i, C i i ≤ β ^ 2) :
    |cavGauss n m A C| ≤ momBound β n 1 := by
  rw [cavGauss_root A hC, ← Real.norm_eq_abs]
  have hi := prodCosh_integrable (fun (a : Fin n) => rootCoeff C (.inl a)) 1
  have hm := prodCosh_moment (fun (a : Fin n) => rootCoeff C (.inl a)) 1 (β := β)
    fun a => (root_sq_sum hC _).le.trans (hd _)
  rw [Fintype.card_fin] at hm
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun g => ?_)).trans hm
  simp only [pow_one]
  exact cavFun_abs_le A _

theorem exp_abs_integrable (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases abs_cases x with h | h <;> rw [h.1]
  · linarith [Real.exp_pos (-c * x)]
  · rw [show c * -x = -c * x by ring]
    linarith [Real.exp_pos (c * x)]

theorem envelope_integrable {κ : Type} [Fintype κ] (c : ℝ) :
    Integrable (fun g : κ → ℝ => Real.exp (c * ∑ k, |g k|)) (stdGaussian κ) := by
  have h (g : κ → ℝ) : Real.exp (c * ∑ k, |g k|) = ∏ k, Real.exp (c * |g k|) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [h]
  unfold stdGaussian
  exact Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (c * |x|))
    fun _ => exp_abs_integrable c

theorem cavFun_envelope {κ : Type} [Fintype κ] {β : ℝ} (B : Fin n ⊕ Fin m → κ → ℝ)
    (hB : ∀ i k, |B i k| ≤ |β|) (g : κ → ℝ) :
    ‖cavFun n m A (fun i => ∑ k, B i k * g k)‖ ≤ Real.exp ((n * |β|) * ∑ k, |g k|) := by
  have h (i) : |∑ k, B i k * g k| ≤ |β| * ∑ k, |g k| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB i k) (abs_nonneg _)
  calc ‖cavFun n m A (fun i => ∑ k, B i k * g k)‖
      ≤ ∏ a : Fin n, Real.cosh (∑ k, B (.inl a) k * g k) := cavFun_abs_le A _
    _ ≤ ∏ _a : Fin n, Real.exp (|β| * ∑ k, |g k|) :=
        Finset.prod_le_prod₀ (fun a _ => (Real.cosh_pos _).le) fun a _ =>
          (cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (h _))
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring

theorem cavFun_linear_continuous {κ : Type} [Fintype κ] (B : Fin n ⊕ Fin m → κ → ℝ) :
    Continuous fun g : κ → ℝ => cavFun n m A (fun i => ∑ k, B i k * g k) :=
  (cavFun_continuous A).comp
    (show Continuous fun (g : κ → ℝ) (i : Fin n ⊕ Fin m) => ∑ k, B i k * g k by fun_prop)

theorem cavFun_root_continuousOn (g : Fin n ⊕ Fin m → ℝ) :
    ContinuousOn (fun C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ =>
      cavFun n m A (fun i => ∑ k, rootCoeff C i k * g k)) {C | C.PosSemidef} := by
  have h : ContinuousOn (fun (C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
      (i : Fin n ⊕ Fin m) => ∑ k, rootCoeff C i k * g k) {C | C.PosSemidef} :=
    continuousOn_pi.mpr fun i => continuousOn_finsetSum _ fun k _ =>
      (root_continuousOn i k).mul continuousOn_const
  exact (cavFun_continuous A).comp_continuousOn h

/-- **Continuity in the covariance matrix** on the positive semidefinite matrices with diagonal
entries at most `β²`. -/
theorem cavGauss_continuousOn_le (β : ℝ) :
    ContinuousOn (cavGauss n m A) {C | C.PosSemidef ∧ ∀ i, C i i ≤ β ^ 2} := by
  let F := fun (C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (g : Fin n ⊕ Fin m → ℝ) =>
    cavFun n m A (fun i => ∑ k, rootCoeff C i k * g k)
  let K := {C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ | C.PosSemidef ∧ ∀ i, C i i ≤ β ^ 2}
  have h₁ : ∀ C ∈ K, AEStronglyMeasurable (F C) (stdGaussian (Fin n ⊕ Fin m)) := fun C _ =>
    (cavFun_linear_continuous A (rootCoeff C)).measurable.aestronglyMeasurable
  have h₂ : ∀ C ∈ K, ∀ᵐ g ∂stdGaussian (Fin n ⊕ Fin m),
      ‖F C g‖ ≤ Real.exp ((n * |β|) * ∑ k, |g k|) := fun C hC => ae_of_all _ fun g =>
    cavFun_envelope A (rootCoeff C) (fun i k => root_abs_le hC.1 (hC.2 i) k) g
  have h₃ : ∀ᵐ g ∂stdGaussian (Fin n ⊕ Fin m), ContinuousOn (fun C => F C g) K :=
    ae_of_all _ fun g => (cavFun_root_continuousOn A g).mono fun C hC => hC.1
  have h₄ := envelope_integrable (κ := Fin n ⊕ Fin m) (n * |β|)
  have : FirstCountableTopology (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ))
  have h : ContinuousOn (fun C => ∫ g, F C g ∂stdGaussian (Fin n ⊕ Fin m)) K :=
    continuousOn_of_dominated h₁ h₂ h₄ h₃
  exact h.congr fun C hC => cavGauss_root A hC.1

/-- **Continuity in the covariance matrix** on the positive semidefinite matrices with all
diagonal entries equal to `β²`. -/
theorem cavGauss_continuousOn (β : ℝ) :
    ContinuousOn (cavGauss n m A) {C | C.PosSemidef ∧ ∀ i, C i i = β ^ 2} :=
  (cavGauss_continuousOn_le A β).mono fun _ hC => ⟨hC.1, fun i => (hC.2 i).le⟩

/-- The bound on the same set, by a constant that depends only on `β` and `n`. -/
theorem cavGauss_bounded (β : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (A : Finset (Fin n))
      (C : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ), C.PosSemidef →
      (∀ i, C i i ≤ β ^ 2) → |cavGauss n m A C| ≤ B :=
  ⟨momBound β n 1, by unfold momBound; positivity, fun _ A _ hC hd => cavGauss_abs_le A hC hd⟩

end Continuity

/-! ## Uniform continuity on the compact set -/

section Uniform

/-- A continuous function on a compact set satisfies `|G M - G M'| ≤ ε + C dist(M, M')²`. -/
theorem unif_quadratic_on {E : Type*} [PseudoMetricSpace E] {K : Set E} (hK : IsCompact K)
    {G : E → ℝ} (hG : ContinuousOn G K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M ∈ K, ∀ M' ∈ K, |G M - G M'| ≤ ε + C * dist M M' ^ 2 := by
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG) ε hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG
  refine ⟨2 * |B| / δ ^ 2, by positivity, fun M hM M' hM' => ?_⟩
  by_cases hd : dist M M' < δ
  · have h := hδG M hM M' hM' hd
    rw [Real.dist_eq] at h
    have : 0 ≤ 2 * |B| / δ ^ 2 * dist M M' ^ 2 := by positivity
    linarith
  · push Not at hd
    have h₁ : |G M - G M'| ≤ 2 * |B| := by
      have e₁ := (hB M hM).trans (le_abs_self B)
      have e₂ := (hB M' hM').trans (le_abs_self B)
      rw [Real.norm_eq_abs] at e₁ e₂
      linarith [abs_sub (G M) (G M')]
    have h₂ : 2 * |B| ≤ 2 * |B| / δ ^ 2 * dist M M' ^ 2 := by
      have : δ ^ 2 ≤ dist M M' ^ 2 := pow_le_pow_left₀ hδ.le hd 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The positive semidefinite matrices with diagonal entries at most `β²`, as arrays. -/
def covSet (κ : Type) [Fintype κ] (β : ℝ) : Set (κ → κ → ℝ) :=
  {C | (Matrix.of C).PosSemidef ∧ ∀ i, C i i ≤ β ^ 2}

theorem covSet_compact (β : ℝ) : IsCompact (covSet κ β) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : IsClosed {C : κ → κ → ℝ | ∀ i, C i i ≤ β ^ 2} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact IsClosed.inter (Matrix.posSemidef_is_closed (𝕜 := ℝ) (n := κ)) h
  · refine (Metric.isBounded_closedBall (x := (0 : κ → κ → ℝ)) (r := β ^ 2)).subset fun C hC => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg β)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (sq_nonneg β)).mpr fun j => ?_
    exact posSemidef_entry_le hC.1 hC.2 i j

/-- Uniform continuity of the Gaussian average on `covSet`, in quadratic form. -/
theorem cavGauss_unif (n m : ℕ) (A : Finset (Fin n)) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M ∈ covSet (Fin n ⊕ Fin m) β, ∀ M' ∈ covSet (Fin n ⊕ Fin m) β,
      |cavGauss n m A (Matrix.of M) - cavGauss n m A (Matrix.of M')| ≤
        ε + C * ∑ i, ∑ j, (M i j - M' i j) ^ 2 := by
  have hc : ContinuousOn (fun M : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ =>
      cavGauss n m A (Matrix.of M)) (covSet (Fin n ⊕ Fin m) β) :=
    cavGauss_continuousOn_le A β
  obtain ⟨C, hC0, hC⟩ := unif_quadratic_on (covSet_compact β) hc hε
  refine ⟨C, hC0, fun M hM M' hM' => (hC M hM M' hM').trans ?_⟩
  have := mul_le_mul_of_nonneg_left (ident_dist_sq_le2 M M') hC0
  linarith

end Uniform

end KacSpinGlass.Limit
