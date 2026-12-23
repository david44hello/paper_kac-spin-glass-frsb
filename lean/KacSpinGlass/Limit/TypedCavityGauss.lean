-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityCont
public import KacSpinGlass.Limit.TypedCavityDefs

/-!
# The Gaussian average of the typed cavity ratio

* `typedCav_fun_abs_le`: the typed cavity ratio is at most `∏ a, cosh (x a)`, because every
  normalization is at least `1`.
* `typedCav_gauss_abs_le`: a bound of `typedGauss m A C` that depends only on the number of
  displayed replicas and on the largest variance.
* `typedCav_gauss_continuousOn`: continuity in the covariance matrix, by the coupling `x = √C g`
  with a standard Gaussian vector `g` and dominated convergence.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (A : Finset ι)

/-! ## The cavity ratio -/

section Ratio

theorem typedCav_fun_eq (x : ι ⊕ ι × Fin m → ℝ) :
    typedCavFun m A x =
      cavNum A (fun a => x (.inl a)) / ∏ a, cavDen m fun j => x (.inr (a, j)) := by
  rw [cavNum_eq]
  rfl

omit [DecidableEq ι] in
theorem typedCav_fun_den_ge (hm : 1 ≤ m) (x : ι ⊕ ι × Fin m → ℝ) :
    1 ≤ ∏ a, cavDen m fun j => x (.inr (a, j)) :=
  Finset.one_le_prod₀ fun _ _ => cavDen_ge hm _

theorem typedCav_fun_zero [Nonempty ι] (x : ι ⊕ ι × Fin 0 → ℝ) : typedCavFun 0 A x = 0 := by
  simp [typedCavFun]

theorem typedCav_fun_isEmpty [IsEmpty ι] (x : ι ⊕ ι × Fin m → ℝ) : typedCavFun m A x = 1 := by
  rw [typedCav_fun_eq, cavNum]
  simp

theorem typedCav_fun_abs_le (x : ι ⊕ ι × Fin m → ℝ) :
    |typedCavFun m A x| ≤ ∏ a, Real.cosh (x (.inl a)) := by
  have hp : 0 ≤ ∏ a, Real.cosh (x (.inl a)) := Finset.prod_nonneg fun a _ => (Real.cosh_pos _).le
  rcases isEmpty_or_nonempty ι with h | h
  · rw [typedCav_fun_isEmpty]
    simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rwa [typedCav_fun_zero, abs_zero]
  · have hd := typedCav_fun_den_ge hm x
    rw [typedCav_fun_eq, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
    exact (div_le_self (abs_nonneg _) hd).trans (cavNum_abs_le _ _)

theorem typedCav_fun_continuous : Continuous (typedCavFun m A) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact continuous_const.congr fun x => (typedCav_fun_isEmpty A x).symm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact continuous_const.congr fun x => (typedCav_fun_zero A x).symm
  · unfold typedCavFun
    exact Continuous.div (by fun_prop) (by fun_prop) fun x =>
      (zero_lt_one.trans_le (typedCav_fun_den_ge hm x)).ne'

theorem typedCav_fun_measurable : Measurable (typedCavFun m A) :=
  (typedCav_fun_continuous A).measurable

end Ratio

/-! ## Representations of the Gaussian average -/

section Mean

/-- The mean of the cavity ratio for linear functions of the disorder. -/
theorem typedCav_gauss_gram {κ : Type} [Fintype κ] (a : ι ⊕ ι × Fin m → κ → ℝ) :
    ∫ g, typedCavFun m A (fun i => ∑ k, a i k * g k) ∂stdGaussian κ =
      typedGauss m A (gramOf a) :=
  integral_linear_family a (typedCav_fun_measurable A)

theorem typedCav_gauss_root {C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ} (hC : C.PosSemidef) :
    typedGauss m A C =
      ∫ g, typedCavFun m A (fun i => ∑ k, rootCoeff C i k * g k)
        ∂stdGaussian (ι ⊕ ι × Fin m) := by
  rw [typedCav_gauss_gram, gramOf_root hC]

/-- **The bound of the Gaussian average** does not depend on the number `m` of auxiliary
replicas. -/
theorem typedCav_gauss_abs_le {β : ℝ} {C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ}
    (hC : C.PosSemidef) (hd : ∀ i, C i i ≤ β ^ 2) :
    |typedGauss m A C| ≤ momBound β (Fintype.card ι) 1 := by
  rw [typedCav_gauss_root A hC, ← Real.norm_eq_abs]
  have hi := prodCosh_integrable (fun a : ι => rootCoeff C (.inl a)) 1
  have hm := prodCosh_moment (fun a : ι => rootCoeff C (.inl a)) 1 (β := β)
    fun a => (root_sq_sum hC _).le.trans (hd _)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun g => ?_)).trans hm
  simp only [pow_one]
  exact typedCav_fun_abs_le A _

end Mean

/-! ## Continuity -/

section Continuity

theorem typedCav_fun_envelope {κ : Type} [Fintype κ] {β : ℝ} (B : ι ⊕ ι × Fin m → κ → ℝ)
    (hB : ∀ i k, |B i k| ≤ |β|) (g : κ → ℝ) :
    ‖typedCavFun m A (fun i => ∑ k, B i k * g k)‖ ≤
      Real.exp ((Fintype.card ι * |β|) * ∑ k, |g k|) := by
  have h (i) : |∑ k, B i k * g k| ≤ |β| * ∑ k, |g k| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB i k) (abs_nonneg _)
  calc ‖typedCavFun m A (fun i => ∑ k, B i k * g k)‖
      ≤ ∏ a : ι, Real.cosh (∑ k, B (.inl a) k * g k) := typedCav_fun_abs_le A _
    _ ≤ ∏ _a : ι, Real.exp (|β| * ∑ k, |g k|) :=
        Finset.prod_le_prod₀ (fun a _ => (Real.cosh_pos _).le) fun a _ =>
          (cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (h _))
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring

theorem typedCav_fun_linear_continuous {κ : Type} [Fintype κ] (B : ι ⊕ ι × Fin m → κ → ℝ) :
    Continuous fun g : κ → ℝ => typedCavFun m A (fun i => ∑ k, B i k * g k) :=
  (typedCav_fun_continuous A).comp
    (show Continuous fun (g : κ → ℝ) (i : ι ⊕ ι × Fin m) => ∑ k, B i k * g k by fun_prop)

theorem typedCav_fun_root_continuousOn (g : ι ⊕ ι × Fin m → ℝ) :
    ContinuousOn (fun C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ =>
      typedCavFun m A (fun i => ∑ k, rootCoeff C i k * g k)) {C | C.PosSemidef} := by
  have h : ContinuousOn (fun (C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ)
      (i : ι ⊕ ι × Fin m) => ∑ k, rootCoeff C i k * g k) {C | C.PosSemidef} :=
    continuousOn_pi.mpr fun i => continuousOn_finsetSum _ fun k _ =>
      (root_continuousOn i k).mul continuousOn_const
  exact (typedCav_fun_continuous A).comp_continuousOn h

/-- **Continuity in the covariance matrix** on the positive semidefinite matrices with diagonal
entries at most `β²`. -/
theorem typedCav_gauss_continuousOn (β : ℝ) :
    ContinuousOn (typedGauss m A) {C | C.PosSemidef ∧ ∀ i, C i i ≤ β ^ 2} := by
  let F := fun (C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ) (g : ι ⊕ ι × Fin m → ℝ) =>
    typedCavFun m A (fun i => ∑ k, rootCoeff C i k * g k)
  let K := {C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ | C.PosSemidef ∧ ∀ i, C i i ≤ β ^ 2}
  have h₁ : ∀ C ∈ K, AEStronglyMeasurable (F C) (stdGaussian (ι ⊕ ι × Fin m)) := fun C _ =>
    (typedCav_fun_linear_continuous A (rootCoeff C)).measurable.aestronglyMeasurable
  have h₂ : ∀ C ∈ K, ∀ᵐ g ∂stdGaussian (ι ⊕ ι × Fin m),
      ‖F C g‖ ≤ Real.exp ((Fintype.card ι * |β|) * ∑ k, |g k|) := fun C hC => ae_of_all _ fun g =>
    typedCav_fun_envelope A (rootCoeff C) (fun i k => root_abs_le hC.1 (hC.2 i) k) g
  have h₃ : ∀ᵐ g ∂stdGaussian (ι ⊕ ι × Fin m), ContinuousOn (fun C => F C g) K :=
    ae_of_all _ fun g => (typedCav_fun_root_continuousOn A g).mono fun C hC => hC.1
  have h₄ := envelope_integrable (κ := ι ⊕ ι × Fin m) (Fintype.card ι * |β|)
  have : FirstCountableTopology (Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ))
  have h : ContinuousOn (fun C => ∫ g, F C g ∂stdGaussian (ι ⊕ ι × Fin m)) K :=
    continuousOn_of_dominated h₁ h₂ h₄ h₃
  exact h.congr fun C hC => typedCav_gauss_root A hC.1

end Continuity

end KacSpinGlass.Limit
