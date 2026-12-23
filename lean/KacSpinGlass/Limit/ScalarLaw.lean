-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CoefBridge
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The scalar moments determine the law of the magnetization
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction Polynomial

/-- The mean of a function that is close to a polynomial on `[-1,1]`. -/
theorem abs_integral_sub_polynomial_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1) (f : ℝ →ᵇ ℝ) (p : ℝ[X]) {ε : ℝ}
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t - f t| < ε) :
    |∫ t, f t ∂ν - ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ t, t ^ i ∂ν| ≤ ε := by
  have hpow : ∀ i : ℕ, Integrable (fun t : ℝ => t ^ i) ν := fun i =>
    Integrable.of_bound (by fun_prop) 1 (hν.mono fun t ht => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (abs_le.2 ht))
  have h1 : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ t, t ^ i ∂ν =
      ∫ t, p.eval t ∂ν := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => (hpow i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have h2 : Integrable (fun t => p.eval t) ν := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ fun i _ => (hpow i).const_mul _
  rw [h1, ← integral_sub (f.integrable ν) h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (hν.mono fun t ht => ?_)).trans (by simp)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (hp t ht).le

/-- Two laws on `[-1,1]` with the same moments are equal. -/
theorem eq_of_moments_eq {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1) (hν' : ∀ᵐ t ∂ν', t ∈ Icc (-1 : ℝ) 1)
    (h : ∀ p : ℕ, 1 ≤ p → ∫ t, t ^ p ∂ν = ∫ t, t ^ p ∂ν') : ν = ν' := by
  have h' : ∀ p : ℕ, ∫ t, t ^ p ∂ν = ∫ t, t ^ p ∂ν' := fun p => by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exact h p hp
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn
    (ε / 2) (half_pos hε)
  have h1 := abs_integral_sub_polynomial_le hν f p hp
  have h2 := abs_integral_sub_polynomial_le hν' f p hp
  simp_rw [h'] at h1
  rw [abs_sub_comm] at h2
  calc dist (∫ t, f t ∂ν) (∫ t, f t ∂ν') ≤ _ := dist_triangle _
        (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ t, t ^ i ∂ν') _
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (by rw [Real.dist_eq]; exact h1) (by rw [Real.dist_eq]; exact h2)
    _ = ε := add_halves ε

/-- If two temperatures have different laws of `|u(q, X_q)|` for all `q` (AL Lemma 9.3,
`lemma93_of_parisi`), then for every `q` some moment `E u(q, X_q)^p` differs. -/
theorem exists_moment_ne {Ω : Bool → Type} [∀ a, MeasurableSpace (Ω a)] {β : Bool → ℝ}
    {μ : Bool → Measure ℝ} {φ u V φ₃ : Bool → ℝ → ℝ → ℝ} {P : ∀ a, Measure (Ω a)}
    {B : ∀ a, ℝ≥0 → Ω a → ℝ} {X : ∀ a, ℝ → ℝ → ℝ → Ω a → ℝ}
    (hμ : ∀ a, IsParisiMeasure (β a) (μ a) (φ a) (u a) (V a) (φ₃ a))
    (hX : ∀ a, IsParisiDiffusionOf (β a) (μ a) (u a) (P a) (B a) (X a))
    (h93 : ALLemma93 β u P X) (hne : β false ≠ β true) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∃ p : ℕ, 1 ≤ p ∧ coefOne (β false) (u false) (P false) (X false) p q ≠
      coefOne (β true) (u true) (P true) (X true) p q := by
  by_contra hc
  push Not at hc
  have ht : ∀ a, β a ^ 2 * q ∈ Icc 0 (β a ^ 2) := fun a =>
    ⟨mul_nonneg (sq_nonneg _) hq.1.le, mul_le_of_le_one_right (sq_nonneg _) hq.2⟩
  have hp : ∀ a, IsProbabilityMeasure (P a) := fun a => (hX a).prob
  let m : ∀ a, Ω a → ℝ := fun a ω => u a (β a ^ 2 * q) (X a 0 0 (β a ^ 2 * q) ω)
  have hm : ∀ a, Measurable (m a) := fun a =>
    (measurable_u (hμ a).sol (ht a)).comp (((hX a).flow 0 ⟨le_rfl, sq_nonneg _⟩ 0).1 _)
  have hprob : ∀ a, IsProbabilityMeasure ((P a).map (m a)) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (hm a).aemeasurable).2 inferInstance
  have hsupp : ∀ a, ∀ᵐ t ∂(P a).map (m a), t ∈ Icc (-1 : ℝ) 1 := fun a => by
    have hs : MeasurableSet {t : ℝ | t ∈ Icc (-1 : ℝ) 1} := measurableSet_Icc
    refine (ae_map_iff (hm a).aemeasurable hs).2 (Eventually.of_forall fun ω => ?_)
    exact abs_le.1 ((hμ a).sol.abs_u_lt _ (ht a) _).le
  have hmom : ∀ a p, ∫ t, t ^ p ∂(P a).map (m a) =
      coefOne (β a) (u a) (P a) (X a) p q := fun a p =>
    integral_map (hm a).aemeasurable (by fun_prop)
  have h1 : (P false).map (m false) = (P true).map (m true) :=
    eq_of_moments_eq (hsupp false) (hsupp true) fun p hp => by rw [hmom, hmom, hc p hp]
  refine hne (h93 q hq ?_)
  have h2 := congrArg (Measure.map fun t : ℝ => |t|) h1
  rwa [Measure.map_map (by fun_prop) (hm false), Measure.map_map (by fun_prop) (hm true)] at h2

end KacSpinGlass.Limit
