-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Limit.CavityLimitSample

/-!
# Integrability of the tests of a joint limit

A continuous function of the block of the overlap array, times conditional means in `[-1, 1]`, is
integrable for the law of the environment and of i.i.d. vectors from the unit ball.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-- A continuous function is bounded on the matrices with entries in `[-1, 1]`. -/
theorem exists_bound_cubeMatrix {n : ℕ} {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    ∃ B, ∀ M, (∀ i j, |M i j| ≤ 1) → |T M| ≤ B := by
  have hK : IsCompact (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hT.continuousOn
  exact ⟨B, fun M hM => hB M fun i _ j _ => abs_le.1 (hM i j)⟩

theorem abs_marks_le {M : Type} [Fintype M] {n : ℕ} (A : M → Finset (Fin n))
    {z : M → Fin n → ℝ} (hz : ∀ r a, |z r a| ≤ 1) : |∏ r, ∏ a ∈ A r, z r a| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun r _ => ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => hz r a

section Test

variable {Ω E M : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype M]

theorem abs_gram_le_one {v : ℕ → E} (hv : ∀ i, ‖v i‖ ≤ 1) (i j : ℕ) : |gram v i j| ≤ 1 := by
  unfold gram
  split_ifs
  · simp
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hv i) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
  {κ : Kernel Ω E} [IsMarkovKernel κ] {Z : M → Ω → E → ℝ} {n : ℕ} {T : (Fin n → Fin n → ℝ) → ℝ}

theorem measurable_jointTest (hZm : ∀ r, Measurable fun p : Ω × E => Z r p.1 p.2)
    (hT : Continuous T) (A : M → Finset (Fin n)) :
    Measurable fun p : Ω × (ℕ → E) =>
      T (block n (gram p.2)) * ∏ r, ∏ a ∈ A r, Z r p.1 (p.2 a) := by
  refine (hT.measurable.comp ((climit_measurable_block n).comp
    (measurable_gram_sequence.comp measurable_snd))).mul ?_
  refine Finset.measurable_prod _ fun r _ => Finset.measurable_prod _ fun a _ => ?_
  exact (hZm r).comp (f := fun p : Ω × (ℕ → E) => (p.1, p.2 a)) (by fun_prop)

theorem integrable_jointTest [IsProbabilityMeasure P] (hball : ∀ᵐ ω ∂P, ∀ᵐ v ∂κ ω, ‖v‖ ≤ 1)
    (hZm : ∀ r, Measurable fun p : Ω × E => Z r p.1 p.2) (hZ : ∀ r ω v, |Z r ω v| ≤ 1)
    (hT : Continuous T) (A : M → Finset (Fin n)) :
    Integrable (fun p : Ω × (ℕ → E) =>
      T (block n (gram p.2)) * ∏ r, ∏ a ∈ A r, Z r p.1 (p.2 a)) (sampleLaw P κ) := by
  obtain ⟨B, hB⟩ := exists_bound_cubeMatrix hT
  refine Integrable.of_bound (measurable_jointTest hZm hT A).aestronglyMeasurable (B * 1) ?_
  filter_upwards [sampleLaw_ae_all (P := P) (κ := κ) (p := fun _ v => ‖v‖ ≤ 1)
    (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const) hball] with p hp
  have h1 := hB (block n (gram p.2)) fun i j => abs_gram_le_one hp i j
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 (abs_marks_le A fun r a => hZ r p.1 (p.2 a)) (abs_nonneg _)
    ((abs_nonneg _).trans h1)

end Test

end KacSpinGlass.Limit
