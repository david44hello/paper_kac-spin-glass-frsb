-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsBracket

/-!
# The joint law of values of the field and of several normalizations

Every label `l` has its own law `μ l` on the vectors. The joint law of finitely many values of the
field and of the integrals `∫ ψ_l(w, z(w)) μ_l(dw)` depends on the covariance of the field only
(`parts_integral_comp_eq`). This is reduced to one integral over the average `ν` of the laws `μ l`,
with the densities of `μ l` with respect to `ν`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## The average of finitely many laws -/

section Average

variable {E ι V : Type*} [MeasurableSpace E] [Fintype ι] [Nonempty ι] (μ : ι → Measure E)
  [∀ l, IsProbabilityMeasure (μ l)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The average of the laws. -/
noncomputable def meanLaw (μ : ι → Measure E) : Measure E :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ l, μ l

instance isProbabilityMeasure_meanLaw : IsProbabilityMeasure (meanLaw μ) := by
  refine ⟨?_⟩
  simp only [meanLaw, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem absolutelyContinuous_meanLaw (l : ι) : μ l ≪ meanLaw μ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  rw [meanLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, mul_eq_zero] at hs
  exact Finset.sum_eq_zero_iff.1 (hs.resolve_left (by simp)) l (Finset.mem_univ l)

/-- The family `ψ l` with the densities of `μ l` with respect to the average. -/
noncomputable def meanFam (μ : ι → Measure E) (ψ : ι → E → V) (w : E) : ι → V :=
  fun l => ((μ l).rnDeriv (meanLaw μ) w).toReal • ψ l w

theorem integrable_meanFam {ψ : ι → E → V} (hi : ∀ l, Integrable (ψ l) (μ l)) :
    Integrable (meanFam μ ψ) (meanLaw μ) :=
  Integrable.of_eval fun l =>
    (integrable_rnDeriv_smul_iff (absolutelyContinuous_meanLaw μ l)).2 (hi l)

theorem integral_meanFam {ψ : ι → E → V} (hi : ∀ l, Integrable (ψ l) (μ l)) :
    ∫ w, meanFam μ ψ w ∂meanLaw μ = fun l => ∫ w, ψ l w ∂μ l := by
  funext l
  rw [eval_integral fun l => (integrable_meanFam μ hi).eval l]
  exact integral_rnDeriv_smul (absolutelyContinuous_meanLaw μ l)

end Average

/-! ## Two fields with the same covariance -/

section Transfer

variable {E Γ Γ' ι V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] [MeasurableSpace Γ'] [Fintype ι] [Nonempty ι] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] {β : ℝ} {γ : Measure Γ} {z : E → Γ → ℝ} {γ' : Measure Γ'}
  {z' : E → Γ' → ℝ} {μ : ι → Measure E} [∀ l, IsProbabilityMeasure (μ l)]

/-- The expectation of a function of finitely many values of the field and of one integral for each
label. -/
theorem parts_integral_comp_eq (h : IsFieldLaw β γ z) (h' : IsFieldLaw β γ' z')
    {ψ : ι → E → ℝ → V} (hψ : ∀ l, Measurable (Function.uncurry (ψ l)))
    (hi : ∀ᵐ g ∂γ, ∀ l, Integrable (fun w => ψ l w (z w g)) (μ l))
    (hi' : ∀ᵐ g ∂γ', ∀ l, Integrable (fun w => ψ l w (z' w g)) (μ l)) (v : ι → E)
    {H : (ι → ℝ) × (ι → V) → ℝ} (hH : Measurable H) :
    ∫ g, H (fun l => z (v l) g, fun l => ∫ w, ψ l w (z w g) ∂μ l) ∂γ
      = ∫ g, H (fun l => z' (v l) g, fun l => ∫ w, ψ l w (z' w g) ∂μ l) ∂γ' := by
  let e := Fintype.equivFin ι
  let φ : E → ℝ → ι → V := fun w y => meanFam μ (fun l w => ψ l w y) w
  have hφ : Measurable (Function.uncurry φ) := Measurable.of_eval fun l =>
    ((((Measure.measurable_rnDeriv (μ l) (meanLaw μ)).ennreal_toReal).comp measurable_fst).smul
      (hψ l) : Measurable fun p : E × ℝ => ((μ l).rnDeriv (meanLaw μ) p.1).toReal • ψ l p.1 p.2)
  have hH' : Measurable fun q : (Fin (Fintype.card ι) → ℝ) × (ι → V) =>
      H (fun l => q.1 (e l), q.2) :=
    hH.comp ((Measurable.of_eval fun l => (measurable_pi_apply (e l)).comp measurable_fst).prodMk
      measurable_snd)
  have key := h.integral_comp_eq h' hφ (meanLaw μ)
    (hi.mono fun g hg => integrable_meanFam μ (ψ := fun l w => ψ l w (z w g)) hg)
    (hi'.mono fun g hg => integrable_meanFam μ (ψ := fun l w => ψ l w (z' w g)) hg)
    (fun k => v (e.symm k)) hH'
  simp only [Equiv.symm_apply_apply] at key
  refine (integral_congr_ae (hi.mono fun g hg => ?_)).trans
    (key.trans (integral_congr_ae (hi'.mono fun g hg => ?_)))
  · exact congrArg (fun q => H (fun l => z (v l) g, q))
      (integral_meanFam μ (ψ := fun l w => ψ l w (z w g)) hg).symm
  · exact congrArg (fun q => H (fun l => z' (v l) g, q))
      (integral_meanFam μ (ψ := fun l w => ψ l w (z' w g)) hg)

end Transfer

end KacSpinGlass.Limit
