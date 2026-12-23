-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Proofs.IdentificationInputs

/-!
# The disorder average of a bond system is a normalized positive linear functional

The lemmas `ident_*` for `kacMoment`, for a general matrix `W` of bond variances.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem bondCut_measurable_gibbsAvg (f : (ι → Λ → Bool) → ℝ) :
    Measurable fun g : Λ × Λ → ℝ => gibbsAvg (gaussHam (bondCoeff W β) g) ι f := by
  unfold gibbsAvg gaussHam
  fun_prop

theorem bondCut_integrable_gibbsAvg (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g => gibbsAvg (gaussHam (bondCoeff W β) g) ι f) (stdGaussian (Λ × Λ)) :=
  Integrable.of_bound (bondCut_measurable_gibbsAvg W β ι f).aestronglyMeasurable (∑ σ, |f σ|)
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact ident_abs_gibbsAvg_le_sum _ ι f)

theorem bondCut_moment_add (f g : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f σ + g σ) = bondMoment W β ι f + bondMoment W β ι g := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_add]
  exact integral_add (bondCut_integrable_gibbsAvg W β ι f) (bondCut_integrable_gibbsAvg W β ι g)

theorem bondCut_moment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => c * f σ) = c * bondMoment W β ι f := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_const_mul]
  exact integral_const_mul c _

theorem bondCut_moment_const (c : ℝ) : bondMoment W β ι (fun _ => c) = c := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_const]
  simp

theorem bondCut_moment_mono {f g : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    bondMoment W β ι f ≤ bondMoment W β ι g :=
  integral_mono (bondCut_integrable_gibbsAvg W β ι f) (bondCut_integrable_gibbsAvg W β ι g)
    fun _ => ident_gibbsAvg_mono _ ι h

theorem bondCut_moment_nonneg {f : (ι → Λ → Bool) → ℝ} (h : ∀ σ, 0 ≤ f σ) :
    0 ≤ bondMoment W β ι f := by
  rw [← bondCut_moment_const W β ι 0]
  exact bondCut_moment_mono W β ι h

end KacSpinGlass.Limit
