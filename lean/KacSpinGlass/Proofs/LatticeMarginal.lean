-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Smooth compactly supported marginals

Projecting the support onto the variables of integration provides a common
compact bound. This applies also to every successive partial derivative.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {f : ℝ × (Fin d → ℝ) → ℂ}

theorem slice_support (hc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun x => f (t,x)) := by
  refine HasCompactSupport.intro (hc.image continuous_snd) fun x hx => ?_
  by_contra h
  exact hx ⟨(t,x), subset_tsupport f h, rfl⟩

theorem marginal_support (hc : HasCompactSupport f) :
    HasCompactSupport (fun t => ∫ x, f (t,x)) := by
  refine HasCompactSupport.intro (hc.image continuous_fst) fun t ht => ?_
  have he (x : Fin d → ℝ) : f (t,x) = 0 := by
    by_contra h
    exact ht ⟨(t,x), subset_tsupport f h, rfl⟩
  simp [he]

private theorem marginal_deriv (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) :
    HasDerivAt (fun u => ∫ x, f (u,x)) (∫ x, fderiv ℝ f (t,x) (1,0)) t := by
  let g := fun p => fderiv ℝ f p (1, (0 : Fin d → ℝ))
  have hgc : HasCompactSupport g := (hc.fderiv ℝ).comp_left
    (g := fun L : ℝ × (Fin d → ℝ) →L[ℝ] ℂ => L (1,0)) rfl
  have hg : Continuous g := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let K := Prod.snd '' tsupport g
  have hk : IsCompact K := hgc.image continuous_snd
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hbound : Integrable (K.indicator (fun _ => C)) (volume : Measure (Fin d → ℝ)) :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  have hint (u : ℝ) : Integrable (fun x => f (u,x)) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (slice_support hc u)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u x => f (u,x))
    (F' := fun u x => g (u,x)) (x₀ := t) (s := Set.univ) univ_mem
    (Eventually.of_forall fun u => (hint u).aestronglyMeasurable) (hint t)
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ hbound ?_).2
  · refine ae_of_all _ fun x u _ => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hC _
    · have hz : g (u,x) = 0 := by
        by_contra h
        exact hx ⟨(u,x), subset_tsupport g h, rfl⟩
      rw [Set.indicator_of_notMem hx, hz, norm_zero]
  · refine ae_of_all _ fun x u _ => ?_
    exact ((hf.differentiable (by simp) (u,x)).hasFDerivAt).comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x))

theorem marginal_smooth (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => ∫ x, f (t,x)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    simpa using (show Differentiable ℝ (fun t => ∫ x, f (t,x)) from
      fun t => (marginal_deriv hc hf t).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (marginal_deriv hc hf t).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun t => ∫ x, f (t,x)) = fun t => ∫ x, fderiv ℝ f (t,x) (1,0) :=
      funext fun t => (marginal_deriv hc hf t).deriv
    rw [hd]
    exact ih (f := fun p => fderiv ℝ f p (1,0))
      ((hc.fderiv ℝ).comp_left (g := fun L : ℝ × (Fin d → ℝ) →L[ℝ] ℂ => L (1,0)) rfl)
      ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

end Lattice
end KacSpinGlass
