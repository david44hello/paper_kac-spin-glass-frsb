-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.LatticeDecay
public import KacSpinGlass.Proofs.LatticeMarginal
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Splitting off the first coordinate

For a compactly supported function the first lattice sum is a finite
sum with the same index set for all remaining coordinates. This section
also identifies product volume in the corresponding coordinates.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory FourierTransform Topology
open scoped SchwartzMap ContDiff

variable {d : ℕ}

noncomputable def pack (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (Fin (d+1) → ℝ) :=
  Fin.consEquivL ℝ (fun _ => ℝ)

theorem packed_integral (f : (Fin (d+1) → ℝ) → ℂ) :
    (∫ x, f x) = ∫ p : ℝ × (Fin d → ℝ), f (pack d p) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have hp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  rw [← hp.symm.integral_comp' f]
  refine integral_congr_ae (ae_of_all _ fun p => congrArg f ?_)
  apply e.injective
  rw [e.apply_symm_apply]
  exact Prod.ext (by simp [e, pack]) (by funext i; simp [e, pack, Fin.tail])

theorem samples_summable (f : (Fin d → ℝ) → ℂ) (hc : HasCompactSupport f) :
    Summable (fun n : Fin d → ℤ => f (lift n)) := by
  have he : IsClosedEmbedding (lift (d := d)) :=
    IsClosedEmbedding.piMap (f := fun _ : Fin d => ((↑) : ℤ → ℝ))
      (fun _ => Int.isClosedEmbedding_coe_real)
  apply summable_of_hasFiniteSupport
  exact (he.isCompact_preimage hc).finite_of_discrete.subset (fun _ h => subset_tsupport f h)

theorem split_sum (g : (Fin (d+1) → ℤ) → ℂ) (hg : Summable g) :
    ∑' m, g m = ∑' m : Fin d → ℤ, ∑' j : ℤ, g (Fin.cons j m) := by
  let e := (Equiv.prodComm (Fin d → ℤ) ℤ).trans (Fin.consEquiv (fun _ => ℤ))
  have he := e.summable_iff.mpr hg
  exact (e.tsum_eq g).symm.trans he.tsum_prod

theorem split_lift (m : Fin d → ℤ) (j : ℤ) :
    lift (Fin.cons j m) = pack d ((j : ℝ), lift m) := by
  funext i
  cases i using Fin.cases <;> simp [lift, pack]

theorem complex_coe_smooth : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem phase_smooth (m : Fin d → ℤ) : ContDiff ℝ ∞ (phase m) := by
  unfold phase
  have := complex_coe_smooth
  fun_prop

theorem phase_cons (m : Fin d → ℤ) (j : ℤ) (t : ℝ) (x : Fin d → ℝ) :
    phase (Fin.cons j m) (pack d (t,x)) =
      Complex.exp (↑(-2 * Real.pi * t * (j : ℝ)) * Complex.I) * phase m x := by
  simp only [phase, ← Complex.exp_add, Fin.sum_univ_succ, pack, Fin.consEquivL_apply,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  push_cast
  ring

variable {F : ℝ × (Fin d → ℝ) → ℂ}

theorem finite_window (hc : HasCompactSupport F) :
    ∃ s : Finset ℤ, ∀ j ∉ s, ∀ x, F ((j : ℝ), x) = 0 := by
  classical
  have hs := (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hc.image continuous_fst)).finite_of_discrete
  refine ⟨hs.toFinset, fun j hj x => ?_⟩
  by_contra h
  exact hj (hs.mem_toFinset.mpr ⟨((j : ℝ),x), subset_tsupport F h, rfl⟩)

noncomputable def sum_one (F : ℝ × (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :=
  ∑' j : ℤ, F ((j : ℝ), x)

theorem sum_one_smooth (hc : HasCompactSupport F) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sum_one F) ∧ HasCompactSupport (sum_one F) := by
  obtain ⟨s, hs⟩ := finite_window hc
  have he : sum_one F = fun x => ∑ j ∈ s, F ((j : ℝ), x) :=
    funext fun x => tsum_eq_sum fun j hj => hs j hj x
  rw [he]
  constructor
  · exact ContDiff.sum fun j _ => hf.comp (contDiff_const.prodMk contDiff_id)
  · refine HasCompactSupport.intro (hc.image continuous_snd) fun x hx => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h
    exact hx ⟨((j : ℝ),x), subset_tsupport F h, rfl⟩

end Lattice
end KacSpinGlass
