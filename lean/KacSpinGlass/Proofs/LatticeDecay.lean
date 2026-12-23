-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Summing the Fourier transform on the integer lattice

Schwartz decay of order `2d` dominates the product of the one-dimensional
summable weights `(1 + |n|)⁻²`. This gives absolute convergence in all
dimensions, including dimension zero.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff

variable {d : ℕ}

def lift (m : Fin d → ℤ) : Fin d → ℝ := fun i => (m i : ℝ)

noncomputable def phase (m : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ∑ i, x i * (m i : ℝ)) * Complex.I)

noncomputable def coeff (f : (Fin d → ℝ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ∫ x, phase m x * f x

theorem weight (d : ℕ) :
    Summable (fun m : Fin d → ℤ => ∏ i, ((1 + |(m i : ℝ)|) ^ 2)⁻¹) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have hw : Summable (fun z : ℤ => ((1 + |(z : ℝ)|) ^ 2)⁻¹) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
      rw [summable_int_iff_summable_nat_and_neg]
      constructor <;> simpa [add_comm] using h
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).summable_iff]
    have hp := hw.mul_of_nonneg ih (fun i => by simp; positivity)
      (fun m => by simp; positivity)
    refine hp.congr fun p => ?_
    simp [Fin.prod_univ_succ, mul_comm]

private theorem schwartz_sum (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Summable (fun m : Fin d → ℤ => f (WithLp.toLp 2 (lift m))) := by
  let k := 2 * d
  let C := (2 : ℝ) ^ k *
    ((Finset.Iic (k, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f)
  refine Summable.of_norm_bounded ((weight d).mul_left C) fun m => ?_
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (lift m)
  have hb : (1 + ‖x‖) ^ k * ‖f x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
        (k := k) (n := 0) le_rfl le_rfl f x)
  have hcoord (i : Fin d) : |(m i : ℝ)| ≤ ‖x‖ := by
    simpa only [x, lift, WithLp.ofLp_toLp, Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hprod : ∏ i, (1 + |(m i : ℝ)|) ^ 2 ≤ (1 + ‖x‖) ^ k := by
    calc
      _ ≤ ∏ _i : Fin d, (1 + ‖x‖) ^ 2 := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun i _ => pow_le_pow_left₀ (by positivity) (by gcongr; exact hcoord i) 2
      _ = _ := by simp [k, pow_mul]
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans hb

theorem coeff_summable (f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Summable (coeff f) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hc.comp_homeomorph e.toHomeomorph).toSchwartzMap (hf.comp e.contDiff)
  refine (schwartz_sum (𝓕 F)).congr fun m => ?_
  rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp e.symm.toHomeomorph.measurableEmbedding]
  unfold coeff
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (↑(-2 * Real.pi *
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (lift m))) *
      Complex.I) • f x = phase m x * f x
  simp [PiLp.inner_apply, lift, phase, smul_eq_mul, mul_comm]

end Lattice
end KacSpinGlass
