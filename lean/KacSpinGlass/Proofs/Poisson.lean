-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Proofs.LatticePoisson

/-!
# Poisson summation with the cosine transform

Multiply the function by the character at frequency `θ`, apply the
lattice formula, and take real parts. No evenness is needed for this
real-part identity.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff

variable {d : ℕ}

private noncomputable def twist (f : (Fin d → ℝ) → ℝ) (θ x : Fin d → ℝ) : ℂ :=
  Complex.exp (↑(-(∑ i, θ i * x i)) * Complex.I) * (f x : ℂ)

private theorem twist_re (f : (Fin d → ℝ) → ℝ) (θ x : Fin d → ℝ) :
    (twist f θ x).re = f x * Real.cos (∑ i, θ i * x i) := by
  rw [twist, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

private theorem twist_add (f : (Fin d → ℝ) → ℝ) (θ x : Fin d → ℝ) (m : Fin d → ℤ) :
    phase m x * twist f θ x = twist f (θ + fun i => 2 * Real.pi * m i) x := by
  unfold twist phase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← add_mul, ← Complex.ofReal_add]
  congr 2
  rw [Finset.mul_sum]
  have h : ∑ i, -2 * Real.pi * (x i * (m i : ℝ)) =
      -(∑ i, 2 * Real.pi * (m i : ℝ) * x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

theorem poisson_cos (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (θ : Fin d → ℝ) :
    Summable (fun m : Fin d → ℤ => cosTransform f (θ + fun i => 2 * Real.pi * m i)) ∧
      ∑' y : Fin d → ℤ, f (fun i => (y i : ℝ)) * Real.cos (∑ i, θ i * y i) =
        ∑' m : Fin d → ℤ, cosTransform f (θ + fun i => 2 * Real.pi * m i) := by
  have ht (w : Fin d → ℝ) : ContDiff ℝ ∞ (twist f w) := by
    have := complex_coe_smooth
    unfold twist
    fun_prop
  have hs (w : Fin d → ℝ) : HasCompactSupport (twist f w) :=
    (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_left
  have he (m : Fin d → ℤ) :
      (coeff (twist f θ) m).re = cosTransform f (θ + fun i => 2 * Real.pi * m i) := by
    unfold coeff cosTransform
    simp_rw [twist_add]
    let w := θ + fun i => 2 * Real.pi * m i
    have h := ((ht w).continuous.integrable_of_hasCompactSupport (μ := volume) (hs w))
    have hi : ∫ x, (twist f w x).re = (∫ x, twist f w x).re := integral_re h
    simp_rw [twist_re] at hi
    exact hi.symm
  have hsumm := coeff_summable _ (ht θ) (hs θ)
  constructor
  · simp_rw [← he]
    exact Summable.of_norm_bounded hsumm.norm fun m => by
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
  · have hp := congrArg Complex.re (poisson _ (ht θ) (hs θ))
    rw [Complex.re_tsum (samples_summable _ (hs θ)), Complex.re_tsum hsumm] at hp
    simp_rw [he, twist_re, lift] at hp
    exact hp

end Lattice

/-- The lattice summation identity used for the Kac normalization and
the positivity of the periodized coupling matrix. -/
theorem lemma_2_1_poisson_summation_proof : PoissonSummation :=
  fun _ f hf hc _ θ => Lattice.poisson_cos f hf hc θ

end KacSpinGlass
