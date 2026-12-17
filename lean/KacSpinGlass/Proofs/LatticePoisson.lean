-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.LatticeSplit

/-!
# Poisson summation on the standard lattice in finite dimension

Apply the one-dimensional Schwartz formula to the integral in the remaining
variables. At each frequency of those variables this identifies one row of
the Fourier series. Absolute convergence allows the rows to be summed.
-/

@[expose] public section
namespace KacSpinGlass
namespace Lattice
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff

private theorem poisson_line (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∑' j : ℤ, g j =
      ∑' j : ℤ, ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * (j : ℝ)) * Complex.I) * g t := by
  have h := SchwartzMap.tsum_eq_tsum_fourier (hc.toSchwartzMap hg) 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero,
    mul_one, SchwartzMap.fourier_coe] at h
  simpa only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul] using! h

variable {d : ℕ}

private theorem line_coeff (f : (Fin (d+1) → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (m : Fin d → ℤ) :
    coeff (sum_one (f ∘ pack d)) m = ∑' j : ℤ, coeff f (Fin.cons j m) := by
  let F := f ∘ pack d
  have hF : ContDiff ℝ ∞ F := hf.comp (pack d).contDiff
  have hFc : HasCompactSupport F := hc.comp_homeomorph (pack d).toHomeomorph
  let G := fun p : ℝ × (Fin d → ℝ) => phase m p.2 * F p
  have hG : ContDiff ℝ ∞ G := ((phase_smooth m).comp contDiff_snd).mul hF
  have hGc : HasCompactSupport G := hFc.mul_left
  let g := fun t : ℝ => ∫ x, G (t,x)
  have hline : coeff (sum_one (f ∘ pack d)) m = ∑' j : ℤ, g j := by
    obtain ⟨s, hs⟩ := finite_window hFc
    have hg (j : ℤ) (hj : j ∉ s) : g j = 0 := by simp [g, G, hs j hj]
    have he : sum_one (f ∘ pack d) = fun x => ∑ j ∈ s, F ((j : ℝ),x) :=
      funext fun x => tsum_eq_sum fun j hj => hs j hj x
    rw [tsum_eq_sum hg, coeff, he]
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum s (f := fun j x => G ((j : ℝ),x)) fun j _ =>
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (slice_support hGc _)
  rw [hline, poisson_line g (marginal_smooth hGc hG) (marginal_support hGc)]
  apply tsum_congr
  intro j
  let u := fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * (j : ℝ)) * Complex.I)
  let Q := fun p : ℝ × (Fin d → ℝ) => u p.1 * G p
  have hu : Continuous u := by unfold u; fun_prop
  have hQ : Integrable Q :=
    ((hu.comp continuous_fst).mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
  rw [coeff, packed_integral]
  have he : (fun p : ℝ × (Fin d → ℝ) => phase (Fin.cons j m) (pack d p) * f (pack d p)) = Q := by
    funext p
    obtain ⟨t,x⟩ := p
    rw [phase_cons, mul_assoc]
    rfl
  rw [he]
  refine Eq.trans ?_ (integral_prod Q hQ).symm
  simp only [Q, G, g, u, integral_const_mul]

theorem poisson (f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∑' n : Fin d → ℤ, f (lift n) = ∑' m, coeff f m := by
  induction d with
  | zero =>
    rw [tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : lift i = 0 := Subsingleton.elim _ _
    rw [coeff, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), integral_dirac, hz]
    simp [phase]
  | succ d ih =>
    have hs := sum_one_smooth (hc.comp_homeomorph (pack d).toHomeomorph)
      (hf.comp (pack d).contDiff)
    rw [split_sum _ (samples_summable f hc), split_sum _ (coeff_summable f hf hc)]
    simp_rw [split_lift, ← line_coeff f hf hc]
    exact ih (sum_one (f ∘ pack d)) hs.1 hs.2

end Lattice
end KacSpinGlass
