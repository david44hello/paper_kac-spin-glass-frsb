-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.GaussianCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gaussian interpolation for the finite spin model

Use one product Gaussian indexed by the disjoint union of the two sets
of bonds. The coefficient path is continuous on the closed interval and
has continuous velocity on the open interval. Its covariance response
is half the diagonal-minus-pair difference of the two covariance kernels.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Interpolation
open Filter Topology Response

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
  (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ)

private noncomputable def merge (g : ι → ℝ) (h : κ → ℝ) : (ι ⊕ κ) → ℝ :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).symm (g, h)

private theorem split (F : ((ι ⊕ κ) → ℝ) → ℝ)
    (hi : Integrable F (stdGaussian (ι ⊕ κ))) :
    (∫ w, F w ∂stdGaussian (ι ⊕ κ)) =
      ∫ g, ∫ h, F (merge g h) ∂stdGaussian κ ∂stdGaussian ι := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have : IsProbabilityMeasure (stdGaussian κ) := by unfold stdGaussian; infer_instance
  have hp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : ι ⊕ κ => ℝ) (fun _ => gaussianReal 0 1)
  have hj := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  exact (hp.integral_comp' F).symm.trans (integral_prod _ hj)

noncomputable def path (t : ℝ) (σ : S → Bool) : (ι ⊕ κ) → ℝ :=
  Sum.elim (fun i => Real.sqrt t * a σ i) (fun k => Real.sqrt (1 - t) * b σ k)

noncomputable def velocity (t : ℝ) (σ : S → Bool) : (ι ⊕ κ) → ℝ :=
  Sum.elim (fun i => 1 / (2 * Real.sqrt t) * a σ i)
    (fun k => -1 / (2 * Real.sqrt (1 - t)) * b σ k)

omit [Fintype S] [DecidableEq S] in
private theorem ham_path (t : ℝ) (g : ι → ℝ) (h : κ → ℝ) :
    gaussHam (path a b t) (merge g h) = interpHam a b t g h := by
  funext σ
  unfold interpHam gaussHam
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  change (∑ i, (Real.sqrt t * a σ i) * g i) +
    (∑ k, (Real.sqrt (1 - t) * b σ k) * h k) = _
  simp only [mul_assoc]

theorem energy_path : interpFreeEnergy a b = fun t => freeEnergy (path a b t) := by
  funext t
  change _ = ∫ w, Block.logZ (path a b t) w ∂stdGaussian _
  rw [split _ (Block.logZ_integrable _)]
  simp only [Block.logZ, ham_path, interpFreeEnergy]

def gap (σ τ : S → Bool) : ℝ :=
  (hamCov a σ σ - hamCov b σ σ) - (hamCov a σ τ - hamCov b σ τ)

omit [Fintype S] [DecidableEq S] in
theorem response_path {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ τ : S → Bool) :
    covTest (path a b t) (velocity a b t) σ τ = (1 / 2 : ℝ) * gap a b σ τ := by
  have ht₁ := (Real.sqrt_pos.mpr ht.1).ne'
  have ht₂ := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hleft (i : ι) :
      1 / (2 * Real.sqrt t) * a σ i * (Real.sqrt t * a σ i - Real.sqrt t * a τ i) =
        (1 / 2 : ℝ) * (a σ i * a σ i - a σ i * a τ i) := by field_simp
  have hright (k : κ) :
      -1 / (2 * Real.sqrt (1 - t)) * b σ k *
        (Real.sqrt (1 - t) * b σ k - Real.sqrt (1 - t) * b τ k) =
        -(1 / 2 : ℝ) * (b σ k * b σ k - b σ k * b τ k) := by field_simp
  simp only [covTest, Fintype.sum_sum_type, path, velocity, Sum.elim_inl, Sum.elim_inr,
    hleft, hright, ← Finset.mul_sum, Finset.sum_sub_distrib, gap, hamCov]
  ring

theorem derivative {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (interpFreeEnergy a b) ((1 / 2 : ℝ) *
      ∫ g, ∫ h, gibbsPair (interpHam a b t g h) (gap a b) ∂stdGaussian κ ∂stdGaussian ι) t := by
  have hc (σ : S → Bool) (i) : ContinuousAt (fun x => velocity a b x σ i) t := by
    cases i with
    | inl i =>
      exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht.1).ne')).mul continuousAt_const
    | inr k =>
      exact (continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id).sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')).mul continuousAt_const
  have hd : ∀ᶠ x in 𝓝 t, ∀ σ i,
      HasDerivAt (fun y => path a b y σ i) (velocity a b x σ i) x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    intro σ i
    cases i with
    | inl i => exact (Real.hasDerivAt_sqrt hx.1.ne').mul_const (a σ i)
    | inr k => exact (((hasDerivAt_id' x).const_sub 1).sqrt
        (sub_pos.mpr hx.2).ne').mul_const (b σ k)
  have h := energy_deriv (path a b) (velocity a b) hc hd
  rw [energy_path]
  have hp (H : (S → Bool) → ℝ) : gibbsPair H (covTest (path a b t) (velocity a b t)) =
      (1 / 2 : ℝ) * gibbsPair H (gap a b) := by
    simp only [pair_eq, response_path _ _ ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hp, integral_const_mul] at h
  rw [split _ (pair_int _ _)] at h
  simp_rw [ham_path] at h
  exact h

end Interpolation

/-- Gaussian interpolation for arbitrary finite coefficient arrays, including
degenerate covariances and empty index sets. -/
theorem eq_11_gaussian_interpolation_proof : GaussianInterpolation := by
  intro S ι κ _ _ _ _ a b
  refine ⟨?_, fun t ht => Interpolation.derivative a b ht⟩
  rw [Interpolation.energy_path]
  apply Continuous.continuousOn
  apply Response.energy_continuous
  intro σ i
  cases i <;> simp only [Interpolation.path, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
end KacSpinGlass
