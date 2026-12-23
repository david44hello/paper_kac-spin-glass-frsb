-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Autocorrelations of bump functions are admissible profiles

For a smooth nonnegative `φ` on `ℝ^d` (sup norm) supported in `{‖x‖ ≤ r}` with `∫ φ = 1`, the
autocorrelation `K(x) = ∫ φ(y) φ(y - x) dy` is the convolution of `φ` with its reflection. It is
smooth, nonnegative, even, supported in `{‖x‖ ≤ 2r}`, has integral `(∫ φ)² = 1`, and its cosine
transform equals `(∫ φ(y) cos(ξ·y) dy)² + (∫ φ(y) sin(ξ·y) dy)² ≥ 0`.

Normalized smooth bump functions provide such a `φ` in every dimension, so admissible profiles
exist in every dimension.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory
open scoped ContDiff Convolution

section Autocorrelation

variable {α : Type*} [NormedAddCommGroup α] [ProperSpace α]

/-- A function vanishing outside the closed ball of radius `r` has compact support. -/
theorem autocorrelation_hasCompactSupport {f : α → ℝ} {r : ℝ}
    (hb : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => by
    by_contra h
    exact hx (mem_closedBall_zero_iff.2 (hb x h))

/-- A continuous function vanishing outside a closed ball is integrable. -/
theorem autocorrelation_integrable [MeasurableSpace α] [BorelSpace α] {f : α → ℝ}
    (hf : Continuous f) {r : ℝ} (hb : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (autocorrelation_hasCompactSupport hb)

variable {d : ℕ}

/-- The autocorrelation is the convolution of `φ` with its reflection `x ↦ φ (-x)`. -/
theorem autocorrelation_eq_convolution (φ : (Fin d → ℝ) → ℝ) :
    (fun x => ∫ y, φ y * φ (y - x)) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun z => φ (-z)) := by
  funext x
  rw [convolution_def]
  simp [neg_sub]

/-- The linear form `y ↦ ξ·y` is additive under subtraction. -/
theorem autocorrelation_dot_sub (ξ y u : Fin d → ℝ) :
    ∑ i, ξ i * (y - u) i = (∑ i, ξ i * y i) - ∑ i, ξ i * u i := by
  simp [mul_sub, Finset.sum_sub_distrib]

/-- The linear form `y ↦ ξ·y` is continuous. -/
theorem autocorrelation_continuous_dot (ξ : Fin d → ℝ) :
    Continuous fun y : Fin d → ℝ => ∑ i, ξ i * y i :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- The integrand `(x, y) ↦ φ(y) φ(y - x) cos(ξ·x)` is integrable on the product space. -/
theorem autocorrelation_integrable_prod {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) {r : ℝ}
    (hb : ∀ x, φ x ≠ 0 → ‖x‖ ≤ r) (ξ : Fin d → ℝ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      φ p.2 * φ (p.2 - p.1) * Real.cos (∑ i, ξ i * p.1 i)) (volume.prod volume) := by
  refine autocorrelation_integrable (r := 2 * r) ?_ ?_ _
  · exact ((hφ.comp continuous_snd).mul (hφ.comp (continuous_snd.sub continuous_fst))).mul
      (Real.continuous_cos.comp ((autocorrelation_continuous_dot ξ).comp continuous_fst))
  · intro p hp
    have h1 := hb p.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have h2 := hb (p.2 - p.1) (right_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have h3 : ‖p.1‖ ≤ 2 * r := by
      calc ‖p.1‖ = ‖p.2 - (p.2 - p.1)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖p.2‖ + ‖p.2 - p.1‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    have h4 : 0 ≤ r := (norm_nonneg _).trans h1
    exact norm_prod_le_iff.2 ⟨h3, by linarith⟩

/-- The cosine transform of the autocorrelation is a sum of two squares. -/
theorem autocorrelation_cosTransform_eq {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) {r : ℝ}
    (hb : ∀ x, φ x ≠ 0 → ‖x‖ ≤ r) (ξ : Fin d → ℝ) :
    cosTransform (fun x => ∫ y, φ y * φ (y - x)) ξ =
      (∫ y, φ y * Real.cos (∑ i, ξ i * y i)) ^ 2 +
        (∫ y, φ y * Real.sin (∑ i, ξ i * y i)) ^ 2 := by
  have hdot := autocorrelation_continuous_dot ξ
  have hc : Integrable fun y => φ y * Real.cos (∑ i, ξ i * y i) :=
    autocorrelation_integrable (hφ.mul (Real.continuous_cos.comp hdot))
      (fun x hx => hb x (left_ne_zero_of_mul hx)) _
  have hs : Integrable fun y => φ y * Real.sin (∑ i, ξ i * y i) :=
    autocorrelation_integrable (hφ.mul (Real.continuous_sin.comp hdot))
      (fun x hx => hb x (left_ne_zero_of_mul hx)) _
  set A := ∫ y, φ y * Real.cos (∑ i, ξ i * y i)
  set B := ∫ y, φ y * Real.sin (∑ i, ξ i * y i)
  unfold cosTransform
  calc ∫ x, (∫ y, φ y * φ (y - x)) * Real.cos (∑ i, ξ i * x i)
      = ∫ x, ∫ y, φ y * φ (y - x) * Real.cos (∑ i, ξ i * x i) := by
        congr 1; ext x; rw [integral_mul_const]
    _ = ∫ y, ∫ x, φ y * φ (y - x) * Real.cos (∑ i, ξ i * x i) :=
        integral_integral_swap (autocorrelation_integrable_prod hφ hb ξ)
    _ = ∫ y, ((φ y * Real.cos (∑ i, ξ i * y i)) * A +
          (φ y * Real.sin (∑ i, ξ i * y i)) * B) := by
        congr 1; ext y
        rw [← integral_sub_left_eq_self
          (fun x => φ y * φ (y - x) * Real.cos (∑ i, ξ i * x i)) volume y]
        simp only [sub_sub_cancel]
        have hpt : ∀ u, φ y * φ u * Real.cos (∑ i, ξ i * (y - u) i) =
            (φ y * Real.cos (∑ i, ξ i * y i)) * (φ u * Real.cos (∑ i, ξ i * u i)) +
              (φ y * Real.sin (∑ i, ξ i * y i)) * (φ u * Real.sin (∑ i, ξ i * u i)) := by
          intro u
          rw [autocorrelation_dot_sub, Real.cos_sub]
          ring
        simp_rw [hpt]
        rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = A ^ 2 + B ^ 2 := by
        rw [integral_add (hc.mul_const _) (hs.mul_const _), integral_mul_const,
          integral_mul_const]
        ring

/-- **Autocorrelations are admissible**: for a smooth nonnegative `φ` supported in
`{‖x‖ ≤ rφ}` with `∫ φ = 1`, the autocorrelation `K(x) = ∫ φ(y) φ(y - x) dy` is an admissible
profile supported in `{‖x‖ ≤ 2 rφ}`. -/
theorem sec_1_1_autocorrelation_proof {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hnn : ∀ x, 0 ≤ φ x) (rφ : ℝ) (hsupp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ rφ) (hint : ∫ x, φ x = 1) :
    Admissible d (fun x => ∫ y, φ y * φ (y - x)) (2 * rφ) := by
  have hcont : Continuous φ := hφ.continuous
  have hrefl : ∀ x, φ (-x) ≠ 0 → ‖x‖ ≤ rφ := fun x hx => norm_neg x ▸ hsupp (-x) hx
  have hφi : Integrable φ := autocorrelation_integrable hcont hsupp _
  have hrefli : Integrable fun z => φ (-z) :=
    autocorrelation_integrable (hcont.comp continuous_neg) hrefl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [autocorrelation_eq_convolution]
    exact (autocorrelation_hasCompactSupport hrefl).contDiff_convolution_right _
      (hcont.locallyIntegrable (μ := volume)) (hφ.comp contDiff_neg)
  · exact fun x => integral_nonneg fun y => mul_nonneg (hnn y) (hnn (y - x))
  · intro x
    simp only [sub_neg_eq_add]
    rw [← integral_add_right_eq_self (fun y => φ y * φ (y - x)) x]
    simp only [add_sub_cancel_right]
    congr 1
    ext y
    ring
  · intro x hx
    by_contra hlt
    apply hx
    have hzero : ∀ y, φ y * φ (y - x) = 0 := by
      intro y
      by_contra hy
      have h1 := hsupp y (left_ne_zero_of_mul hy)
      have h2 := hsupp (y - x) (right_ne_zero_of_mul hy)
      apply hlt
      calc ‖x‖ = ‖y - (y - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
        _ ≤ 2 * rφ := by linarith
    simp [hzero]
  · rw [autocorrelation_eq_convolution, integral_convolution _ hφi hrefli,
      integral_neg_eq_self φ volume, hint]
    simp
  · intro ξ
    rw [autocorrelation_cosTransform_eq hcont hsupp ξ]
    positivity

/-- **Admissible profiles exist in every dimension**: the autocorrelation of a normalized smooth
bump function supported in the unit ball is admissible. -/
theorem sec_1_1_admissible_exists_proof (d : ℕ) :
    ∃ (K : (Fin d → ℝ) → ℝ) (rK : ℝ), Admissible d K rK := by
  let f : ContDiffBump (0 : Fin d → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨_, _, sec_1_1_autocorrelation_proof (f.normed volume) f.contDiff_normed
    f.nonneg_normed 1 ?_ f.integral_normed⟩
  intro x hx
  have hmem : x ∈ Function.support (f.normed volume) := hx
  rw [f.support_normed_eq] at hmem
  exact (mem_ball_zero_iff.1 hmem).le

end Autocorrelation

end KacSpinGlass
