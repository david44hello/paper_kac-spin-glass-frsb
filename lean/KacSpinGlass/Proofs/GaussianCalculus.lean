-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.GaussianResponse
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Varying the coefficients of a finite Gaussian Hamiltonian

On a neighborhood of any parameter where the coefficients are continuous,
all Hamiltonians are bounded by a single integrable function of the disorder.
The same argument applied to their derivatives justifies differentiating
the expectation at every point of a continuously differentiable path.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Response
open Filter Topology

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (a b : ℝ → (S → Bool) → ι → ℝ) {x : ℝ}

private theorem envelope (ha : ∀ σ i, ContinuousAt (fun t => a t σ i) x) :
    ∃ M : (ι → ℝ) → ℝ, Integrable M (stdGaussian ι) ∧
      ∀ᶠ t in 𝓝 x, ∀ g σ, |gaussHam (a t) g σ| ≤ M g := by
  let B := fun σ i => |a x σ i| + 1
  let M := fun g : ι → ℝ => ∑ σ, ∑ i, B σ i * |g i|
  refine ⟨M, integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun i _ =>
    (coord i).abs.const_mul (B σ i), ?_⟩
  have hb : ∀ᶠ t in 𝓝 x, ∀ σ i, |a t σ i| < B σ i :=
    eventually_all.mpr fun σ => eventually_all.mpr fun i =>
      (ha σ i).abs.eventually (gt_mem_nhds (by unfold B; linarith))
  filter_upwards [hb] with t ht
  intro g σ
  calc
    _ ≤ ∑ i, |a t σ i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B σ i * |g i| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ht σ i).le (abs_nonneg _)
    _ ≤ M g := Finset.single_le_sum (f := fun τ => ∑ i, B τ i * |g i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold B; positivity) (Finset.mem_univ σ)

private theorem log_bound (H : (S → Bool) → ℝ) (M : ℝ) (h : ∀ σ, |H σ| ≤ M) :
    ‖Real.log (Z H)‖ ≤ M + Real.log (Fintype.card (S → Bool)) := by
  let N : ℝ := Fintype.card (S → Bool)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := S → Bool)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log (Z_pos H)]
    let σ : S → Bool := fun _ => false
    apply le_trans _ (Finset.single_le_sum (f := fun τ => Real.exp (H τ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ))
    exact Real.exp_le_exp.mpr (by change -(M + Real.log N) ≤ H σ
                                  linarith [(abs_le.mp (h σ)).1, Real.log_nonneg hN])
  · rw [Real.log_le_iff_le_exp (Z_pos H), Real.exp_add, Real.exp_log (by positivity)]
    calc
      _ ≤ ∑ _σ : S → Bool, Real.exp M :=
        Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (h σ)).2
      _ = _ := by simp [mul_comm]

theorem energy_continuous (ha : ∀ σ i, Continuous (fun t => a t σ i)) :
    Continuous (fun t => freeEnergy (a t)) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M, hM, hb⟩ := envelope a (x := x) (fun σ i => (ha σ i).continuousAt)
  refine continuousAt_of_dominated (F := fun t g => Block.logZ (a t) g)
    (Eventually.of_forall fun t => (Block.logZ_integrable (a t)).aestronglyMeasurable)
    ?_ (hM.add (integrable_const (Real.log (Fintype.card (S → Bool))))) ?_
  · filter_upwards [hb] with t ht
    exact ae_of_all _ fun g => log_bound _ _ (ht g)
  · refine ae_of_all _ fun g => ?_
    exact (show Continuous (fun t => Z (gaussHam (a t) g)) by
      unfold Z gaussHam; fun_prop).continuousAt.log (Z_pos _).ne'

private theorem slope_bound (A B : (S → Bool) → ι → ℝ) (g : ι → ℝ) (M : ℝ)
    (h : ∀ σ, |gaussHam B g σ| ≤ M) : ‖slope A B g‖ ≤ M := by
  unfold slope
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ σ, |prob (gaussHam A g) σ * gaussHam B g σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, prob (gaussHam A g) σ * M := Finset.sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_pos (prob_pos _ _)]
      exact mul_le_mul_of_nonneg_left (h σ) (prob_pos _ _).le
    _ = M := by rw [← Finset.sum_mul, prob_sum, one_mul]

private theorem log_deriv (g : ι → ℝ)
    (hd : ∀ σ i, HasDerivAt (fun t => a t σ i) (b x σ i) x) :
    HasDerivAt (fun t => Block.logZ (a t) g) (slope (a x) (b x) g) x := by
  have hh (σ) : HasDerivAt (fun t => gaussHam (a t) g σ) (gaussHam (b x) g σ) x :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd σ i).mul_const (g i)
  have hz : HasDerivAt (fun t => Z (gaussHam (a t) g))
      (∑ σ, Real.exp (gaussHam (a x) g σ) * gaussHam (b x) g σ) x :=
    HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => (hh σ).exp
  have he : slope (a x) (b x) g =
      (∑ σ, Real.exp (gaussHam (a x) g σ) * gaussHam (b x) g σ) /
        Z (gaussHam (a x) g) := by
    simp only [slope, prob, Finset.sum_div, div_mul_eq_mul_div]
  rw [he]
  exact hz.log (Z_pos _).ne'

theorem energy_deriv (hb : ∀ σ i, ContinuousAt (fun t => b t σ i) x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ σ i, HasDerivAt (fun t => a t σ i) (b y σ i) y) :
    HasDerivAt (fun t => freeEnergy (a t))
      (∫ g, gibbsPair (gaussHam (a x) g) (covTest (a x) (b x)) ∂stdGaussian ι) x := by
  obtain ⟨M, hM, hM'⟩ := envelope b hb
  rw [← slope_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => Block.logZ (a t)) (F' := fun t => slope (a t) (b t))
    (hd.and hM' : {y | _} ∈ 𝓝 x)
    (Eventually.of_forall fun t => (Block.logZ_integrable (a t)).aestronglyMeasurable)
    (Block.logZ_integrable (a x)) (slope_int (a x) (b x)).aestronglyMeasurable
    ?_ hM ?_).2
  · exact ae_of_all _ fun g y hy => slope_bound _ _ _ _ (hy.2 g)
  · exact ae_of_all _ fun g y hy => log_deriv a b g hy.1

end Response
end KacSpinGlass
