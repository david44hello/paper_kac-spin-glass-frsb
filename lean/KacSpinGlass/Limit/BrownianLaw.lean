-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The law of a series of independent Gaussian variables

`stdGaussProd ι` is the law of independent standard Gaussian variables `ω p`, `p : ι`. If the finite
sums `∑ p ∈ s N, a t p * ω p` converge almost surely to `X t`, and `∑ p ∈ s N, a t p * a t' p` tends
to `min t t'`, then `X` is a pre-Brownian motion (`isPreBrownianReal_of_series`). The proof is by
characteristic functions, so convergence in `L²` is not needed.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {ι : Type*}

/-- The law of independent standard Gaussian variables with indices in `ι`. -/
noncomputable def stdGaussProd (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

instance : IsProbabilityMeasure (stdGaussProd ι) := by
  unfold stdGaussProd
  infer_instance

lemma hasLaw_coord (p : ι) :
    HasLaw (fun ω : ι → ℝ => ω p) (gaussianReal 0 1) (stdGaussProd ι) :=
  (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) p).hasLaw

lemma iIndepFun_mul_coord (a : ι → ℝ) :
    iIndepFun (fun p (ω : ι → ℝ) => a p * ω p) (stdGaussProd ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun p x => a p * x)
    fun p => measurable_const_mul (a p)

/-! ## Finite sums -/

lemma charFun_mul_coord (a : ι → ℝ) (p : ι) :
    charFun ((stdGaussProd ι).map fun ω => a p * ω p) 1
      = Complex.exp (-((a p ^ 2 : ℝ) : ℂ) / 2) := by
  rw [(gaussianReal_const_mul (hasLaw_coord p) (a p)).map_eq, charFun_gaussianReal]
  congr 1
  simp
  ring

/-- The characteristic function of a finite sum of independent Gaussian variables. -/
lemma integral_exp_sum (s : Finset ι) (a : ι → ℝ) :
    ∫ ω, Complex.exp (((∑ p ∈ s, a p * ω p : ℝ) : ℂ) * Complex.I) ∂(stdGaussProd ι)
      = Complex.exp (-((∑ p ∈ s, a p ^ 2 : ℝ) : ℂ) / 2) := by
  have hm (p : ι) : Measurable fun ω : ι → ℝ => a p * ω p := by fun_prop
  have h := iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := s)
    (fun p _ => (hm p).aemeasurable) ((iIndepFun_mul_coord a).restrict s)
  have h1 := congrFun h 1
  rw [charFun_apply_real, integral_map (Finset.measurable_sum s fun p _ => hm p).aemeasurable
    (by fun_prop)] at h1
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [h1, Finset.prod_apply, Finset.prod_congr rfl fun p _ => charFun_mul_coord a p,
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-! ## Limits -/

/-- The characteristic function of an almost sure limit of finite sums. -/
lemma integral_exp_limit {s : ℕ → Finset ι} {a : ι → ℝ} {Z : (ι → ℝ) → ℝ} {v : ℝ}
    (hZ : ∀ᵐ ω ∂(stdGaussProd ι), Tendsto (fun N => ∑ p ∈ s N, a p * ω p) atTop (𝓝 (Z ω)))
    (hv : Tendsto (fun N => ∑ p ∈ s N, a p ^ 2) atTop (𝓝 v)) :
    ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂(stdGaussProd ι) = Complex.exp (-(v : ℂ) / 2) := by
  have hc : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) := by fun_prop
  have hc' : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) / 2) := by fun_prop
  have h1 : Tendsto (fun N => ∫ ω, Complex.exp (((∑ p ∈ s N, a p * ω p : ℝ) : ℂ) * Complex.I)
      ∂(stdGaussProd ι)) atTop
      (𝓝 (∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂(stdGaussProd ι))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
      (integrable_const 1) (fun N => ?_) ?_
    · exact (hc.measurable.comp (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hZ] with ω hω using (hc.tendsto _).comp hω
  simp only [integral_exp_sum] at h1
  exact tendsto_nhds_unique h1 ((hc'.tendsto v).comp hv)

lemma aemeasurable_limit {s : ℕ → Finset ι} {a : ι → ℝ} {Z : (ι → ℝ) → ℝ}
    (hZ : ∀ᵐ ω ∂(stdGaussProd ι), Tendsto (fun N => ∑ p ∈ s N, a p * ω p) atTop (𝓝 (Z ω))) :
    AEMeasurable Z (stdGaussProd ι) :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun N => (Finset.measurable_sum (s N) fun p _ => by fun_prop).aemeasurable) hZ

/-! ## The finite-dimensional laws -/

/-- A linear functional on `I → ℝ` in coordinates. -/
lemma dual_eq_sum (I : Finset ℝ≥0) (L : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The variance of a linear functional under the finite-dimensional law of Brownian motion. -/
lemma variance_projectiveFamily_dual (I : Finset ℝ≥0) (L : StrongDual ℝ (I → ℝ)) :
    Var[L; BrownianReal.projectiveFamily I]
      = ∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) * min (i : ℝ) (j : ℝ) := by
  have hL : (L : (I → ℝ) → ℝ) = fun x => ∑ i, L (Pi.single i 1) * x i := funext (dual_eq_sum I L)
  have hm (i : I) : MemLp (fun x : I → ℝ => L (Pi.single i 1) * x i) 2
      (BrownianReal.projectiveFamily I) :=
    ((IsGaussian.hasGaussianLaw_id.eval i).memLp_two).const_mul _
  conv_lhs => rw [hL]
  rw [variance_fun_sum hm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    BrownianReal.covariance_eval_projectiveFamily]
  push_cast
  ring

lemma charFunDual_projectiveFamily (I : Finset ℝ≥0) (L : StrongDual ℝ (I → ℝ)) :
    charFunDual (BrownianReal.projectiveFamily I) L
      = Complex.exp (-((∑ i : I, ∑ j : I,
          L (Pi.single i 1) * L (Pi.single j 1) * min (i : ℝ) (j : ℝ) : ℝ) : ℂ) / 2) := by
  rw [IsGaussian.charFunDual_eq, variance_projectiveFamily_dual]
  have h0 : ∫ x, (L x : ℂ) ∂(BrownianReal.projectiveFamily I) = 0 := by
    rw [integral_complex_ofReal, L.integral_comp_id_comm IsGaussian.integrable_id,
      BrownianReal.integral_id_projectiveFamily, map_zero, Complex.ofReal_zero]
  rw [h0, zero_mul, zero_sub, neg_div]

/-- Linear combinations of the finite sums. -/
lemma sum_comb (I : Finset ℝ≥0) (c : I → ℝ) (a : ℝ≥0 → ι → ℝ) (s : Finset ι) (ω : ι → ℝ) :
    ∑ p ∈ s, (∑ i : I, c i * a i p) * ω p = ∑ i : I, c i * ∑ p ∈ s, a i p * ω p := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Squares of the coefficients of linear combinations. -/
lemma sum_comb_sq (I : Finset ℝ≥0) (c : I → ℝ) (a : ℝ≥0 → ι → ℝ) (s : Finset ι) :
    ∑ p ∈ s, (∑ i : I, c i * a i p) ^ 2
      = ∑ i : I, ∑ j : I, c i * c j * ∑ p ∈ s, a i p * a j p := by
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

/-- **A Gaussian series with the covariance `min` is a pre-Brownian motion.** -/
theorem isPreBrownianReal_of_series {s : ℕ → Finset ι} {a : ℝ≥0 → ι → ℝ}
    {X : ℝ≥0 → (ι → ℝ) → ℝ}
    (hX : ∀ t, ∀ᵐ ω ∂(stdGaussProd ι),
      Tendsto (fun N => ∑ p ∈ s N, a t p * ω p) atTop (𝓝 (X t ω)))
    (hcov : ∀ t t', Tendsto (fun N => ∑ p ∈ s N, a t p * a t' p) atTop (𝓝 (min (t : ℝ) t'))) :
    IsPreBrownianReal X (stdGaussProd ι) where
  hasLaw I := by
    have hm : AEMeasurable (fun ω => I.restrict (X · ω)) (stdGaussProd ι) :=
      AEMeasurable.of_eval fun i => aemeasurable_limit (hX i)
    refine ⟨hm, ?_⟩
    have := (Measure.isProbabilityMeasure_map_iff hm).2 (inferInstanceAs
      (IsProbabilityMeasure (stdGaussProd ι)))
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_projectiveFamily, charFunDual_apply, integral_map hm (by fun_prop)]
    have hae : ∀ᵐ ω ∂(stdGaussProd ι), ∀ i : I,
        Tendsto (fun N => ∑ p ∈ s N, a i p * ω p) atTop (𝓝 (X i ω)) :=
      ae_all_iff.2 fun i => hX i
    refine integral_exp_limit (s := s) (a := fun p => ∑ i : I, L (Pi.single i 1) * a i p) ?_ ?_
    · filter_upwards [hae] with ω hω
      simp only [sum_comb I (fun i => L (Pi.single i 1)) a]
      rw [dual_eq_sum I L]
      exact tendsto_finsetSum _ fun i _ => (hω i).const_mul _
    · simp only [sum_comb_sq I (fun i => L (Pi.single i 1)) a]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hcov i j).const_mul _

end KacSpinGlass.Limit
