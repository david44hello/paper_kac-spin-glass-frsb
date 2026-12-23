-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import KacSpinGlass.Limit.GaussSeries
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence of the centered Gaussian field on a separable Hilbert space

`Y v = β ∑ ⟪b k, v⟫ g k` for an orthonormal basis `b` and independent standard Gaussian `g k`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

private theorem gaussSeq_probability : IsProbabilityMeasure gaussSeq :=
  isProbabilityMeasure_gaussSeq

private theorem isGaussField_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] :
    IsGaussField 0 gaussSeq (fun (_ : E) (_ : ℕ → ℝ) => (0 : ℝ)) := by
  have : IsProbabilityMeasure gaussSeq := gaussSeq_probability
  refine
    { prob := inferInstance
      meas := measurable_const
      charFun := ?_
      approx := ?_ }
  · intro n v t
    simp
  · refine ⟨fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro m
      exact measurable_const
    · intro m g
      exact continuous_const
    · intro m v
      simp
    · intro v
      simp

private theorem gauss_norm_smul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℝ) (v : E) :
    ‖β • v‖ ^ 2 = β ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- A unit-covariance field gives every covariance parameter by rescaling its vector argument. -/
private theorem rescale_gaussField {E Γ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Γ] {γ : Measure Γ} {Y : E → Γ → ℝ}
    (hY : IsGaussField 1 γ Y) (β : ℝ) :
    IsGaussField β γ (fun v g => Y (β • v) g) := by
  have hscale : Continuous (fun v : E => β • v) :=
    continuous_const.smul continuous_id
  have hpair : Measurable (fun p : E × Γ => (β • p.1, p.2)) :=
    (hscale.measurable.comp measurable_fst).prodMk measurable_snd
  refine
    { prob := hY.prob
      meas := hY.meas.comp hpair
      charFun := ?_
      approx := ?_ }
  · intro n v t
    have hsum :
        (∑ j, t j • (β • v j)) = β • ∑ j, t j • v j := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact smul_comm (t j) β (v j)
    simpa only [one_pow, one_mul, hsum, gauss_norm_smul_sq] using
      (hY.charFun n (fun j => β • v j) t)
  · rcases hY.approx with ⟨Y', hmeas, hcont, hbound, hlim⟩
    refine ⟨fun m v g => Y' m (β • v) g, ?_, ?_, ?_, ?_⟩
    · intro m
      exact (hmeas m).comp hpair
    · intro m g
      exact (hcont m g).comp hscale
    · intro m v
      simpa only [one_pow, one_mul, gauss_norm_smul_sq] using
        (hbound m (β • v))
    · intro v
      exact hlim (β • v)

/-- Finite coordinate sums, before imposing any basis conditions on `b`. -/
private noncomputable def gaussPartial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (v : E) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ⟪b k, v⟫ * g k

private theorem gaussPartial_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E) (g : ℕ → ℝ) :
    gaussPartial b 0 v g = 0 := by
  simp [gaussPartial]

private theorem gaussPartial_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (v : E) (g : ℕ → ℝ) :
    gaussPartial b (m + 1) v g =
      gaussPartial b m v g + ⟪b m, v⟫ * g m := by
  classical
  simp only [gaussPartial, Finset.sum_range_succ]

/-- If the coefficients vanish from `N` onwards, the partial sums converge everywhere,
without a probabilistic convergence theorem. -/
private theorem gaussPartial_tendsto_of_finiteCoefficients {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (v : E) (g : ℕ → ℝ) (N : ℕ)
    (hzero : ∀ k, N ≤ k → ⟪b k, v⟫ = 0) :
    Tendsto (fun m => gaussPartial b m v g) atTop
      (𝓝 (gaussPartial b N v g)) := by
  have hstable (m : ℕ) (hm : N ≤ m) :
      gaussPartial b m v g = gaussPartial b N v g := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
        rw [gaussPartial_succ, ih, hzero m hm, zero_mul, add_zero]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨N, fun m hm => ?_⟩
  simpa only [hstable m hm, dist_self] using hε

private theorem gaussPartial_measurable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : ℕ → E) (m : ℕ) :
    Measurable (fun p : E × (ℕ → ℝ) => gaussPartial b m p.1 p.2) := by
  classical
  unfold gaussPartial
  refine Finset.measurable_sum _ fun k hk => ?_
  have hcoeff : Measurable (fun v : E => ⟪b k, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  exact (hcoeff.comp measurable_fst).mul
    ((measurable_pi_apply k).comp measurable_snd)

private theorem gaussPartial_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (g : ℕ → ℝ) :
    Continuous (fun v : E => gaussPartial b m v g) := by
  classical
  unfold gaussPartial
  exact continuous_finsetSum _ fun k hk =>
    (continuous_const.inner continuous_id).mul continuous_const

/-- Finite linear combinations of coordinate sums reduce to one vector argument. -/
private theorem gaussPartial_linearCombination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m n : ℕ)
    (v : Fin n → E) (t : Fin n → ℝ) (g : ℕ → ℝ) :
    (∑ j, t j * gaussPartial b m (v j) g) =
      gaussPartial b m (∑ j, t j • v j) g := by
  classical
  simp only [gaussPartial, Finset.mul_sum, inner_sum, inner_smul_right,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  exact (mul_assoc _ _ _).symm

/-- A fixed choice of the series limit, also defined where convergence fails. -/
private noncomputable def gaussSeriesLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E) (g : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun m : ℕ => gaussPartial b m v g)

/-- Joint measurability of the chosen limit does not require almost-sure convergence. -/
private theorem gaussSeriesLimit_measurable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : ℕ → E) :
    Measurable (fun p : E × (ℕ → ℝ) => gaussSeriesLimit b p.1 p.2) := by
  have hm : ∀ m : ℕ, StronglyMeasurable
      (fun p : E × (ℕ → ℝ) => gaussPartial b m p.1 p.2) :=
    fun m => (gaussPartial_measurable b m).stronglyMeasurable
  simpa only [gaussSeriesLimit] using
    (MeasureTheory.StronglyMeasurable.limUnder
      (l := (atTop : Filter ℕ)) hm).measurable

private theorem gaussPartial_tendsto_limit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E) (g : ℕ → ℝ)
    (h : ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) :
    Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 (gaussSeriesLimit b v g)) := by
  obtain ⟨c, hc⟩ := h
  unfold gaussSeriesLimit
  rw [hc.limUnder_eq]
  exact hc

/-- Almost-sure convergence passes the finite linear-combination identity to the limit.
Only finitely many vector arguments are used, so their exceptional sets can be combined. -/
private theorem gaussSeriesLimit_linearCombination_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)
    (hconv : ∀ v : E, ∀ᵐ g ∂gaussSeq,
      ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c))
    (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ) :
    (fun g => ∑ j, t j * gaussSeriesLimit b (v j) g) =ᵐ[gaussSeq]
      (fun g => gaussSeriesLimit b (∑ j, t j • v j) g) := by
  classical
  have hv : ∀ᵐ g ∂gaussSeq, ∀ j : Fin n,
      ∃ c : ℝ, Tendsto (fun m => gaussPartial b m (v j) g) atTop (𝓝 c) :=
    ae_all_iff.mpr (fun j => hconv (v j))
  filter_upwards [hv, hconv (∑ j, t j • v j)] with g hg hz
  have hsum :
      Tendsto (fun m => ∑ j, t j * gaussPartial b m (v j) g) atTop
        (𝓝 (∑ j, t j * gaussSeriesLimit b (v j) g)) := by
    exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (gaussPartial_tendsto_limit b (v j) g (hg j))
  have heq :
      (fun m : ℕ => ∑ j, t j * gaussPartial b m (v j) g) =
        (fun m : ℕ => gaussPartial b m (∑ j, t j • v j) g) := by
    funext m
    exact gaussPartial_linearCombination b m n v t g
  rw [heq] at hsum
  exact tendsto_nhds_unique hsum
    (gaussPartial_tendsto_limit b (∑ j, t j • v j) g hz)

/-- The characteristic integrals of the partial sums converge to that of the chosen
series limit. The dominating function is the constant function `1`. -/
private theorem gaussSeriesLimit_charFun_tendsto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : ℕ → E) (v : E)
    (hconv : ∀ᵐ g ∂gaussSeq,
      ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) :
    Tendsto
      (fun m => ∫ g, Complex.exp
        (Complex.I * ((gaussPartial b m v g : ℝ) : ℂ)) ∂gaussSeq)
      atTop
      (𝓝 (∫ g, Complex.exp
        (Complex.I * ((gaussSeriesLimit b v g : ℝ) : ℂ)) ∂gaussSeq)) := by
  have : IsProbabilityMeasure gaussSeq := gaussSeq_probability
  let φ : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  have hφ : Continuous φ :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : ∀ m : ℕ,
      AEStronglyMeasurable (fun g : ℕ → ℝ => φ (gaussPartial b m v g)) gaussSeq := by
    intro m
    have hm : Measurable (fun g : ℕ → ℝ => gaussPartial b m v g) :=
      (gaussPartial_measurable b m).comp
        (measurable_const.prodMk measurable_id)
    exact (hφ.measurable.comp hm).aestronglyMeasurable
  have hbound : ∀ m : ℕ, ∀ᵐ g ∂gaussSeq,
      ‖φ (gaussPartial b m v g)‖ ≤ (1 : ℝ) := by
    intro m
    filter_upwards [] with g
    simp [φ, Complex.norm_exp, Complex.mul_re]
  have hlim : ∀ᵐ g ∂gaussSeq,
      Tendsto (fun m => φ (gaussPartial b m v g)) atTop
        (𝓝 (φ (gaussSeriesLimit b v g))) := by
    filter_upwards [hconv] with g hg
    exact (hφ.tendsto _).comp (gaussPartial_tendsto_limit b v g hg)
  simpa only [φ] using
    (tendsto_integral_of_dominated_convergence
      (fun _ : (ℕ → ℝ) => (1 : ℝ))
      hmeas (integrable_const (1 : ℝ)) hbound hlim)

/-- Adding the next independent Gaussian coordinate multiplies the characteristic
integral by its one-dimensional Gaussian characteristic function. No basis
assumption on `b` is needed here. -/
private theorem gaussPartial_charFun_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (v : E) :
    (∫ g, Complex.exp
      (Complex.I * ((gaussPartial b (m + 1) v g : ℝ) : ℂ)) ∂gaussSeq) =
      (∫ g, Complex.exp
        (Complex.I * ((gaussPartial b m v g : ℝ) : ℂ)) ∂gaussSeq) *
      Complex.exp (-((⟪b m, v⟫ ^ 2 / 2 : ℝ) : ℂ)) := by
  classical
  have : IsProbabilityMeasure gaussSeq := gaussSeq_probability
  have hmap (k : ℕ) :
      gaussSeq.map (fun g : ℕ → ℝ => g k) = gaussianReal 0 1 := by
    exact
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ => gaussianReal 0 1) k).map_eq
  have hcoord (k : ℕ) :
      charFun (gaussSeq.map (fun g : ℕ → ℝ => ⟪b k, v⟫ * g k)) (1 : ℝ) =
        Complex.exp (-((⟪b k, v⟫ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [charFun_map_mul_comp (measurable_pi_apply k).aemeasurable,
      hmap k, mul_one, charFun_gaussianReal]
    congr 1
    push_cast; norm_num
  have hind :
      iIndepFun (fun k (g : ℕ → ℝ) => ⟪b k, v⟫ * g k) gaussSeq := by
    unfold gaussSeq
    exact iIndepFun_infinitePi
      (X := fun k (x : ℝ) => ⟪b k, v⟫ * x) (by fun_prop)
  have hprod (l : ℕ) :
      charFun (gaussSeq.map (gaussPartial b l v)) (1 : ℝ) =
        ∏ k ∈ Finset.range l,
          Complex.exp (-((⟪b k, v⟫ ^ 2 / 2 : ℝ) : ℂ)) := by
    have hcf :=
      (hind.restrict (Finset.range l)).charFun_map_fun_finsetSum_eq_prod
        (fun k hk =>
          (measurable_const.mul (measurable_pi_apply k)).aemeasurable)
    have hcf' := congrFun hcf (1 : ℝ)
    simp only [Finset.prod_apply] at hcf'
    change
      charFun (gaussSeq.map (gaussPartial b l v)) (1 : ℝ) =
        ∏ k ∈ Finset.range l,
          charFun (gaussSeq.map
            (fun g : ℕ → ℝ => ⟪b k, v⟫ * g k)) (1 : ℝ) at hcf'
    simpa only [hcoord] using hcf'
  have hm (l : ℕ) : Measurable (gaussPartial b l v) := by
    unfold gaussPartial
    exact Finset.measurable_sum _ fun k hk =>
      measurable_const.mul (measurable_pi_apply k)
  have hbridge (l : ℕ) :
      charFun (gaussSeq.map (gaussPartial b l v)) (1 : ℝ) =
        ∫ g, Complex.exp
          (Complex.I * ((gaussPartial b l v g : ℝ) : ℂ)) ∂gaussSeq := by
    rw [charFun_apply, integral_map (hm l).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with g
    congr 1
    simp [mul_comm]
  rw [← hbridge (m + 1), ← hbridge m, hprod (m + 1), hprod m,
    Finset.prod_range_succ]

/-- The exact finite-sum characteristic function depends only on the sum of the
squared coefficients. -/
private theorem gaussPartial_charFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (v : E) :
    (∫ g, Complex.exp
      (Complex.I * ((gaussPartial b m v g : ℝ) : ℂ)) ∂gaussSeq) =
      Complex.exp (-(((∑ k ∈ Finset.range m, ⟪b k, v⟫ ^ 2) / 2 : ℝ) : ℂ)) := by
  classical
  have : IsProbabilityMeasure gaussSeq := gaussSeq_probability
  induction m with
  | zero =>
      simp [gaussPartial]
  | succ m ih =>
      rw [gaussPartial_charFun_step b m v, ih, ← Complex.exp_add]
      congr 1
      simp only [Finset.sum_range_succ]
      push_cast
      ring

/-- Parseval's identity turns the finite-sum Gaussian characteristic formula into
the required limiting characteristic formula. -/
private theorem gaussPartial_charFun_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E)
    (hparseval : HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) :
    Tendsto
      (fun m => ∫ g, Complex.exp
        (Complex.I * ((gaussPartial b m v g : ℝ) : ℂ)) ∂gaussSeq)
      atTop (𝓝 (Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ)))) := by
  have hsum :
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, ⟪b k, v⟫ ^ 2)
        atTop (𝓝 (‖v‖ ^ 2)) :=
    hparseval.tendsto_sum_nat
  have hF : Continuous (fun x : ℝ => Complex.exp (-((x / 2 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.div_const (2 : ℝ))).neg)
  simpa only [Function.comp_def, gaussPartial_charFun] using
    ((hF.tendsto (‖v‖ ^ 2)).comp hsum)

/-- Parseval in the real squared-coefficient form needed for the Gaussian series.
The index type need not yet be identified with a subset of `ℕ`. -/
private theorem hilbertBasis_parseval {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : HilbertBasis ι ℝ E) (v : E) :
    HasSum (fun i => ⟪b i, v⟫ ^ 2) (‖v‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner v v
  simpa only [real_inner_comm v, ← pow_two, real_inner_self_eq_norm_sq] using h

/-- A countably indexed Hilbert basis can be padded with zeros to give natural-number
coordinates. This handles finite and infinite index types uniformly. -/
private theorem hilbertBasis_natCoordinates {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Countable ι]
    (B : HilbertBasis ι ℝ E) :
    ∃ b : ℕ → E,
      ∀ v : E, HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let b : ℕ → E := Function.extend e (fun i => B i) (fun _ => 0)
  refine ⟨b, ?_⟩
  intro v
  have hcoeff :
      (fun k : ℕ => ⟪b k, v⟫ ^ 2) =
        Function.extend e (fun i => ⟪B i, v⟫ ^ 2) (fun _ => (0 : ℝ)) := by
    funext k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      simp only [b, he.extend_apply]
    · simp only [b, Function.extend_apply' _ _ _ hk, inner_zero_left, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hcoeff]
  change HasSum
    (Function.extend e (fun i => ⟪B i, v⟫ ^ 2) (0 : ℕ → ℝ)) (‖v‖ ^ 2)
  exact (hasSum_extend_zero he).2 (hilbertBasis_parseval B v)

private theorem gaussPartial_eq_gaussSum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (m : ℕ) (v : E) (g : ℕ → ℝ) :
    gaussPartial b m v g = gaussSum (fun k => ⟪b k, v⟫) (Finset.range m) g := by
  simp only [gaussPartial, gaussSum]

/-- With Parseval coordinates the partial sums converge almost surely. -/
private theorem gaussPartial_ae_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E)
    (hparseval : HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) :
    ∀ᵐ g ∂gaussSeq, ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c) := by
  simp only [gaussPartial_eq_gaussSum]
  exact ae_exists_tendsto_gaussSum hparseval

private theorem gaussSeriesLimit_measurable_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℕ → E) (v : E) :
    Measurable (gaussSeriesLimit b v) := by
  have hpair : Measurable fun g : ℕ → ℝ => ((v, g) : E × (ℕ → ℝ)) := measurable_prodMk_left
  have h := (gaussSeriesLimit_measurable b).comp hpair
  exact h

private theorem gaussSum_ae_tendsto_limit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℕ → E) (v : E)
    (hparseval : HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) :
    ∀ᵐ g ∂gaussSeq, Tendsto (fun m => gaussSum (fun k => ⟪b k, v⟫) (Finset.range m) g) atTop
      (𝓝 (gaussSeriesLimit b v g)) := by
  filter_upwards [gaussPartial_ae_tendsto b v hparseval] with g hg
  have h := gaussPartial_tendsto_limit b v g hg
  simp only [gaussPartial_eq_gaussSum] at h
  exact h

/-- The mean-square distance of a partial sum to the limit is at most the tail of the series of
the squared coefficients. -/
private theorem gaussPartial_tailBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℕ → E) (v : E)
    (hparseval : HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) (m : ℕ) :
    ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq
      ≤ ‖v‖ ^ 2 - ∑ k ∈ Finset.range m, ⟪b k, v⟫ ^ 2 := by
  have h := integral_sq_gaussSum_sub_le (c := fun k => ⟪b k, v⟫) (y := gaussSeriesLimit b v)
    hparseval (gaussSeriesLimit_measurable_right b v) (gaussSum_ae_tendsto_limit b v hparseval) m
  simp only [gaussPartial_eq_gaussSum]
  exact h

/-- Parseval coordinates exist; the partial sums converge almost surely, and the mean-square
error is at most the tail of the squared coefficients. -/
private theorem exists_gaussCoordinates_tailBound (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ b : ℕ → E,
      (∀ v : E, HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) ∧
      (∀ v : E, ∀ᵐ g ∂gaussSeq,
        ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) ∧
      (∀ m v,
        ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq
          ≤ ‖v‖ ^ 2 - ∑ k ∈ Finset.range m, ⟪b k, v⟫ ^ 2) := by
  obtain ⟨w, B, hw⟩ := exists_countable_hilbertBasis E
  obtain ⟨b, hb⟩ := hilbertBasis_natCoordinates B
  exact ⟨b, hb, fun v => gaussPartial_ae_tendsto b v (hb v),
    fun m v => gaussPartial_tailBound b v (hb v) m⟩

/-- Parseval coordinates with the coarse bound and the convergence of the mean-square errors. -/
private theorem exists_gaussCoordinates_L2 (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ b : ℕ → E,
      (∀ v : E, HasSum (fun k : ℕ => ⟪b k, v⟫ ^ 2) (‖v‖ ^ 2)) ∧
      (∀ v : E, ∀ᵐ g ∂gaussSeq,
        ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) ∧
      (∀ m v,
        ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq
          ≤ ‖v‖ ^ 2) ∧
      (∀ v, Tendsto
        (fun m =>
          ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq)
        atTop (𝓝 0)) := by
  obtain ⟨b, hparseval, hconv, htail⟩ := exists_gaussCoordinates_tailBound E
  refine ⟨b, hparseval, hconv, ?_, ?_⟩
  · intro m v
    exact (htail m v).trans
      (sub_le_self _ (Finset.sum_nonneg fun k _ => sq_nonneg ⟪b k, v⟫))
  · intro v
    have htail_lim :
        Tendsto
          (fun m : ℕ => ‖v‖ ^ 2 - ∑ k ∈ Finset.range m, ⟪b k, v⟫ ^ 2)
          atTop (𝓝 0) := by
      simpa only [sub_self] using
        ((tendsto_const_nhds :
          Tendsto (fun _ : ℕ => ‖v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2))).sub
          (hparseval v).tendsto_sum_nat)
    exact squeeze_zero
      (fun m => integral_nonneg fun g => sq_nonneg
        (gaussPartial b m v g - gaussSeriesLimit b v g))
      (fun m => htail m v) htail_lim

/-- Analytic input stated entirely in terms of partial sums and mean-square errors.
The characteristic identity for the limiting field follows by dominated convergence. -/
private theorem exists_gaussCoordinates_partialChar (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ b : ℕ → E,
      (∀ v : E, ∀ᵐ g ∂gaussSeq,
        ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) ∧
      (∀ v : E, Tendsto
        (fun m => ∫ g, Complex.exp
          (Complex.I * ((gaussPartial b m v g : ℝ) : ℂ)) ∂gaussSeq)
        atTop (𝓝 (Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ))))) ∧
      (∀ m v,
        ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq
          ≤ ‖v‖ ^ 2) ∧
      (∀ v, Tendsto
        (fun m =>
          ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq)
        atTop (𝓝 0)) := by
  obtain ⟨b, hparseval, hconv, hbound, hlim⟩ := exists_gaussCoordinates_L2 E
  refine ⟨b, hconv, ?_, hbound, hlim⟩
  intro v
  exact gaussPartial_charFun_tendsto b v (hparseval v)

/-- There are coordinates giving almost-sure convergence, the
one-vector characteristic identity, and the mean-square approximation estimates.
Joint measurability and finite linear combinations are handled separately. -/
private theorem exists_gaussCoordinates (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ b : ℕ → E,
      (∀ v : E, ∀ᵐ g ∂gaussSeq,
        ∃ c : ℝ, Tendsto (fun m => gaussPartial b m v g) atTop (𝓝 c)) ∧
      (∀ v : E,
        ∫ g, Complex.exp
            (Complex.I * ((gaussSeriesLimit b v g : ℝ) : ℂ)) ∂gaussSeq
          = Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ))) ∧
      (∀ m v,
        ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq
          ≤ ‖v‖ ^ 2) ∧
      (∀ v, Tendsto
        (fun m =>
          ∫ g, (gaussPartial b m v g - gaussSeriesLimit b v g) ^ 2 ∂gaussSeq)
        atTop (𝓝 0)) := by
  obtain ⟨b, hconv, hchar, hbound, hlim⟩ := exists_gaussCoordinates_partialChar E
  refine ⟨b, hconv, ?_, hbound, hlim⟩
  intro v
  exact tendsto_nhds_unique
    (gaussSeriesLimit_charFun_tendsto b v (hconv v)) (hchar v)

/-- The analytic part of the construction: choose basis coordinates and a measurable
Gaussian-series limit with the required mean-square estimates. The regularity of its
finite-coordinate approximants is proved separately above. -/
private theorem exists_gaussSeries (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ (b : ℕ → E) (Y : E → (ℕ → ℝ) → ℝ),
      (Measurable fun p : E × (ℕ → ℝ) => Y p.1 p.2) ∧
      (∀ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ),
        ∫ g, Complex.exp (Complex.I * ((∑ j, t j * Y (v j) g : ℝ) : ℂ)) ∂gaussSeq
          = Complex.exp (-((‖∑ j, t j • v j‖ ^ 2 / 2 : ℝ) : ℂ))) ∧
      (∀ m v, ∫ g, (gaussPartial b m v g - Y v g) ^ 2 ∂gaussSeq ≤ ‖v‖ ^ 2) ∧
      (∀ v, Tendsto
        (fun m => ∫ g, (gaussPartial b m v g - Y v g) ^ 2 ∂gaussSeq)
        atTop (𝓝 0)) := by
  obtain ⟨b, hconv, hchar, hbound, hlim⟩ := exists_gaussCoordinates E
  refine ⟨b, gaussSeriesLimit b, gaussSeriesLimit_measurable b, ?_, hbound, hlim⟩
  intro n v t
  calc
    (∫ g, Complex.exp
        (Complex.I * ((∑ j, t j * gaussSeriesLimit b (v j) g : ℝ) : ℂ)) ∂gaussSeq)
        =
        ∫ g, Complex.exp
          (Complex.I * ((gaussSeriesLimit b (∑ j, t j • v j) g : ℝ) : ℂ)) ∂gaussSeq := by
            apply integral_congr_ae
            filter_upwards [gaussSeriesLimit_linearCombination_ae b hconv n v t] with g hg
            rw [hg]
    _ = Complex.exp (-((‖∑ j, t j • v j‖ ^ 2 / 2 : ℝ) : ℂ)) :=
      hchar (∑ j, t j • v j)

/-- The field with unit covariance parameter. -/
private theorem exists_standardGaussField (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ Y : E → (ℕ → ℝ) → ℝ, IsGaussField 1 gaussSeq Y := by
  obtain ⟨b, Y, hmeas, hchar, hbound, hlim⟩ := exists_gaussSeries E
  refine ⟨Y, {
    prob := gaussSeq_probability
    meas := hmeas
    charFun := ?_
    approx := ?_
  }⟩
  · intro n v t
    simpa only [one_pow, one_mul] using hchar n v t
  · refine ⟨gaussPartial b, ?_, ?_, ?_, hlim⟩
    · intro m
      exact gaussPartial_measurable b m
    · intro m g
      exact gaussPartial_continuous b m g
    · intro m v
      simpa only [one_pow, one_mul] using hbound m v

/-- On a separable real Hilbert space there is a centered Gaussian field with covariance
`β² ⟪v, w⟫`. -/
theorem exists_gaussField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (β : ℝ) :
    ∃ Y : E → (ℕ → ℝ) → ℝ, IsGaussField β gaussSeq Y := by
  by_cases hβ : β = 0
  · subst β
    exact ⟨fun _ _ => 0, isGaussField_zero E⟩
  · obtain ⟨Y, hY⟩ := exists_standardGaussField E
    exact ⟨fun v g => Y (β • v) g, rescale_gaussField hY β⟩

end KacSpinGlass.Limit
