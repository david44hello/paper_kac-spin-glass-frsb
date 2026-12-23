-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B2

/-!
# The Parisi diffusion: one Gaussian step, and the drift along a path

For a path `y` on `[0, K]`, `a(t) = ρ([0,t])` and a number `c` put
`tiltE c s q y = a(q) φ(q, y_q) - ∫_(s,q] φ(p, y_p) ρ(dp)
                  + c (y_q - y_s - ∫_s^q a(p) u(p, y_p) dp) - c² (q - s) / 2`.
`DiffusionMartingale.lean` shows that `q ↦ E exp (tiltE c s q y)` is constant for a Brownian path
`y`. This file has the tools for one step `q ≤ q'`:
* `gauss_step`: the estimate for one Gaussian increment (Cameron-Martin and `heatStep_one`);
* `aInt`: the drift `∫_s^q a(p) f(p) dp` along a path `f`, and `along`: the path `q ↦ f(q, y_q)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-! ### One Gaussian variable -/

/-- The shift of a standard Gaussian variable. -/
theorem integral_gauss_shift (c : ℝ) (F : ℝ → ℝ) :
    ∫ g, Real.exp (c * g - c ^ 2 / 2) * F g ∂gaussianReal 0 1
      = ∫ g, F (g + c) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (fun g => gaussianPDFReal 0 1 g • (Real.exp (c * g - c ^ 2 / 2)
      * F g)) c]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  simp only [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- The second order Taylor bound for `φ(q, ·)`. -/
theorem phi_taylor (sol : ParisiSolution K ρ φ u V φ₃) {q : ℝ} (hq : q ∈ Icc 0 K) (y η : ℝ) :
    |φ q (y + η) - φ q y - η * u q y| ≤ η ^ 2 := by
  have hu : ∀ z z' : ℝ, |u q z - u q z'| ≤ |z - z'| := fun z z' => by
    simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun x _ => (sol.deriv_u q hq x).hasDerivWithinAt)
      (fun x _ => sol.V_bounds hq x) (mem_univ z') (mem_univ z)
  have h1 := (convex_uIcc y (y + η)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |η|)
    (f := fun x => φ q x - x * u q y) (f' := fun x => u q x - 1 * u q y)
    (fun x _ => ((sol.deriv_phi q hq x).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt)
    (fun x hx => ?_) left_mem_uIcc right_mem_uIcc
  · have h2 : φ q (y + η) - (y + η) * u q y - (φ q y - y * u q y)
        = φ q (y + η) - φ q y - η * u q y := by ring
    simp only [h2, Real.norm_eq_abs, add_sub_cancel_left] at h1
    rwa [← sq, sq_abs] at h1
  · rw [one_mul, Real.norm_eq_abs]
    refine (hu x y).trans ?_
    have h3 := abs_sub_left_of_mem_uIcc hx
    simpa using h3

/-- The Cameron-Martin shift inside the Gaussian step. -/
theorem gauss_step_shift (c α h : ℝ) (hh : 0 ≤ h) (f : ℝ → ℝ) (y : ℝ) :
    ∫ g, Real.exp (α * f (y + √h * g) + c * (√h * g) - c ^ 2 * h / 2) ∂gaussianReal 0 1
      = ∫ g, Real.exp (α * f (y + c * h + √h * g)) ∂gaussianReal 0 1 := by
  have h1 := integral_gauss_shift (c * √h) fun g => Real.exp (α * f (y + √h * g))
  have h2 : √h * √h = h := Real.mul_self_sqrt hh
  calc _ = ∫ g, Real.exp (c * √h * g - (c * √h) ^ 2 / 2) * Real.exp (α * f (y + √h * g))
        ∂gaussianReal 0 1 := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        beta_reduce
        rw [← Real.exp_add]
        congr 1
        rw [mul_pow, sq √h, h2]; ring
    _ = _ := by
        rw [h1]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        beta_reduce
        congr 3
        linear_combination c * h2

/-- `exp (α (φ(q, y + η) - η u(q, y)))` against `exp (α φ(q, y))`. -/
theorem exp_taylor_le (sol : ParisiSolution K ρ φ u V φ₃) {C : ℝ}
    (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) {q : ℝ} (hq : q ∈ Icc 0 K) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (y η : ℝ) :
    |Real.exp (α * φ q (y + η)) * Real.exp (-(η * (α * u q y))) - Real.exp (α * φ q y)|
      ≤ η ^ 2 * Real.exp (η ^ 2) * (Real.exp C * Real.exp |y|) := by
  set R := α * (φ q (y + η) - φ q y - η * u q y) with hR
  have hRb : |R| ≤ η ^ 2 := by
    rw [hR, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (phi_taylor sol hq y η)
  have h2 : Real.exp (α * φ q (y + η)) * Real.exp (-(η * (α * u q y))) - Real.exp (α * φ q y)
      = (Real.exp R - 1) * Real.exp (α * φ q y) := by
    rw [sub_mul, one_mul, ← Real.exp_add, ← Real.exp_add, hR]
    congr 2; ring
  have h3 : Real.exp (α * φ q y) ≤ Real.exp C * Real.exp |y| := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hC q hq y)
  rw [h2, abs_mul, Real.abs_exp]
  refine mul_le_mul ((abs_exp_sub_one_le_mul R).trans ?_) h3 (Real.exp_pos _).le (by positivity)
  exact mul_le_mul hRb (Real.exp_le_exp.2 hRb) (Real.exp_pos _).le (by positivity)

/-- **One Gaussian step of the exponent.** The error is of the order of the step times the mass of
the step, where the mass counts both `ρ` and the length. -/
theorem gauss_step (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
    (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q q' : ℝ, 0 ≤ q → q ≤ q' → q' ≤ K → ∀ y : ℝ,
    |(∫ g, Real.exp (distFun ρ q * φ q' (y + √(q' - q) * g) + c * (√(q' - q) * g)
        - c ^ 2 * (q' - q) / 2) ∂gaussianReal 0 1)
        * Real.exp (-(c * (q' - q) * (distFun ρ q * u q y))) - Real.exp (distFun ρ q * φ q y)|
      ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * ((q' - q) * (C * Real.exp |y|)) := by
  obtain ⟨C₀, hC₀, hH⟩ := heatStep_one hK sol
  obtain ⟨C₁, hC₁, hb⟩ := sol.exists_phi_bound hK.le
  refine ⟨C₀ * Real.exp (2 * (|c| * K)) + c ^ 2 * Real.exp ((c * K) ^ 2) * Real.exp C₁,
    by positivity, fun q q' h0 hqq hq' y => ?_⟩
  have hq : q ∈ Icc 0 K := ⟨h0, hqq.trans hq'⟩
  set α := distFun ρ q with hα
  set Δ := distFun ρ q' - α with hΔ
  set h := q' - q with hh
  have hh0 : 0 ≤ h := sub_nonneg.2 hqq
  have hhK : h ≤ K := by linarith
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (distFun_mono hqq)
  have hα0 : 0 ≤ α := distFun_nonneg q
  have hα1 : α ≤ 1 := distFun_le_one q
  have hch : |c * h| ≤ |c| * K := by
    rw [abs_mul, abs_of_nonneg hh0]
    exact mul_le_mul_of_nonneg_left hhK (abs_nonneg _)
  rw [gauss_step_shift c α h hh0 (φ q') y]
  set I := ∫ g, Real.exp (α * φ q' (y + c * h + √h * g)) ∂gaussianReal 0 1 with hI
  set E := Real.exp (-(c * h * (α * u q y))) with hE
  have h1 : |I - Real.exp (α * φ q (y + c * h))| ≤ Δ * h * (C₀ * Real.exp |y + c * h|) := by
    simpa using hH q q' h0 hqq hq' (y + c * h)
  have hE1 : E ≤ Real.exp (|c| * K) := by
    refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
    rw [abs_mul, abs_mul α, abs_of_nonneg hα0]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hch
    exact (mul_le_of_le_one_left (abs_nonneg _) hα1).trans (sol.abs_u_lt q hq y).le
  have h2 : Real.exp |y + c * h| ≤ Real.exp |y| * Real.exp (|c| * K) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 ((abs_add_le _ _).trans (add_le_add_right hch _))
  have h3 := exp_taylor_le sol hb hq hα0 hα1 y (c * h)
  have h4 : (c * h) ^ 2 * Real.exp ((c * h) ^ 2) ≤ h * h * (c ^ 2 * Real.exp ((c * K) ^ 2)) := by
    have h5 : (c * h) ^ 2 ≤ (c * K) ^ 2 := by
      rw [mul_pow, mul_pow]
      gcongr
    calc _ = h * h * (c ^ 2 * Real.exp ((c * h) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have h6 : I * E - Real.exp (α * φ q y) = (I - Real.exp (α * φ q (y + c * h))) * E
      + (Real.exp (α * φ q (y + c * h)) * E - Real.exp (α * φ q y)) := by ring
  have h7 : Real.exp (2 * (|c| * K)) = Real.exp (|c| * K) * Real.exp (|c| * K) := by
    rw [← Real.exp_add]; congr 1; ring
  have h8 : distFun ρ q' + q' - (α + q) = Δ + h := by rw [hΔ, hh]; ring
  rw [h6, h8, h7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hE, Real.abs_exp, ← hE]
  set X := Real.exp (|c| * K)
  set Y := Real.exp |y|
  set Q := c ^ 2 * Real.exp ((c * K) ^ 2)
  have hX : 0 < X := Real.exp_pos _
  have hY : 0 < Y := Real.exp_pos _
  have hQ : 0 ≤ Q := by positivity
  calc _ ≤ Δ * h * (C₀ * (Y * X)) * X + h * h * Q * (Real.exp C₁ * Y) := by
        refine add_le_add (mul_le_mul (h1.trans ?_) hE1 (Real.exp_pos _).le (by positivity))
          (h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
        gcongr
    _ ≤ (Δ + h) * h * (C₀ * (Y * X)) * X + (Δ + h) * h * Q * (Real.exp C₁ * Y) := by
        gcongr <;> linarith
    _ = _ := by ring

/-! ### The drift along a path -/

/-- `∫_s^q a(p) f(p) dp` for a path `f` on `[0, K]`. -/
noncomputable def aInt (ρ : Measure ℝ) (s : Icc (0 : ℝ) K) (f : PathC K) (q : ℝ) : ℝ :=
  ∫ p in (s : ℝ)..q, distFun ρ p * f (projIcc 0 K (s.2.1.trans s.2.2) p)

theorem intervalIntegrable_aInt [IsFiniteMeasure ρ] (hK : 0 ≤ K) (f : PathC K) (q q' : ℝ) :
    IntervalIntegrable (fun p => distFun ρ p * f (projIcc 0 K hK p)) volume q q' :=
  (intervalIntegrable_distFun q q').mul_continuousOn
    (f.continuous.comp continuous_projIcc).continuousOn

theorem aInt_sub [IsFiniteMeasure ρ] (s : Icc (0 : ℝ) K) (f : PathC K) (q q' : ℝ) :
    aInt ρ s f q' - aInt ρ s f q
      = ∫ p in q..q', distFun ρ p * f (projIcc 0 K (s.2.1.trans s.2.2) p) :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_aInt _ f _ _)
    (intervalIntegrable_aInt _ f _ _)

theorem abs_aInt_sub_le [IsProbabilityMeasure ρ] (s : Icc (0 : ℝ) K) {f : PathC K} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C) (q q' : ℝ) : |aInt ρ s f q' - aInt ρ s f q| ≤ C * |q' - q| := by
  rw [aInt_sub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun p _ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (distFun_nonneg p)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one p)).trans (hf _)

theorem aInt_self (s : Icc (0 : ℝ) K) (f : PathC K) : aInt ρ s f s = 0 :=
  intervalIntegral.integral_same

theorem abs_aInt_le [IsProbabilityMeasure ρ] (s : Icc (0 : ℝ) K) {f : PathC K} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C) (q : Icc (0 : ℝ) K) : |aInt ρ s f q| ≤ C * K := by
  have h1 := abs_aInt_sub_le (ρ := ρ) s hf s q
  rw [aInt_self, sub_zero] at h1
  have h2 : 0 ≤ C := (abs_nonneg _).trans (hf s)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ h2)
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2, q.2.1, q.2.2]

theorem abs_aInt_sub_path_le [IsProbabilityMeasure ρ] (s : Icc (0 : ℝ) K) (f f' : PathC K)
    (q : Icc (0 : ℝ) K) : |aInt ρ s f q - aInt ρ s f' q| ≤ ‖f - f'‖ * K := by
  have h1 : aInt ρ s f q - aInt ρ s f' q = aInt ρ s (f - f') q := by
    unfold aInt
    rw [← intervalIntegral.integral_sub (intervalIntegrable_aInt _ f _ _)
      (intervalIntegrable_aInt _ f' _ _)]
    simp only [ContinuousMap.sub_apply, mul_sub]
  rw [h1]
  exact abs_aInt_le s (fun p => by simpa using (f - f').norm_coe_le_norm p) q

theorem continuous_aInt [IsProbabilityMeasure ρ] (s q : Icc (0 : ℝ) K) :
    Continuous fun f : PathC K => aInt ρ s f q := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun f f' => ?_).continuous
  rw [Real.coe_toNNReal _ (s.2.1.trans s.2.2), Real.dist_eq, dist_eq_norm, mul_comm]
  exact abs_aInt_sub_path_le s f f' q

theorem aInt_congr {s q : Icc (0 : ℝ) K} (hsq : s ≤ q) {f f' : PathC K}
    (h : ∀ p, s ≤ p → p ≤ q → f p = f' p) : aInt ρ s f q = aInt ρ s f' q := by
  have hsq' : (s : ℝ) ≤ q := hsq
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [uIcc_of_le hsq'] at hp
  have hp' : p ∈ Icc 0 K := ⟨s.2.1.trans hp.1, hp.2.trans q.2.2⟩
  rw [projIcc_of_mem _ hp', h ⟨p, hp'⟩ hp.1 hp.2]

/-! ### The functions `φ` and `u` along a path -/

/-- The path `q ↦ f(q, y_q)`. -/
def along {f : Icc (0 : ℝ) K → ℝ → ℝ} (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2)
    (y : PathC K) : PathC K :=
  ⟨fun q => f q (y q), hf.comp (continuous_id.prodMk y.continuous)⟩

theorem continuous_along {f : Icc (0 : ℝ) K → ℝ → ℝ}
    (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2) : Continuous (along hf) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : PathC K × Icc (0 : ℝ) K => (q.2, q.1 q.2) := by fun_prop
  exact hf.comp h

end KacSpinGlass.Limit
