-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.IdentificationInputs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Ring

/-!
# From continuous to bounded measurable tests of the overlap

Let `μ` be a probability measure on `[0,1]` and `ψ` a bounded measurable function that is
continuous within `[0,1]` at `μ`-almost every point.

* `lowerEnv ψ B k` is the `k`-Lipschitz lower envelope of `ψ` over `[0,1]`, cut off at `B`. It is
  continuous, bounded by `B`, below `ψ` on `[0,1]`, and converges to `ψ x` at every point `x` of
  `[0,1]` where `ψ` is continuous within `[0,1]`.
* `exists_continuous_approx`: for every `ε > 0` there are bounded continuous `f`, `g` with
  `|ψ - f| ≤ g` on `[0,1]` and `∫ g dμ ≤ ε`.
* `tendsto_bounded_pair_moments`: if the moments of `φ(|R¹²|)` and `φ(|R¹²|) φ(|R³⁴|)` converge to
  the cascade values for all bounded continuous `φ`, they converge for `ψ`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory Filter Topology Set

/-! ## Lipschitz envelopes over the unit interval -/

/-- The `k`-Lipschitz lower envelope of `ψ` over `[0,1]`, cut off at the level `B`. -/
noncomputable def lowerEnv (ψ : ℝ → ℝ) (B : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  min (⨅ y : Icc (0 : ℝ) 1, (ψ y + k * |x - y|)) B

instance overlapApprox_nonempty_Icc : Nonempty (Icc (0 : ℝ) 1) :=
  ⟨⟨0, by norm_num, by norm_num⟩⟩

section Envelope

variable {ψ : ℝ → ℝ} {B : ℝ}

theorem lowerEnv_term_ge (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) (x y : ℝ) :
    -B ≤ ψ y + k * |x - y| := by
  have h₁ := (abs_le.mp (hB y)).1
  have h₂ : 0 ≤ (k : ℝ) * |x - y| := by positivity
  linarith

theorem lowerEnv_bddBelow (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) (x : ℝ) :
    BddBelow (range fun y : Icc (0 : ℝ) 1 => ψ y + k * |x - y|) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact lowerEnv_term_ge hB k x y

theorem abs_lowerEnv_le (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) (x : ℝ) : |lowerEnv ψ B k x| ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0)
  refine abs_le.mpr ⟨le_min (le_ciInf fun y => lowerEnv_term_ge hB k x y) ?_, min_le_right _ _⟩
  linarith

theorem lowerEnv_le (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lowerEnv ψ B k x ≤ ψ x := by
  refine (min_le_left _ _).trans ((ciInf_le (lowerEnv_bddBelow hB k x) ⟨x, hx⟩).trans ?_)
  simp

/-- Moving the base point by `|x - z|` changes the envelope by at most `k |x - z|`. -/
theorem lowerEnv_iInf_le_add (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) (x z : ℝ) :
    (⨅ y : Icc (0 : ℝ) 1, (ψ y + k * |x - y|)) ≤
      (⨅ y : Icc (0 : ℝ) 1, (ψ y + k * |z - y|)) + k * |x - z| := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun y => ?_
  have h₁ := ciInf_le (lowerEnv_bddBelow hB k x) y
  have h₂ : (k : ℝ) * |x - y| ≤ k * (|x - z| + |z - y|) :=
    mul_le_mul_of_nonneg_left (abs_sub_le x z y) (Nat.cast_nonneg k)
  linarith

theorem continuous_lowerEnv (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) : Continuous (lowerEnv ψ B k) := by
  have hlip : LipschitzWith (k : NNReal)
      (fun x : ℝ => ⨅ y : Icc (0 : ℝ) 1, (ψ y + k * |x - y|)) := by
    refine LipschitzWith.of_le_add_mul _ fun x z => ?_
    simpa only [Real.dist_eq, NNReal.coe_natCast] using lowerEnv_iInf_le_add hB k x z
  exact hlip.continuous.min continuous_const

/-- Lower bound of the envelope near a point where `ψ` oscillates by at most `ε`. -/
theorem le_lowerEnv_of_near (hB : ∀ x, |ψ x| ≤ B) {k : ℕ} {x ε δ : ℝ} (hε : 0 ≤ ε)
    (hk : 2 * B ≤ k * δ) (hnear : ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ → ψ x - ε ≤ ψ y) :
    ψ x - ε ≤ lowerEnv ψ B k x := by
  have hx := (abs_le.mp (hB x)).2
  refine le_min (le_ciInf fun y => ?_) (by linarith)
  rcases lt_or_ge |x - y| δ with hlt | hge
  · have h₁ := hnear y y.2 hlt
    have h₂ : 0 ≤ (k : ℝ) * |x - y| := by positivity
    linarith
  · have h₁ : (k : ℝ) * δ ≤ k * |x - y| := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg k)
    have h₂ := (abs_le.mp (hB y)).1
    linarith

theorem tendsto_lowerEnv (hB : ∀ x, |ψ x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun k => lowerEnv ψ B k x) atTop (𝓝 (ψ x)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * B / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hkδ : 2 * B ≤ k * δ :=
    (div_le_iff₀ hδ).mp (hN.trans (Nat.cast_le.mpr hk))
  have hlow := le_lowerEnv_of_near hB (half_pos hε).le hkδ fun y hy hlt => by
    have h := hnear hy (by rwa [Real.dist_eq, abs_sub_comm])
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hup := lowerEnv_le hB k hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Envelope

/-! ## The gap between the upper and the lower envelope -/

/-- The upper envelope of `ψ` minus its lower envelope. -/
noncomputable def envGap (ψ : ℝ → ℝ) (B : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -lowerEnv (fun y => -ψ y) B k x - lowerEnv ψ B k x

section Gap

variable {ψ : ℝ → ℝ} {B : ℝ}

theorem abs_neg_bound (hB : ∀ x, |ψ x| ≤ B) (x : ℝ) : |-ψ x| ≤ B := by
  rw [abs_neg]
  exact hB x

theorem continuous_envGap (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) : Continuous (envGap ψ B k) :=
  (continuous_lowerEnv (abs_neg_bound hB) k).neg.sub (continuous_lowerEnv hB k)

theorem abs_envGap_le (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) (x : ℝ) : |envGap ψ B k x| ≤ 2 * B := by
  have h₁ := abs_le.mp (abs_lowerEnv_le (abs_neg_bound hB) k x)
  have h₂ := abs_le.mp (abs_lowerEnv_le hB k x)
  unfold envGap
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem abs_sub_lowerEnv_le (hB : ∀ x, |ψ x| ≤ B) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |ψ x - lowerEnv ψ B k x| ≤ envGap ψ B k x := by
  have h₁ := lowerEnv_le (abs_neg_bound hB) k hx
  have h₂ := lowerEnv_le hB k hx
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
  unfold envGap
  linarith

theorem tendsto_envGap (hB : ∀ x, |ψ x| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun k => envGap ψ B k x) atTop (𝓝 0) := by
  have h := (tendsto_lowerEnv (abs_neg_bound hB) hx hc.neg).neg.sub (tendsto_lowerEnv hB hx hc)
  simpa only [envGap, neg_neg, sub_self] using h

theorem tendsto_integral_envGap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hB : ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun k => ∫ t, envGap ψ B k t ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k t => envGap ψ B k t) (f := fun _ => (0 : ℝ)) (fun _ => 2 * B)
    (fun k => (continuous_envGap hB k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using abs_envGap_le hB k t)
    (by filter_upwards [hμ, hd] with t ht hct using tendsto_envGap hB ht hct)
  simpa using h

end Gap

/-- Approximation of a bounded function with `μ`-null discontinuities by a bounded continuous
function, with a continuous error bound of small integral. -/
theorem exists_continuous_approx {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ (∀ x, |f x| ≤ B) ∧ (∀ x, |g x| ≤ 2 * B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) ∧ ∫ t, g t ∂μ ≤ ε := by
  obtain ⟨k, hk⟩ :=
    ((tendsto_integral_envGap hμ hB hd).eventually (eventually_le_nhds hε)).exists
  exact ⟨lowerEnv ψ B k, envGap ψ B k, continuous_lowerEnv hB k, continuous_envGap hB k,
    abs_lowerEnv_le hB k, abs_envGap_le hB k, fun x hx => abs_sub_lowerEnv_le hB k hx, hk⟩

/-! ## Elementary estimates -/

/-- A sequence converges if it is approximated, up to arbitrarily small limiting errors, by
convergent sequences whose limits are close to the claimed one. -/
theorem tendsto_of_approx {a : ℕ → ℝ} {l : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (b e : ℕ → ℝ) (m r : ℝ), Tendsto b atTop (𝓝 m) ∧
      Tendsto e atTop (𝓝 r) ∧ (∀ n, |a n - b n| ≤ e n) ∧ r ≤ ε ∧ |l - m| ≤ ε) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, e, m, r, hb, he, hab, hr, hlm⟩ := h (ε / 4) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp hb (ε / 4) (by linarith),
    Metric.tendsto_nhds.mp he (ε / 4) (by linarith)] with n hbn hen
  rw [Real.dist_eq] at hbn hen ⊢
  have h₁ := abs_le.mp (hab n)
  have h₂ := abs_lt.mp hbn
  have h₃ := abs_lt.mp hen
  have h₄ := abs_le.mp hlm
  rw [abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

/-- The product of two approximated bounded values. -/
theorem abs_mul_sub_mul_le {a a' b b' u v B : ℝ} (ha : |a| ≤ B) (hb' : |b'| ≤ B)
    (hu : |a - a'| ≤ u) (hv : |b - b'| ≤ v) : |a * b - a' * b'| ≤ B * (u + v) := by
  have hB₀ : 0 ≤ B := (abs_nonneg a).trans ha
  have hsplit : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  have h₁ : |a * (b - b')| ≤ B * v := by
    rw [abs_mul]
    exact mul_le_mul ha hv (abs_nonneg _) hB₀
  have h₂ : |(a - a') * b'| ≤ u * B := by
    rw [abs_mul]
    exact mul_le_mul hu hb' (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem abs_integral_sub_le_const_mul {μ : Measure ℝ} {F G g : ℝ → ℝ} {c : ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, |F t - G t| ≤ c * g t) :
    |(∫ t, F t ∂μ) - ∫ t, G t ∂μ| ≤ c * ∫ t, g t ∂μ := by
  rw [← integral_sub hF hG, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.const_mul c) ?_
  filter_upwards [h] with t ht
  simpa only [Real.norm_eq_abs] using ht

theorem integrable_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {B : ℝ}
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)

theorem abs_integral_le_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) : |∫ t, F t ∂μ| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := B)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
  simpa using h

theorem abs_sq_le_mul {x B : ℝ} (hx : |x| ≤ B) : |x ^ 2| ≤ B * B := by
  rw [pow_two, abs_mul]
  exact mul_le_mul hx hx (abs_nonneg _) ((abs_nonneg _).trans hx)

/-! ## The limiting values -/

/-- The cascade value of the product moment of two disjoint pairs. -/
noncomputable def pairValue (μ : Measure ℝ) (φ : ℝ → ℝ) : ℝ :=
  (2 * (∫ t, φ t ∂μ) ^ 2 + ∫ t, φ t ^ 2 ∂μ) / 3

section Values

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ψ f g : ℝ → ℝ} {B : ℝ}

theorem abs_integral_sub_le_gap (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hψ : Measurable ψ)
    (hf : Continuous f) (hg : Continuous g) (hψB : ∀ x, |ψ x| ≤ B) (hfB : ∀ x, |f x| ≤ B)
    (hgB : ∀ x, |g x| ≤ 2 * B) (h : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) :
    |(∫ t, ψ t ∂μ) - ∫ t, f t ∂μ| ≤ ∫ t, g t ∂μ := by
  have hmain := abs_integral_sub_le_const_mul (μ := μ) (c := 1)
    (integrable_of_abs_le hψ hψB) (integrable_of_abs_le hf.measurable hfB)
    (integrable_of_abs_le hg.measurable hgB)
    (by filter_upwards [hμ] with t ht using by simpa only [one_mul] using h t ht)
  simpa only [one_mul] using hmain

theorem abs_integral_sq_sub_le_gap (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hψ : Measurable ψ)
    (hf : Continuous f) (hg : Continuous g) (hψB : ∀ x, |ψ x| ≤ B) (hfB : ∀ x, |f x| ≤ B)
    (hgB : ∀ x, |g x| ≤ 2 * B) (h : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) :
    |(∫ t, ψ t ^ 2 ∂μ) - ∫ t, f t ^ 2 ∂μ| ≤ 2 * B * ∫ t, g t ∂μ := by
  refine abs_integral_sub_le_const_mul
    (integrable_of_abs_le (hψ.pow_const 2) fun x => abs_sq_le_mul (hψB x))
    (integrable_of_abs_le (hf.measurable.pow_const 2) fun x => abs_sq_le_mul (hfB x))
    (integrable_of_abs_le hg.measurable hgB) ?_
  filter_upwards [hμ] with t ht
  have hmul := abs_mul_sub_mul_le (hψB t) (hfB t) (h t ht) (h t ht)
  rw [pow_two, pow_two]
  linarith

theorem abs_pairValue_sub_le (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hψ : Measurable ψ)
    (hf : Continuous f) (hg : Continuous g) (hψB : ∀ x, |ψ x| ≤ B) (hfB : ∀ x, |f x| ≤ B)
    (hgB : ∀ x, |g x| ≤ 2 * B) (h : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) :
    |pairValue μ ψ - pairValue μ f| ≤ 2 * B * ∫ t, g t ∂μ := by
  have h₁ := abs_integral_sub_le_gap hμ hψ hf hg hψB hfB hgB h
  have h₂ := abs_le.mp (abs_integral_sq_sub_le_gap hμ hψ hf hg hψB hfB hgB h)
  have h₃ := abs_le.mp (abs_mul_sub_mul_le (abs_integral_le_of_abs_le (μ := μ) hψB)
    (abs_integral_le_of_abs_le (μ := μ) hfB) h₁ h₁)
  unfold pairValue
  rw [abs_le]
  constructor <;> nlinarith [h₂.1, h₂.2, h₃.1, h₃.2]

/-- The value of `(1 + g) ⊗ (1 + g) - g ⊗ g - 1 = g ⊗ 1 + 1 ⊗ g` is twice the mean of `g`. -/
theorem pairValue_one_add (hg : Continuous g) (hgB : ∀ x, |g x| ≤ B) :
    pairValue μ (fun t => 1 + g t) - pairValue μ g - 1 = 2 * ∫ t, g t ∂μ := by
  have hgi : Integrable g μ := integrable_of_abs_le hg.measurable hgB
  have hgi₂ : Integrable (fun t => g t ^ 2) μ :=
    integrable_of_abs_le (hg.measurable.pow_const 2) fun x => abs_sq_le_mul (hgB x)
  have hmean : ∫ t, 1 + g t ∂μ = 1 + ∫ t, g t ∂μ := by
    rw [integral_add (integrable_const 1) hgi]
    simp
  have hsq : ∫ t, (1 + g t) ^ 2 ∂μ = 1 + 2 * (∫ t, g t ∂μ) + ∫ t, g t ^ 2 ∂μ := by
    have hexp : (fun t => (1 + g t) ^ 2) = fun t => (1 + 2 * g t) + g t ^ 2 := by
      funext t
      ring
    have hlin : Integrable (fun t => 1 + 2 * g t) μ :=
      (integrable_const 1).add (hgi.const_mul 2)
    rw [hexp, integral_add hlin hgi₂,
      integral_add (integrable_const 1) (hgi.const_mul 2), integral_const_mul]
    simp
  unfold pairValue
  rw [hmean, hsq]
  ring

end Values

/-! ## Moments of functions of the overlaps -/

section KacMoments

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
  (D : Finset Λ)

/-- `E⟨φ(|R¹²|)⟩`. -/
noncomputable def oneMoment (φ : ℝ → ℝ) : ℝ :=
  kacMoment J β (Fin 2) fun σ => φ |overlap D (σ 0) (σ 1)|

/-- `E⟨φ(|R¹²|) φ(|R³⁴|)⟩`. -/
noncomputable def pairMoment (φ : ℝ → ℝ) : ℝ :=
  kacMoment J β (Fin 4) fun σ => φ |overlap D (σ 0) (σ 1)| * φ |overlap D (σ 2) (σ 3)|

theorem abs_overlap_mem_Icc {S : Type} (D : Finset S) (σ τ : S → Bool) :
    |overlap D σ τ| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, ident_abs_overlap_le D σ τ⟩

theorem abs_kacMoment_sub_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {F G E : (ι → Λ → Bool) → ℝ} (h : ∀ σ, |F σ - G σ| ≤ E σ) :
    |kacMoment J β ι F - kacMoment J β ι G| ≤ kacMoment J β ι E := by
  rw [← ident_kacMoment_sub]
  exact (ident_abs_kacMoment_le J β ι _).trans (ident_kacMoment_mono J β ι h)

theorem abs_oneMoment_sub_le {ψ f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) :
    |oneMoment J β D ψ - oneMoment J β D f| ≤ oneMoment J β D g :=
  abs_kacMoment_sub_le J β fun σ => h _ (abs_overlap_mem_Icc D (σ 0) (σ 1))

/-- The sum of the two one-pair moments of `g`, written with product moments only. -/
theorem kacMoment_add_eq_pairMoment (g : ℝ → ℝ) :
    kacMoment J β (Fin 4)
        (fun σ => g |overlap D (σ 0) (σ 1)| + g |overlap D (σ 2) (σ 3)|) =
      pairMoment J β D (fun t => 1 + g t) - pairMoment J β D g - 1 := by
  have hone := ident_kacMoment_const J β (Fin 4) 1
  have hprod := ident_kacMoment_sub J β (Fin 4)
    (fun σ => (1 + g |overlap D (σ 0) (σ 1)|) * (1 + g |overlap D (σ 2) (σ 3)|))
    (fun σ => g |overlap D (σ 0) (σ 1)| * g |overlap D (σ 2) (σ 3)|)
  have hsub := ident_kacMoment_sub J β (Fin 4)
    (fun σ => (1 + g |overlap D (σ 0) (σ 1)|) * (1 + g |overlap D (σ 2) (σ 3)|) -
      g |overlap D (σ 0) (σ 1)| * g |overlap D (σ 2) (σ 3)|) (fun _ => 1)
  rw [hone, hprod] at hsub
  refine Eq.trans ?_ hsub
  congr 1
  funext σ
  ring

theorem abs_pairMoment_sub_le {ψ f g : ℝ → ℝ} {B : ℝ} (hψB : ∀ x, |ψ x| ≤ B)
    (hfB : ∀ x, |f x| ≤ B) (h : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x - f x| ≤ g x) :
    |pairMoment J β D ψ - pairMoment J β D f| ≤
      B * (pairMoment J β D (fun t => 1 + g t) - pairMoment J β D g - 1) := by
  rw [← kacMoment_add_eq_pairMoment, ← ident_kacMoment_const_mul]
  exact abs_kacMoment_sub_le J β fun σ =>
    abs_mul_sub_mul_le (hψB _) (hfB _) (h _ (abs_overlap_mem_Icc D (σ 0) (σ 1)))
      (h _ (abs_overlap_mem_Icc D (σ 2) (σ 3)))

end KacMoments

/-! ## The extension to bounded tests with null discontinuities -/

section Extension

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {J : ∀ n, Λ n → ℝ} {β : ℝ} {D : ∀ n, Finset (Λ n)} {ψ : ℝ → ℝ} {B : ℝ}

theorem tendsto_oneMoment_of_continuous (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (hc : ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
      Tendsto (fun n => oneMoment (J n) β (D n) φ) atTop (𝓝 (∫ t, φ t ∂μ)))
    (hψ : Measurable ψ) (hB : ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun n => oneMoment (J n) β (D n) ψ) atTop (𝓝 (∫ t, ψ t ∂μ)) := by
  refine tendsto_of_approx fun ε hε => ?_
  obtain ⟨f, g, hf, hg, hfB, hgB, hfg, hgε⟩ := exists_continuous_approx hμ hB hd hε
  exact ⟨_, _, _, _, hc f hf ⟨B, hfB⟩, hc g hg ⟨2 * B, hgB⟩,
    fun n => abs_oneMoment_sub_le (J n) β (D n) hfg, hgε,
    (abs_integral_sub_le_gap hμ hψ hf hg hB hfB hgB hfg).trans hgε⟩

/-- The limit of the error term for the product moments. -/
theorem tendsto_pairMoment_error
    (hc : ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
      Tendsto (fun n => pairMoment (J n) β (D n) φ) atTop (𝓝 (pairValue μ φ)))
    {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (hgC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => B * (pairMoment (J n) β (D n) (fun t => 1 + g t) -
      pairMoment (J n) β (D n) g - 1)) atTop (𝓝 (B * (2 * ∫ t, g t ∂μ))) := by
  have hbound (x : ℝ) : |1 + g x| ≤ 1 + C := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith [hgC x]
  have h := ((hc (fun t => 1 + g t) (continuous_const.add hg) ⟨1 + C, hbound⟩).sub
    (hc g hg ⟨C, hgC⟩)).sub_const 1
  rw [pairValue_one_add hg hgC] at h
  exact h.const_mul B

theorem tendsto_pairMoment_of_continuous (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (hc : ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
      Tendsto (fun n => pairMoment (J n) β (D n) φ) atTop (𝓝 (pairValue μ φ)))
    (hψ : Measurable ψ) (hB : ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun n => pairMoment (J n) β (D n) ψ) atTop (𝓝 (pairValue μ ψ)) := by
  have hB₀ : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0)
  refine tendsto_of_approx fun ε hε => ?_
  have hpos : 0 < 2 * B + 1 := by linarith
  obtain ⟨f, g, hf, hg, hfB, hgB, hfg, hgε⟩ :=
    exists_continuous_approx hμ hB hd (div_pos hε hpos)
  have hsmall : 2 * B * ∫ t, g t ∂μ ≤ ε := by
    have h₁ : 2 * B * ∫ t, g t ∂μ ≤ 2 * B * (ε / (2 * B + 1)) :=
      mul_le_mul_of_nonneg_left hgε (by linarith)
    have h₂ : (2 * B + 1) * (ε / (2 * B + 1)) = ε := mul_div_cancel₀ ε hpos.ne'
    linarith [div_pos hε hpos]
  exact ⟨_, _, _, _, hc f hf ⟨B, hfB⟩, tendsto_pairMoment_error (B := B) hc hg hgB,
    fun n => abs_pairMoment_sub_le (J n) β (D n) hB hfB hfg, by linarith,
    (abs_pairValue_sub_le hμ hψ hf hg hB hfB hgB hfg).trans hsmall⟩

/-- **Bounded tests with null discontinuities.** If the one-pair and the two-pair moments of the
overlap converge to the cascade values for every bounded continuous test, they do so for every
bounded measurable test that is continuous within `[0,1]` at `μ`-almost every point. -/
theorem tendsto_bounded_pair_moments
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    (hc : ∀ (φ : ℝ → ℝ), Continuous φ → (∃ B, ∀ x, |φ x| ≤ B) →
      Tendsto (fun n => kacMoment (J n) β (Fin 2)
        (fun σ => φ |overlap (D n) (σ 0) (σ 1)|)) atTop
        (𝓝 (∫ t, φ t ∂μ)) ∧
      Tendsto (fun n => kacMoment (J n) β (Fin 4)
        (fun σ => φ |overlap (D n) (σ 0) (σ 1)| *
          φ |overlap (D n) (σ 2) (σ 3)|)) atTop
        (𝓝 ((2 * (∫ t, φ t ∂μ) ^ 2 + ∫ t, φ t ^ 2 ∂μ) / 3)))
    (hψ : Measurable ψ) (hb : ∃ B, ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun n => kacMoment (J n) β (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)) atTop
      (𝓝 (∫ t, ψ t ∂μ)) ∧
    Tendsto (fun n => kacMoment (J n) β (Fin 4)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)| *
        ψ |overlap (D n) (σ 2) (σ 3)|)) atTop
      (𝓝 ((2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3)) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨tendsto_oneMoment_of_continuous hμ (fun φ hφ hφb => (hc φ hφ hφb).1) hψ hB hd,
    tendsto_pairMoment_of_continuous hμ (fun φ hφ hφb => (hc φ hφ hφb).2) hψ hB hd⟩

end Extension

end KacSpinGlass.Limit
