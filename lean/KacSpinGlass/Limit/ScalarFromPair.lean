-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ScalarFromDensity

/-!
# The signed pair law in the form that `ScalarInput` asks for

Everything here is for one end point `K` and the solution `φ` with this end point. `PairFacts … x p`
collects what `ScalarInput` says about the pair law `p` at the level `x`, `|x| ≤ K`, in the time
scale of the covariance; `pairFacts_signedPairLaw` proves it for `signedPairLaw`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal ENNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-! ### Functions of one coordinate -/

theorem continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'

theorem expBound_of_abs_le {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) : ExpBound f :=
  ⟨M, 0, (abs_nonneg _).trans (h 0), le_rfl, fun x => by simpa using h x⟩

theorem expBound_tanh_pow (a : ℕ) : ExpBound fun x => Real.tanh x ^ a :=
  expBound_of_abs_le (M := 1) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le

theorem expBound_exp_abs (c : ℝ) : ExpBound fun x => Real.exp (c * |x|) :=
  ⟨1, |c|, zero_le_one, abs_nonneg _, fun x => by
    rw [Real.abs_exp, one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))⟩

theorem expBound_one : ExpBound fun _ => 1 := expBound_of_abs_le (M := 1) fun _ => by simp

/-! ### The pair law on the path space -/

section Path

variable {μ : Measure (PathC K)} (hK : 0 < K) [IsProbabilityMeasure ρ]
  (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol hμ

/-- A product of two functions of exponential growth is integrable for the pair law. -/
theorem integrable_pairLaw (r e : Icc (0 : ℝ) K) {g f : ℝ → ℝ} (hgm : Measurable g)
    (hgb : ExpBound g) (hfm : Measurable f) (hfb : ExpBound f) :
    Integrable (fun x : ℝ × ℝ => g x.1 * f x.2) (pairLaw K ρ φ μ r e) := by
  have hsm : Measurable fun p : PathC K × PathC K => splice r p.1 p.2 :=
    (continuous_splice r).measurable
  have hev : Measurable fun v : PathC K => v e := Continuous.measurable (by fun_prop)
  have hpos : Measurable fun p : PathC K × PathC K => (p.1 e, splice r p.1 p.2 e) :=
    (hev.comp measurable_fst).prodMk (hev.comp hsm)
  have hGm : Measurable fun x : ℝ × ℝ => g x.1 * f x.2 :=
    (hgm.comp measurable_fst).mul (hfm.comp measurable_snd)
  have hfut := expGrowth_futW (t := r) (r := r) (e := e) hK hsupp sol (StartAt.zero r)
  have hint := expGrowth_intW hK hsupp sol (StartAt.zero r) (Iic r)
  have hφr : ExpGrowth fun w : PathC K => Real.exp (-(distFun ρ r * φ r (w r))) := by
    obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
    refine ExpGrowth.exp_of_le ?_ (A := C) (c := 1) zero_le_one fun w => ?_
    · have hc : Continuous (φ r) := sol.tailPotential.cont_phi.comp
        (continuous_const.prodMk continuous_id : Continuous fun x : ℝ => (r, x))
      exact ((hc.measurable.comp (Continuous.measurable (by fun_prop))).const_mul _).neg
    · have h1 := w.norm_coe_le_norm r
      rw [Real.norm_eq_abs] at h1
      have h2 : |distFun ρ r * φ r (w r)| ≤ |φ r (w r)| := by
        rw [abs_mul, abs_of_nonneg (distFun_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one _)
      linarith [neg_le_abs (distFun ρ r * φ r (w r)), hC r r.2 (w r)]
  have hge : ExpGrowth fun w : PathC K => g (w e) := by
    simpa only [zero_add] using (StartAt.zero e).expGrowth_comp hgm hgb e
  have hfe : ExpGrowth fun w : PathC K => f (w e) := by
    simpa only [zero_add] using (StartAt.zero e).expGrowth_comp hfm hfb e
  have hDm : Measurable (pairD K ρ φ r e) :=
    (((hint.1.comp measurable_fst).mul (hφr.1.comp measurable_fst)).mul
      (hfut.1.comp measurable_fst)).mul (hfut.1.comp hsm)
  have hD0 : ∀ p, 0 ≤ pairD K ρ φ r e p := fun p => by
    unfold pairD intW futW; positivity
  rw [pairLaw, integrable_map_measure hGm.aestronglyMeasurable hpos.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hDm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_mul_splice hμ r (((hint.mul hφr).mul hfut).mul hge) (hfut.mul hfe)).congr
    (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hD0 p), pairD]
  ring

/-- The pair law does not see the order of the two coordinates. -/
theorem integral_pairLaw_swap {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {g f : ℝ → ℝ}
    (hgm : Measurable g) (hgb : ExpBound g) (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ x, g x.1 * f x.2 ∂pairLaw K ρ φ μ r e = ∫ x, f x.1 * g x.2 ∂pairLaw K ρ φ μ r e := by
  rw [integral_pairLaw hK hsupp sol hμ he hgm hgb hfm hfb,
    integral_pairLaw hK hsupp sol hμ he hfm hfb hgm hgb]
  simp only [mul_comm (trH K ρ φ μ r e f _)]

/-- Exponential moments of the pair law, bounded by those of one coordinate. -/
theorem pairLaw_exp {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (c : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.exp (c * (|p.1| + |p.2|))) (pairLaw K ρ φ μ r e) ∧
      ∫ p, Real.exp (c * (|p.1| + |p.2|)) ∂pairLaw K ρ φ μ r e
        ≤ ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * Real.exp (2 * c * |w e|) ∂μ := by
  have hm : ∀ c : ℝ, Measurable fun x : ℝ => Real.exp (c * |x|) := fun c => by fun_prop
  have h1 : ∀ p : ℝ × ℝ, Real.exp (c * (|p.1| + |p.2|))
      = Real.exp (c * |p.1|) * Real.exp (c * |p.2|) := fun p => by rw [← Real.exp_add]; ring_nf
  have i0 := integrable_pairLaw hK hsupp sol hμ r e (hm c) (expBound_exp_abs c) (hm c)
    (expBound_exp_abs c)
  have i1 := integrable_pairLaw hK hsupp sol hμ r e (hm (2 * c)) (expBound_exp_abs (2 * c))
    measurable_const expBound_one
  have i2 := integrable_pairLaw hK hsupp sol hμ r e measurable_const expBound_one (hm (2 * c))
    (expBound_exp_abs (2 * c))
  simp only [mul_one, one_mul] at i1 i2
  simp only [h1]
  refine ⟨i0, ?_⟩
  have h2 : ∀ p : ℝ × ℝ, Real.exp (c * |p.1|) * Real.exp (c * |p.2|)
      ≤ 1 / 2 * (Real.exp (2 * c * |p.1|) + Real.exp (2 * c * |p.2|)) := fun p => by
    have h3 : ∀ x : ℝ, Real.exp (2 * c * x) = Real.exp (c * x) ^ 2 := fun x => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3, h3]
    nlinarith [sq_nonneg (Real.exp (c * |p.1|) - Real.exp (c * |p.2|))]
  refine (integral_mono i0 ((i1.add i2).const_mul (1 / 2)) h2).trans (le_of_eq ?_)
  have h4 := pairLaw_fst hK hsupp sol hμ (r := r) he (hm (2 * c)) (expBound_exp_abs (2 * c))
  have h5 := pairLaw_snd hK hsupp sol hμ (r := r) he (hm (2 * c)) (expBound_exp_abs (2 * c))
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2, h4, h5]
  ring

end Path

/-! ### The signed pair law -/

theorem signedPairLaw_of_nonneg (hK : 0 ≤ K) {μ : Measure (PathC K)} {x : ℝ} (hx : |x| ≤ K)
    (h0 : 0 ≤ x) : signedPairLaw hK ρ φ μ x
      = pairLaw K ρ φ μ ⟨|x|, abs_nonneg _, hx⟩ ⟨K, hK, le_rfl⟩ := by
  rw [signedPairLaw, projIcc_of_mem hK ⟨abs_nonneg _, hx⟩, ite_eq_left h0]

theorem signedPairLaw_of_neg (hK : 0 ≤ K) {μ : Measure (PathC K)} {x : ℝ} (hx : |x| ≤ K)
    (h0 : x < 0) : signedPairLaw hK ρ φ μ x
      = (pairLaw K ρ φ μ ⟨|x|, abs_nonneg _, hx⟩ ⟨K, hK, le_rfl⟩).map fun p => (p.1, -p.2) := by
  rw [signedPairLaw, projIcc_of_mem hK ⟨abs_nonneg _, hx⟩, ite_eq_right (not_le.2 h0)]

/-- An integral over the signed pair law. -/
theorem integral_signedPairLaw (hK : 0 ≤ K) {μ : Measure (PathC K)} {x : ℝ} (hx : |x| ≤ K)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    ∫ p, F p ∂signedPairLaw hK ρ φ μ x
      = ∫ p, F (p.1, if x < 0 then -p.2 else p.2)
          ∂pairLaw K ρ φ μ ⟨|x|, abs_nonneg _, hx⟩ ⟨K, hK, le_rfl⟩ := by
  rcases lt_or_ge x 0 with h0 | h0
  · rw [signedPairLaw_of_neg hK hx h0, integral_map (by fun_prop) hF.aestronglyMeasurable]
    simp only [ite_eq_left h0]
  · rw [signedPairLaw_of_nonneg hK hx h0]
    simp only [ite_eq_right (not_lt.2 h0)]

/-- Integrability for the signed pair law. -/
theorem integrable_signedPairLaw (hK : 0 ≤ K) {μ : Measure (PathC K)} {x : ℝ} (hx : |x| ≤ K)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (h : Integrable (fun p => F (p.1, if x < 0 then -p.2 else p.2))
      (pairLaw K ρ φ μ ⟨|x|, abs_nonneg _, hx⟩ ⟨K, hK, le_rfl⟩)) :
    Integrable F (signedPairLaw hK ρ φ μ x) := by
  rcases lt_or_ge x 0 with h0 | h0
  · rw [signedPairLaw_of_neg hK hx h0, integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
    simpa only [Function.comp_def, ite_eq_left h0] using h
  · rw [signedPairLaw_of_nonneg hK hx h0]
    simpa only [ite_eq_right (not_lt.2 h0)] using h

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- What `ScalarInput` says about the pair law `p` at the level `x`, for one end point `K`. -/
structure PairFacts (K : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (p : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure p
  moment : ∀ a b : ℕ, ∫ q, Real.tanh q.1 ^ a * Real.tanh q.2 ^ b ∂p
    = (if x < 0 then (-1) ^ b else 1) * diffE ρ φ P B 0 0 |x| fun y =>
        diffE ρ φ P B |x| y K (fun z => u K z ^ a) * diffE ρ φ P B |x| y K (fun z => u K z ^ b)
  fst : ∀ a : ℕ, ∫ q, Real.tanh q.1 ^ a ∂p = diffE ρ φ P B 0 0 K fun y => u K y ^ a
  diag : x = K → ∀ᵐ q ∂p, q.1 = q.2
  exp : ∀ c : ℝ, Integrable (fun q : ℝ × ℝ => Real.exp (c * (|q.1| + |q.2|))) p ∧
    ∫ q, Real.exp (c * (|q.1| + |q.2|)) ∂p ≤ diffE ρ φ P B 0 0 K fun y => Real.exp (2 * c * |y|)
  cross : ∀ θ : ℝ, ∫ q, Real.sinh (θ * q.1) * Real.tanh q.2 ∂p
    = oddExt (scalarC K ρ φ u P B fun y => Real.sinh (θ * y)) x
  crossW : ∀ θ : ℝ, ∫ q, (q.1 * Real.sinh (θ * q.2) - x * (θ * Real.cosh (θ * q.2))) ∂p
    = SignType.sign x * scalarK K (tailInt ρ K) ρ
        (scalarC K ρ φ u P B fun y => Real.sinh (θ * y)) |x|

variable (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
  (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K}
  (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω)
include hB hK hsupp sol hWm hW

theorem signedPairLaw_moment {x : ℝ} (hx : |x| ≤ K) (a b : ℕ) :
    ∫ q, Real.tanh q.1 ^ a * Real.tanh q.2 ^ b ∂signedPairLaw hK.le ρ φ (P.map W) x
      = (if x < 0 then (-1) ^ b else 1) * diffE ρ φ P B 0 0 |x| fun y =>
          diffE ρ φ P B |x| y K (fun z => u K z ^ a)
            * diffE ρ φ P B |x| y K (fun z => u K z ^ b) := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  set r : Icc (0 : ℝ) K := ⟨|x|, abs_nonneg _, hx⟩ with hr
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hct := continuous_tanh
  have hm : ∀ n : ℕ, Measurable fun z => Real.tanh z ^ n := fun n =>
    (hct.pow n).measurable
  have hu : ∀ n : ℕ, (fun z => u K z ^ n) = fun z => Real.tanh z ^ n := fun n => by
    funext z; rw [sol.u_terminal hK.le]
  have hT : ∀ n : ℕ, ∀ y, diffE ρ φ P B |x| y K (fun z => u K z ^ n)
      = trH K ρ φ (P.map W) r e (fun z => Real.tanh z ^ n) y := fun n y => by
    rw [hu]
    exact diffE_start hsupp sol hK hWm hW r y (hm n)
  have hG := fun n => expGrowth_trH hK hsupp sol hμ r e (hm n) (expBound_tanh_pow n)
  simp only [hT]
  have h1 := diffE_zero_tower hsupp sol hK hB hWm hW (t := r) (e := e) rfl
    (g := fun y => trH K ρ φ (P.map W) r e (fun z => Real.tanh z ^ a) y
      * trH K ρ φ (P.map W) r e (fun z => Real.tanh z ^ b) y) ((hG a).mul (hG b))
  have h2 := integral_pairLaw hK hsupp sol hμ (r := r) (e := e) rfl (hm a) (expBound_tanh_pow a)
    (hm b) (expBound_tanh_pow b)
  have h3 : ∫ q, Real.tanh q.1 ^ a * Real.tanh q.2 ^ b ∂pairLaw K ρ φ (P.map W) r e
      = diffE ρ φ P B 0 0 |x| fun y => trH K ρ φ (P.map W) r e (fun z => Real.tanh z ^ a) y
        * trH K ρ φ (P.map W) r e (fun z => Real.tanh z ^ b) y := by
    rw [h2]
    refine Eq.trans ?_ h1.symm
    simp only [mul_comm]
  rw [integral_signedPairLaw hK.le hx (F := fun q => Real.tanh q.1 ^ a * Real.tanh q.2 ^ b)
    (Continuous.measurable (by fun_prop)), ← h3]
  split_ifs
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [Real.tanh_neg, neg_pow]
    ring
  · rw [one_mul]

theorem signedPairLaw_fst {x : ℝ} (hx : |x| ≤ K) (a : ℕ) :
    ∫ q, Real.tanh q.1 ^ a ∂signedPairLaw hK.le ρ φ (P.map W) x
      = diffE ρ φ P B 0 0 K fun y => u K y ^ a := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hct := continuous_tanh
  have hm : Measurable fun z => Real.tanh z ^ a := (hct.pow a).measurable
  have hu : (fun z => u K z ^ a) = fun z => Real.tanh z ^ a := by
    funext z; rw [sol.u_terminal hK.le]
  rw [hu, integral_signedPairLaw hK.le hx (F := fun q => Real.tanh q.1 ^ a)
    (Continuous.measurable (by fun_prop))]
  exact (pairLaw_fst hK hsupp sol hμ (e := e) rfl hm (expBound_tanh_pow a)).trans
    (diffE_zero_expBound hsupp sol hK hB hWm hW (t := e) (e := e) rfl hm (expBound_tanh_pow a)).symm

omit hB [IsProbabilityMeasure ρ] hsupp sol hWm hW in
theorem signedPairLaw_diag : ∀ᵐ q ∂signedPairLaw hK.le ρ φ (P.map W) K, q.1 = q.2 := by
  have hx : |K| ≤ K := (abs_of_pos hK).le
  rw [signedPairLaw_of_nonneg hK.le hx hK.le]
  have hr : (⟨|K|, abs_nonneg _, hx⟩ : Icc (0 : ℝ) K) = ⟨K, hK.le, le_rfl⟩ :=
    Subtype.ext (abs_of_pos hK)
  rw [hr, pairLaw]
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hpos : Measurable fun p : PathC K × PathC K => (p.1 e, splice e p.1 p.2 e) :=
    Continuous.measurable (by fun_prop)
  rw [ae_map_iff hpos.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)]
  exact Eventually.of_forall fun p => (splice_of_le le_rfl p.1 p.2).symm

theorem signedPairLaw_exp {x : ℝ} (hx : |x| ≤ K) (c : ℝ) :
    Integrable (fun q : ℝ × ℝ => Real.exp (c * (|q.1| + |q.2|)))
        (signedPairLaw hK.le ρ φ (P.map W) x) ∧
      ∫ q, Real.exp (c * (|q.1| + |q.2|)) ∂signedPairLaw hK.le ρ φ (P.map W) x
        ≤ diffE ρ φ P B 0 0 K fun y => Real.exp (2 * c * |y|) := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  set r : Icc (0 : ℝ) K := ⟨|x|, abs_nonneg _, hx⟩ with hr
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  obtain ⟨h1, h2⟩ := pairLaw_exp hK hsupp sol hμ (r := r) (e := e) rfl c
  have hF : Measurable fun q : ℝ × ℝ => Real.exp (c * (|q.1| + |q.2|)) := by fun_prop
  have h3 : ∀ q : ℝ × ℝ, |if x < 0 then -q.2 else q.2| = |q.2| := fun q => by
    split_ifs <;> simp
  constructor
  · refine integrable_signedPairLaw hK.le hx hF ?_
    simpa only [h3] using h1
  · rw [integral_signedPairLaw hK.le hx hF]
    simp only [h3]
    refine h2.trans (le_of_eq ?_)
    exact (diffE_zero_expBound hsupp sol hK hB hWm hW (t := e) (e := e) rfl (by fun_prop)
      (expBound_exp_abs (2 * c))).symm

theorem signedPairLaw_cross {x : ℝ} (hx : |x| ≤ K) (θ : ℝ) :
    ∫ q, Real.sinh (θ * q.1) * Real.tanh q.2 ∂signedPairLaw hK.le ρ φ (P.map W) x
      = oddExt (scalarC K ρ φ u P B fun y => Real.sinh (θ * y)) x := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  have hct := continuous_tanh
  obtain ⟨M, k, hM, hk, hb⟩ := (TestFun.sinh θ).bound
  have hsb : ExpBound fun y => Real.sinh (θ * y) := ⟨M, k, hM, hk, fun y => (hb y).1⟩
  have htb : ExpBound Real.tanh := by simpa using expBound_tanh_pow 1
  rw [← signedPairLaw_tanh hB hK hsupp sol hWm hW (TestFun.sinh θ)
    (fun y => by rw [mul_neg, Real.sinh_neg]) hx,
    integral_signedPairLaw hK.le hx (F := fun q => Real.sinh (θ * q.1) * Real.tanh q.2)
      (Continuous.measurable (by fun_prop)),
    integral_signedPairLaw hK.le hx (F := fun q => Real.tanh q.1 * Real.sinh (θ * q.2))
      (Continuous.measurable (by fun_prop))]
  have h := integral_pairLaw_swap hK hsupp sol hμ (r := ⟨|x|, abs_nonneg _, hx⟩)
    (e := ⟨K, hK.le, le_rfl⟩) rfl (g := fun y => Real.sinh (θ * y)) (f := Real.tanh)
    (by fun_prop) hsb hct.measurable htb
  split_ifs
  · simp only [Real.tanh_neg, mul_neg, Real.sinh_neg, integral_neg]
    exact congrArg _ h
  · exact h

theorem signedPairLaw_crossW {x : ℝ} (hx : |x| ≤ K) (θ : ℝ) :
    ∫ q, (q.1 * Real.sinh (θ * q.2) - x * (θ * Real.cosh (θ * q.2)))
        ∂signedPairLaw hK.le ρ φ (P.map W) x
      = SignType.sign x * scalarK K (tailInt ρ K) ρ
        (scalarC K ρ φ u P B fun y => Real.sinh (θ * y)) |x| := by
  obtain ⟨M, k, hM, hk, hb⟩ := (TestFun.sinh θ).bound
  have hi := (signedPairLaw_exp hB hK hsupp sol hWm hW hx (1 + k)).1.const_mul M
  have hle : ∀ q : ℝ × ℝ, Real.exp (k * |q.2|) ≤ Real.exp ((1 + k) * (|q.1| + |q.2|)) := fun q =>
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
  have i1 : Integrable (fun q : ℝ × ℝ => q.1 * Real.sinh (θ * q.2))
      (signedPairLaw hK.le ρ φ (P.map W) x) := by
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |q.1| ≤ Real.exp |q.1| := by linarith [Real.add_one_le_exp |q.1|]
    have h2 : Real.exp |q.1| * Real.exp (k * |q.2|) ≤ Real.exp ((1 + k) * (|q.1| + |q.2|)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
    calc |q.1| * |Real.sinh (θ * q.2)| ≤ Real.exp |q.1| * (M * Real.exp (k * |q.2|)) :=
          mul_le_mul h1 (hb q.2).1 (abs_nonneg _) (Real.exp_pos _).le
      _ = M * (Real.exp |q.1| * Real.exp (k * |q.2|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hM
  have i2 : Integrable (fun q : ℝ × ℝ => θ * Real.cosh (θ * q.2))
      (signedPairLaw hK.le ρ φ (P.map W) x) :=
    hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun q =>
      (hb q.2).2.trans (mul_le_mul_of_nonneg_left (hle q) hM))
  rw [integral_sub i1 (i2.const_mul x), integral_const_mul]
  exact signedPairLaw_field hB hK hsupp sol hWm hW (TestFun.sinh θ)
    (fun y => by rw [mul_neg, Real.sinh_neg]) hx

/-- **All facts about the signed pair law**, for one end point `K` and `|x| ≤ K`. -/
theorem pairFacts_signedPairLaw {x : ℝ} (hx : |x| ≤ K) :
    PairFacts K ρ φ u P B x (signedPairLaw hK.le ρ φ (P.map W) x) where
  prob := isProbabilityMeasure_signedPairLaw hB hK hsupp sol hWm hW x
  moment := signedPairLaw_moment hB hK hsupp sol hWm hW hx
  fst := signedPairLaw_fst hB hK hsupp sol hWm hW hx
  diag := by rintro rfl; exact signedPairLaw_diag hK
  exp := signedPairLaw_exp hB hK hsupp sol hWm hW hx
  cross := signedPairLaw_cross hB hK hsupp sol hWm hW hx
  crossW := signedPairLaw_crossW hB hK hsupp sol hWm hW hx

end Omega

end KacSpinGlass.Limit
