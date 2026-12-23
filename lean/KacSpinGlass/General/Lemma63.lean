-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.WeightDeriv

/-!
# Lemma 6.3 of the overlap paper, the monotone half

`C_f(t) = E[D u(t, B_t) f(B_K)]` is strictly increasing on `[0, K]` for every `C¹` function `f` with
`f' > 0` of exponential growth, in particular for `f = sinh(θ ·)`, `θ > 0`.

**The proof on paper.** `E_Q` is the expectation with the weight `D`.
* *Pivot lemma.* Let `t ≤ s`, `f` increasing, `Γ ≥ 0` a function of the path up to `t`. Let `Y(x)`
  be the point with `u(s, Y(x)) = u(t, x)`. By B2, `E_Q[(u(s, w_s) - u(t, w_t)) f(Y(w_t)) Γ] = 0`,
  so `E_Q[(u(s, w_s) - u(t, w_t)) f(w_s) Γ] = E_Q[(u(s, w_s) - u(s, Y)) (f(w_s) - f(Y)) Γ] ≥ 0`.
* *The transition is monotone.* `N_t f(x)` is the integral of `f(y_K)` with the weight after `t`
  over the paths that start at `x` at the time `t`. By B2, `N_t 1(x) = exp (a(t) φ(t, x))`. Then
  `(N_t f)' - a(t) u(t, x) N_t f` is the sum of `N_t[f']`,
  `∫_(t,K] N_t[f (u(K, y_K) - u(q, y_q))] ρ(dq)` and `a(t) N_t[f (u(K, y_K) - u(t, x))]`. The last
  two are `≥ 0` by the pivot lemma with `s = K`. So `h_t = N_t f / N_t 1` is increasing.
* *Conclusion.* By the Markov property `E_Q[f(w_K) | path up to s] = h_s(w_s)`, so
  `C_f(s) - C_f(t) = E_Q[(u(s, w_s) - u(t, w_t)) h_s(w_s)] ≥ 0` by the pivot lemma. It is `> 0` for
  `t < s`, because `w_s = Y(w_t)` has probability `0`.
This replaces the coupling argument of the overlap paper; neither Ito nor a stochastic differential
equation is used.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### The pivot -/

theorem ParisiSolution.strictMono_u (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ} (ht : t ∈ Icc 0 K) :
    StrictMono (u t) :=
  strictMono_of_deriv_pos fun x => by rw [(sol.deriv_u t ht x).deriv]; exact sol.V_pos t ht x

/-- `exp (-2|x|) ≤ 1 - |u(t, x)|`, from `V ≤ 1 - u²`. -/
theorem ParisiSolution.exp_le_one_sub_abs (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ}
    (ht : t ∈ Icc 0 K) (x : ℝ) : Real.exp (-2 * |x|) ≤ 1 - |u t x| := by
  have hodd := sol.tailPotential.odd ⟨t, ht⟩
  simp only at hodd
  have h0 : u t 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  have hg : Monotone fun y => (1 - u t y) * Real.exp (2 * y) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun y => (2 * (1 - u t y) - V t y) * Real.exp
        (2 * y))
      (fun y => ?_) fun y => ?_
    · have h1 := ((sol.deriv_u t ht y).const_sub 1).mul (((hasDerivAt_id y).const_mul 2).exp)
      refine h1.congr_deriv ?_
      simp only [id]
      ring
    · have h1 := sol.V_le t ht y
      have h2 := abs_lt.1 (sol.abs_u_lt t ht y)
      exact mul_nonneg (by nlinarith [h2.1, h2.2]) (Real.exp_pos _).le
  have hpos : ∀ y, 0 ≤ y → Real.exp (-2 * y) ≤ 1 - u t y ∧ 0 ≤ u t y := by
    intro y hy
    have h1 := hg hy
    simp only [h0, sub_zero, mul_zero, Real.exp_zero, mul_one] at h1
    constructor
    · have h2 : Real.exp (-2 * y) * Real.exp (2 * y) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 * y), Real.exp_pos (-2 * y)]
    · rw [← h0]; exact (sol.strictMono_u ht).monotone hy
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := hpos x hx
    rwa [abs_of_nonneg hx, abs_of_nonneg h2]
  · obtain ⟨h1, h2⟩ := hpos (-x) (neg_nonneg.2 hx)
    rw [hodd] at h1 h2
    rwa [abs_of_nonpos hx, abs_of_nonpos (by linarith)]

/-- The pivot: `u(s, Y(x)) = u(t, x)`, with `Y` increasing and `|Y(x)| ≤ C + |x|`. -/
theorem ParisiSolution.exists_pivot (hK : 0 ≤ K) (sol : ParisiSolution K ρ φ u V φ₃)
    (t s : Icc (0 : ℝ) K) : ∃ Y : ℝ → ℝ, StrictMono Y ∧ (∀ x, u s (Y x) = u t x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |Y x| ≤ C + |x| := by
  have hcs : Continuous (u s) :=
    continuous_iff_continuousAt.2 fun y => (sol.deriv_u s s.2 y).continuousAt
  have hex : ∀ x, ∃ y, |y| ≤ (1 + 2 * K) + |x| ∧ u s y = u t x := by
    intro x
    set z := (1 + 2 * K) + |x| with hz
    have hz0 : 0 ≤ z := by positivity
    have h1 := sol.one_sub_u_le s s.2 z
    have h2 := sol.exp_le_one_sub_abs t.2 x
    have h3 : 2 * Real.exp (4 * K) * Real.exp (-2 * z) ≤ Real.exp (-2 * |x|) := by
      have h4 : Real.exp (4 * K) * Real.exp (-2 * z) = Real.exp (-2) * Real.exp (-2 * |x|) := by
        rw [← Real.exp_add, ← Real.exp_add, hz]; ring_nf
      have h5 : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (2 : ℝ)])
      rw [mul_assoc, h4]
      nlinarith [Real.exp_pos (-2 * |x|)]
    have h4 : |u t x| ≤ u s z := by linarith
    have hodd := sol.tailPotential.odd s z
    obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc (by linarith : -z ≤ z) hcs.continuousOn
      (show u t x ∈ Icc (u s (-z)) (u s z) from
        ⟨by rw [hodd]; linarith [(abs_le.1 h4).1], (abs_le.1 h4).2⟩)
    exact ⟨y, abs_le.2 hy, hyu⟩
  choose Y hYb hYu using hex
  refine ⟨Y, fun x x' hx => ?_, hYu, 1 + 2 * K, by positivity, hYb⟩
  have h1 := sol.strictMono_u t.2 hx
  rw [← hYu, ← hYu] at h1
  exact (sol.strictMono_u s.2).lt_iff_lt.1 h1

/-! ### Functions of one coordinate -/

/-- At most exponential growth on the line. -/
def ExpBound (f : ℝ → ℝ) : Prop :=
  ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ x, |f x| ≤ M * Real.exp (c * |x|)

theorem StartAt.expGrowth_comp {t : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : StartAt t ξ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : ExpBound f) (q : Icc (0 : ℝ) K) :
    ExpGrowth fun w => f (ξ w + w q) := by
  obtain ⟨A, hA0, hA⟩ := hξ.bound
  obtain ⟨M, c, hM, hc, hb⟩ := hf
  refine ⟨hfm.comp (hξ.meas.add (Continuous.measurable (by fun_prop))), M * Real.exp (c * A), c * 2,
    by positivity, by positivity, fun w => (hb _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
  have h1 := w.norm_coe_le_norm q
  rw [Real.norm_eq_abs] at h1
  have h2 : |ξ w + w q| ≤ A + 2 * ‖w‖ := (abs_add_le _ _).trans (by linarith [hA w])
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

theorem StartAt.past_comp {t s : Icc (0 : ℝ) K} (hts : t ≤ s) {ξ : PathC K → ℝ} (hξ : StartAt t ξ)
    {q : Icc (0 : ℝ) K} (hq : q ≤ s) (f : ℝ → ℝ) (w : PathC K) :
    f (ξ (stop s w) + stop s w q) = f (ξ w + w q) := by
  rw [(hξ.mono hts).past, stop_apply, min_eq_left hq]

theorem ExpGrowth.past_mul {t : Icc (0 : ℝ) K} {F G : PathC K → ℝ} (hF : ∀ w, F (stop t w) = F w)
    (hG : ∀ w, G (stop t w) = G w) (w : PathC K) : F (stop t w) * G (stop t w) = F w * G w := by
  rw [hF, hG]

/-- The transition of the path weight from the time `t` to the end, starting at `x`. -/
noncomputable def trN (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (t e : Icc (0 : ℝ) K) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ w, futW K ρ φ t e (fun w => x - w t) w * f (x - w t + w e) ∂μ

section

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol hμ

/-- B2 between two times: `E[weight after t · u(K, y_K) Γ] = E[weight after t · u(s, y_s) Γ]`. -/
theorem futW_tower_u {t s e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hts : t ≤ s) {ξ Γ : PathC K → ℝ}
    (hξ : StartAt t ξ) (hΓ : ExpGrowth Γ) (hΓs : ∀ w, Γ (stop s w) = Γ w) :
    ∫ w, futW K ρ φ t e ξ w * (u e (ξ w + w e) * Γ w) ∂μ
      = ∫ w, futW K ρ φ t e ξ w * (u s (ξ w + w s) * Γ w) ∂μ := by
  have hse : s ≤ e := by
    have h : (s : ℝ) ≤ e := by rw [he]; exact s.2.2
    exact h
  have hξs := hξ.mono hts
  have hL : ExpGrowth (intW K ρ φ (Ioc t s) ξ) := expGrowth_intW hK hsupp sol hξ _
  have hLs : ∀ w, intW K ρ φ (Ioc t s) ξ (stop s w) = intW K ρ φ (Ioc t s) ξ w :=
    intW_past hts hξ measurableSet_Ioc fun q hq => hq.2
  have hum : Measurable (u s) := (sol.strictMono_u s.2).monotone.measurable
  have hus : ExpGrowth fun w => u s (ξ w + w s) := hξ.expGrowth_comp hum
    ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt s s.2 x).le⟩ s
  have h1 := tower_u hK hμ hsupp sol he hξs (hL.mul hΓ) (ExpGrowth.past_mul hLs hΓs)
  have h2 := tower_one hK hμ hsupp sol he hξs (hL.mul (hus.mul hΓ))
    (ExpGrowth.past_mul (G := fun w => u s (ξ w + w s) * Γ w) hLs
      (ExpGrowth.past_mul (F := fun w => u s (ξ w + w s)) (hξ.past_comp hts le_rfl (u s)) hΓs))
  calc _ = ∫ w, futW K ρ φ s e ξ w * u e (ξ w + w e) * (intW K ρ φ (Ioc t s) ξ w * Γ w) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [futW_split hsupp sol hts hse]; ring
    _ = _ := h1
    _ = ∫ w, Real.exp (distFun ρ s * φ s (ξ w + w s))
          * (intW K ρ φ (Ioc t s) ξ w * (u s (ξ w + w s) * Γ w)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce; ring
    _ = _ := h2.symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [futW_split hsupp sol hts hse]; ring

/-- **The pivot identity.** -/
theorem pivot_identity {t s e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hts : t ≤ s)
    {ξ Γ : PathC K → ℝ} (hξ : StartAt t ξ) (hΓ : ExpGrowth Γ) (hΓt : ∀ w, Γ (stop t w) = Γ w)
    {f Y : ℝ → ℝ} (hfm : Measurable f) (hfb : ExpBound f) (hYm : Measurable Y)
    (hYu : ∀ x, u s (Y x) = u t x) {C : ℝ} (hYb : ∀ x, |Y x| ≤ C + |x|) :
    ExpGrowth (fun w => futW K ρ φ t e ξ w * ((u s (ξ w + w s) - u s (Y (ξ w + w t)))
      * (f (ξ w + w s) - f (Y (ξ w + w t))) * Γ w)) ∧
    ∫ w, futW K ρ φ t e ξ w * ((u s (ξ w + w s) - u t (ξ w + w t)) * f (ξ w + w s) * Γ w) ∂μ
      = ∫ w, futW K ρ φ t e ξ w * ((u s (ξ w + w s) - u s (Y (ξ w + w t)))
          * (f (ξ w + w s) - f (Y (ξ w + w t))) * Γ w) ∂μ := by
  have hfut : ExpGrowth (futW K ρ φ t e ξ) := expGrowth_futW hK hsupp sol hξ
  have hub : ∀ q : Icc (0 : ℝ) K, ExpGrowth fun w => u q (ξ w + w q) := fun q =>
    hξ.expGrowth_comp (sol.strictMono_u q.2).monotone.measurable
      ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt q q.2 x).le⟩ q
  have hfs := hξ.expGrowth_comp hfm hfb s
  have hfY : ExpBound fun x => f (Y x) := by
    obtain ⟨M, c, hM, hc, hb⟩ := hfb
    refine ⟨M * Real.exp (c * C), c, by positivity, hc, fun x => (hb _).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hYb x) hc)) hM
  have hP := (hξ.expGrowth_comp (hfm.comp hYm) hfY t).mul hΓ
  have hPt : ∀ w, (f ∘ Y) (ξ (stop t w) + stop t w t) * Γ (stop t w)
      = (f ∘ Y) (ξ w + w t) * Γ w :=
    ExpGrowth.past_mul (F := fun w => (f ∘ Y) (ξ w + w t))
      (hξ.past_comp le_rfl le_rfl (f ∘ Y)) hΓt
  have h1 := futW_tower_u hK hsupp sol hμ he hts hξ hP 
    (past_mono (G := fun w => (f ∘ Y) (ξ w + w t) * Γ w) hts hPt)
  have h2 := futW_tower_u hK hsupp sol hμ he le_rfl hξ hP hPt
  have h3 := h1.symm.trans h2
  have i1 := (hfut.mul ((hub s).mul hP)).integrable hμ
  have i2 := (hfut.mul ((hub t).mul hP)).integrable hμ
  have g3 := hfut.mul ((((hub s).sub (hub t)).mul hfs).mul hΓ)
  have i3 := g3.integrable hμ
  constructor
  · have g4 := g3.sub ((hfut.mul ((hub s).mul hP)).sub (hfut.mul ((hub t).mul hP)))
    convert g4 using 2 with w
    simp only [hYu, Function.comp_apply]
    ring
  · have h4 : ∫ w, (futW K ρ φ t e ξ w * (u s (ξ w + w s) * ((f ∘ Y) (ξ w + w t) * Γ w))
        - futW K ρ φ t e ξ w * (u t (ξ w + w t) * ((f ∘ Y) (ξ w + w t) * Γ w))) ∂μ = 0 := by
      rw [integral_sub i1 i2]
      exact sub_eq_zero.2 h3
    have h5 := integral_sub i3 (i1.sub i2)
    simp only [Pi.sub_apply] at h5
    rw [h4, sub_zero] at h5
    rw [← h5]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hYu, Function.comp_apply]
    ring

/-- **The pivot lemma.** -/
theorem pivot_nonneg {t s e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hts : t ≤ s)
    {ξ Γ : PathC K → ℝ} (hξ : StartAt t ξ) (hΓ : ExpGrowth Γ) (hΓt : ∀ w, Γ (stop t w) = Γ w)
    (hΓ0 : ∀ w, 0 ≤ Γ w) {f : ℝ → ℝ} (hfm : Monotone f) (hfb : ExpBound f) :
    0 ≤ ∫ w, futW K ρ φ t e ξ w * ((u s (ξ w + w s) - u t (ξ w + w t)) * f (ξ w + w s) * Γ w) ∂μ :=
        by
  obtain ⟨Y, hY, hYu, C, -, hYb⟩ := sol.exists_pivot hK.le t s
  rw [(pivot_identity hK hsupp sol hμ he hts hξ hΓ hΓt hfm.measurable hfb hY.monotone.measurable
    hYu hYb).2]
  refine integral_nonneg fun w => mul_nonneg (Real.exp_pos _).le (mul_nonneg ?_ (hΓ0 w))
  rcases le_total (Y (ξ w + w t)) (ξ w + w s) with h | h
  · exact mul_nonneg (sub_nonneg.2 ((sol.strictMono_u s.2).monotone h)) (sub_nonneg.2 (hfm h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((sol.strictMono_u s.2).monotone h))
      (sub_nonpos.2 (hfm h))

omit hK [IsProbabilityMeasure ρ] hsupp sol in
/-- `w_s` does not hit a given function of `w_t`, `t < s`. -/
theorem ae_ne_of_lt {t s : Icc (0 : ℝ) K} (hts : t < s) {Y : ℝ → ℝ} (hY : Measurable Y) :
    ∀ᵐ w ∂μ, w s ≠ Y (w t) := by
  have hμp := hμ.wiener.prob
  have hset : MeasurableSet {w : PathC K | w s = Y (w t)} :=
    measurableSet_eq_fun (Continuous.measurable (by fun_prop))
      (hY.comp (Continuous.measurable (by fun_prop)))
  have hsm : Measurable fun p : PathC K × PathC K => splice t p.1 p.2 :=
    (continuous_splice t).measurable
  have h0 : μ {w : PathC K | w s = Y (w t)} = 0 := by
    rw [← hμ.splice_map t, Measure.map_apply hsm hset, Measure.measure_prod_null (hsm hset)]
    refine Eventually.of_forall fun w => ?_
    have h1 : Prod.mk w ⁻¹' ((fun p : PathC K × PathC K => splice t p.1 p.2) ⁻¹'
        {w | w s = Y (w t)}) = (fun w' : PathC K => w' s - w' t) ⁻¹' {Y (w t) - w t} := by
      ext w'
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, splice_of_ge hts.le,
        splice_of_le le_rfl]
      constructor <;> intro h <;> linarith
    change μ (Prod.mk w ⁻¹' ((fun p : PathC K × PathC K => splice t p.1 p.2) ⁻¹'
        {w | w s = Y (w t)})) = 0
    rw [h1, ← Measure.map_apply (Continuous.measurable (by fun_prop)) (measurableSet_singleton _),
      hμ.incr t s hts.le, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hpos : 0 < √((s : ℝ) - t) := Real.sqrt_pos.2 (sub_pos.2 hts)
    have h2 : (fun z : ℝ => √((s : ℝ) - t) * z) ⁻¹' {Y (w t) - w t}
        = {(Y (w t) - w t) / √((s : ℝ) - t)} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      rw [eq_div_iff hpos.ne', mul_comm]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [h2]
    exact measure_singleton _
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-! ### The transition is monotone -/

theorem trN_one {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    trN K ρ φ μ t e (fun _ => 1) x = Real.exp (distFun ρ t * φ t x) := by
  have hμp := hμ.wiener.prob
  have h := tower_one hK hμ hsupp sol he (StartAt.point t x) (ExpGrowth.const 1) fun _ => rfl
  rw [trN, h]
  simp

theorem hasDerivAt_trN (t e : Icc (0 : ℝ) K) {f f' : ℝ → ℝ} (hf : TestFun f f') (x : ℝ) :
    HasDerivAt (trN K ρ φ μ t e f) (∫ w, futW K ρ φ t e (fun w => x - w t) w
      * (f' (x - w t + w e) + f (x - w t + w e)
        * (u e (x - w t + w e) - ∫ q in Ioc t e, u q (x - w t + w q) ∂rhoT K ρ)) ∂μ) x := by
  set m : PathC K := ContinuousMap.const _ 1 with hm
  set p : PathC K → PathC K := fun w => w - ContinuousMap.const _ (w t) with hp
  have hpc : Continuous p := by
    refine continuous_id.sub ?_
    exact ContinuousMap.continuous_const'.comp (by fun_prop : Continuous fun w : PathC K => w t)
  have hpb : ∀ w, ‖p w‖ ≤ 2 * ‖w‖ := fun w => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
    exact abs_sub_le_norm w q t
  have hv : ∀ (w : PathC K) (c : ℝ) (q : Icc (0 : ℝ) K), (p w + c • m) q = c - w t + w q := by
    intro w c q
    simp only [hp, hm, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul, mul_one]
    ring
  have h := hasDerivAt_integral_wW hK hsupp sol hμ (Ioc t e) e m hpc.measurable hpb hf x
  have h1 : (fun c : ℝ => ∫ w, wW K ρ φ (Ioc t e) e (p w + c • m) * f ((p w + c • m) e) ∂μ)
      = trN K ρ φ μ t e f := by
    funext c
    simp only [trN, wW, futW, hv]
  rw [h1] at h
  refine h.congr_deriv (integral_congr_ae (Eventually.of_forall fun w => ?_))
  have hm1 : ∀ q, m q = 1 := fun _ => rfl
  simp only [wW, futW, dirU, hv, hm1, mul_one]

/-- `|N_t f(x)| ≤ M exp (c|x|)`. -/
theorem expBound_trN (t e : Icc (0 : ℝ) K) {f f' : ℝ → ℝ} (hf : TestFun f f') :
    ExpBound (trN K ρ φ μ t e f) := by
  obtain ⟨M, k, hM, hk, hb⟩ := wW_growth hK hsupp sol (Ioc t e) e 0 hf
  have hi := (hμ.exp_norm (k * 2)).const_mul M
  refine ⟨∫ w, M * Real.exp (k * 2 * ‖w‖) ∂μ, k, integral_nonneg fun _ => by positivity, hk,
    fun x => ?_⟩
  rw [← integral_mul_const]
  have h := norm_integral_le_of_norm_le (f := fun w : PathC K =>
    futW K ρ φ t e (fun w => x - w t) w * f (x - w t + w e)) (hi.mul_const (Real.exp (k * |x|)))
    (Eventually.of_forall fun w => ?_)
  · rwa [Real.norm_eq_abs] at h
  · set v : PathC K := ⟨fun q => x - w t + w q, by fun_prop⟩ with hv
    have h1 := (hb v).1
    have h2 : ‖v‖ ≤ 2 * ‖w‖ + |x| := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
      have h3 := abs_sub_le_norm w q t
      have h4 : v q = x + (w q - w t) := by simp only [hv, ContinuousMap.coe_mk]; ring
      rw [h4, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
    nlinarith [mul_le_mul_of_nonneg_left h2 hk]

/-- `h_t = N_t f / N_t 1`, the conditional expectation of `f(w_K)` given `w_t = x`. -/
noncomputable def trH (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (t e : Icc (0 : ℝ) K) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  trN K ρ φ μ t e f x * Real.exp (-(distFun ρ t * φ t x))

theorem expBound_trH (t e : Icc (0 : ℝ) K) {f f' : ℝ → ℝ} (hf : TestFun f f') :
    ExpBound (trH K ρ φ μ t e f) := by
  obtain ⟨M, k, hM, hk, hb⟩ := expBound_trN hK hsupp sol hμ t e hf
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  refine ⟨M * Real.exp C, k + 1, by positivity, by positivity, fun x => ?_⟩
  have h1 : Real.exp (-(distFun ρ t * φ t x)) ≤ Real.exp C * Real.exp |x| := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
    rw [abs_mul, abs_of_nonneg (distFun_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one _)).trans (hC t t.2 x)
  rw [trH, abs_mul, Real.abs_exp]
  calc _ ≤ (M * Real.exp (k * |x|)) * (Real.exp C * Real.exp |x|) :=
        mul_le_mul (hb x) h1 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

/-- **The transition is strictly monotone.** -/
theorem strictMono_trH {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {f f' : ℝ → ℝ} (hf : TestFun f f')
    (hf' : ∀ x, 0 < f' x) : StrictMono (trH K ρ φ μ t e f) := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hμp := hμ.wiener.prob
  have cu := sol.tailPotential.cont_u
  have hte : t ≤ e := by
    have h : (t : ℝ) ≤ e := by rw [he]; exact t.2.2
    exact h
  have hfmono : Monotone f := monotone_of_hasDerivAt_nonneg hf.deriv fun x => (hf' x).le
  obtain ⟨Mf, cf, hMf, hcf, hbf⟩ := hf.bound
  have hfb : ExpBound f := ⟨Mf, cf, hMf, hcf, fun x => (hbf x).1⟩
  have hfb' : ExpBound f' := ⟨Mf, cf, hMf, hcf, fun x => (hbf x).2⟩
  set a := distFun ρ t with ha
  refine strictMono_of_deriv_pos fun x => ?_
  have hE : HasDerivAt (fun x => Real.exp (-(a * φ t x)))
      (Real.exp (-(a * φ t x)) * -(a * u t x)) x :=
    ((sol.deriv_phi t t.2 x).const_mul a).neg.exp
  have hd := (hasDerivAt_trN hK hsupp sol hμ t e hf x).mul hE
  have hd' : deriv (trH K ρ φ μ t e f) x = _ := hd.deriv
  rw [hd']
  set ξ : PathC K → ℝ := fun w => x - w t with hξd
  have hξ : StartAt t ξ := StartAt.point t x
  have hfut : ExpGrowth (futW K ρ φ t e ξ) := expGrowth_futW hK hsupp sol hξ
  have hge := hξ.expGrowth_comp hfmono.measurable hfb e
  have hge' := hξ.expGrowth_comp hf.cont.measurable hfb' e
  have hub : ∀ q : Icc (0 : ℝ) K, ExpGrowth fun w => u q (ξ w + w q) := fun q =>
    hξ.expGrowth_comp (sol.strictMono_u q.2).monotone.measurable
      ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt q q.2 x).le⟩ q
  -- the three terms
  have hA1 : 0 < ∫ w, futW K ρ φ t e ξ w * f' (ξ w + w e) ∂μ := by
    have hnn : 0 ≤ fun w => futW K ρ φ t e ξ w * f' (ξ w + w e) :=
      fun w => (mul_pos (Real.exp_pos _) (hf' _)).le
    refine (integral_pos_iff_support_of_nonneg hnn ((hfut.mul hge').integrable hμ)).2 ?_
    have h : (Function.support fun w => futW K ρ φ t e ξ w * f' (ξ w + w e)) = univ :=
      eq_univ_of_forall fun w => (mul_pos (Real.exp_pos _) (hf' _)).ne'
    rw [h, measure_univ]
    exact one_pos
  have hA2 : 0 ≤ ∫ q in Ioc t e, ∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
      * (u e (ξ w + w e) - u q (ξ w + w q)) ∂μ ∂rhoT K ρ := by
    refine setIntegral_nonneg measurableSet_Ioc fun q hq => ?_
    have h := pivot_nonneg hK hsupp sol hμ he hq.2 (hξ.mono hq.1.le)
      (expGrowth_intW hK hsupp sol hξ (Ioc t q))
      (intW_past hq.1.le hξ measurableSet_Ioc fun r hr => hr.2) (fun w => (Real.exp_pos _).le)
      hfmono hfb
    refine h.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun w => ?_)))
    beta_reduce
    rw [futW_split hsupp sol hq.1.le hq.2]
    ring
  have hA3 : 0 ≤ ∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
      * (u e (ξ w + w e) - u t (ξ w + w t)) ∂μ := by
    have h := pivot_nonneg hK hsupp sol hμ he hte hξ (ExpGrowth.const 1) (fun _ => rfl)
      (fun _ => zero_le_one) hfmono hfb
    refine h.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun w => ?_)))
    beta_reduce
    ring
  -- Fubini for the second term
  have hHm : Measurable fun p : PathC K × Icc (0 : ℝ) K =>
      u e (ξ p.1 + p.1 e) - u p.2 (ξ p.1 + p.1 p.2) := by
    have h1 : Continuous fun p : PathC K × Icc (0 : ℝ) K => (e, ξ p.1 + p.1 e) := by fun_prop
    have h2 : Continuous fun p : PathC K × Icc (0 : ℝ) K => (p.2, ξ p.1 + p.1 p.2) := by fun_prop
    exact (cu.comp h1).measurable.sub (cu.comp h2).measurable
  have hfub := integral_mul_setIntegral (ρ' := rhoT K ρ) ((hfut.mul hge).integrable hμ)
    (H := fun w q => u e (ξ w + w e) - u q (ξ w + w q)) hHm (N := 2) (fun w q => by
      have h1 := sol.abs_u_lt e e.2 (ξ w + w e)
      have h2 := sol.abs_u_lt q q.2 (ξ w + w q)
      linarith [abs_sub (u e (ξ w + w e)) (u q (ξ w + w q))]) (Ioc t e)
  rw [← hfub] at hA2
  have hI : ∀ w : PathC K, ∫ q in Ioc t e, (u e (ξ w + w e) - u q (ξ w + w q)) ∂rhoT K ρ
      = (1 - a) * u e (ξ w + w e) - ∫ q in Ioc t e, u q (ξ w + w q) ∂rhoT K ρ := by
    intro w
    have hc : Continuous fun q : Icc (0 : ℝ) K => u q (ξ w + w q) :=
      cu.comp (continuous_id.prodMk (by fun_prop))
    rw [integral_sub (integrable_const _).integrableOn (integrable_cont hc).integrableOn,
      setIntegral_const, rhoT_real_Ioc hte, he, distFun_top hsupp, smul_eq_mul]
  have g2 : ExpGrowth fun w => (futW K ρ φ t e ξ w * f (ξ w + w e))
      * ∫ q in Ioc t e, (u e (ξ w + w e) - u q (ξ w + w q)) ∂rhoT K ρ := by
    refine (hfut.mul hge).mul (ExpGrowth.of_bounded
      (hHm.stronglyMeasurable.integral_prod_right'
        (ν := (rhoT K ρ).restrict (Ioc t e))).measurable (M := 2) fun w => ?_)
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc t e)
      (measure_lt_top _ _) (f := fun q : Icc (0 : ℝ) K => u e (ξ w + w e) - u q (ξ w + w q))
      (C := 2) fun q _ => by
        have h1 := sol.abs_u_lt e e.2 (ξ w + w e)
        have h2 := sol.abs_u_lt q q.2 (ξ w + w q)
        rw [Real.norm_eq_abs]
        linarith [abs_sub (u e (ξ w + w e)) (u q (ξ w + w q))]
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right zero_le_two measureReal_le_one)
  have g3 := (hfut.mul hge).mul ((hub e).sub (hub t))
  have i1 := (hfut.mul hge').integrable hμ
  have i2 := g2.integrable hμ
  have i3 := (g3.integrable hμ).const_mul a
  have i4 := ((hfut.mul hge).integrable hμ).const_mul (a * u t x)
  -- the sum of the three terms is the derivative
  have hsum : (∫ w, futW K ρ φ t e ξ w * (f' (ξ w + w e) + f (ξ w + w e)
        * (u e (ξ w + w e) - ∫ q in Ioc t e, u q (ξ w + w q) ∂rhoT K ρ)) ∂μ)
      = (∫ w, futW K ρ φ t e ξ w * f' (ξ w + w e) ∂μ)
        + (∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
          * ∫ q in Ioc t e, (u e (ξ w + w e) - u q (ξ w + w q)) ∂rhoT K ρ ∂μ)
        + a * (∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
          * (u e (ξ w + w e) - u t (ξ w + w t)) ∂μ)
        + a * u t x * ∫ w, futW K ρ φ t e ξ w * f (ξ w + w e) ∂μ := by
    have e1 := integral_add i1 i2
    have e2 := integral_add (i1.add i2) i3
    have e3 := integral_add ((i1.add i2).add i3) i4
    simp only [Pi.add_apply] at e1 e2 e3
    rw [← integral_const_mul, ← integral_const_mul, ← e1, ← e2, ← e3]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hyt : ξ w + w t = x := by simp only [hξd]; ring
    simp only [hI, hyt]
    ring
  have hN : trN K ρ φ μ t e f x = ∫ w, futW K ρ φ t e ξ w * f (ξ w + w e) ∂μ := rfl
  have hfin : (∫ w, futW K ρ φ t e ξ w * (f' (ξ w + w e) + f (ξ w + w e)
        * (u e (ξ w + w e) - ∫ q in Ioc t e, u q (ξ w + w q) ∂rhoT K ρ)) ∂μ)
        * Real.exp (-(a * φ t x)) + trN K ρ φ μ t e f x * (Real.exp (-(a * φ t x)) * -(a * u t x))
      = ((∫ w, futW K ρ φ t e ξ w * f' (ξ w + w e) ∂μ)
        + (∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
          * ∫ q in Ioc t e, (u e (ξ w + w e) - u q (ξ w + w q)) ∂rhoT K ρ ∂μ)
        + a * (∫ w, (futW K ρ φ t e ξ w * f (ξ w + w e))
          * (u e (ξ w + w e) - u t (ξ w + w t)) ∂μ)) * Real.exp (-(a * φ t x)) := by
    rw [hsum, hN]; ring
  refine lt_of_lt_of_eq (mul_pos ?_ (Real.exp_pos (-(a * φ t x)))) hfin.symm
  have := mul_nonneg (distFun_nonneg (ρ := ρ) t) hA3
  linarith

/-- **The Markov property of the weight:** the path after `s` is integrated out. -/
theorem markov {s e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {G : PathC K → ℝ} (hG : ExpGrowth G)
    (hGs : ∀ w, G (stop s w) = G w) {f : ℝ → ℝ} (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * G w * f (w e) ∂μ
      = ∫ w, intW K ρ φ (Iic s) (fun _ => 0) w * G w * trN K ρ φ μ s e f (w s) ∂μ := by
  have hμp := hμ.wiener.prob
  have hse : s ≤ e := by
    have h : (s : ℝ) ≤ e := by rw [he]; exact s.2.2
    exact h
  set F : PathC K → ℝ := fun w => dens (rhoT K ρ) e (fun s x => φ s x) w * G w * f (w e) with hF
  have hFg : ExpGrowth F := by
    have h := (StartAt.zero e).expGrowth_comp hfm hfb e
    simp only [zero_add] at h
    exact ((expGrowth_dens hK hsupp sol he).mul hG).mul h
  have hsm : Measurable fun p : PathC K × PathC K => splice s p.1 p.2 :=
    (continuous_splice s).measurable
  have hsp : ∀ w w', F (splice s w w') = intW K ρ φ (Iic s) (fun _ => 0) w * G w
      * (futW K ρ φ s e (fun v => w s - v s) w' * f (w s - w' s + w' e)) := by
    intro w w'
    have h1 : intW K ρ φ (Iic s) (fun _ => 0) (splice s w w') = intW K ρ φ (Iic s) (fun _ => 0)
        w := by
      rw [← intW_past le_rfl (StartAt.zero s) measurableSet_Iic (fun q hq => hq) (splice s w w'),
        stop_splice, intW_past le_rfl (StartAt.zero s) measurableSet_Iic fun q hq => hq]
    have h2 : G (splice s w w') = G w := by rw [← hGs (splice s w w'), stop_splice, hGs]
    have h3 : ∀ q, s ≤ q → splice s w w' q = w s - w' s + w' q := fun q hq => by
      rw [splice_of_ge hq]; ring
    have h4 : futW K ρ φ s e (fun _ => 0) (splice s w w') = futW K ρ φ s e (fun v => w s - v s)
        w' := by
      unfold futW
      rw [h3 e hse, zero_add]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
      simp only [h3 q hq.1.le, zero_add]
    simp only [hF]
    rw [dens_eq_mul hsupp sol (t := s) he, h1, h2, h3 e hse, h4]
    ring
  have hi : Integrable (fun p : PathC K × PathC K => F (splice s p.1 p.2)) (μ.prod μ) := by
    have h3 : Integrable F ((μ.prod μ).map fun p => splice s p.1 p.2) := by
      rw [hμ.splice_map s]; exact hFg.integrable hμ
    exact (integrable_map_measure hFg.1.aestronglyMeasurable hsm.aemeasurable).1 h3
  calc ∫ w, F w ∂μ = ∫ w, F w ∂((μ.prod μ).map fun p => splice s p.1 p.2) := by
        rw [hμ.splice_map s]
    _ = ∫ p : PathC K × PathC K, F (splice s p.1 p.2) ∂μ.prod μ :=
        integral_map hsm.aemeasurable hFg.1.aestronglyMeasurable
    _ = ∫ w, ∫ w', F (splice s w w') ∂μ ∂μ := integral_prod _ hi
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hsp, integral_const_mul]
        rfl

/-- **Lemma 6.3, strict monotonicity, on the path space.** -/
theorem path_strictMono {t s e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hts : t < s) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (hf' : ∀ x, 0 < f' x) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u t (w t) * f (w e) ∂μ
      < ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u s (w s) * f (w e) ∂μ := by
  have hμp := hμ.wiener.prob
  obtain ⟨Mf, cf, hMf, hcf, hbf⟩ := hf.bound
  have hfb : ExpBound f := ⟨Mf, cf, hMf, hcf, fun x => (hbf x).1⟩
  have hfm : Measurable f := hf.cont_self.measurable
  have hD := expGrowth_dens hK hsupp sol he
  have hub : ∀ q : Icc (0 : ℝ) K, ExpGrowth fun w : PathC K => u q (w q) := fun q => by
    have h := (StartAt.zero q).expGrowth_comp (sol.strictMono_u q.2).monotone.measurable
      ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt q q.2 x).le⟩ q
    simpa only [zero_add] using h
  have hfe : ExpGrowth fun w : PathC K => f (w e) := by
    simpa only [zero_add] using (StartAt.zero e).expGrowth_comp hfm hfb e
  set G : PathC K → ℝ := fun w => u s (w s) - u t (w t) with hG
  have hGg : ExpGrowth G := (hub s).sub (hub t)
  have hGs : ∀ w, G (stop s w) = G w := fun w => by
    simp only [hG, stop_apply, min_self, min_eq_left hts.le]
  set h := trH K ρ φ μ s e f with hh
  have hhm : StrictMono h := strictMono_trH hK hsupp sol hμ he hf hf'
  have hhb : ExpBound h := expBound_trH hK hsupp sol hμ s e hf
  have hhs : ExpGrowth fun w : PathC K => h (w s) := by
    simpa only [zero_add] using (StartAt.zero s).expGrowth_comp hhm.monotone.measurable hhb s
  -- the difference, with `f(w_K)` replaced by its conditional expectation
  have h1 : ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u s (w s) * f (w e) ∂μ
      - ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u t (w t) * f (w e) ∂μ
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (G w * h (w s)) * 1 ∂μ := by
    rw [← integral_sub (((hD.mul (hub s)).mul hfe).integrable hμ)
      (((hD.mul (hub t)).mul hfe).integrable hμ)]
    have h2 := markov hK hsupp sol hμ he hGg hGs hfm hfb
    have h3 := markov hK hsupp sol hμ he (hGg.mul hhs)
      (ExpGrowth.past_mul (G := fun w => h (w s)) hGs fun w => by simp) (f := fun _ => 1)
      measurable_const ⟨1, 0, zero_le_one, le_rfl, fun x => by simp⟩
    rw [h3]
    calc _ = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * G w * f (w e) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [hG]; ring
      _ = _ := h2
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          have h4 : Real.exp (-(distFun ρ s * φ s (w s))) * Real.exp (distFun ρ s * φ s (w s)) =
              1 := by
            rw [← Real.exp_add]; simp
          simp only [trN_one hK hsupp sol hμ he, hh, trH]
          linear_combination (-(intW K ρ φ (Iic s) (fun _ => 0) w * G w
            * trN K ρ φ μ s e f (w s))) * h4
  -- the pivot
  obtain ⟨Y, hY, hYu, C, -, hYb⟩ := sol.exists_pivot hK.le t s
  obtain ⟨g1, g2⟩ := pivot_identity hK hsupp sol hμ he hts.le (StartAt.zero t)
    (expGrowth_intW hK hsupp sol (StartAt.zero t) (Iic t))
    (intW_past le_rfl (StartAt.zero t) measurableSet_Iic fun q hq => hq)
    hhm.monotone.measurable hhb hY.monotone.measurable hYu hYb
  have h5 : ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (G w * h (w s)) * 1 ∂μ
      = ∫ w, futW K ρ φ t e (fun _ => 0) w * ((u s (0 + w s) - u t (0 + w t)) * h (0 + w s)
        * intW K ρ φ (Iic t) (fun _ => 0) w) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [dens_eq_mul hsupp sol (t := t) he]
    simp only [zero_add, hG]
    ring
  have hsign : ∀ x y, 0 ≤ (u s x - u s y) * (h x - h y) ∧
      (x ≠ y → 0 < (u s x - u s y) * (h x - h y)) := by
    intro x y
    have h6 := sol.strictMono_u s.2
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have := mul_pos_of_neg_of_neg (sub_neg.2 (h6 hxy)) (sub_neg.2 (hhm hxy))
      exact ⟨this.le, fun _ => this⟩
    · simp
    · have := mul_pos (sub_pos.2 (h6 hxy)) (sub_pos.2 (hhm hxy))
      exact ⟨this.le, fun _ => this⟩
  have hpos : 0 < ∫ w, futW K ρ φ t e (fun _ => 0) w
      * ((u s (0 + w s) - u s (Y (0 + w t))) * (h (0 + w s) - h (Y (0 + w t)))
        * intW K ρ φ (Iic t) (fun _ => 0) w) ∂μ := by
    have hnn : 0 ≤ fun w : PathC K => futW K ρ φ t e (fun _ => 0) w
        * ((u s (0 + w s) - u s (Y (0 + w t))) * (h (0 + w s) - h (Y (0 + w t)))
          * intW K ρ φ (Iic t) (fun _ => 0) w) := fun w =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hsign _ _).1 (Real.exp_pos _).le)
    refine (integral_pos_iff_support_of_nonneg hnn (g1.integrable hμ)).2 (pos_iff_ne_zero.2 ?_)
    intro h0
    obtain ⟨w, hw1, hw2⟩ := ((measure_eq_zero_iff_ae_notMem.1 h0).and
      (ae_ne_of_lt hμ hts hY.monotone.measurable)).exists
    refine hw1 (ne_of_gt (mul_pos (Real.exp_pos _) (mul_pos ((hsign _ _).2 ?_) (Real.exp_pos _))))
    simpa only [zero_add] using hw2
  rw [h5, g2] at h1
  linarith

end

/-! ### Lemma 6.3 for the real `C_θ` -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Lemma 6.3, strict monotonicity:** `t ↦ C_f(t)` is strictly increasing on `[0, K]` for every
`C¹` function `f` with `f' > 0` and exponential growth. -/
theorem strictMonoOn_scalarC (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (hf' : ∀ x, 0 < f' x) : StrictMonoOn (scalarC K ρ φ u P B f) (Icc 0 K) := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  intro t ht s hs hts
  have h1 := scalarC_eq hK.le hsupp sol hWm hW hf.cont_self ⟨t, ht⟩
  have h2 := scalarC_eq hK.le hsupp sol hWm hW hf.cont_self ⟨s, hs⟩
  rw [h1, h2]
  exact path_strictMono hK hsupp sol hμ (e := ⟨K, hK.le, le_rfl⟩) rfl
    (show (⟨t, ht⟩ : Icc (0 : ℝ) K) < ⟨s, hs⟩ from hts) hf hf'

/-- `C_θ` is strictly increasing on `[0, K]`, `f = sinh(θ ·)`, for every `θ > 0`. -/
theorem strictMonoOn_scalarC_sinh (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) (Icc 0 K) :=
  strictMonoOn_scalarC hB hK hsupp sol (TestFun.sinh θ) fun _ => mul_pos hθ (Real.cosh_pos _)

/-- `C_θ(K) > 0` for every `θ > 0`. -/
theorem scalarC_top_pos' (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {θ : ℝ} (hθ : 0 < θ) :
    0 < scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K := by
  have h := strictMonoOn_scalarC_sinh hB hK hsupp sol hθ ⟨le_rfl, hK.le⟩ ⟨hK.le, le_rfl⟩ hK
  rwa [scalarC_zero hB hK.le sol] at h

/-- **Lemma 6.3** for the real normalised family `C_θ(t) / C_θ(K)`, `f = sinh(θ ·)`, with no
hypothesis left besides the Brownian motion and the Parisi solution. -/
theorem scalarFamily_scalarC (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) :
    ScalarFamily K fun θ t => scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t
      / scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K :=
  scalarFamily_of_mono hB hK hsupp sol
    (fun _ hθ => (strictMonoOn_scalarC_sinh hB hK hsupp sol hθ).monotoneOn)
    fun _ hθ _ ht => strictMonoOn_scalarC_sinh hB hK hsupp sol hθ ⟨ht.1, ht.2.le⟩ ⟨hK.le, le_rfl⟩
        ht.2

/-- `TheoremAOn` does not see a factor that depends on `θ` only. -/
theorem TheoremAOn.div {C : ℝ → ℝ → ℝ} {b : ℝ} (hA : TheoremAOn C b K) {Z : ℝ → ℝ}
    (hZ : ∀ θ : ℝ, 0 < θ → Z θ ≠ 0) : TheoremAOn (fun θ t => C θ t / Z θ) b K := by
  intro κ ν hκ hν hκs hνs h
  refine hA κ ν hκ hν hκs hνs fun θ hθ => ?_
  have h1 := h θ hθ
  simp only [integral_div] at h1
  exact (div_left_inj' (hZ θ hθ)).1 h1

/-- **Proposition C.2 for the normalised family** `C_θ(t) / C_θ(K)`, the family that Step 7 uses. -/
theorem theoremAOn_normalized (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {b : ℝ} (hb : b ∈ Ioc 0 K) :
    TheoremAOn (fun θ t => scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t
      / scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K) b K :=
  (theoremAOn_scalarC hB hK hsupp sol hb).div fun _ hθ => (scalarC_top_pos' hB hK hsupp sol hθ).ne'

end Main

end KacSpinGlass.General
