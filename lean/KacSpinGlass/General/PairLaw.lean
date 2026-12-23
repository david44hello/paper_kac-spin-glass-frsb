-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B616

/-!
# The scalar pair law `p_r` of Theorem C.1, and (6.16)

`pairLaw … r e` is the joint law of `(X¹_K, X²_K)` for two paths of the diffusion that agree up to
the time `r` and are conditionally independent afterwards. It is written with the path density `D`:
relative to two Brownian paths that agree up to `r` and are independent afterwards, the density is
`D_r · (D/D_r)(path 1) · (D/D_r)(path 2)`.
* `integral_pairLaw`: `∫ g(x₁) f(x₂) dp_r = E_Q[ĝ(w_r) f̂(w_r)]` with the conditional expectations
  `ĝ`, `f̂` given `w_r`. This is the conditional independence.
* `pairLaw_tanh`: `∫ tanh(x₁) f(x₂) dp_r = C_f(r)`;
* `pairLaw_field`: `∫ x₁ f(x₂) dp_r - r ∫ f'(x₂) dp_r = (𝒦 C_f)(r)`, that is (6.16).
`signedPairLaw` is the extension to `r < 0` by the reflection of `x₂`; there `f` is odd, and the two
expectations are `H_f(r) = oddExt C_f r` and `K_f(r) = sgn(r) (𝒦 C_f)(|r|)`, as (6.17) needs them.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-- The density of the pair of paths relative to two Brownian paths that agree up to `r`. -/
noncomputable def pairD (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (r e : Icc (0 : ℝ) K)
    (p : PathC K × PathC K) : ℝ :=
  intW K ρ φ (Iic r) (fun _ => 0) p.1 * Real.exp (-(distFun ρ r * φ r (p.1 r)))
    * futW K ρ φ r e (fun _ => 0) p.1 * futW K ρ φ r e (fun _ => 0) (splice r p.1 p.2)

/-- **The scalar pair law `p_r`**, `0 ≤ r ≤ K`; `e` is the time `K`. -/
noncomputable def pairLaw (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (r e : Icc (0 : ℝ) K) : Measure (ℝ × ℝ) :=
  ((μ.prod μ).withDensity fun p => ENNReal.ofReal (pairD K ρ φ r e p)).map
    fun p => (p.1 e, splice r p.1 p.2 e)

theorem norm_splice_le (r : Icc (0 : ℝ) K) (w w' : PathC K) :
    ‖splice r w w'‖ ≤ ‖w‖ + 2 * ‖w'‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
  have h1 := w.norm_coe_le_norm (min q r)
  have h2 := abs_sub_le_norm w' q (min q r)
  rw [← Real.norm_eq_abs] at h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- A functional of the first path times a functional of the spliced path is integrable. -/
theorem integrable_mul_splice (hμ : PathLaw K μ) (r : Icc (0 : ℝ) K) {F₁ F₂ : PathC K → ℝ}
    (h₁ : ExpGrowth F₁) (h₂ : ExpGrowth F₂) :
    Integrable (fun p : PathC K × PathC K => F₁ p.1 * F₂ (splice r p.1 p.2)) (μ.prod μ) := by
  have := hμ.wiener.prob
  obtain ⟨m₁, M₁, c₁, hM₁, hc₁, b₁⟩ := h₁
  obtain ⟨m₂, M₂, c₂, hM₂, hc₂, b₂⟩ := h₂
  have hi := ((hμ.exp_norm (c₁ + c₂)).mul_prod (hμ.exp_norm (2 * c₂))).const_mul (M₁ * M₂)
  refine hi.mono' ((m₁.comp measurable_fst).mul
    (m₂.comp (continuous_splice r).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h3 : Real.exp (c₂ * ‖splice r p.1 p.2‖) ≤ Real.exp (c₂ * ‖p.1‖) * Real.exp
      (2 * c₂ * ‖p.2‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (norm_splice_le r p.1 p.2) hc₂]
  calc |F₁ p.1| * |F₂ (splice r p.1 p.2)|
      ≤ (M₁ * Real.exp (c₁ * ‖p.1‖)) * (M₂ * (Real.exp (c₂ * ‖p.1‖) * Real.exp (2 * c₂ * ‖p.2‖))) :=
        mul_le_mul (b₁ _) ((b₂ _).trans (mul_le_mul_of_nonneg_left h3 hM₂)) (abs_nonneg _)
          (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- The weight of the spliced path after `r`, integrated over the second path. -/
theorem integral_splice_futW {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (w : PathC K) (f : ℝ → ℝ) :
    ∫ w', futW K ρ φ r e (fun _ => 0) (splice r w w') * f (splice r w w' e) ∂μ
      = trN K ρ φ μ r e f (w r) := by
  have hre : r ≤ e := by
    have h : (r : ℝ) ≤ e := by rw [he]; exact r.2.2
    exact h
  rw [trN]
  refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
  have h3 : ∀ q, r ≤ q → splice r w w' q = w r - w' r + w' q := fun q hq => by
    rw [splice_of_ge hq]; ring
  have h4 : futW K ρ φ r e (fun _ => 0) (splice r w w') = futW K ρ φ r e (fun v => w r - v r) w' :=
      by
    unfold futW
    rw [h3 e hre, zero_add]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    simp only [h3 q hq.1.le, zero_add]
  beta_reduce
  rw [h4, h3 e hre]

/-- `C_f(r)` on the path space. -/
noncomputable def pathC (K : ℝ) (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (e : Icc (0 : ℝ) K) (f : ℝ → ℝ) (r : Icc (0 : ℝ) K) : ℝ :=
  ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u r (w r) * f (w e) ∂μ

section

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol hμ

/-- **Conditional independence given `w_r`.** -/
theorem integral_pairLaw {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {g f : ℝ → ℝ}
    (hgm : Measurable g) (hgb : ExpBound g) (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ x, g x.1 * f x.2 ∂pairLaw K ρ φ μ r e
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w
          * (trH K ρ φ μ r e f (w r) * trH K ρ φ μ r e g (w r)) ∂μ := by
  have hμp := hμ.wiener.prob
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
  set F₁ : PathC K → ℝ := fun w => intW K ρ φ (Iic r) (fun _ => 0) w
    * Real.exp (-(distFun ρ r * φ r (w r))) * futW K ρ φ r e (fun _ => 0) w * g (w e) with hF₁
  set F₂ : PathC K → ℝ := fun w => futW K ρ φ r e (fun _ => 0) w * f (w e) with hF₂
  have h₁ : ExpGrowth F₁ := ((hint.mul hφr).mul hfut).mul hge
  have h₂ : ExpGrowth F₂ := hfut.mul hfe
  have hM := markov_trH hK hsupp sol hμ (r := r) he (G := fun w => trH K ρ φ μ r e f (w r))
    (expGrowth_trH hK hsupp sol hμ r e hfm hfb) (fun w => by simp) hgm hgb
  rw [pairLaw, integral_map hpos.aemeasurable hGm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc _ = ∫ p : PathC K × PathC K, F₁ p.1 * F₂ (splice r p.1 p.2) ∂μ.prod μ := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        beta_reduce
        rw [ENNReal.toReal_ofReal (hD0 p), smul_eq_mul]
        simp only [hF₁, hF₂, pairD]
        ring
    _ = ∫ w, F₁ w * trN K ρ φ μ r e f (w r) ∂μ := by
        rw [integral_prod _ (integrable_mul_splice hμ r h₁ h₂)]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [integral_const_mul]
        rw [← integral_splice_futW (ρ := ρ) (φ := φ) (μ := μ) he w f]
    _ = _ := by
        rw [← hM]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hF₁, trH, dens_eq_mul hsupp sol (t := r) he]
        ring

theorem trH_one {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    trH K ρ φ μ r e (fun _ => 1) x = 1 := by
  rw [trH, trN_one hK hsupp sol hμ he, ← Real.exp_add]
  simp

/-- The second marginal of `p_r` is the law of `X_K`. -/
theorem pairLaw_snd {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {f : ℝ → ℝ}
    (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ x, f x.2 ∂pairLaw K ρ φ μ r e
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * f (w e) ∂μ := by
  have h1 := integral_pairLaw hK hsupp sol hμ (r := r) he (g := fun _ => 1) measurable_const
    ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp⟩ hfm hfb
  have h2 := markov_trH hK hsupp sol hμ (r := r) he (ExpGrowth.const 1) (fun _ => rfl) hfm hfb
  simp only [one_mul, mul_one, trH_one hK hsupp sol hμ he] at h1 h2
  rw [h1, h2]

/-- The first marginal of `p_r` is the law of `X_K`. -/
theorem pairLaw_fst {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {f : ℝ → ℝ}
    (hfm : Measurable f) (hfb : ExpBound f) :
    ∫ x, f x.1 ∂pairLaw K ρ φ μ r e
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * f (w e) ∂μ := by
  have h1 := integral_pairLaw hK hsupp sol hμ (r := r) he hfm hfb (f := fun _ => 1) measurable_const
    ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp⟩
  have h2 := markov_trH hK hsupp sol hμ (r := r) he (ExpGrowth.const 1) (fun _ => rfl) hfm hfb
  simp only [one_mul, mul_one, trH_one hK hsupp sol hμ he] at h1 h2
  rw [h1, h2]

/-- `E[D] = 1`, the last assertion of (6.9). -/
theorem integral_dens {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w ∂μ = 1 := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hμp := hμ.wiener.prob
  set z : Icc (0 : ℝ) K := ⟨0, le_rfl, hK.le⟩ with hz
  have hle : ∀ q : Icc (0 : ℝ) K, q ≤ e := fun q => by
    have h : (q : ℝ) ≤ e := by rw [he]; exact q.2.2
    exact h
  have hmass : (rhoT K ρ).real (Iic z) = distFun ρ z := by
    have h1 := rhoT_real_Ioc (ρ := ρ) (hle z)
    have h2 : Ioc z e = (Iic z)ᶜ := by
      ext q
      simp only [mem_Ioc, mem_compl_iff, mem_Iic, not_le]
      exact ⟨fun h => h.1, fun h => ⟨h, hle q⟩⟩
    rw [h2, probReal_compl_eq_one_sub measurableSet_Iic, he, distFun_top hsupp] at h1
    linarith
  have h := dens_tower hK hsupp sol hμ (t := z) he (ExpGrowth.const 1) fun _ => rfl
  simp only [mul_one] at h
  rw [h]
  have h1 : ∀ w, densAt K ρ φ z w = 1 := by
    intro w
    have h2 : ∫ q in Iic z, φ q (w q) ∂rhoT K ρ = ∫ _ in Iic z, φ z (w z) ∂rhoT K ρ := by
      refine setIntegral_congr_fun measurableSet_Iic fun q hq => ?_
      have h3 : q = z := le_antisymm hq q.2.1
      simp only [h3]
    rw [densAt, h2, setIntegral_const, hmass, smul_eq_mul, sub_self, Real.exp_zero]
  simp [h1]

theorem isProbabilityMeasure_pairLaw {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) :
    IsProbabilityMeasure (pairLaw K ρ φ μ r e) := by
  have h1 := pairLaw_snd hK hsupp sol hμ (r := r) he (f := fun _ => 1) measurable_const
    ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp⟩
  simp only [mul_one, integral_dens hK hsupp sol hμ he, integral_const, smul_eq_mul] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩

/-- **`∫ tanh(x₁) f(x₂) dp_r = C_f(r)`.** -/
theorem pairLaw_tanh {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfb : ExpBound f) :
    ∫ x, Real.tanh x.1 * f x.2 ∂pairLaw K ρ φ μ r e = pathC K ρ φ u μ e f r := by
  have hue : (fun x => Real.tanh x) = u e := by
    funext x; rw [he, sol.u_terminal hK.le]
  have hub : ∀ q : Icc (0 : ℝ) K, ExpBound (u q) := fun q =>
    ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt q q.2 x).le⟩
  have hum : ∀ q : Icc (0 : ℝ) K, Measurable (u q) := fun q =>
    (sol.strictMono_u q.2).monotone.measurable
  have hur : ExpGrowth fun w : PathC K => u r (w r) := by
    simpa only [zero_add] using (StartAt.zero r).expGrowth_comp (hum r) (hub r) r
  have h1 := integral_pairLaw hK hsupp sol hμ (r := r) he (hum e) (hub e) hfm hfb
  have h2 := markov_trH hK hsupp sol hμ (r := r) he hur (fun w => by simp) hfm hfb
  rw [pathC, h2]
  simp only [← hue] at h1
  rw [h1, hue]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [trH_u hK hsupp sol hμ he]
  ring

/-- **(6.16):**
`∫ x₁ f(x₂) dp_r - r ∫ f'(x₂) dp_r = A(r) C_f(r) + r C_f(K) - ∫ min(r, t) C_f(t) ρ(dt)`. -/
theorem pairLaw_field {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {f f' : ℝ → ℝ} (hf : TestFun f f') :
    ∫ x, x.1 * f x.2 ∂pairLaw K ρ φ μ r e - r * ∫ x, f' x.2 ∂pairLaw K ρ φ μ r e
      = tailInt ρ K r * pathC K ρ φ u μ e f r + r * pathC K ρ φ u μ e f e
        - ∫ t : Icc (0 : ℝ) K, min (r : ℝ) t * pathC K ρ φ u μ e f t ∂rhoT K ρ := by
  obtain ⟨M, c, hM, hc, hb⟩ := hf.bound
  have hfb : ExpBound f := ⟨M, c, hM, hc, fun x => (hb x).1⟩
  have hfb' : ExpBound f' := ⟨M, c, hM, hc, fun x => (hb x).2⟩
  have hfm := hf.cont_self.measurable
  have hidb : ExpBound fun x : ℝ => x := ⟨1, 1, zero_le_one, zero_le_one, fun x => by
    rw [one_mul, one_mul]; linarith [Real.add_one_le_exp |x|]⟩
  have h1 := integral_pairLaw hK hsupp sol hμ (r := r) he (g := fun x => x) measurable_id hidb hfm
      hfb
  have h2 := pairLaw_snd hK hsupp sol hμ (r := r) he hf.cont.measurable hfb'
  have h3 := ibp_path hK hsupp sol hμ hf he r
  have hur : ExpGrowth fun w : PathC K => u r (w r) := by
    simpa only [zero_add] using (StartAt.zero r).expGrowth_comp
      (sol.strictMono_u r.2).monotone.measurable
      ⟨1, 0, zero_le_one, le_rfl, fun x => by simpa using (sol.abs_u_lt r r.2 x).le⟩ r
  have hwr : ExpGrowth fun w : PathC K => w r := by
    simpa only [zero_add] using (StartAt.zero r).expGrowth_comp (f := fun x => x) measurable_id
        hidb r
  have hG : ExpGrowth fun w : PathC K => w r + tailInt ρ K r * u r (w r) :=
    hwr.add ((ExpGrowth.const (tailInt ρ K r)).mul hur)
  have h4 := markov_trH hK hsupp sol hμ (r := r) he hG (fun w => by simp) hfm hfb
  have hD := expGrowth_dens hK hsupp sol he
  have hfe : ExpGrowth fun w : PathC K => f (w e) := by
    simpa only [zero_add] using (StartAt.zero e).expGrowth_comp hfm hfb e
  have h5 : ∫ x, x.1 * f x.2 ∂pairLaw K ρ φ μ r e
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * (w r * f (w e)) ∂μ
        + tailInt ρ K r * pathC K ρ φ u μ e f r := by
    rw [h1, pathC, ← integral_const_mul, ← integral_add ((hD.mul (hwr.mul hfe)).integrable hμ)
      ((((hD.mul hur).mul hfe).integrable hμ).const_mul _)]
    calc _ = _ := integral_congr_ae (Eventually.of_forall fun w => by
          simp only [trH_id hK hsupp sol hμ he]; exact congrArg _ (mul_comm _ _))
      _ = _ := h4.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun w => by beta_reduce; ring)
  rw [h5, h2, h3]
  simp only [pathC]
  ring

end

/-! ### The signed pair law, with the real `C_f` -/

/-- **The pair law `p_x` for `-K ≤ x ≤ K`:** for `x < 0` the image of `p_{|x|}` under
`(x₁, x₂) ↦ (x₁, -x₂)`. -/
noncomputable def signedPairLaw (hK : 0 ≤ K) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (μ : Measure (PathC K))
    (x : ℝ) : Measure (ℝ × ℝ) :=
  if 0 ≤ x then pairLaw K ρ φ μ (projIcc 0 K hK |x|) ⟨K, hK, le_rfl⟩
  else (pairLaw K ρ φ μ (projIcc 0 K hK |x|) ⟨K, hK, le_rfl⟩).map fun p => (p.1, -p.2)

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem pathC_eq_scalarC (hK : 0 ≤ K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {f : ℝ → ℝ} (hf : Continuous f)
    (r : Icc (0 : ℝ) K) :
    pathC K ρ φ u (P.map W) ⟨K, hK, le_rfl⟩ f r = scalarC K ρ φ u P B f r :=
  (scalarC_eq hK hsupp sol hWm hW hf r).symm

/-- A signed pair law is a probability measure. -/
theorem isProbabilityMeasure_signedPairLaw (hB : IsBrownianReal B P) (hK : 0 < K)
    [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃)
    {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (x : ℝ) :
    IsProbabilityMeasure (signedPairLaw hK.le ρ φ (P.map W) x) := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  have h := isProbabilityMeasure_pairLaw hK hsupp sol hμ (r := projIcc 0 K hK.le |x|)
    (e := ⟨K, hK.le, le_rfl⟩) rfl
  unfold signedPairLaw
  split_ifs
  · exact h
  · exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 h

/-- **`∫ tanh(x₁) f(x₂) dp_x = H_f(x)`** for odd `f` and `|x| ≤ K`, `H_f(x) = sgn(x) C_f(|x|)`. -/
theorem signedPairLaw_tanh (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K}
    (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (hodd : ∀ y, f (-y) = -f y) {x : ℝ} (hx : |x| ≤ K) :
    ∫ p, Real.tanh p.1 * f p.2 ∂signedPairLaw hK.le ρ φ (P.map W) x
      = oddExt (scalarC K ρ φ u P B f) x := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  obtain ⟨M, c, hM, hc, hb⟩ := hf.bound
  have hI : |x| ∈ Icc 0 K := ⟨abs_nonneg _, hx⟩
  have h := pairLaw_tanh hK hsupp sol hμ (r := ⟨|x|, hI⟩) (e := ⟨K, hK.le, le_rfl⟩) rfl
    hf.cont_self.measurable ⟨M, c, hM, hc, fun y => (hb y).1⟩
  rw [pathC_eq_scalarC hK.le hsupp sol hWm hW hf.cont_self] at h
  have hth : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun y => by
      have h1 := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
      have h2 : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
        funext y; exact Real.tanh_eq_sinh_div_cosh y
      rw [h2]
      exact h1.continuousAt
  have hfc := hf.cont_self
  rw [signedPairLaw, projIcc_of_mem hK.le hI, oddExt]
  split_ifs with h0
  · rw [h]
    rcases h0.eq_or_lt with rfl | h1
    · simp [scalarC_zero hB hK.le sol]
    · rw [sign_pos h1]; simp
  · rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [hodd, mul_neg, integral_neg, h]
    rw [sign_neg (not_le.1 h0)]
    simp

/-- **(6.16) with sign:** `∫ x₁ f(x₂) dp_x - x ∫ f'(x₂) dp_x = K_f(x)` for odd `f` and `|x| ≤ K`,
`K_f(x) = sgn(x) (𝒦 C_f)(|x|)`. This is the last term of (6.17), `scalarK` of `OverlapIdentity`. -/
theorem signedPairLaw_field (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K}
    (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {f f' : ℝ → ℝ}
    (hf : TestFun f f') (hodd : ∀ y, f (-y) = -f y) {x : ℝ} (hx : |x| ≤ K) :
    ∫ p, p.1 * f p.2 ∂signedPairLaw hK.le ρ φ (P.map W) x
        - x * ∫ p, f' p.2 ∂signedPairLaw hK.le ρ φ (P.map W) x
      = (SignType.sign x : ℝ) * scalarK K (tailInt ρ K) ρ (scalarC K ρ φ u P B f) |x| := by
  have hμ := pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  have hI : |x| ∈ Icc 0 K := ⟨abs_nonneg _, hx⟩
  have hfc := hf.cont_self
  have hfc' := hf.cont
  have h := pairLaw_field hK hsupp sol hμ (r := ⟨|x|, hI⟩) (e := ⟨K, hK.le, le_rfl⟩) rfl hf
  have hS : tailInt ρ K |x| * pathC K ρ φ u (P.map W) ⟨K, hK.le, le_rfl⟩ f ⟨|x|, hI⟩
      + |x| * pathC K ρ φ u (P.map W) ⟨K, hK.le, le_rfl⟩ f ⟨K, hK.le, le_rfl⟩
      - ∫ t : Icc (0 : ℝ) K, min |x| (t : ℝ) * pathC K ρ φ u (P.map W) ⟨K, hK.le, le_rfl⟩ f t
          ∂rhoT K ρ
      = scalarK K (tailInt ρ K) ρ (scalarC K ρ φ u P B f) |x| := by
    simp only [pathC_eq_scalarC hK.le hsupp sol hWm hW hfc]
    rw [scalarK, integral_eq_subtype hsupp]
  rw [hS] at h
  have heven : ∀ y, f' (-y) = f' y := by
    intro y
    have h1 : HasDerivAt (fun z => f (-z)) (f' (-y) * -1) y := (hf.deriv (-y)).comp y
        (hasDerivAt_neg y)
    have h2 : (fun z => f (-z)) = fun z => -f z := funext hodd
    rw [h2] at h1
    have h3 := h1.unique (hf.deriv y).neg
    linarith
  rw [signedPairLaw, projIcc_of_mem hK.le hI]
  split_ifs with h0
  · rcases h0.eq_or_lt with rfl | h1
    · have h2 : scalarK K (tailInt ρ K) ρ (scalarC K ρ φ u P B f) |0| = 0 := by
        have h3 : ∫ t, min 0 t * scalarC K ρ φ u P B f t ∂ρ = 0 :=
          integral_eq_zero_of_ae (hsupp.mono fun t ht => by simp [min_eq_left ht.1])
        rw [abs_zero, scalarK, scalarC_zero hB hK.le sol, h3]
        ring
      rw [h2] at h
      simpa using h
    · rw [sign_pos h1, SignType.coe_one, one_mul, ← h]
      simp only [abs_of_pos h1]
  · have h1 := not_le.1 h0
    rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [hodd, heven, mul_neg, integral_neg]
    rw [sign_neg h1, ← h]
    simp only [abs_of_neg h1, SignType.coe_neg_one]
    ring

end Main

end KacSpinGlass.General
