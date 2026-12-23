-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.A1

/-!
# Theorem C.1, Step 2: the one-step estimate for `exp (α φ)` and `exp (α φ) u`

`heat_formula` is
`E H(r', x + √(r'-r) g) - H(r, x) = ∫_r^{r'} E (H_t + H_xx/2)(v, x + √(v-r) g) dv`, proved as
`step1Formula`, without Ito. With `α = a(r)`:
* `H = exp (α φ)`:   `H_t + H_xx/2 = α (α - a) u² H / 2`;
* `H = exp (α φ) u`: `H_t + H_xx/2 = (α - a) (u V + α u³ / 2) exp (α φ)`. Both are at most
  `(a(r') - a(r)) · 2 exp (α φ)` on `[r, r']`. This factor `a(r') - a(r)` is what makes the errors
  of all steps add up to something small.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-- The chain rule along a curve, from the time derivative and a continuous space derivative. -/
theorem hasDerivAt_curve {f fx : ℝ → ℝ → ℝ} {s ft : ℝ} (hs : s ∈ Ioo 0 K) {z : ℝ → ℝ} {z' : ℝ}
    (hz : HasDerivAt z z' s) (h1 : HasDerivAt (fun r => f r (z s)) ft s)
    (hx : ∀ t ∈ Icc 0 K, ∀ x, HasDerivAt (f t) (fx t x) x)
    (hc : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) (Icc 0 K ×ˢ univ)) :
    HasDerivAt (fun r => f r (z r)) (ft + fx s (z s) * z') s := by
  have hnhds : Icc 0 K ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, z s) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
  have hVc : ContinuousAt (fun p : ℝ × ℝ => fx p.1 p.2) (s, z s) := hc.continuousAt hnhds
  have h2 : (fun r => f r (z r) - f r (z s) - fx s (z s) * (z r - z s)) =o[𝓝 s]
      fun r => z r - z s := by
    rw [isLittleO_iff]
    intro c hc
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 s ×ˢ 𝓝 (z s), |fx p.1 p.2 - fx s (z s)| < c := by
      rw [← nhds_prod_eq]
      have h := Metric.tendsto_nhds.1 hVc.tendsto c hc
      simpa only [Real.dist_eq] using h
    obtain ⟨U1, hU1, U2, hU2, hU⟩ := Filter.eventually_prod_iff.1 h3
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU2
    filter_upwards [hU1, Icc_mem_nhds hs.1 hs.2,
      hz.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ)] with r hr hrI hrz
    have h4 := (convex_ball (z s) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := c)
      (f := fun y => f r y - fx s (z s) * y) (f' := fun y => fx r y - fx s (z s))
      (fun y _ => by
        have h5 := (hx r hrI y).sub ((hasDerivAt_id y).const_mul (fx s (z s)))
        rw [mul_one] at h5
        exact h5.hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact (hU hr (hball hy)).le)
      (Metric.mem_ball_self hδ) hrz
    refine le_trans (le_of_eq ?_) h4
    congr 1; ring
  have h3 : HasDerivAt (fun r => f r (z r) - f r (z s)) (fx s (z s) * z') s := by
    rw [hasDerivAt_iff_isLittleO]
    have h4 := (h2.trans_isBigO hz.isBigO_sub).add
      ((hasDerivAt_iff_isLittleO.1 hz).const_mul_left (fx s (z s)))
    refine h4.congr_left fun r => ?_
    simp only [smul_eq_mul]
    ring
  have h5 := h1.add h3
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp

theorem integrable_exp_abs_gaussian (c : ℝ) :
    Integrable (fun g : ℝ => Real.exp (c * |g|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Pi.add_apply]
  rcases abs_cases g with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-c * g)]
  · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * g)]

theorem integrable_abs_mul_exp_abs_gaussian (c : ℝ) :
    Integrable (fun g : ℝ => |g| * Real.exp (c * |g|)) (gaussianReal 0 1) := by
  refine (integrable_exp_abs_gaussian (1 + c)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp, add_mul, one_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |g|]) (Real.exp_pos _).le

/-- **The heat formula for one Gaussian variable.** -/
theorem heat_formula {r r' : ℝ} (hr : r < r') {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (cH : Continuous fun p : ℝ × ℝ => H p.1 p.2) (cHx : Continuous fun p : ℝ × ℝ => Hx p.1 p.2)
    (cHxx : Continuous fun p : ℝ × ℝ => Hxx p.1 p.2)
    (mHt : Measurable fun p : ℝ × ℝ => Ht p.1 p.2) {S : Set ℝ} (hS : S.Countable)
    (halong : ∀ v ∈ Ioo r r', v ∉ S → ∀ (y : ℝ → ℝ) (y' : ℝ), HasDerivAt y y' v →
      HasDerivAt (fun s => H s (y s)) (Ht v (y v) + Hx v (y v) * y') v)
    (hxx : ∀ v x, HasDerivAt (Hx v) (Hxx v x) x) {M : ℝ}
    (bHx : ∀ v x, |Hx v x| ≤ M * Real.exp |x|) (bHxx : ∀ v x, |Hxx v x| ≤ M * Real.exp |x|)
    (bHt : ∀ v x, |Ht v x| ≤ M * Real.exp |x|) (bH : ∀ v x, |H v x| ≤ M * Real.exp |x|) (x : ℝ) :
    ∫ g, H r' (x + √(r' - r) * g) ∂gaussianReal 0 1 - H r x
      = ∫ v in r..r', ∫ g, (Ht v (x + √(v - r) * g) + Hxx v (x + √(v - r) * g) / 2)
          ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1 with hγ
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (bH 0 0)
    simpa using this
  set Y : ℝ → ℝ → ℝ := fun v g => x + √(v - r) * g with hY
  have hYc : Continuous fun p : ℝ × ℝ => Y p.1 p.2 := by fun_prop
  set D : ℝ → ℝ → ℝ := fun v g => Ht v (Y v g) + Hx v (Y v g) * (g * (1 / (2 * √(v - r)))) with hD
  have hcH : Continuous fun p : ℝ × ℝ => H p.1 (Y p.1 p.2) := cH.comp (continuous_fst.prodMk hYc)
  have hcHx : Continuous fun p : ℝ × ℝ => Hx p.1 (Y p.1 p.2) :=
    cHx.comp (continuous_fst.prodMk hYc)
  have hcHxx : Continuous fun p : ℝ × ℝ => Hxx p.1 (Y p.1 p.2) :=
    cHxx.comp (continuous_fst.prodMk hYc)
  have hmHt : Measurable fun p : ℝ × ℝ => Ht p.1 (Y p.1 p.2) :=
    mHt.comp (measurable_fst.prodMk hYc.measurable)
  have hDm : Measurable fun p : ℝ × ℝ => D p.1 p.2 := by
    have h1 := hcHx.measurable
    simp only [hD]
    fun_prop
  -- domination
  set d := √(r' - r) with hd
  have hYb : ∀ v ≤ r', ∀ g, Real.exp |Y v g| ≤ Real.exp |x| * Real.exp (d * |g|) := by
    intro v hv g
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((abs_add_le _ _).trans (add_le_add_right ?_ _))
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg _)
  set N := M * Real.exp |x| with hN
  have hN0 : 0 ≤ N := by positivity
  have hbd : ∀ {F : ℝ → ℝ → ℝ}, (∀ v x, |F v x| ≤ M * Real.exp |x|) → ∀ v ≤ r', ∀ g,
      |F v (Y v g)| ≤ N * Real.exp (d * |g|) := by
    intro F hF v hv g
    refine (hF _ _).trans ?_
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hYb v hv g) hM
  have hDb : ∀ v ≤ r', ∀ g, |D v g| ≤ N * Real.exp (d * |g|)
      + 1 / (2 * √(v - r)) * (N * (|g| * Real.exp (d * |g|))) := by
    intro v hv g
    refine (abs_add_le _ _).trans (add_le_add (hbd bHt v hv g) ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * √(v - r)))]
    calc |Hx v (Y v g)| * (|g| * (1 / (2 * √(v - r))))
        ≤ (N * Real.exp (d * |g|)) * (|g| * (1 / (2 * √(v - r)))) :=
          mul_le_mul_of_nonneg_right (hbd bHx v hv g) (by positivity)
      _ = _ := by ring
  have hsq : IntervalIntegrable (fun s => 1 / (2 * √(s - r))) volume r r' := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s => √(s - r))
      (by fun_prop) (fun s hs => ?_) fun s _ => by positivity
    rw [min_eq_left hr.le, max_eq_right hr.le] at hs
    have h := ((hasDerivAt_id s).sub_const r).sqrt (sub_pos.2 hs.1).ne'
    simpa using h
  have hsqOn : Integrable (fun s => 1 / (2 * √(s - r))) (volume.restrict (Ioc r r')) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 hsq
  have i1 : Integrable (fun g => N * Real.exp (d * |g|)) γ :=
    (integrable_exp_abs_gaussian d).const_mul N
  have i2 : Integrable (fun g => N * (|g| * Real.exp (d * |g|))) γ :=
    (integrable_abs_mul_exp_abs_gaussian d).const_mul N
  have hprod : Integrable (fun p : ℝ × ℝ => D p.1 p.2) ((volume.restrict (Ioc r r')).prod γ) := by
    have h1 := ((integrable_const (μ := volume.restrict (Ioc r r')) (1 : ℝ)).mul_prod i1).add
      (hsqOn.mul_prod i2)
    refine h1.mono' hDm.aestronglyMeasurable ?_
    have h2 : ∀ᵐ v ∂volume.restrict (Ioc r r'), v ≤ r' :=
      (ae_restrict_mem measurableSet_Ioc).mono fun v hv => hv.2
    have h3 := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc r r')) (ν := γ) |>.ae
        h2
    filter_upwards [h3] with p hp
    simpa using hDb p.1 hp p.2
  -- the fundamental theorem of calculus for a fixed `g`
  have hFTC : ∀ g, ∫ s in r..r', D s g = H r' (Y r' g) - H r (Y r g) := by
    intro g
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun s => H s (Y s g)) (fun s => D s g)
      hr.le hS ?_ ?_ ?_
    · exact (hcH.comp (continuous_id.prodMk continuous_const)).continuousOn
    · rintro s ⟨hs, hsS⟩
      have h2 : HasDerivAt (fun q => √(q - r)) (1 / (2 * √(s - r))) s := by
        simpa using ((hasDerivAt_id s).sub_const r).sqrt (sub_pos.2 hs.1).ne'
      have h3 : HasDerivAt (fun q => Y q g) (g * (1 / (2 * √(s - r)))) s := by
        have h := (h2.mul_const g).const_add x
        rwa [mul_comm _ g] at h
      exact halong s hs hsS (fun q => Y q g) _ h3
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      refine ((integrable_const (N * Real.exp (d * |g|))).add
        (hsqOn.mul_const (N * (|g| * Real.exp (d * |g|))))).mono'
        (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hDb s hs.2 g
  -- the Gaussian integral of `D` at a fixed time
  have hcs : ∀ s : ℝ, Continuous fun g : ℝ => (s, g) := fun s => by fun_prop
  have hinner : ∀ s ∈ Ioc r r', ∫ g, D s g ∂γ
      = ∫ g, (Ht s (Y s g) + Hxx s (Y s g) / 2) ∂γ := by
    intro s hs
    have hpos : 0 < √(s - r) := Real.sqrt_pos.2 (sub_pos.2 hs.1)
    have j1 : Integrable (fun g => Hx s (Y s g)) γ :=
      i1.mono' (hcHx.comp (hcs s)).aestronglyMeasurable
        (Eventually.of_forall fun g => hbd bHx s hs.2 g)
    have j2 : Integrable (fun g => Hxx s (Y s g)) γ :=
      i1.mono' (hcHxx.comp (hcs s)).aestronglyMeasurable
        (Eventually.of_forall fun g => hbd bHxx s hs.2 g)
    have j3 : Integrable (fun g => Ht s (Y s g)) γ :=
      i1.mono' (hmHt.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun g => hbd bHt s hs.2 g)
    have j4 : Integrable (fun g => g * Hx s (Y s g)) γ := by
      refine i2.mono' (continuous_id.mul (hcHx.comp (hcs s))).aestronglyMeasurable
        (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |g| * |Hx s (Y s g)| ≤ |g| * (N * Real.exp (d * |g|)) :=
            mul_le_mul_of_nonneg_left (hbd bHx s hs.2 g) (abs_nonneg _)
        _ = _ := by ring
    have hIBP : ∫ g, g * Hx s (Y s g) ∂γ = √(s - r) * ∫ g, Hxx s (Y s g) ∂γ := by
      rw [← integral_const_mul]
      refine GaussianParts.one (f := fun g => Hx s (Y s g))
        (f' := fun g => √(s - r) * Hxx s (Y s g)) (fun g => ?_) j1 (j2.const_mul _) j4
      have h1 : HasDerivAt (fun g => Y s g) (√(s - r)) g := by
        have h := ((hasDerivAt_id g).const_mul √(s - r)).const_add x
        rw [mul_one] at h
        exact h
      have h2 := (hxx s (Y s g)).comp g h1
      rwa [mul_comm] at h2
    have hsplit : ∀ g, D s g = Ht s (Y s g) + 1 / (2 * √(s - r)) * (g * Hx s (Y s g)) := fun g => by
      simp only [hD]; ring
    simp_rw [hsplit]
    rw [integral_add j3 (j4.const_mul _), integral_add j3 (j2.div_const 2), integral_const_mul,
        hIBP,
      integral_div]
    field_simp
  -- Fubini
  have hswap : ∫ g, (H r' (Y r' g) - H r (Y r g)) ∂γ
      = ∫ s in r..r', ∫ g, (Ht s (Y s g) + Hxx s (Y s g) / 2) ∂γ := by
    simp_rw [← hFTC, intervalIntegral.integral_of_le hr.le]
    rw [← integral_integral_swap (f := fun s g => D s g) hprod]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hinner s hs
  have hYt : ∀ g, H r (Y r g) = H r x := fun g => by simp [hY]
  have iK : Integrable (fun g => H r' (Y r' g)) γ :=
    i1.mono' (hcH.comp (hcs r')).aestronglyMeasurable
      (Eventually.of_forall fun g => hbd bH r' le_rfl g)
  simp_rw [hYt] at hswap
  rw [integral_sub iK (integrable_const _)] at hswap
  rw [← hswap]
  simp [hY, hd]

/-- The heat formula with a bound on `H_t + H_xx / 2` on `(r, r']`. -/
theorem heat_bound {r r' : ℝ} (hr : r ≤ r') {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (cH : Continuous fun p : ℝ × ℝ => H p.1 p.2) (cHx : Continuous fun p : ℝ × ℝ => Hx p.1 p.2)
    (cHxx : Continuous fun p : ℝ × ℝ => Hxx p.1 p.2)
    (mHt : Measurable fun p : ℝ × ℝ => Ht p.1 p.2) {S : Set ℝ} (hS : S.Countable)
    (halong : ∀ v ∈ Ioo r r', v ∉ S → ∀ (y : ℝ → ℝ) (y' : ℝ), HasDerivAt y y' v →
      HasDerivAt (fun s => H s (y s)) (Ht v (y v) + Hx v (y v) * y') v)
    (hxx : ∀ v x, HasDerivAt (Hx v) (Hxx v x) x) {M : ℝ}
    (bHx : ∀ v x, |Hx v x| ≤ M * Real.exp |x|) (bHxx : ∀ v x, |Hxx v x| ≤ M * Real.exp |x|)
    (bHt : ∀ v x, |Ht v x| ≤ M * Real.exp |x|) (bH : ∀ v x, |H v x| ≤ M * Real.exp |x|)
    {Δ : ℝ} (hq : ∀ v ∈ Ioc r r', ∀ x, |Ht v x + Hxx v x / 2| ≤ Δ * Real.exp |x|) (x : ℝ) :
    |∫ g, H r' (x + √(r' - r) * g) ∂gaussianReal 0 1 - H r x|
      ≤ Δ * (Real.exp |x| * ∫ g, Real.exp (√(r' - r) * |g|) ∂gaussianReal 0 1) * (r' - r) := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  rw [heat_formula hlt cH cHx cHxx mHt hS halong hxx bHx bHxx bHt bH x]
  have hbd : ∀ v ∈ uIoc r r', ‖∫ g, (Ht v (x + √(v - r) * g) + Hxx v (x + √(v - r) * g) / 2)
      ∂gaussianReal 0 1‖
      ≤ Δ * (Real.exp |x| * ∫ g, Real.exp (√(r' - r) * |g|) ∂gaussianReal 0 1) := by
    intro v hv
    rw [uIoc_of_le hr] at hv
    have hΔ : 0 ≤ Δ := by
      have := (abs_nonneg _).trans (hq v hv 0)
      simpa using this
    rw [← integral_const_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((integrable_exp_abs_gaussian _).const_mul _).const_mul _)
      (Eventually.of_forall fun g => (hq v hv _).trans (mul_le_mul_of_nonneg_left ?_ hΔ))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((abs_add_le _ _).trans (add_le_add_right ?_ _))
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hv.2])) (abs_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr)] at h

/-! ### The two instances -/

/-- `|φ(s, x)| ≤ C + |x|` on `[0, K]`. -/
theorem ParisiSolution.exists_phi_bound (hK : 0 ≤ K) (sol : ParisiSolution K ρ φ u V φ₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x| := by
  have hc : ContinuousOn (fun s => φ s 0) (Icc 0 K) :=
    sol.cont_phi.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, hK⟩), fun s hs x => ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun z _ => (sol.deriv_phi s hs z).hasDerivWithinAt)
    (fun z _ => (sol.abs_u_lt s hs z).le) (mem_univ 0) (mem_univ x)
  have h2 := hC s hs
  simp only [Real.norm_eq_abs, sub_zero, one_mul] at h1 h2
  have h3 := abs_sub_abs_le_abs_sub (φ s x) (φ s 0)
  linarith

theorem ParisiSolution.V_bounds (sol : ParisiSolution K ρ φ u V φ₃) {s : ℝ} (hs : s ∈ Icc 0 K)
    (x : ℝ) : |V s x| ≤ 1 := by
  rw [abs_of_pos (sol.V_pos s hs x)]
  exact (sol.V_le s hs x).trans (by nlinarith [sq_nonneg (u s x)])

/-- The one-step estimate, for `H = exp (α φ) η` with `α = a(r)`. -/
def HeatStep (K : ℝ) (ρ : Measure ℝ) (φ η : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → r' ≤ K → ∀ x : ℝ,
    |∫ g, Real.exp (distFun ρ r * φ r' (x + √(r' - r) * g)) * η r' (x + √(r' - r) * g)
        ∂gaussianReal 0 1 - Real.exp (distFun ρ r * φ r x) * η r x|
      ≤ (distFun ρ r' - distFun ρ r) * (r' - r) * (C * Real.exp |x|)

section Instances

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
include hK sol

theorem heatStep_one : HeatStep K ρ φ fun _ _ => 1 := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  set a := distFun ρ with ha
  have ham : Measurable a := distFun_mono.measurable
  refine ⟨Real.exp C * ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1,
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le),
    fun r r' h0 hrr hrK x => ?_⟩
  set α := a r with hα
  have hα0 : 0 ≤ α := distFun_nonneg r
  have hα1 : α ≤ 1 := distFun_le_one r
  set pr : ℝ → ℝ := fun s => projIcc 0 K hK.le s with hpr
  have hprI : ∀ s, pr s ∈ Icc 0 K := fun s => (projIcc 0 K hK.le s).2
  have hclamp : ∀ s ∈ Icc 0 K, pr s = s := fun s hs => by simp only [hpr, projIcc_of_mem hK.le hs]
  have cφ : Continuous fun p : ℝ × ℝ => φ (pr p.1) p.2 := continuous_clamp hK.le sol.cont_phi
  have cu : Continuous fun p : ℝ × ℝ => u (pr p.1) p.2 := continuous_clamp hK.le sol.cont_u
  have cV : Continuous fun p : ℝ × ℝ => V (pr p.1) p.2 := continuous_clamp hK.le sol.cont_V
  have cE : Continuous fun p : ℝ × ℝ => Real.exp (α * φ (pr p.1) p.2) :=
    (continuous_const.mul cφ).rexp
  have hE : ∀ v x, Real.exp (α * φ (pr v) x) ≤ Real.exp C * Real.exp |x| := fun v x => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα1).trans (hC _ (hprI v) x)
  have hub : ∀ v x, |u (pr v) x| ≤ 1 := fun v x => (sol.abs_u_lt _ (hprI v) x).le
  have hVb : ∀ v x, |V (pr v) x| ≤ 1 := fun v x => sol.V_bounds (hprI v) x
  have hu2 : ∀ v x, 0 ≤ u (pr v) x ^ 2 ∧ u (pr v) x ^ 2 ≤ 1 := fun v x =>
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hub v x)⟩
  have hgen : ∀ {F : ℝ → ℝ → ℝ} (N : ℝ), (∀ v x, |F v x| ≤ N) → ∀ v x,
      |F v x * Real.exp (α * φ (pr v) x)| ≤ N * Real.exp C * Real.exp |x| := by
    intro F N hF v x
    rw [abs_mul, Real.abs_exp, mul_assoc]
    exact mul_le_mul (hF v x) (hE v x) (Real.exp_pos _).le ((abs_nonneg _).trans (hF v x))
  have key := heat_bound hrr (H := fun v x => 1 * Real.exp (α * φ (pr v) x))
    (Hx := fun v x => α * u (pr v) x * Real.exp (α * φ (pr v) x))
    (Hxx := fun v x => (α * V (pr v) x + α ^ 2 * u (pr v) x ^ 2) * Real.exp (α * φ (pr v) x))
    (Ht := fun v x => α * (-(V (pr v) x + a v * u (pr v) x ^ 2) / 2) * Real.exp (α * φ (pr v) x))
    (S := {s | ¬ContinuousAt (distFun ρ) s} ∪ {s | 0 < ρ {s}}) (M := 2 * Real.exp C)
    (Δ := (a r' - a r) * Real.exp C)
    (continuous_const.mul cE) ((continuous_const.mul cu).mul cE)
    (((continuous_const.mul cV).add (continuous_const.mul (cu.pow 2))).mul cE)
    ?_ countable_exceptional ?_ ?_
    (hgen 2 fun v x => ?_) (hgen 2 fun v x => ?_) (hgen 2 fun v x => ?_)
    (hgen 2 fun v x => by norm_num) ?_ x
  · have h1 := hclamp r ⟨h0, hrr.trans hrK⟩
    have h2 := hclamp r' ⟨h0.trans hrr, hrK⟩
    simp only [h1, h2, one_mul] at key
    simp only [mul_one]
    refine key.trans ?_
    have h3 : ∫ g, Real.exp (√(r' - r) * |g|) ∂gaussianReal 0 1
        ≤ ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1 :=
      integral_mono (integrable_exp_abs_gaussian _) (integrable_exp_abs_gaussian _) fun g =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith))
          (abs_nonneg _))
    have h4 : 0 ≤ a r' - a r := sub_nonneg.2 (distFun_mono hrr)
    have h5 : 0 ≤ r' - r := sub_nonneg.2 hrr
    calc _ ≤ (a r' - a r) * Real.exp C
          * (Real.exp |x| * ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1) * (r' - r) := by gcongr
      _ = _ := by ring
  · have h1 : Measurable fun p : ℝ × ℝ => a p.1 := ham.comp measurable_fst
    exact (((cV.measurable.add (h1.mul (cu.measurable.pow_const 2))).neg.div_const 2).const_mul
      α).mul cE.measurable
  · intro v hv hvS y y' hy
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt, nonpos_iff_eq_zero] at hvS
    have hv' : v ∈ Ioo 0 K := ⟨h0.trans_lt hv.1, hv.2.trans_le hrK⟩
    have h1 := hasDerivAt_curve hv' hy (sol.pde_phi v hv' hvS.2 (y v)) sol.deriv_phi sol.cont_u
    have h2 := (h1.const_mul α).exp
    have h3 := hclamp v ⟨hv'.1.le, hv'.2.le⟩
    simp only [h3]
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Icc_mem_nhds hv'.1 hv'.2] with s hs
      rw [hclamp s hs, one_mul]
    · simp only [ha]; ring
  · intro v x
    have h1 := ((sol.deriv_phi _ (hprI v) x).const_mul α).exp
    have h2 := ((sol.deriv_u _ (hprI v) x).const_mul α).mul h1
    refine h2.congr_deriv ?_
    ring
  · rw [abs_mul, abs_of_nonneg hα0]
    nlinarith [hub v x, abs_nonneg (u (pr v) x)]
  · have h1 := abs_le.1 (hVb v x)
    have h2 := hu2 v x
    have h3 : 0 ≤ α ^ 2 := sq_nonneg α
    have h4 : α ^ 2 ≤ 1 := pow_le_one₀ hα0 hα1
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hα0 (by linarith [h1.1] : 0 ≤ 1 + V (pr v) x),
      mul_nonneg hα0 (by linarith [h1.2] : 0 ≤ 1 - V (pr v) x), mul_nonneg h3 h2.1,
      mul_nonneg h3 (by linarith [h2.2] : 0 ≤ 1 - u (pr v) x ^ 2)]
  · have h1 := abs_le.1 (hVb v x)
    have h2 := hu2 v x
    have h3 : 0 ≤ a v := distFun_nonneg v
    have h4 : a v ≤ 1 := distFun_le_one v
    have h5 : 0 ≤ a v * u (pr v) x ^ 2 := mul_nonneg h3 h2.1
    have h6 : a v * u (pr v) x ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
    rw [abs_mul, abs_of_nonneg hα0]
    have h7 : |-(V (pr v) x + a v * u (pr v) x ^ 2) / 2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    nlinarith [abs_nonneg (-(V (pr v) x + a v * u (pr v) x ^ 2) / 2)]
  · intro v hv x
    have h1 : a r ≤ a v := distFun_mono hv.1.le
    have h2 : a v ≤ a r' := distFun_mono hv.2
    have h3 : α * (-(V (pr v) x + a v * u (pr v) x ^ 2) / 2) * Real.exp (α * φ (pr v) x)
        + (α * V (pr v) x + α ^ 2 * u (pr v) x ^ 2) * Real.exp (α * φ (pr v) x) / 2
        = (α - a v) * (α * u (pr v) x ^ 2 / 2) * Real.exp (α * φ (pr v) x) := by ring
    rw [h3, abs_mul, abs_mul, Real.abs_exp, mul_assoc ((a r' - a r))]
    have h4 : |α - a v| ≤ a r' - a r := by rw [abs_le]; constructor <;> linarith
    have h5 : |α * u (pr v) x ^ 2 / 2| ≤ 1 := by
      have h6 := hu2 v x
      rw [abs_of_nonneg (by have := mul_nonneg hα0 h6.1; linarith)]
      nlinarith [mul_nonneg hα0 h6.1]
    calc _ ≤ (a r' - a r) * 1 * (Real.exp C * Real.exp |x|) := by
          refine mul_le_mul (mul_le_mul h4 h5 (abs_nonneg _) (by linarith)) (hE v x)
            (Real.exp_pos _).le (by linarith)
      _ = _ := by ring

theorem heatStep_u : HeatStep K ρ φ u := by
  obtain ⟨C, hC0, hC⟩ := sol.exists_phi_bound hK.le
  set a := distFun ρ with ha
  have ham : Measurable a := distFun_mono.measurable
  refine ⟨2 * Real.exp C * ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1,
    mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le),
    fun r r' h0 hrr hrK x => ?_⟩
  set α := a r with hα
  have hα0 : 0 ≤ α := distFun_nonneg r
  have hα1 : α ≤ 1 := distFun_le_one r
  set pr : ℝ → ℝ := fun s => projIcc 0 K hK.le s with hpr
  have hprI : ∀ s, pr s ∈ Icc 0 K := fun s => (projIcc 0 K hK.le s).2
  have hclamp : ∀ s ∈ Icc 0 K, pr s = s := fun s hs => by simp only [hpr, projIcc_of_mem hK.le hs]
  have cφ : Continuous fun p : ℝ × ℝ => φ (pr p.1) p.2 := continuous_clamp hK.le sol.cont_phi
  have cu : Continuous fun p : ℝ × ℝ => u (pr p.1) p.2 := continuous_clamp hK.le sol.cont_u
  have cV : Continuous fun p : ℝ × ℝ => V (pr p.1) p.2 := continuous_clamp hK.le sol.cont_V
  have cp : Continuous fun p : ℝ × ℝ => φ₃ (pr p.1) p.2 := continuous_clamp hK.le sol.cont_phi₃
  have cE : Continuous fun p : ℝ × ℝ => Real.exp (α * φ (pr p.1) p.2) :=
    (continuous_const.mul cφ).rexp
  have hE : ∀ v x, Real.exp (α * φ (pr v) x) ≤ Real.exp C * Real.exp |x| := fun v x => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα1).trans (hC _ (hprI v) x)
  have hub : ∀ v x, |u (pr v) x| ≤ 1 := fun v x => (sol.abs_u_lt _ (hprI v) x).le
  have hVb : ∀ v x, |V (pr v) x| ≤ 1 := fun v x => sol.V_bounds (hprI v) x
  have hpb : ∀ v x, |φ₃ (pr v) x| ≤ 4 := fun v x => sol.abs_phi₃_le _ (hprI v) x
  have hgen : ∀ {F : ℝ → ℝ → ℝ} (N : ℝ), (∀ v x, |F v x| ≤ N) → ∀ v x,
      |F v x * Real.exp (α * φ (pr v) x)| ≤ N * Real.exp C * Real.exp |x| := by
    intro F N hF v x
    rw [abs_mul, Real.abs_exp, mul_assoc]
    exact mul_le_mul (hF v x) (hE v x) (Real.exp_pos _).le ((abs_nonneg _).trans (hF v x))
  -- products of quantities bounded by `1`
  have hone : ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 → |p * q| ≤ 1 := fun {p q} hp hq => by
    rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have hαa : |α| ≤ 1 := by rwa [abs_of_nonneg hα0]
  have hau : ∀ v x, |α * u (pr v) x| ≤ 1 := fun v x => hone hαa (hub v x)
  have hUV : ∀ v x, |u (pr v) x * V (pr v) x| ≤ 1 := fun v x => hone (hub v x) (hVb v x)
  have hU3 : ∀ v x, |u (pr v) x ^ 3| ≤ 1 := fun v x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hub v x)
  have hU2 : ∀ v x, |u (pr v) x ^ 2| ≤ 1 := fun v x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hub v x)
  have key := heat_bound hrr (H := fun v x => u (pr v) x * Real.exp (α * φ (pr v) x))
    (Hx := fun v x => (V (pr v) x + α * u (pr v) x ^ 2) * Real.exp (α * φ (pr v) x))
    (Hxx := fun v x => (φ₃ (pr v) x + 3 * (α * (u (pr v) x * V (pr v) x))
      + α * (α * u (pr v) x ^ 3)) * Real.exp (α * φ (pr v) x))
    (Ht := fun v x => (-(φ₃ (pr v) x + 2 * a v * u (pr v) x * V (pr v) x) / 2
      - α * u (pr v) x * (V (pr v) x + a v * u (pr v) x ^ 2) / 2) * Real.exp (α * φ (pr v) x))
    (S := {s | ¬ContinuousAt (distFun ρ) s} ∪ {s | 0 < ρ {s}}) (M := 8 * Real.exp C)
    (Δ := (a r' - a r) * (2 * Real.exp C))
    (cu.mul cE) ((cV.add (continuous_const.mul (cu.pow 2))).mul cE)
    (((cp.add (continuous_const.mul (continuous_const.mul (cu.mul cV)))).add
      (continuous_const.mul (continuous_const.mul (cu.pow 3)))).mul cE)
    ?_ countable_exceptional ?_ ?_
    (hgen 8 fun v x => ?_) (hgen 8 fun v x => ?_) (hgen 8 fun v x => ?_)
    (hgen 8 fun v x => (hub v x).trans (by norm_num)) ?_ x
  · have h1 := hclamp r ⟨h0, hrr.trans hrK⟩
    have h2 := hclamp r' ⟨h0.trans hrr, hrK⟩
    simp only [h1, h2] at key
    simp only [mul_comm (Real.exp _) (u _ _)]
    refine key.trans ?_
    have h3 : ∫ g, Real.exp (√(r' - r) * |g|) ∂gaussianReal 0 1
        ≤ ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1 :=
      integral_mono (integrable_exp_abs_gaussian _) (integrable_exp_abs_gaussian _) fun g =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith))
          (abs_nonneg _))
    have h4 : 0 ≤ a r' - a r := sub_nonneg.2 (distFun_mono hrr)
    have h5 : 0 ≤ r' - r := sub_nonneg.2 hrr
    calc _ ≤ (a r' - a r) * (2 * Real.exp C)
          * (Real.exp |x| * ∫ g, Real.exp (√K * |g|) ∂gaussianReal 0 1) * (r' - r) := by gcongr
      _ = _ := by ring
  · have h1 : Measurable fun p : ℝ × ℝ => a p.1 := ham.comp measurable_fst
    have h2 := cu.measurable
    have h3 := cV.measurable
    exact (((cp.measurable.add (((h1.const_mul 2).mul h2).mul h3)).neg.div_const 2).sub
      (((h2.const_mul α).mul (h3.add (h1.mul (h2.pow_const 2)))).div_const 2)).mul cE.measurable
  · intro v hv hvS y y' hy
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt, nonpos_iff_eq_zero] at hvS
    have hv' : v ∈ Ioo 0 K := ⟨h0.trans_lt hv.1, hv.2.trans_le hrK⟩
    have h1 := hasDerivAt_curve hv' hy (sol.pde_phi v hv' hvS.2 (y v)) sol.deriv_phi sol.cont_u
    have h1' := hasDerivAt_curve hv' hy (sol.pde_u v hv' hvS.2 (y v)) sol.deriv_u sol.cont_V
    have h2 := h1'.mul (h1.const_mul α).exp
    have h3 := hclamp v ⟨hv'.1.le, hv'.2.le⟩
    simp only [h3]
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Icc_mem_nhds hv'.1 hv'.2] with s hs
      rw [hclamp s hs]; rfl
    · simp only [ha]; ring
  · intro v x
    have h1 := ((sol.deriv_phi _ (hprI v) x).const_mul α).exp
    have h2 := ((sol.deriv_V _ (hprI v) x).add
      (((sol.deriv_u _ (hprI v) x).pow 2).const_mul α)).mul h1
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  · refine (abs_add_le _ _).trans ?_
    linarith [hVb v x, hone hαa (hU2 v x)]
  · refine (abs_add_le _ _).trans ?_
    have h1 := abs_add_le (φ₃ (pr v) x) (3 * (α * (u (pr v) x * V (pr v) x)))
    have h2 : |3 * (α * (u (pr v) x * V (pr v) x))| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [hone hαa (hUV v x)]
    linarith [hpb v x, hone hαa (hone hαa (hU3 v x))]
  · have h3 : |a v| ≤ 1 := by rw [abs_of_nonneg (distFun_nonneg v)]; exact distFun_le_one v
    have h1 := abs_le.1 (hpb v x)
    have h2 := abs_le.1 (hone h3 (hUV v x))
    have h4 := abs_le.1 (hone (hau v x) (hVb v x))
    have h5 := abs_le.1 (hone (hau v x) (hone h3 (hU2 v x)))
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2, h5.1, h5.2]
  · intro v hv x
    have h1 : a r ≤ a v := distFun_mono hv.1.le
    have h2 : a v ≤ a r' := distFun_mono hv.2
    have h3 : (-(φ₃ (pr v) x + 2 * a v * u (pr v) x * V (pr v) x) / 2
          - α * u (pr v) x * (V (pr v) x + a v * u (pr v) x ^ 2) / 2) * Real.exp (α * φ (pr v) x)
        + (φ₃ (pr v) x + 3 * (α * (u (pr v) x * V (pr v) x))
          + α * (α * u (pr v) x ^ 3)) * Real.exp (α * φ (pr v) x) / 2
        = (α - a v) * (u (pr v) x * V (pr v) x + α * u (pr v) x ^ 3 / 2)
          * Real.exp (α * φ (pr v) x) := by ring
    rw [h3, abs_mul, abs_mul, Real.abs_exp, mul_assoc ((a r' - a r))]
    have h4 : |α - a v| ≤ a r' - a r := by rw [abs_le]; constructor <;> linarith
    have h5 : |u (pr v) x * V (pr v) x + α * u (pr v) x ^ 3 / 2| ≤ 2 := by
      have h6 := abs_le.1 (hUV v x)
      have h7 := abs_le.1 (hone hαa (hU3 v x))
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
    calc _ ≤ (a r' - a r) * 2 * (Real.exp C * Real.exp |x|) := by
          refine mul_le_mul (mul_le_mul h4 h5 (abs_nonneg _) (by linarith)) (hE v x)
            (Real.exp_pos _).le (by linarith)
      _ = _ := by ring

end Instances

end KacSpinGlass.General
