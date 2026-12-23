-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.ScalarStatements
public import KacSpinGlass.Proofs.GaussianParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Proposition C.2, Step 1: the tail of `1 - u` to second order

`step1Formula` is the formula of Step 1, proved without Ito and without Girsanov. For a fixed value
`g` of one Gaussian variable the path `s ↦ u(s, x + ∫_t^s a + √(s-t) g)` is differentiable off a
countable set, so the fundamental theorem of calculus applies; then Fubini and one Gaussian
integration by parts. `step1` is the bound `|v - c₁ exp(-2x)| ≤ C₂ exp(-4x)`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

theorem distFun_mono [IsFiniteMeasure ρ] : Monotone (distFun ρ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

theorem distFun_nonneg (s : ℝ) : 0 ≤ distFun ρ s := measureReal_nonneg

theorem distFun_le_one [IsProbabilityMeasure ρ] (s : ℝ) : distFun ρ s ≤ 1 := measureReal_le_one

theorem intervalIntegrable_distFun [IsFiniteMeasure ρ] (a b : ℝ) :
    IntervalIntegrable (distFun ρ) volume a b := distFun_mono.intervalIntegrable

/-- The countable exceptional set: atoms of `ρ` and jumps of its distribution function. -/
theorem countable_exceptional [IsFiniteMeasure ρ] :
    ({s | ¬ContinuousAt (distFun ρ) s} ∪ {s | 0 < ρ {s}}).Countable := by
  refine distFun_mono.countable_not_continuousAt.union ?_
  have h := Measure.countable_meas_level_set_pos (μ := ρ) measurable_id
  simpa using h

/-- The chain rule for `r ↦ u(r, z(r))` at a time that is not an atom of `ρ`. -/
theorem ParisiSolution.hasDerivAt_along (sol : ParisiSolution K ρ φ u V φ₃) {s : ℝ}
    (hs : s ∈ Ioo 0 K) (hatom : ρ {s} = 0) {z : ℝ → ℝ} {z' : ℝ} (hz : HasDerivAt z z' s) :
    HasDerivAt (fun r => u r (z r))
      (-(φ₃ s (z s) + 2 * distFun ρ s * u s (z s) * V s (z s)) / 2 + V s (z s) * z') s := by
  have h1 := sol.pde_u s hs hatom (z s)
  have hnhds : Icc 0 K ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, z s) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
  have hVc : ContinuousAt (fun p : ℝ × ℝ => V p.1 p.2) (s, z s) := sol.cont_V.continuousAt hnhds
  have h2 : (fun r => u r (z r) - u r (z s) - V s (z s) * (z r - z s)) =o[𝓝 s]
      fun r => z r - z s := by
    rw [isLittleO_iff]
    intro c hc
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 s ×ˢ 𝓝 (z s), |V p.1 p.2 - V s (z s)| < c := by
      rw [← nhds_prod_eq]
      have h := Metric.tendsto_nhds.1 hVc.tendsto c hc
      simpa only [Real.dist_eq] using h
    obtain ⟨U1, hU1, U2, hU2, hU⟩ := Filter.eventually_prod_iff.1 h3
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU2
    filter_upwards [hU1, Icc_mem_nhds hs.1 hs.2,
      hz.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ)] with r hr hrI hrz
    have h4 := (convex_ball (z s) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := c)
      (f := fun y => u r y - V s (z s) * y) (f' := fun y => V r y - V s (z s))
      (fun y _ => by
        have h5 := (sol.deriv_u r hrI y).sub ((hasDerivAt_id y).const_mul (V s (z s)))
        rw [mul_one] at h5
        exact h5.hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact (hU hr (hball hy)).le)
      (Metric.mem_ball_self hδ) hrz
    refine le_trans (le_of_eq ?_) h4
    congr 1; ring
  have h3 : HasDerivAt (fun r => u r (z r) - u r (z s)) (V s (z s) * z') s := by
    rw [hasDerivAt_iff_isLittleO]
    have h4 := (h2.trans_isBigO hz.isBigO_sub).add
      ((hasDerivAt_iff_isLittleO.1 hz).const_mul_left (V s (z s)))
    refine h4.congr_left fun r => ?_
    simp only [smul_eq_mul]
    ring
  have h5 := h1.add h3
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp

/-- `u(K, x) = tanh x`. -/
theorem ParisiSolution.u_terminal (hK : 0 ≤ K) (sol : ParisiSolution K ρ φ u V φ₃) (x : ℝ) :
    u K x = Real.tanh x := by
  have h1 := sol.deriv_phi K ⟨hK, le_rfl⟩ x
  have h2 : HasDerivAt (fun y => Real.log (2 * Real.cosh y)) (2 * Real.sinh x / (2 * Real.cosh x))
      x := ((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)
  have h3 : φ K = fun y => Real.log (2 * Real.cosh y) := funext sol.terminal
  rw [h3] at h1
  rw [h1.unique h2, Real.tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ two_ne_zero]

/-- A function of the solution, continued to all times by its values at `0` and `K`. -/
theorem continuous_clamp (hK : 0 ≤ K) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 K ×ˢ univ)) :
    Continuous fun p : ℝ × ℝ => f (projIcc 0 K hK p.1) p.2 :=
  hf.comp_continuous (f := fun p : ℝ × ℝ => ((projIcc 0 K hK p.1 : ℝ), p.2)) (by fun_prop)
    fun p => ⟨(projIcc 0 K hK p.1).2, mem_univ _⟩

/-- **Step 1, the formula.** -/
theorem step1Formula (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃) :
    Step1Formula K ρ u V := by
  intro t ht x
  rcases ht.2.eq_or_lt with rfl | htK
  · simp
  set γ := gaussianReal 0 1 with hγ
  set a := distFun ρ with ha
  have ham : Measurable a := distFun_mono.measurable
  have hclamp : ∀ s ∈ Icc 0 K, (projIcc 0 K hK.le s : ℝ) = s := fun s hs => by
    rw [projIcc_of_mem hK.le hs]
  set uc : ℝ → ℝ → ℝ := fun s => u (projIcc 0 K hK.le s) with huc
  set Vc : ℝ → ℝ → ℝ := fun s => V (projIcc 0 K hK.le s) with hVc
  set pc : ℝ → ℝ → ℝ := fun s => φ₃ (projIcc 0 K hK.le s) with hpc
  have hucc : Continuous fun p : ℝ × ℝ => uc p.1 p.2 := continuous_clamp hK.le sol.cont_u
  have hVcc : Continuous fun p : ℝ × ℝ => Vc p.1 p.2 := continuous_clamp hK.le sol.cont_V
  have hpcc : Continuous fun p : ℝ × ℝ => pc p.1 p.2 := continuous_clamp hK.le sol.cont_phi₃
  have hub : ∀ s y, |uc s y| ≤ 1 := fun s y => (sol.abs_u_lt _ (projIcc 0 K hK.le s).2 y).le
  have hVb : ∀ s y, |Vc s y| ≤ 1 := fun s y => by
    have h1 := sol.V_pos _ (projIcc 0 K hK.le s).2 y
    have h2 := sol.V_le _ (projIcc 0 K hK.le s).2 y
    rw [abs_of_pos h1]
    exact h2.trans (by nlinarith [sq_nonneg (u (projIcc 0 K hK.le s) y)])
  have hpb : ∀ s y, |pc s y| ≤ 4 := fun s y => sol.abs_phi₃_le _ (projIcc 0 K hK.le s).2 y
  set yy : ℝ → ℝ := fun s => x + ∫ q in t..s, a q with hyy
  have hyc : Continuous yy := continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_distFun _ _) t)
  set Y : ℝ → ℝ → ℝ := fun s g => yy s + √(s - t) * g with hY
  have hYc : Continuous fun p : ℝ × ℝ => Y p.1 p.2 := by fun_prop
  set D : ℝ → ℝ → ℝ := fun s g => -(pc s (Y s g) + 2 * a s * uc s (Y s g) * Vc s (Y s g)) / 2
    + Vc s (Y s g) * (a s + g * (1 / (2 * √(s - t)))) with hD
  have hcu : Continuous fun p : ℝ × ℝ => uc p.1 (Y p.1 p.2) := hucc.comp (continuous_fst.prodMk hYc)
  have hcV : Continuous fun p : ℝ × ℝ => Vc p.1 (Y p.1 p.2) := hVcc.comp (continuous_fst.prodMk hYc)
  have hcp : Continuous fun p : ℝ × ℝ => pc p.1 (Y p.1 p.2) := hpcc.comp (continuous_fst.prodMk hYc)
  have hDm : Measurable fun p : ℝ × ℝ => D p.1 p.2 := by
    have h1 := hcu.measurable
    have h2 := hcV.measurable
    have h3 := hcp.measurable
    have h4 : Measurable fun p : ℝ × ℝ => a p.1 := ham.comp measurable_fst
    simp only [hD]
    fun_prop
  have hDb : ∀ s g, |D s g| ≤ 4 + 1 / (2 * √(s - t)) * |g| := by
    intro s g
    have ha0 : |a s| ≤ 1 := by rw [abs_of_nonneg (distFun_nonneg s)]; exact distFun_le_one s
    have h1 : |a s * uc s (Y s g) * Vc s (Y s g)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have h0 : |a s| * |uc s (Y s g)| ≤ 1 := by
        nlinarith [hub s (Y s g), abs_nonneg (a s), abs_nonneg (uc s (Y s g))]
      nlinarith [hVb s (Y s g), abs_nonneg (Vc s (Y s g)),
        mul_nonneg (abs_nonneg (a s)) (abs_nonneg (uc s (Y s g)))]
    have h2 : |Vc s (Y s g) * (a s + g * (1 / (2 * √(s - t))))| ≤ 1 + 1 / (2 * √(s - t)) * |g| := by
      rw [abs_mul]
      have h3 : |a s + g * (1 / (2 * √(s - t)))| ≤ 1 + 1 / (2 * √(s - t)) * |g| := by
        refine (abs_add_le _ _).trans (add_le_add ha0 (le_of_eq ?_))
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * √(s - t)))]
        ring
      calc _ ≤ 1 * (1 + 1 / (2 * √(s - t)) * |g|) :=
            mul_le_mul (hVb _ _) h3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h3 := hpb s (Y s g)
    simp only [hD]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  -- the singular weight is integrable
  have hsq : IntervalIntegrable (fun s => 1 / (2 * √(s - t))) volume t K := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s => √(s - t))
      (by fun_prop) (fun s hs => ?_) fun s _ => by positivity
    rw [min_eq_left htK.le, max_eq_right htK.le] at hs
    have h := ((hasDerivAt_id s).sub_const t).sqrt (sub_pos.2 hs.1).ne'
    simpa using h
  have hsqOn : Integrable (fun s => 1 / (2 * √(s - t))) (volume.restrict (Ioc t K)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htK.le).1 hsq
  have hgabs : Integrable (fun g : ℝ => |g|) γ :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have hprod : Integrable (fun p : ℝ × ℝ => D p.1 p.2) ((volume.restrict (Ioc t K)).prod γ) :=
    ((integrable_const (4 : ℝ)).add (hsqOn.mul_prod hgabs)).mono' hDm.aestronglyMeasurable
      (Eventually.of_forall fun p => hDb p.1 p.2)
  -- the fundamental theorem of calculus for a fixed `g`
  have hFTC : ∀ g, ∫ s in t..K, D s g = uc K (Y K g) - uc t (Y t g) := by
    intro g
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun s => uc s (Y s g)) (fun s => D s g)
      htK.le (countable_exceptional (ρ := ρ)) ?_ ?_ ?_
    · exact (hcu.comp (continuous_id.prodMk continuous_const)).continuousOn
    · rintro s ⟨hs, hsS⟩
      simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt, nonpos_iff_eq_zero] at hsS
      have hs' : s ∈ Ioo 0 K := ⟨ht.1.trans_lt hs.1, hs.2⟩
      have hsI : s ∈ Icc 0 K := ⟨hs'.1.le, hs'.2.le⟩
      have h1 : HasDerivAt yy (a s) s :=
        (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_distFun _ _)
          ham.stronglyMeasurable.stronglyMeasurableAtFilter hsS.1).const_add x
      have h2 : HasDerivAt (fun r => √(r - t)) (1 / (2 * √(s - t))) s := by
        simpa using ((hasDerivAt_id s).sub_const t).sqrt (sub_pos.2 hs.1).ne'
      have h3 : HasDerivAt (fun r => Y r g) (a s + g * (1 / (2 * √(s - t)))) s := by
        have h := h1.add (h2.mul_const g)
        rwa [mul_comm _ g] at h
      have h4 := sol.hasDerivAt_along hs' hsS.2 h3
      have h5 : D s g = -(φ₃ s (Y s g) + 2 * distFun ρ s * u s (Y s g) * V s (Y s g)) / 2
          + V s (Y s g) * (a s + g * (1 / (2 * √(s - t)))) := by
        simp only [hD, huc, hVc, hpc, hclamp s hsI, ha]
      rw [h5]
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with r hr
      simp only [huc, hclamp r hr]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htK.le]
      refine ((integrable_const (4 : ℝ)).add (hsqOn.mul_const |g|)).mono'
        (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun s => hDb s g)
  -- the Gaussian integral of `D` at a fixed time
  have hbdd : ∀ {f : ℝ → ℝ} (C : ℝ), Continuous f → (∀ g, |f g| ≤ C) → Integrable f γ :=
    fun C hf hC => Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hcs : ∀ s : ℝ, Continuous fun g : ℝ => (s, g) := fun s => by fun_prop
  have hinner : ∀ s ∈ Ioc t K, ∫ g, D s g ∂γ
      = a s * ∫ g, (1 - uc s (Y s g)) * Vc s (Y s g) ∂γ := by
    intro s hs
    have hsI : s ∈ Icc 0 K := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hpos : 0 < √(s - t) := Real.sqrt_pos.2 (sub_pos.2 hs.1)
    have i1 : Integrable (fun g => Vc s (Y s g)) γ := hbdd 1 (hcV.comp (hcs s)) fun g => hVb _ _
    have i2 : Integrable (fun g => pc s (Y s g)) γ := hbdd 4 (hcp.comp (hcs s)) fun g => hpb _ _
    have i3 : Integrable (fun g => (1 - uc s (Y s g)) * Vc s (Y s g)) γ := by
      refine hbdd 2 ((continuous_const.sub (hcu.comp (hcs s))).mul (hcV.comp (hcs s))) fun g => ?_
      rw [abs_mul]
      have h1 : |1 - uc s (Y s g)| ≤ 2 := by
        have := abs_le.1 (hub s (Y s g)); rw [abs_le]; constructor <;> linarith
      calc _ ≤ 2 * 1 := mul_le_mul h1 (hVb _ _) (abs_nonneg _) zero_le_two
        _ = 2 := mul_one 2
    have i4 : Integrable (fun g => g * Vc s (Y s g)) γ := by
      refine hgabs.mono' (continuous_id.mul (hcV.comp (hcs s))).aestronglyMeasurable
        (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hVb _ _)
    have hIBP : ∫ g, g * Vc s (Y s g) ∂γ = √(s - t) * ∫ g, pc s (Y s g) ∂γ := by
      rw [← integral_const_mul]
      refine GaussianParts.one (f := fun g => Vc s (Y s g))
        (f' := fun g => √(s - t) * pc s (Y s g)) (fun g => ?_) i1 (i2.const_mul _) i4
      have h1 : HasDerivAt (fun g => Y s g) (√(s - t)) g := by
        have h := ((hasDerivAt_id g).const_mul √(s - t)).const_add (yy s)
        rw [mul_one] at h
        exact h
      have h2 := (sol.deriv_V _ (projIcc 0 K hK.le s).2 (Y s g)).comp g h1
      rwa [mul_comm] at h2
    have hsplit : ∀ g, D s g = a s * ((1 - uc s (Y s g)) * Vc s (Y s g))
        + (-(1 / 2) * pc s (Y s g) + 1 / (2 * √(s - t)) * (g * Vc s (Y s g))) := fun g => by
      simp only [hD]; ring
    simp_rw [hsplit]
    have e1 : ∫ g, (a s * ((1 - uc s (Y s g)) * Vc s (Y s g))
        + (-(1 / 2) * pc s (Y s g) + 1 / (2 * √(s - t)) * (g * Vc s (Y s g)))) ∂γ
        = ∫ g, a s * ((1 - uc s (Y s g)) * Vc s (Y s g)) ∂γ
          + ∫ g, (-(1 / 2) * pc s (Y s g) + 1 / (2 * √(s - t)) * (g * Vc s (Y s g))) ∂γ :=
      integral_add (i3.const_mul _) ((i2.const_mul _).add (i4.const_mul _))
    have e2 : ∫ g, (-(1 / 2) * pc s (Y s g) + 1 / (2 * √(s - t)) * (g * Vc s (Y s g))) ∂γ
        = ∫ g, -(1 / 2) * pc s (Y s g) ∂γ
          + ∫ g, 1 / (2 * √(s - t)) * (g * Vc s (Y s g)) ∂γ :=
      integral_add (i2.const_mul _) (i4.const_mul _)
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, hIBP]
    field_simp
    ring
  -- Fubini
  have hswap : ∫ g, (uc K (Y K g) - uc t (Y t g)) ∂γ
      = ∫ s in t..K, a s * ∫ g, (1 - uc s (Y s g)) * Vc s (Y s g) ∂γ := by
    simp_rw [← hFTC, intervalIntegral.integral_of_le htK.le]
    rw [← integral_integral_swap (f := fun s g => D s g) hprod]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hinner s hs
  have hYt : ∀ g, uc t (Y t g) = u t x := fun g => by
    simp only [huc, hY, hyy, hclamp t ht]; simp
  have iK : Integrable (fun g => uc K (Y K g)) γ := hbdd 1 (hcu.comp (hcs K)) fun g => hub _ _
  simp_rw [hYt] at hswap
  rw [integral_sub iK (integrable_const _)] at hswap
  have hKI : K ∈ Icc 0 K := ⟨hK.le, le_rfl⟩
  have e1 : ∫ g, (1 - u K (x + (∫ q in t..K, distFun ρ q) + √(K - t) * g)) ∂γ
      = 1 - ∫ g, uc K (Y K g) ∂γ := by
    have : ∀ g, u K (x + (∫ q in t..K, distFun ρ q) + √(K - t) * g) = uc K (Y K g) := fun g => by
      simp only [huc, hclamp K hKI]; rfl
    simp_rw [this]
    rw [integral_sub (integrable_const _) iK]; simp
  have e2 : (∫ s in t..K, distFun ρ s * ∫ g,
        (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
          * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂γ)
      = ∫ s in t..K, a s * ∫ g, (1 - uc s (Y s g)) * Vc s (Y s g) ∂γ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le htK.le] at hs
    have hsI : s ∈ Icc 0 K := ⟨ht.1.trans hs.1, hs.2⟩
    simp only [huc, hVc, hclamp s hsI]; rfl
  rw [e1, e2, ← hswap]
  simp

/-- The Gaussian moment `E exp(c (y + √τ g)) = exp(c y + c² τ / 2)`. -/
theorem gaussian_exp_moment {τ : ℝ} (hτ : 0 ≤ τ) (c y : ℝ) :
    Integrable (fun g => Real.exp (c * (y + √τ * g))) (gaussianReal 0 1) ∧
      ∫ g, Real.exp (c * (y + √τ * g)) ∂gaussianReal 0 1 = Real.exp (c * y + c ^ 2 * τ / 2) := by
  have h1 : ∀ g, Real.exp (c * (y + √τ * g)) = Real.exp (c * y) * Real.exp (c * √τ * g) :=
    fun g => by rw [← Real.exp_add]; ring_nf
  simp_rw [h1]
  refine ⟨(integrable_exp_mul_gaussianReal _).const_mul _, ?_⟩
  have h2 : ∫ g, Real.exp (c * √τ * g) ∂gaussianReal 0 1 = Real.exp ((c * √τ) ^ 2 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c * √τ)
    simpa [mgf] using h
  rw [integral_const_mul, h2, ← Real.exp_add, mul_pow, Real.sq_sqrt hτ]

theorem abs_one_sub_tanh_sub_le (y : ℝ) :
    |1 - Real.tanh y - 2 * Real.exp (-2 * y)| ≤ 2 * Real.exp (-4 * y) := by
  set q := Real.exp (-2 * y) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h4 : Real.exp (-4 * y) = q ^ 2 := by
    rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : 1 - Real.tanh y = 2 * q / (1 + q) := by
    have hb := Real.exp_pos y
    have hq' : q = (Real.exp y)⁻¹ ^ 2 := by
      rw [hq, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hq', Real.exp_neg]
    field_simp
    ring
  have h2 : 2 * q / (1 + q) - 2 * q = -(2 * q ^ 2 / (1 + q)) := by field_simp; ring
  rw [h1, h2, h4, abs_neg, abs_of_pos (by positivity)]
  exact div_le_self (by positivity) (by linarith)

/-- **Step 1.** -/
theorem step1 (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃) :
    Step1 K ρ u := by
  intro t ht x
  have hKI : K ∈ Icc 0 K := ⟨hK.le, le_rfl⟩
  set A := ∫ q in t..K, distFun ρ q with hA
  have hAnn : ∀ s, t ≤ s → 0 ≤ ∫ q in t..s, distFun ρ q := fun s hs =>
    intervalIntegral.integral_nonneg hs fun q _ => distFun_nonneg q
  have h4 : ∀ s ∈ Icc t K, Integrable (fun g => Real.exp (-4 * (x + (∫ q in t..s, distFun ρ q)
        + √(s - t) * g))) (gaussianReal 0 1) ∧
      ∫ g, Real.exp (-4 * (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g)) ∂gaussianReal 0 1
        ≤ Real.exp (8 * K) * Real.exp (-4 * x) := by
    intro s hs
    obtain ⟨h1, h2⟩ := gaussian_exp_moment (sub_nonneg.2 hs.1) (-4) (x + ∫ q in t..s, distFun ρ q)
    refine ⟨h1, h2.le.trans ?_⟩
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hAnn s hs.1
    nlinarith [hs.2, ht.1]
  -- the terminal term
  have hT : |∫ g, (1 - u K (x + A + √(K - t) * g)) ∂gaussianReal 0 1
      - cOne K ρ t * Real.exp (-2 * x)| ≤ 2 * (Real.exp (8 * K) * Real.exp (-4 * x)) := by
    obtain ⟨h1, h2⟩ := gaussian_exp_moment (sub_nonneg.2 ht.2) (-2) (x + A)
    have hc : cOne K ρ t * Real.exp (-2 * x)
        = ∫ g, 2 * Real.exp (-2 * (x + A + √(K - t) * g)) ∂gaussianReal 0 1 := by
      rw [integral_const_mul, h2, cOne, tailInt, mul_assoc, ← Real.exp_add]
      congr 2; rw [hA]; ring
    have hi : Integrable (fun g => 1 - u K (x + A + √(K - t) * g)) (gaussianReal 0 1) := by
      refine Integrable.of_bound (C := 2) ?_ (Eventually.of_forall fun g => ?_)
      · have hcu : Continuous (u K) :=
          continuous_iff_continuousAt.2 fun y => (sol.deriv_u K hKI y).continuousAt
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · have := abs_lt.1 (sol.abs_u_lt K hKI (x + A + √(K - t) * g))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [hc, ← integral_sub hi (h1.const_mul 2)]
    obtain ⟨h5, h6⟩ := h4 K ⟨ht.2, le_rfl⟩
    have h7 : ‖∫ g, (1 - u K (x + A + √(K - t) * g) - 2 * Real.exp (-2 * (x + A + √(K - t) * g)))
        ∂gaussianReal 0 1‖ ≤ ∫ g, 2 * Real.exp (-4 * (x + A + √(K - t) * g)) ∂gaussianReal 0 1 :=
      norm_integral_le_of_norm_le (h5.const_mul 2) (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, sol.u_terminal hK.le]
        exact abs_one_sub_tanh_sub_le _)
    rw [Real.norm_eq_abs, integral_const_mul] at h7
    exact h7.trans (by linarith)
  -- the drift term
  set C := 2 * Real.exp (4 * K) with hC
  have hI : |∫ s in t..K, distFun ρ s * ∫ g,
      (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
        * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂gaussianReal 0 1|
      ≤ 2 * C ^ 2 * (Real.exp (8 * K) * Real.exp (-4 * x)) * K := by
    have hbd : ∀ s ∈ uIoc t K, ‖distFun ρ s * ∫ g,
        (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
          * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂gaussianReal 0 1‖
        ≤ 2 * C ^ 2 * (Real.exp (8 * K) * Real.exp (-4 * x)) := by
      intro s hs
      rw [uIoc_of_le ht.2] at hs
      have hsI : s ∈ Icc 0 K := ⟨ht.1.trans hs.1.le, hs.2⟩
      obtain ⟨h5, h6⟩ := h4 s ⟨hs.1.le, hs.2⟩
      have h7 : |∫ g, (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
          * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂gaussianReal 0 1|
          ≤ 2 * C ^ 2 * (Real.exp (8 * K) * Real.exp (-4 * x)) := by
        have h8 := norm_integral_le_of_norm_le (h5.const_mul (2 * C ^ 2))
          (f := fun g => (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
            * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
          (Eventually.of_forall fun g => by
            set y := x + (∫ q in t..s, distFun ρ q) + √(s - t) * g
            have hu := abs_lt.1 (sol.abs_u_lt s hsI y)
            have hV0 := sol.V_pos s hsI y
            have hV1 := sol.V_le s hsI y
            have hv := sol.one_sub_u_le s hsI y
            have hq : Real.exp (-4 * y) = Real.exp (-2 * y) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [← hC] at hv
            have hv0 : 0 < 1 - u s y := by linarith
            rw [Real.norm_eq_abs, abs_of_pos (mul_pos hv0 hV0), hq]
            calc (1 - u s y) * V s y ≤ (1 - u s y) * (2 * (1 - u s y)) := by
                  refine mul_le_mul_of_nonneg_left (hV1.trans ?_) hv0.le
                  nlinarith
              _ = 2 * (1 - u s y) ^ 2 := by ring
              _ ≤ 2 * (C * Real.exp (-2 * y)) ^ 2 := by gcongr
              _ = _ := by ring)
        rw [Real.norm_eq_abs, integral_const_mul] at h8
        exact h8.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (distFun_nonneg s)]
      calc _ ≤ 1 * (2 * C ^ 2 * (Real.exp (8 * K) * Real.exp (-4 * x))) :=
            mul_le_mul (distFun_le_one s) h7 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [ht.1]
  rw [step1Formula hK sol t ht x, ← hA]
  set T1 := ∫ g, (1 - u K (x + A + √(K - t) * g)) ∂gaussianReal 0 1
  set T2 := ∫ s in t..K, distFun ρ s * ∫ g,
      (1 - u s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g))
        * V s (x + (∫ q in t..s, distFun ρ q) + √(s - t) * g) ∂gaussianReal 0 1
  calc |T1 + T2 - cOne K ρ t * Real.exp (-2 * x)|
      = |(T1 - cOne K ρ t * Real.exp (-2 * x)) + T2| := by congr 1; ring
    _ ≤ 2 * (Real.exp (8 * K) * Real.exp (-4 * x))
        + 2 * C ^ 2 * (Real.exp (8 * K) * Real.exp (-4 * x)) * K :=
        (abs_add_le _ _).trans (add_le_add hT hI)
    _ = _ := by ring

end KacSpinGlass.General
