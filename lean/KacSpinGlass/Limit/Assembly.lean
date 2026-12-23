-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblyTransfer

/-!
# From a cavity system to the cascade law

`hasCascadeLaw_of_cavity`: let the vectors be i.i.d. draws from the random law `G`, reweighted by
`exp (β² (1 - ‖v‖²) / 2) cosh Y(v)`, let the magnetizations `tanh Y(v)` satisfy the relations of
`IsSpinSystem`, and let `E ⟪v 0, v 1⟫² = ∫ t² dμ`. Then all vectors lie on the sphere `‖v‖² = Q`,
and the overlap array has the Ghirlanda–Guerra law for `μ`, is ultrametric, and has consistent
signs.

The proof: the norms are at least `Q` and take countably many values (`ae_sq_norm_mem`); on each
sphere of positive mass the cascade law holds (`cascade_sphereLaw`), so overlaps are at most `Q`
there, and the radius is `Q` (`radius_eq`); so the law is the one on the sphere of radius `Q`.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## Change of scale -/

section Scale

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure (α × (ℕ → E))} {β S : ℝ} {μ : Measure ℝ}

/-- A block of the overlap array from a block of the covariance array. -/
noncomputable def unscale (n : ℕ) (β : ℝ) (x : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if (i : ℕ) = j then 1 else x i j / β ^ 2

theorem measurable_unscale (n : ℕ) (β : ℝ) : Measurable (unscale n β) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  by_cases h : (i : ℕ) = j
  · simp only [unscale, h, ite_true]
    exact measurable_const
  · simp only [unscale, h, ite_false]
    have hij : Measurable fun x : Fin n → Fin n → ℝ => x i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact hij.div_const _

theorem unscale_covArr (hβ : 0 < β) (n : ℕ) (v : ℕ → E) :
    unscale n β (block n (covArr β S v)) = block n (gram v) := by
  funext i j
  by_cases h : (i : ℕ) = j
  · simp only [unscale, block, gram, h, ite_true]
  · simp only [unscale, block, h, ite_false]
    rw [covArr, gramK_ne h, gram_ne h, mul_div_cancel_left₀ _ (pow_pos hβ 2).ne']

theorem covArr_ne (β S : ℝ) (v : ℕ → E) {i j : ℕ} (h : i ≠ j) :
    covArr β S v i j = β ^ 2 * gram v i j := by
  rw [covArr, gramK_ne h, gram_ne h]

theorem abs_covArr_ne (β S : ℝ) (v : ℕ → E) {i j : ℕ} (h : i ≠ j) :
    |covArr β S v i j| = β ^ 2 * |gram v i j| := by
  rw [covArr_ne β S v h, abs_mul, abs_of_nonneg (sq_nonneg β)]

/-- The cascade law for the covariance array is the cascade law for the overlap array. -/
theorem HasCascadeLaw.of_covArr (hβ : 0 < β)
    (H : HasCascadeLaw P (fun p => covArr β S p.2) (covTime β μ)) :
    HasCascadeLaw P (fun p => gram p.2) μ where
  gg n hn Φ hΦ hb h hh hhb := by
    have hβ2 : β ^ 2 ≠ 0 := (pow_pos hβ 2).ne'
    have key := H.gg n hn (fun x => Φ (unscale n β x)) (hΦ.comp (measurable_unscale n β))
      (hb.imp fun B hB x => hB _) (fun t => h (t / β ^ 2)) (hh.comp (measurable_id.div_const _))
      (hhb.imp fun B hB x => hB _)
    have hρ : ∫ t, h (t / β ^ 2) ∂covTime β μ = ∫ t, h t ∂μ := by
      have hm : Measurable fun t => h (t / β ^ 2) := hh.comp (measurable_id.div_const _)
      rw [covTime, integral_map (φ := fun q => β ^ 2 * q) (by fun_prop) hm.aestronglyMeasurable]
      simp only [mul_div_cancel_left₀ _ hβ2]
    have hT : ∀ (v : ℕ → E) (j : ℕ), 1 ≤ j → h (|covArr β S v 0 j| / β ^ 2) = h |gram v 0 j| :=
      fun v j hj => by rw [abs_covArr_ne β S v (by omega), mul_div_cancel_left₀ _ hβ2]
    have hsum : ∀ v : ℕ → E, ∑ j ∈ Finset.Ico 1 n, h (|covArr β S v 0 j| / β ^ 2)
        = ∑ j ∈ Finset.Ico 1 n, h |gram v 0 j| := fun v =>
      Finset.sum_congr rfl fun j hj => hT v j (Finset.mem_Ico.1 hj).1
    simpa only [unscale_covArr hβ, hρ, hT _ n hn, hsum] using key
  ultra := by
    filter_upwards [H.ultra] with p hp i j k hij hik hjk
    have h := hp i j k hij hik hjk
    rw [abs_covArr_ne β S _ hij, abs_covArr_ne β S _ hik, abs_covArr_ne β S _ hjk,
      ← mul_min_of_nonneg _ _ (sq_nonneg β)] at h
    exact le_of_mul_le_mul_left h (pow_pos hβ 2)
  sign := by
    have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
    filter_upwards [H.sign] with p hp i j k hij hik hjk h1 h2
    have h := hp i j k hij hik hjk
    rw [covArr_ne β S _ hij, covArr_ne β S _ hik, covArr_ne β S _ hjk] at h
    simp only [sign_mul, sign_pos hβ2, one_mul] at h
    obtain ⟨h3, h4⟩ := h (mul_ne_zero hβ2.ne' h1) (mul_ne_zero hβ2.ne' h2)
    exact ⟨right_ne_zero_of_mul h3, h4⟩

end Scale

/-! ## The cavity system -/

section Cavity

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {γ : Measure Γ} {β S Q : ℝ} {Y : E → Γ → ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ}
  {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)}
  {C : ℝ → ℝ → ℝ → ℝ}

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  refine h.congr_deriv ?_
  have hc := (Real.cosh_pos x).ne'
  field_simp

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

variable (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
include hY hG

theorem integrable_field_mul_tanh :
    Integrable (fun p : (Ω₀ × Γ) × (ℕ → E) => Y (p.2 0) p.1.2 * Real.tanh (Y (p.2 0) p.1.2))
      (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas) := by
  have hm := measurable_fieldAt (Ω₀ := Ω₀) hY (0 : ℕ)
  refine (exp_moment hG (isTiltWeight_radial β) hY 1 0).mono'
    (hm.mul (measurable_tanh.comp hm)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul]
  have h1 := (Real.abs_tanh_lt_one (Y (p.2 0) p.1.2)).le
  have h2 := Real.add_one_le_exp |Y (p.2 0) p.1.2|
  nlinarith [abs_nonneg (Y (p.2 0) p.1.2), abs_nonneg (Real.tanh (Y (p.2 0) p.1.2))]

/-- The integration by parts with one label and `f = tanh`. -/
theorem integral_field_mul_tanh :
    ∫ p, Y (p.2 0) p.1.2 * Real.tanh (Y (p.2 0) p.1.2)
        ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas
      = β ^ 2 * ∫ p, (‖p.2 0‖ ^ 2 - ⟪p.2 0, p.2 1⟫ *
          (Real.tanh (Y (p.2 0) p.1.2) * Real.tanh (Y (p.2 1) p.1.2)))
          ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas := by
  have hgr : ∃ D c : ℝ, ∀ x : ℝ,
      |Real.tanh x| + |1 - Real.tanh x ^ 2| ≤ D * Real.exp (c * |x|) := by
    refine ⟨2, 0, fun x => ?_⟩
    have h1 := (Real.abs_tanh_lt_one x).le
    have h2 : |1 - Real.tanh x ^ 2| ≤ 1 := abs_le.2
      ⟨by nlinarith [Real.tanh_sq_lt_one x], by nlinarith [sq_nonneg (Real.tanh x)]⟩
    rw [zero_mul, Real.exp_zero]
    linarith
  have h := cavity_ibp hG (isTiltWeight_radial β) hY (n := 1) 0 0 (F := fun _ => 1)
    measurable_const ⟨1, fun _ => by simp⟩ (f := Real.tanh) (f' := fun x => 1 - Real.tanh x ^ 2)
    hasDerivAt_tanh (by have := continuous_tanh; fun_prop) hgr
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) (h.trans
    (congrArg _ (integral_congr_ae (Eventually.of_forall fun p => ?_))))
  · exact (one_mul _).symm
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Finset.sum_singleton,
      Nat.cast_one, one_mul, real_inner_self_eq_norm_sq]
    ring

variable (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
  (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
    IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
      (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
include hs hspin

/-- The norms of the cavity system. -/
theorem ae_tilt_sq_norm_mem
    (henergy : ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas
      = ∫ t, t ^ 2 ∂μ) :
    ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q,
      ‖v‖ ^ 2 ∈ {S | S ∈ Icc Q 1 ∧ c₁ 2 S = S} := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have hX : Measurable fun p : (Ω₀ × Γ) × E => Y p.2 p.1.2 := by
    have h : Measurable fun p : (Ω₀ × Γ) × E => ((p.2, p.1.2) : E × Γ) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    exact hY.meas.comp h
  have he : cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas = sampleLaw (Q₀.prod γ)
      (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas) := rfl
  have h1 := integrable_field_mul_tanh hY hG
  have h2 := integral_field_mul_tanh hY hG
  rw [he] at h1 h2 henergy
  exact ae_sq_norm_mem (X := fun q v => Y v q.2) hs hspin hX h1 h2 henergy

/-- The cascade law on every sphere of positive mass. -/
theorem cascade_sphereLaw (hS : S ∈ Icc Q 1) (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) :
    HasCascadeLaw (sphereLaw G Q₀ hY S) (fun p => covArr β S p.2) (covTime β μ) := by
  have := hY.prob
  have := isProbabilityMeasure_condEnv (measurableSet_sphereSet (E := E) S) hpos
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have := isMarkovKernel_tiltKernel (condKernel G (measurableSet_sphereSet S))
    (isTiltWeight_one (E := E)) hY.meas
  refine (isSphereSystem_sphereLaw hY hs hS hG hspin hpos).cascade hs hS
    (continuousOn_c₂ hspin hS.2) ?_
  refine isExchArray_gramK (sq_nonneg β)
    (mul_nonneg (sq_nonneg β) (hs.top_mem.1.le.trans hS.1)) ?_
  filter_upwards [ae_sphere_tilt hY hS.2 hpos] with q hq
  filter_upwards [hq] with v hv
  rw [hv]

/-- **A sphere of positive mass has radius `Q`.** -/
theorem radius_eq (hS : S ∈ Icc Q 1) (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) : S = Q := by
  have := hY.prob
  have := isProbabilityMeasure_condEnv (measurableSet_sphereSet (E := E) S) hpos
  have hκ := isMarkovKernel_tiltKernel (condKernel G (measurableSet_sphereSet S))
    (isTiltWeight_one (E := E)) hY.meas
  have hP : IsProbabilityMeasure (sphereLaw G Q₀ hY S) :=
    isProbabilityMeasure_cavityLaw isTiltWeight_one hY.meas
  have hβ : 0 < β ^ 2 := pow_pos hs.beta_pos 2
  refine le_antisymm ?_ hS.1
  let h : ℝ → ℝ := (Ioi (β ^ 2 * Q)).indicator 1
  have hh : Measurable h := measurable_one.indicator measurableSet_Ioi
  have hh1 : ∀ x, |h x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Ioi (β ^ 2 * Q)
    · simp only [h, indicator_of_mem hx, Pi.one_apply, abs_one, le_refl]
    · simp only [h, indicator_of_notMem hx, abs_zero, zero_le_one]
  have hh0 : ∀ x, 0 ≤ h x := indicator_nonneg fun _ _ => zero_le_one
  have hρ : ∫ t, h t ∂covTime β μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [IsSphereSystem.covTime_mem hs ⟨le_rfl, hs.top_mem.2⟩] with t ht
    exact indicator_of_notMem (not_lt.2 ht.2) _
  have key := (cascade_sphereLaw hY hG hs hspin hS hpos).gg 1 le_rfl (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩ h hh ⟨1, hh1⟩
  simp only [Finset.Ico_self, Finset.sum_empty, hρ, one_mul, add_zero, integral_zero,
    Nat.cast_one] at key
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => h |covArr β S p.2 0 1| :=
    hh.comp (continuous_abs.measurable.comp (IsSphereSystem.measurable_level _ _ 0 1))
  have hae := (integral_eq_zero_iff_of_nonneg (fun p => hh0 _)
    (Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => hh1 _))).1 key
  refine le_of_inner_le (P := (condEnv G Q₀ (sphereSet E S)).prod γ) (ae_sphere_tilt hY hS.2 hpos)
    (hae.mono fun p hp => ?_)
  by_contra! hlt
  have hmem : |covArr β S p.2 0 1| ∈ Ioi (β ^ 2 * Q) := by
    rw [abs_covArr_ne β S _ zero_ne_one, gram_ne zero_ne_one]
    exact mul_lt_mul_of_pos_left (hlt.trans_le (le_abs_self _)) hβ
  have h1 : h |covArr β S p.2 0 1| = 1 := indicator_of_mem hmem _
  exact one_ne_zero (h1.symm.trans hp)

/-- **All vectors lie on the sphere `‖v‖² = Q`.** -/
theorem ae_tilt_sq_norm_eq
    (henergy : ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas
      = ∫ t, t ^ 2 ∂μ) :
    ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q,
      ‖v‖ ^ 2 = Q := by
  have := hY.prob
  have hD := hs.countable_fixed
  have hnull : ∀ᵐ q ∂Q₀.prod γ, ∀ S ∈ {S | S ∈ Icc Q 1 ∧ c₁ 2 S = S}, S ≠ Q →
      tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q (sphereSet E S) = 0 := by
    refine (ae_ball_iff hD).2 fun S hS => ?_
    by_cases hSQ : S = Q
    · exact Eventually.of_forall fun q h => absurd hSQ h
    have h0 : Q₀ {ω | G ω (sphereSet E S) ≠ 0} = 0 := by
      by_contra h
      exact hSQ (radius_eq hY hG hs hspin hS.1 h)
    have h1 : ∀ᵐ ω ∂Q₀, G ω (sphereSet E S) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
      by_contra h
      exact hω h
    have h2 : ∀ᵐ q ∂Q₀.prod γ, G q.1 (sphereSet E S) = 0 :=
      Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [h2, tilt_null_iff hG (isTiltWeight_radial β) hY (measurableSet_sphereSet S)]
      with q hq hq' _
    exact hq'.2 hq
  filter_upwards [ae_tilt_sq_norm_mem hY hG hs hspin henergy, hnull] with q hq hq'
  have h3 : ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q,
      ∀ S ∈ {S | S ∈ Icc Q 1 ∧ c₁ 2 S = S}, S ≠ Q → ‖v‖ ^ 2 ≠ S := by
    refine (ae_ball_iff hD).2 fun S hS => ?_
    by_cases hSQ : S = Q
    · exact Eventually.of_forall fun v h => absurd hSQ h
    · exact (measure_eq_zero_iff_ae_notMem.1 (hq' S hS hSQ)).mono fun v hv _ => hv
  filter_upwards [hq, h3] with v hv hv'
  by_contra h
  exact hv' _ hv h rfl

end Cavity

/-! ## The restriction to a sphere of full mass changes nothing -/

section Full

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {γ : Measure Γ} {β Q : ℝ} {Y : E → Γ → ℝ}

theorem cond_eq_self {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) (h : ∀ᵐ x ∂ν, x ∈ A) : ProbabilityTheory.cond ν A = ν := by
  have h1 : ν A = 1 := (prob_compl_eq_zero_iff hA).1 h
  rw [ProbabilityTheory.cond, h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem h]

variable (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
  (hfull : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas
    hY.meas q, ‖v‖ ^ 2 = Q)
include hG hfull

/-- Almost every environment gives positive mass to the sphere. -/
theorem ae_sphere_ne_zero : ∀ᵐ ω ∂Q₀, G ω (sphereSet E Q) ≠ 0 := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have h : ∀ᵐ q ∂Q₀.prod γ, G q.1 (sphereSet E Q) ≠ 0 := by
    filter_upwards [hfull, tilt_null_iff hG (isTiltWeight_radial β) hY
      (measurableSet_sphereSet (E := E) Q)] with q hq hq' h0
    have h1 := (prob_compl_eq_zero_iff (measurableSet_sphereSet (E := E) Q)).1 hq
    exact one_ne_zero (h1.symm.trans (hq'.2 h0))
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  exact hω.exists.choose_spec

theorem sphereLaw_eq_cavityLaw :
    sphereLaw G Q₀ hY Q = cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have := isMarkovKernel_tiltKernel (condKernel G (measurableSet_sphereSet Q))
    (isTiltWeight_one (E := E)) hY.meas
  have hB := measurableSet_sphereSet (E := E) Q
  have henv : condEnv G Q₀ (sphereSet E Q) = Q₀ :=
    cond_eq_self (measurableSet_posMass hB) (ae_sphere_ne_zero hY hG hfull)
  have hk := ae_tiltKernel_cond hG (isTiltWeight_radial β) hY hB radial_of_mem
  rw [henv] at hk
  change (condEnv G Q₀ (sphereSet E Q)).prod γ ⊗ₘ iidKernel (tiltKernel (condKernel G hB)
      (fun _ : E => (1 : ℝ)) Y isTiltWeight_one.meas hY.meas)
    = Q₀.prod γ ⊗ₘ iidKernel (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
  rw [henv]
  refine Measure.compProd_congr ?_
  filter_upwards [hk, hfull] with q hq hq'
  rw [iidKernel_apply, iidKernel_apply]
  simp only [hq.2, cond_eq_self hB hq']

end Full

end KacSpinGlass.Limit.Assembly

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set Assembly
open scoped RealInnerProductSpace

/-! ## The main theorem -/

/-- **From a cavity system to the cascade law.** -/
theorem hasCascadeLaw_of_cavity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω₀ Γ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} {β Q : ℝ} {Y : E → Γ → ℝ}
    (hY : IsGaussField β γ Y) (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ}
    {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}
    (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
    (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
    (henergy : ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas
      = ∫ t, t ^ 2 ∂μ) :
    IsExchArray 1 (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas) (fun p => gram p.2)
      ∧ HasCascadeLaw (cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas) (fun p => gram p.2) μ
      ∧ ∀ᵐ p ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas, ∀ i, ‖p.2 i‖ ^ 2 = Q := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have hfull := ae_tilt_sq_norm_eq hY hG hs hspin henergy
  refine ⟨?_, ?_, ?_⟩
  · rw [gram_eq_gramK]
    refine isExchArray_gramK zero_le_one zero_le_one ?_
    filter_upwards [hspin.ball] with q hq
    filter_upwards [hq] with v hv
    rw [one_mul]
    exact (sq_norm_mem hv).2
  · have hpos : Q₀ {ω | G ω (sphereSet E Q) ≠ 0} ≠ 0 := fun h0 => by
      obtain ⟨ω, h1, h2⟩ := ((ae_sphere_ne_zero hY hG hfull).and
        (measure_eq_zero_iff_ae_notMem.1 h0)).exists
      exact h2 h1
    have h := cascade_sphereLaw hY hG hs hspin ⟨le_rfl, hs.top_mem.2⟩ hpos
    rw [sphereLaw_eq_cavityLaw hY hG hfull] at h
    exact Assembly.HasCascadeLaw.of_covArr hs.beta_pos h
  · exact ae_sampleLaw_of_ae (C := fun _ v => ‖v‖ ^ 2 = Q)
      (measurableSet_eq_fun (by fun_prop) measurable_const) hfull

end KacSpinGlass.Limit
