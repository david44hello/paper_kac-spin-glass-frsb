-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblyCavity

/-!
# The restricted cavity system satisfies `IsSphereSystem`

* `cut_identity`: the moments of two magnetizations under the restricted law, with the cutoff
  `w ≥ ϑ` for the mass `w` of the sphere;
* `integral_eq_of_cut`: removal of the cutoff;
* `isSphereSystem_sphereLaw`: the restricted law has all the properties used on one sphere.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## The cutoff -/

section Cut

/-- The cutoff `1{w ≥ ϑ}`. -/
noncomputable def massCut (ϑ w : ℝ) : ℝ := if ϑ ≤ w then 1 else 0

theorem measurable_massCut (ϑ : ℝ) : Measurable (massCut ϑ) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem abs_massCut_le (ϑ w : ℝ) : |massCut ϑ w| ≤ 1 := by
  rw [massCut]
  split_ifs <;> simp

theorem abs_massCut_mul_inv_le {ϑ : ℝ} (hϑ : 0 < ϑ) (w : ℝ) (n : ℕ) :
    |massCut ϑ w * w⁻¹ ^ n| ≤ ϑ⁻¹ ^ n := by
  rw [massCut]
  split_ifs with h
  · have hw : 0 < w := hϑ.trans_le h
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hϑ h) n
  · rw [zero_mul, abs_zero]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g w : Ω → ℝ}

theorem tendsto_integral_cut (hf : AEStronglyMeasurable f P) (hb : ∃ B, ∀ ω, |f ω| ≤ B)
    (hw : AEMeasurable w P) (hpos : ∀ᵐ ω ∂P, 0 < w ω) :
    Tendsto (fun m : ℕ => ∫ ω, f ω * massCut (1 / ((m : ℝ) + 1)) (w ω) ∂P) atTop
      (𝓝 (∫ ω, f ω ∂P)) := by
  obtain ⟨B, hB⟩ := hb
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun m => hf.mul ((measurable_massCut _).comp_aemeasurable hw).aestronglyMeasurable)
    (integrable_const B) (fun m => Eventually.of_forall fun ω => ?_) ?_
  · rw [norm_mul]
    exact (mul_le_mul (hB ω) (abs_massCut_le _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hB ω))).trans_eq (mul_one B)
  · filter_upwards [hpos] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hω]
      with m hm
    rw [massCut, ite_eq_left hm, mul_one]

/-- Two integrals agree if they agree with every cutoff. -/
theorem integral_eq_of_cut (hf : AEStronglyMeasurable f P) (hfb : ∃ B, ∀ ω, |f ω| ≤ B)
    (hg : AEStronglyMeasurable g P) (hgb : ∃ B, ∀ ω, |g ω| ≤ B)
    (hw : AEMeasurable w P) (hpos : ∀ᵐ ω ∂P, 0 < w ω)
    (h : ∀ ϑ : ℝ, 0 < ϑ → ∫ ω, f ω * massCut ϑ (w ω) ∂P = ∫ ω, g ω * massCut ϑ (w ω) ∂P) :
    ∫ ω, f ω ∂P = ∫ ω, g ω ∂P :=
  tendsto_nhds_unique (tendsto_integral_cut hf hfb hw hpos)
    ((tendsto_integral_cut hg hgb hw hpos).congr fun m => (h _ (by positivity)).symm)

end Cut

section Transfer

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {γ : Measure Γ} {β S Q : ℝ} {Y : E → Γ → ℝ}

/-- The block of the array `gramK K c` as a function of the first `n` vectors. -/
noncomputable def gramBlk {n : ℕ} (K c : ℝ) (x : Fin n → E) : Fin n → Fin n → ℝ :=
  fun a b => if (a : ℕ) = b then K else c * ⟪x a, x b⟫

theorem measurable_gramBlk {n : ℕ} (K c : ℝ) :
    Measurable (gramBlk K c : (Fin n → E) → Fin n → Fin n → ℝ) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  by_cases h : (a : ℕ) = b
  · simp only [gramBlk, h, ite_true]
    exact measurable_const
  · simp only [gramBlk, h, ite_false]
    exact (Measurable.inner (measurable_pi_apply a) (measurable_pi_apply b)).const_mul c

/-- The block of `covArr` as a function of the overlap array. -/
noncomputable def covOf (n : ℕ) (β S : ℝ) (R : Arr) : Fin n → Fin n → ℝ :=
  fun a b => if (a : ℕ) = b then β ^ 2 * S else β ^ 2 * R a b

theorem measurable_covOf (n : ℕ) (β S : ℝ) : Measurable (covOf n β S) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  by_cases h : (a : ℕ) = b
  · simp only [covOf, h, ite_true]
    exact measurable_const
  · simp only [covOf, h, ite_false]
    have hab : Measurable fun R : Arr => R a b :=
      (measurable_pi_apply (b : ℕ)).comp (measurable_pi_apply (a : ℕ))
    exact hab.const_mul _

theorem covOf_gram (n : ℕ) (β S : ℝ) (v : ℕ → E) :
    covOf n β S (gram v) = block n (covArr β S v) := by
  funext a b
  by_cases h : (a : ℕ) = b
  · simp only [covOf, block, gramK, h, ite_true]
  · simp only [covOf, block, gramK, gram, h, ite_false]

/-- The law of the system restricted to the sphere `‖v‖² = S`. -/
noncomputable abbrev sphereLaw (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q₀ : Measure Ω₀)
    (hY : IsGaussField β γ Y) (S : ℝ) : Measure ((Ω₀ × Γ) × (ℕ → E)) :=
  cavityLaw (condKernel G (measurableSet_sphereSet S)) (condEnv G Q₀ (sphereSet E S)) γ
    isTiltWeight_one hY.meas

variable {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ}
  {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ} {n : ℕ}
  {Φ : (Fin n → Fin n → ℝ) → ℝ} (hY : IsGaussField β γ Y)
include hY

theorem measurable_fieldAt {ι : Type*} (a : ι) :
    Measurable fun p : (Ω₀ × Γ) × (ι → E) => Y (p.2 a) p.1.2 := by
  have h : Measurable fun p : (Ω₀ × Γ) × (ι → E) => ((p.2 a, p.1.2) : E × Γ) :=
    ((measurable_pi_apply a).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  exact hY.meas.comp h

/-- The test function of the full system. -/
theorem exists_sphereTest (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B)
    (hball : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ v ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas
      hY.meas q, ‖v‖ ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ Φ' : Arr → ℝ, Measurable Φ' ∧ (∃ B, ∀ R, |Φ' R| ≤ B) ∧
      ∀ᵐ p ∂cavityLaw G Q₀ γ (isTiltWeight_radial β) hY.meas, Φ' (gram p.2)
        = Φ (block n (covArr β S p.2)) * (∏ l : Fin n, sphereInd S (p.2 l)) *
          (massCut ϑ (sphereMass G hY S p.1) * (sphereMass G hY S p.1)⁻¹ ^ n) := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  obtain ⟨N, hN, hNe⟩ := norm_measurable hball
  obtain ⟨w, hw, hwe⟩ := sphere_mass_measurable hball S
  obtain ⟨B, hB⟩ := hb
  let I : Arr → ℝ := fun R => ∏ l : Fin n, if N R l = S then 1 else 0
  have hI : Measurable I := Finset.measurable_prod _ fun l _ => Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply (l : ℕ)).comp hN) measurable_const)
    measurable_const measurable_const
  have hI1 : ∀ R, |I R| ≤ 1 := fun R => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => by split_ifs <;> simp
  refine ⟨fun R => Φ (covOf n β S R) * I R * (massCut ϑ (w R) * (w R)⁻¹ ^ n),
    ((hΦ.comp (measurable_covOf n β S)).mul hI).mul
      (((measurable_massCut ϑ).comp hw).mul (hw.inv.pow_const n)),
    ⟨B * 1 * ϑ⁻¹ ^ n, fun R => ?_⟩, ?_⟩
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hB _) (hI1 R) (abs_nonneg _) hB0)
      (abs_massCut_mul_inv_le hϑ _ n) (abs_nonneg _) (by positivity)
  · filter_upwards [hNe, hwe] with p hp hp'
    have h1 : w (gram p.2) = sphereMass G hY S p.1 := hp'
    have h2 : I (gram p.2) = ∏ l : Fin n, sphereInd S (p.2 l) :=
      Finset.prod_congr rfl fun l _ => by rw [hp, sphereInd_eq_ite]
    rw [covOf_gram, h1, h2]

omit hY in
theorem radial_of_mem : ∀ v ∈ sphereSet E S, radial β v = Real.exp (β ^ 2 * (1 - S) / 2) :=
  fun v hv => by rw [radial, show ‖v‖ ^ 2 = S from hv]

/-- The moments under the restricted law, with the cutoff. -/
theorem cut_identity (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1)
    (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
    (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B)
    (i j : Fin n) (k l : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ r, |f r| ≤ 1)
    (hfe : ∀ r, |r| ≤ S → f r = ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S r)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∫ p, Φ (block n (covArr β S p.2)) *
        (Real.tanh (Y (p.2 i) p.1.2) ^ k * Real.tanh (Y (p.2 j) p.1.2) ^ l) *
        massCut ϑ (sphereMass G hY S p.1) ∂sphereLaw G Q₀ hY S
      = ∫ p, Φ (block n (covArr β S p.2)) * f (gramK S 1 p.2 i j) *
        massCut ϑ (sphereMass G hY S p.1) ∂sphereLaw G Q₀ hY S := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have hB := measurableSet_sphereSet (E := E) S
  obtain ⟨Φ', hΦ', hb', he⟩ := exists_sphereTest (S := S) hY hΦ hb hspin.ball hϑ
  have hYm := measurable_fieldAt (Ω₀ := Ω₀) (ι := Fin n) hY
  have hcm : Measurable fun p : (Ω₀ × Γ) × (Fin n → E) => massCut ϑ (sphereMass G hY S p.1) :=
    (measurable_massCut ϑ).comp ((measurable_sphereMass hY).comp measurable_fst)
  have hΦm : ∀ K c : ℝ, Measurable fun p : (Ω₀ × Γ) × (Fin n → E) => Φ (gramBlk K c p.2) :=
    fun K c => hΦ.comp ((measurable_gramBlk K c).comp measurable_snd)
  have hbd : ∀ {t : ℝ} (x : Fin n → Fin n → ℝ) (w : ℝ), |t| ≤ 1 →
      |Φ x * t * massCut ϑ w| ≤ hb.choose := fun {t} x w ht => by
    have h0 := hb.choose_spec x
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul h0 ht (abs_nonneg _) ((abs_nonneg _).trans h0)
    exact (mul_le_mul h1 (abs_massCut_le ϑ w) (abs_nonneg _)
      (by simpa using (abs_nonneg _).trans h0)).trans_eq (by ring)
  have hn : 1 ≤ n := i.pos
  have e₁ := sphere_restrict_repaired (n := n) hG (isTiltWeight_radial β) hY hB radial_of_mem hn
    (F := fun q x => Φ (gramBlk (β ^ 2 * S) (β ^ 2) x) *
      (Real.tanh (Y (x i) q.2) ^ k * Real.tanh (Y (x j) q.2) ^ l) *
      massCut ϑ (sphereMass G hY S q))
    (((hΦm _ _).mul (((measurable_tanh.comp (hYm i)).pow_const k).mul
      ((measurable_tanh.comp (hYm j)).pow_const l))).mul hcm)
    ⟨_, fun q x => hbd _ _ (abs_tanh_mul_le k l _ _)⟩
  have e₂ := sphere_restrict_repaired (n := n) hG (isTiltWeight_radial β) hY hB radial_of_mem hn
    (F := fun q x => Φ (gramBlk (β ^ 2 * S) (β ^ 2) x) * f (gramBlk S 1 x i j) *
      massCut ϑ (sphereMass G hY S q))
    (((hΦm _ _).mul (hf.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_gramBlk S 1).comp measurable_snd))))).mul hcm)
    ⟨_, fun q x => hbd _ _ (hf1 _)⟩
  have hc : Q₀.real {ω | G ω (sphereSet E S) ≠ 0} ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hpos, measure_ne_top _ _⟩
  refine mul_left_cancel₀ hc (e₁.trans (Eq.trans ?_ e₂.symm))
  refine Eq.trans (integral_congr_ae ?_)
    ((moment_sphere hspin hs hS hΦ' hb' i j k l).trans (integral_congr_ae ?_))
  · filter_upwards [he] with p hp
    have h0 := prod_sphereInd_mul S (fun a : Fin n => p.2 a) i j
    rw [hp]
    change Φ (block n (covArr β S p.2)) * _ * _ * (∏ l : Fin n, sphereInd S (p.2 l))
      * (sphereMass G hY S p.1)⁻¹ ^ n = _
    linear_combination (-(Φ (block n (covArr β S p.2)) *
      (Real.tanh (Y (p.2 i) p.1.2) ^ k * Real.tanh (Y (p.2 j) p.1.2) ^ l) *
      massCut ϑ (sphereMass G hY S p.1) * (sphereMass G hY S p.1)⁻¹ ^ n)) * h0
  · filter_upwards [he] with p hp
    have h0 := prod_sphereInd_mul S (fun a : Fin n => p.2 a) i j
    have h1 : sphereInd S (p.2 i) * sphereInd S (p.2 j) * f (gramK S 1 p.2 i j)
        = sphereInd S (p.2 i) * sphereInd S (p.2 j) *
          ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (gramK S 1 p.2 i j) := by
      by_cases hi : ‖p.2 i‖ ^ 2 = S
      · by_cases hj : ‖p.2 j‖ ^ 2 = S
        · rw [hfe _ (abs_level_le_of_mem hi hj)]
        · rw [sphereInd_of_notMem hj, mul_zero, zero_mul, zero_mul]
      · rw [sphereInd_of_notMem hi, zero_mul, zero_mul, zero_mul]
    rw [hp]
    change _ = Φ (block n (covArr β S p.2)) * f (gramK S 1 p.2 i j) * _ *
      (∏ l : Fin n, sphereInd S (p.2 l)) * (sphereMass G hY S p.1)⁻¹ ^ n
    linear_combination (Φ (block n (covArr β S p.2)) * f (gramK S 1 p.2 i j) *
      massCut ϑ (sphereMass G hY S p.1) * (sphereMass G hY S p.1)⁻¹ ^ n) * h0
      - (Φ (block n (covArr β S p.2)) * (∏ l : Fin n, sphereInd S (p.2 l)) *
        massCut ϑ (sphereMass G hY S p.1) * (sphereMass G hY S p.1)⁻¹ ^ n) * h1

/-- **The moments of two magnetizations under the restricted law.** -/
theorem moments_sphereLaw (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1)
    (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
    (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0)
    (hball : ∀ᵐ p ∂sphereLaw G Q₀ hY S, ∀ a, ‖p.2 a‖ ^ 2 = S)
    (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B) (i j : Fin n) (k l : ℕ) :
    ∫ p, Φ (block n (covArr β S p.2)) *
        (Real.tanh (Y (p.2 i) p.1.2) ^ k * Real.tanh (Y (p.2 j) p.1.2) ^ l) ∂sphereLaw G Q₀ hY S
      = ∫ p, Φ (block n (covArr β S p.2)) *
        ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (gramK S 1 p.2 i j)
          ∂sphereLaw G Q₀ hY S := by
  have := hY.prob
  have := isProbabilityMeasure_condEnv (measurableSet_sphereSet (E := E) S) hpos
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have hprob : IsProbabilityMeasure (sphereLaw G Q₀ hY S) :=
    isProbabilityMeasure_cavityLaw isTiltWeight_one hY.meas
  obtain ⟨f, hf, hf1, hfe⟩ := exists_pairMoment hs hS (continuousOn_c₂ hspin hS.2) k l
  obtain ⟨B, hB⟩ := hb
  have hbd : ∀ (x : Fin n → Fin n → ℝ) (t : ℝ), |t| ≤ 1 → |Φ x * t| ≤ B := fun x t ht => by
    rw [abs_mul]
    exact (mul_le_mul (hB x) ht (abs_nonneg _) ((abs_nonneg _).trans (hB x))).trans_eq (mul_one B)
  have hYm := measurable_fieldAt (Ω₀ := Ω₀) (ι := ℕ) hY
  have hΦm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => Φ (block n (covArr β S p.2)) :=
    hΦ.comp (IsSphereSystem.measurable_blockArr n _ _)
  refine (integral_eq_of_cut (P := sphereLaw G Q₀ hY S) (w := fun p => sphereMass G hY S p.1)
    (f := fun p => Φ (block n (covArr β S p.2)) *
      (Real.tanh (Y (p.2 i) p.1.2) ^ k * Real.tanh (Y (p.2 j) p.1.2) ^ l))
    (g := fun p => Φ (block n (covArr β S p.2)) * f (gramK S 1 p.2 i j))
    (hΦm.mul (((measurable_tanh.comp (hYm i)).pow_const k).mul
      ((measurable_tanh.comp (hYm j)).pow_const l))).aestronglyMeasurable
    ⟨B, fun p => hbd _ _ (abs_tanh_mul_le k l _ _)⟩
    (hΦm.mul (hf.comp (IsSphereSystem.measurable_level S 1 i j))).aestronglyMeasurable
    ⟨B, fun p => hbd _ _ (hf1 _)⟩ ((measurable_sphereMass hY).comp measurable_fst).aemeasurable
    (ae_sphereMass_pos hY hG hpos) fun ϑ hϑ =>
      cut_identity hY hs hS hG hspin hpos hΦ ⟨B, hB⟩ i j k l hf hf1 hfe hϑ).trans ?_
  refine integral_congr_ae (hball.mono fun p hp => ?_)
  simp only [hfe _ (abs_level_le_of_mem (hp i) (hp j))]

/-- **The restricted law is a sphere system.** -/
theorem isSphereSystem_sphereLaw (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1)
    (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hspin : haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
      IsSpinSystem (Q₀.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
        (fun p v => Real.tanh (Y v p.2)) c₁ c₂)
    (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) :
    IsSphereSystem (sphereLaw G Q₀ hY S) (fun q v => Y v q.2) β S pair := by
  have := hY.prob
  have := isProbabilityMeasure_condEnv (measurableSet_sphereSet (E := E) S) hpos
  have := isMarkovKernel_tiltKernel (condKernel G (measurableSet_sphereSet S))
    (isTiltWeight_one (E := E)) hY.meas
  have hGS := ae_condKernel_ball (G := G) (Q₀ := Q₀) hS.2
  have hball : ∀ᵐ p ∂sphereLaw G Q₀ hY S, ∀ a, ‖p.2 a‖ ^ 2 = S :=
    ae_sampleLaw_of_ae (C := fun _ v => ‖v‖ ^ 2 = S)
      (measurableSet_eq_fun (by fun_prop) measurable_const) (ae_sphere_tilt hY hS.2 hpos)
  refine ⟨isProbabilityMeasure_cavityLaw isTiltWeight_one hY.meas,
    hY.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)), hball,
    fun c i => exp_moment hGS isTiltWeight_one hY c i,
    fun n i j k l Φ hΦ hb => moments_sphereLaw hY hs hS hG hspin hpos hball hΦ hb i j k l,
    fun n i j θ Φ hΦ hb => ?_⟩
  refine cavity_ibp hGS isTiltWeight_one hY i j (F := fun x => Φ (gramBlk (β ^ 2 * S) (β ^ 2) x))
    (hΦ.comp (measurable_gramBlk _ _)) (hb.imp fun B hB x => hB _)
    (f := fun x => Real.sinh (θ * x)) (f' := fun x => θ * Real.cosh (θ * x)) (fun x => ?_)
    (by fun_prop) ⟨1 + |θ|, |θ|, fun x => ?_⟩
  · simpa [mul_comm] using ((hasDerivAt_id x).const_mul θ).sinh
  · have h1 := cosh_le_exp_abs (θ * x)
    have h2 : |Real.sinh (θ * x)| ≤ Real.cosh (θ * x) := by
      rw [Real.abs_sinh, ← Real.cosh_abs]
      exact (Real.sinh_lt_cosh _).le
    rw [abs_mul] at h1
    rw [abs_mul θ, abs_of_pos (Real.cosh_pos _), add_mul, one_mul]
    exact add_le_add (h2.trans h1) (mul_le_mul_of_nonneg_left h1 (abs_nonneg θ))

end Transfer

end KacSpinGlass.Limit.Assembly
