-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblySphere
public import KacSpinGlass.Limit.AssemblyRestrict

/-!
# The cavity system restricted to one sphere is a sphere system

Let `B` be the sphere `‖v‖² = S`, `S ∈ [Q, 1]`, of positive mass. The moments of the magnetizations
of the cavity system pass to the system restricted to `B`: the restriction divides by the mass `w`
of `B` once per vector, and `w` is a function of the overlap array, so it may enter the test. The
cutoff `w ≥ ϑ` is removed at the end.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

section Sphere

variable {E : Type*} [NormedAddCommGroup E]

/-- The sphere `‖v‖² = S`. -/
abbrev sphereSet (E : Type*) [NormedAddCommGroup E] (S : ℝ) : Set E := {x : E | ‖x‖ ^ 2 = S}

theorem measurableSet_sphereSet [MeasurableSpace E] [BorelSpace E] (S : ℝ) :
    MeasurableSet (sphereSet E S) :=
  measurableSet_eq_fun (by fun_prop) measurable_const

/-- The indicator of the sphere as a real function. -/
noncomputable abbrev sphereInd (S : ℝ) (x : E) : ℝ := (sphereSet E S).indicator 1 x

theorem sphereInd_of_mem {S : ℝ} {x : E} (h : ‖x‖ ^ 2 = S) : sphereInd S x = 1 :=
  indicator_of_mem (s := sphereSet E S) h 1

theorem sphereInd_of_notMem {S : ℝ} {x : E} (h : ‖x‖ ^ 2 ≠ S) : sphereInd S x = 0 :=
  indicator_of_notMem (s := sphereSet E S) h 1

theorem sphereInd_eq_ite (S : ℝ) (x : E) : sphereInd S x = if ‖x‖ ^ 2 = S then 1 else 0 := by
  split_ifs with h
  exacts [sphereInd_of_mem h, sphereInd_of_notMem h]

theorem prod_sphereInd_mul {n : ℕ} (S : ℝ) (x : Fin n → E) (i j : Fin n) :
    (∏ l, sphereInd S (x l)) * (sphereInd S (x i) * sphereInd S (x j))
      = ∏ l, sphereInd S (x l) := by
  by_cases h : ∀ l, ‖x l‖ ^ 2 = S
  · rw [sphereInd_of_mem (h i), sphereInd_of_mem (h j), mul_one, mul_one]
  · push Not at h
    obtain ⟨l, hl⟩ := h
    have h0 : ∏ l, sphereInd S (x l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (sphereInd_of_notMem (x := x l) hl)
    rw [h0, zero_mul]

end Sphere

/-! ## The conditional moments as bounded measurable functions of the overlap -/

section PairMoment

variable {β S Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
  {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

theorem abs_tanh_mul_le (k l : ℕ) (x y : ℝ) : |Real.tanh x ^ k * Real.tanh y ^ l| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_one_of_le (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)

theorem measurable_tanh : Measurable Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.measurable_sinh.div Real.measurable_cosh

theorem exists_pairMoment (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1)
    (hc : ∀ k l : ℕ, 1 ≤ k + l → ContinuousOn (fun r => c₂ k l r S) (Icc (-S) S)) (k l : ℕ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ r, |f r| ≤ 1) ∧ ∀ r, |r| ≤ S →
      f r = ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S r := by
  have hS0 : -S ≤ S := by linarith [hs.top_mem.1, hS.1]
  have hmem : ∀ r : ℝ, |(projIcc (-S) S hS0 r : ℝ)| ≤ S := fun r =>
    abs_le.2 (projIcc (-S) S hS0 r).2
  refine ⟨fun r => ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (projIcc (-S) S hS0 r),
    ?_, fun r => ?_, fun r hr => ?_⟩
  · rcases Nat.eq_zero_or_pos (k + l) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
      convert measurable_const (a := (1 : ℝ)) using 2 with r
      have := hs.pair_prob S hS _ (hmem r)
      simp
    · refine Continuous.measurable (Continuous.congr (f := fun r : ℝ =>
        c₂ k l (projIcc (-S) S hS0 r) S) ?_ fun r => (hs.pair_moment S hS _ (hmem r) k l h0).symm)
      exact (hc k l h0).comp_continuous (by fun_prop) fun r => (projIcc (-S) S hS0 r).2
  · have := hs.pair_prob S hS _ (hmem r)
    have hle := norm_integral_le_of_norm_le_const (μ := pair S (projIcc (-S) S hS0 r)) (C := 1)
      (f := fun z : ℝ × ℝ => Real.tanh z.1 ^ k * Real.tanh z.2 ^ l)
      (Eventually.of_forall fun z : ℝ × ℝ => abs_tanh_mul_le k l z.1 z.2)
    simpa using hle
  · simp only [projIcc_of_mem hS0 (abs_le.1 hr)]

/-- On the diagonal the moments are those of one field. -/
theorem pair_self_moment (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1) (k l : ℕ)
    (h : 1 ≤ k + l) :
    ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S S = c₁ (k + l) S := by
  have hS0 : |S| ≤ S := (abs_of_nonneg (hs.top_mem.1.le.trans hS.1)).le
  rw [← hs.pair_fst S hS S hS0 _ h]
  refine integral_congr_ae ((hs.pair_diag S hS).mono fun z hz => ?_)
  simp only [← hz, pow_add]

end PairMoment

/-! ## The moments of two magnetizations on the sphere, under the full law -/

section Moments

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ] {X : α → E → ℝ}
  {β Q S : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ}
  {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

theorem continuousOn_c₂ (h : IsSpinSystem P κ (fun a v => Real.tanh (X a v)) c₁ c₂) (hS : S ≤ 1)
    (k l : ℕ) (hkl : 1 ≤ k + l) : ContinuousOn (fun r => c₂ k l r S) (Icc (-S) S) :=
  (h.cont_two k l hkl).comp (f := fun r : ℝ => (r, S)) (by fun_prop)
    fun _ hr => ⟨abs_le.2 hr, hS⟩

theorem abs_level_le_of_mem {v : ℕ → E} {i j : ℕ} (hi : ‖v i‖ ^ 2 = S) (hj : ‖v j‖ ^ 2 = S) :
    |gramK S 1 v i j| ≤ S := by
  by_cases h : i = j
  · rw [h, gramK_diag, abs_of_nonneg (hi ▸ sq_nonneg _)]
  · rw [gramK_ne h, one_mul]
    exact abs_inner_le_of_sq hi.le hj.le

theorem moment_sphere (h : IsSpinSystem P κ (fun a v => Real.tanh (X a v)) c₁ c₂)
    (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hb : ∃ B, ∀ R, |Φ R| ≤ B) (i j k l : ℕ) :
    ∫ p, Φ (gram p.2) * (sphereInd S (p.2 i) * sphereInd S (p.2 j)) *
        (Real.tanh (X p.1 (p.2 i)) ^ k * Real.tanh (X p.1 (p.2 j)) ^ l) ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * (sphereInd S (p.2 i) * sphereInd S (p.2 j)) *
        ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (gramK S 1 p.2 i j) ∂sampleLaw P κ := by
  have hS0 : S ∈ Icc (0 : ℝ) 1 := ⟨hs.top_mem.1.le.trans hS.1, hS.2⟩
  -- off the sphere both sides vanish
  have hred : ∀ (p : α × (ℕ → E)) (x y : ℝ), (‖p.2 i‖ ^ 2 = S → ‖p.2 j‖ ^ 2 = S → x = y) →
      Φ (gram p.2) * (sphereInd S (p.2 i) * sphereInd S (p.2 j)) * x
        = Φ (gram p.2) * (sphereInd S (p.2 i) * sphereInd S (p.2 j)) * y := by
    intro p x y hxy
    by_cases hi : ‖p.2 i‖ ^ 2 = S
    · by_cases hj : ‖p.2 j‖ ^ 2 = S
      · rw [hxy hi hj]
      · rw [sphereInd_of_notMem hj]; ring
    · rw [sphereInd_of_notMem hi]; ring
  rcases Nat.eq_zero_or_pos (k + l) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    refine integral_congr_ae (Eventually.of_forall fun p => hred p _ _ fun hi hj => ?_)
    have := hs.pair_prob S hS _ (abs_level_le_of_mem hi hj)
    simp
  by_cases hij : i = j
  · subst hij
    obtain ⟨N, hN, hNe⟩ := norm_measurable h.ball
    obtain ⟨B, hB⟩ := hb
    let Φ' : Arr → ℝ := fun R => Φ R * if N R i = S then 1 else 0
    have hΦ' : Measurable Φ' := hΦ.mul (Measurable.ite (measurableSet_eq_fun
      ((measurable_pi_apply i).comp hN) measurable_const) measurable_const measurable_const)
    have hb' : ∃ B, ∀ R, |Φ' R| ≤ B := ⟨B, fun R => by
      rw [abs_mul]
      refine (mul_le_mul (hB R) (?_ : _ ≤ (1 : ℝ)) (abs_nonneg _)
        ((abs_nonneg _).trans (hB R))).trans_eq (mul_one B)
      split_ifs <;> simp⟩
    have he : ∀ᵐ p ∂sampleLaw P κ, Φ' (gram p.2)
        = Φ (gram p.2) * (sphereInd S (p.2 i) * sphereInd S (p.2 i)) := by
      filter_upwards [hNe] with p hp
      simp only [Φ', hp i, sphereInd_eq_ite]
      split_ifs <;> simp
    refine Eq.trans (integral_congr_ae ?_) ((moment_single h hΦ' hb' i (k + l) h0).trans
      (integral_congr_ae ?_))
    · filter_upwards [he] with p hp
      rw [hp, pow_add]
    · filter_upwards [he] with p hp
      rw [hp]
      refine hred p _ _ fun hi _ => ?_
      rw [hi, gramK_diag, pair_self_moment hs hS k l h0]
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
      ((moment_pair h hS0 hij k l h0 hΦ hb).trans
        (integral_congr_ae (Eventually.of_forall fun p => ?_)))
    · simp only [mul_assoc]
    · refine Eq.trans (congrArg (· * _) (mul_assoc _ _ _)) (hred p _ _ fun hi hj => ?_)
      have hl := abs_level_le_of_mem hi hj
      rw [hs.pair_moment S hS _ hl k l h0, gramK_ne hij, one_mul]

end Moments

/-! ## The system restricted to the sphere -/

section Restrict

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {γ : Measure Γ} {β S Q : ℝ} {Y : E → Γ → ℝ}

theorem isProbabilityMeasure_cavityLaw [IsProbabilityMeasure γ] {a : E → ℝ} (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) : IsProbabilityMeasure (cavityLaw G Q₀ γ ha hY) :=
  haveI := isMarkovKernel_tiltKernel G ha hY
  inferInstanceAs (IsProbabilityMeasure (sampleLaw (Q₀.prod γ) (tiltKernel G a Y ha.meas hY)))

/-- The conditioned random law lives on `B`. -/
theorem ae_condKernel_mem {B : Set E} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂condEnv G Q₀ B, ∀ᵐ v ∂condKernel G hB ω, v ∈ B := by
  filter_upwards [ae_cond_mem (μ := Q₀) (measurableSet_posMass hB)] with ω hω
  rw [condKernel_eq hB hω]
  exact ae_cond_mem hB

theorem ae_condKernel_ball (hS : S ≤ 1) :
    ∀ᵐ ω ∂condEnv G Q₀ (sphereSet E S), ∀ᵐ v ∂condKernel G (measurableSet_sphereSet S) ω,
      ‖v‖ ≤ 1 := by
  filter_upwards [ae_condKernel_mem (Q₀ := Q₀) (measurableSet_sphereSet (E := E) S)] with ω hω
  filter_upwards [hω] with v hv
  have h : ‖v‖ ^ 2 ≤ 1 := (show ‖v‖ ^ 2 = S from hv).trans_le hS
  exact (sq_le_one_iff₀ (norm_nonneg v)).1 h

variable (hY : IsGaussField β γ Y)
include hY

/-- The vectors of the restricted system lie on the sphere. -/
theorem ae_sphere_tilt (hS : S ≤ 1) (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) :
    ∀ᵐ q ∂(condEnv G Q₀ (sphereSet E S)).prod γ,
      ∀ᵐ v ∂tiltKernel (condKernel G (measurableSet_sphereSet S)) (fun _ : E => (1 : ℝ)) Y
        isTiltWeight_one.meas hY.meas q, ‖v‖ ^ 2 = S := by
  have := hY.prob
  have hB := measurableSet_sphereSet (E := E) S
  have := isProbabilityMeasure_condEnv hB hpos
  have h1 : ∀ᵐ q ∂(condEnv G Q₀ (sphereSet E S)).prod γ,
      condKernel G hB q.1 (sphereSet E S)ᶜ = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_condKernel_mem hB)
  filter_upwards [h1, tilt_null_iff (ae_condKernel_ball hS) isTiltWeight_one hY hB.compl]
    with q hq hq'
  exact hq'.2 hq

/-- The mass of the sphere under the reweighted law. -/
noncomputable def sphereMass (G : Kernel Ω₀ E) [IsMarkovKernel G] (hY : IsGaussField β γ Y)
    (S : ℝ) (q : Ω₀ × Γ) : ℝ :=
  (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas q).real (sphereSet E S)

theorem measurable_sphereMass : Measurable (sphereMass G hY S) :=
  (Kernel.measurable_coe _ (measurableSet_sphereSet S)).ennreal_toReal

/-- The mass is positive on the environments with a sphere of positive mass. -/
theorem ae_sphereMass_pos (hG : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hpos : Q₀ {ω | G ω (sphereSet E S) ≠ 0} ≠ 0) :
    ∀ᵐ p ∂cavityLaw (condKernel G (measurableSet_sphereSet S)) (condEnv G Q₀ (sphereSet E S)) γ
      isTiltWeight_one hY.meas, 0 < sphereMass G hY S p.1 := by
  have := hY.prob
  have hB := measurableSet_sphereSet (E := E) S
  have := isProbabilityMeasure_condEnv hB hpos
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial β) hY.meas
  have := isMarkovKernel_tiltKernel (condKernel G hB) (isTiltWeight_one (E := E)) hY.meas
  have hac : (condEnv G Q₀ (sphereSet E S)).prod γ ≪ Q₀.prod γ :=
    cond_absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have h1 : ∀ᵐ q ∂(condEnv G Q₀ (sphereSet E S)).prod γ, G q.1 (sphereSet E S) ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (measurableSet_posMass hB))
  have h2 : ∀ᵐ q ∂(condEnv G Q₀ (sphereSet E S)).prod γ, 0 < sphereMass G hY S q := by
    filter_upwards [h1, hac.ae_le (tilt_null_iff hG (isTiltWeight_radial β) hY hB)] with q hq hq'
    exact ENNReal.toReal_pos (fun h => hq (hq'.1 h)) (measure_ne_top _ _)
  exact Measure.ae_compProd_of_ae_fst _
    (measurableSet_lt measurable_const (measurable_sphereMass hY)) h2

end Restrict

end KacSpinGlass.Limit.Assembly
