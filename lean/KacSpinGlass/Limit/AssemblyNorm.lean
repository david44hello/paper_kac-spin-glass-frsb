-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblyInputs
public import KacSpinGlass.Limit.AssemblyBasic
public import KacSpinGlass.Limit.AssemblyPair

/-!
# The norms of the vectors: at least `Q`, and countably many values

* `integral_mul_tanh_eq`: `E[X tanh X] = E ∫ z artanh z dν(q)` when the moments of `tanh X` are the
  mean moments of `ν(q)`. It uses `z artanh z = ∑ z^{2j+2} / (2j+1)`, a series of nonnegative terms.
* `ae_sq_norm_mem`: together with the integration by parts for `E[X tanh X]`, the site identity and
  the energy identity, the radial inequality forces `‖v‖² ≥ Q`, and `‖v‖²` is a fixed point of the
  second moment `c₁ 2`.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

theorem mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-! ## Two facts on integrals -/

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Term by term integration of a series of nonnegative terms with an integrable sum. -/
theorem hasSum_integral_of_nonneg {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ j, AEStronglyMeasurable (F j) P) (h0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ F j ω)
    (hs : ∀ᵐ ω ∂P, HasSum (fun j => F j ω) (f ω)) (hf : Integrable f P) :
    HasSum (fun j => ∫ ω, F j ω ∂P) (∫ ω, f ω ∂P) :=
  hasSum_integral_of_dominated_convergence F hF
    (fun j => h0.mono fun _ hω => (Real.norm_of_nonneg (hω j)).le)
    (hs.mono fun _ hω => hω.summable) (hf.congr (hs.mono fun _ hω => hω.tsum_eq.symm)) hs

/-- A function that is continuous on an interval, composed with a variable in this interval. -/
theorem aesm_comp_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hm : ∀ᵐ ω ∂P, X ω ∈ Icc a b) :
    AEStronglyMeasurable (fun ω => f (X ω)) P := by
  have hc : Continuous fun x : ℝ => f (projIcc a b hab x) :=
    hf.comp_continuous (by fun_prop) fun x => (projIcc a b hab x).2
  refine (hc.measurable.comp_aemeasurable hX).aestronglyMeasurable.congr ?_
  filter_upwards [hm] with ω hω
  simp only [Function.comp, projIcc_of_mem hab hω]

end Integrals

/-! ## One spin -/

section OneSpin

theorem measurable_artanh : Measurable Real.artanh := by
  unfold Real.artanh
  fun_prop

theorem hasSum_mul_artanh {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j : ℕ => z ^ (2 * j + 2) / (2 * j + 1)) (z * Real.artanh z) :=
  ((hasSum_artanh hz).mul_left z).congr_fun fun j => by ring

theorem term_nonneg (z : ℝ) (j : ℕ) : 0 ≤ z ^ (2 * j + 2) / (2 * (j : ℝ) + 1) := by
  have h : z ^ (2 * j + 2) = (z ^ (j + 1)) ^ 2 := by ring
  rw [h]
  positivity

variable {nu : ℝ → Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {B : ℝ}

/-- The radial term as a series in the moments. -/
theorem hasSum_nu {q : ℝ} (hp : IsProbabilityMeasure (nu q)) (hm : ∀ᵐ z ∂nu q, |z| < 1)
    (hc : ∀ a : ℕ, 1 ≤ a → ∫ z, z ^ a ∂nu q = c₁ a q)
    (hi : Integrable (fun z => (z * Real.artanh z) ^ 2) (nu q)) :
    Integrable (fun z => z * Real.artanh z) (nu q) ∧
      HasSum (fun j : ℕ => c₁ (2 * j + 2) q / (2 * j + 1)) (∫ z, z * Real.artanh z ∂nu q) := by
  have hme : Measurable fun z => z * Real.artanh z := measurable_id.mul measurable_artanh
  have hint : Integrable (fun z => z * Real.artanh z) (nu q) := by
    refine ((integrable_const (1 : ℝ)).add hi).mono' hme.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, ← sq_abs]
    nlinarith [sq_nonneg (|z * Real.artanh z| - 1), abs_nonneg (z * Real.artanh z)]
  refine ⟨hint, ?_⟩
  have h := hasSum_integral_of_nonneg (P := nu q)
    (F := fun (j : ℕ) z => z ^ (2 * j + 2) / (2 * (j : ℝ) + 1))
    (fun j => (by fun_prop : Measurable _).aestronglyMeasurable)
    (Eventually.of_forall fun z j => term_nonneg z j)
    (hm.mono fun z hz => hasSum_mul_artanh hz) hint
  refine h.congr_fun fun j => ?_
  rw [integral_div, hc _ (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X q : Ω → ℝ}

/-- **One spin**: `E[X tanh X] = E ∫ z artanh z dν(q)`. -/
theorem integral_mul_tanh_eq (hX : AEMeasurable X P) (hq : ∀ᵐ ω ∂P, q ω ∈ Icc (0 : ℝ) 1)
    (hprob : ∀ t ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (nu t))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂nu t, |z| < 1)
    (hmom : ∀ a : ℕ, 1 ≤ a → ∀ t ∈ Icc (0 : ℝ) 1, ∫ z, z ^ a ∂nu t = c₁ a t)
    (hart : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun z => (z * Real.artanh z) ^ 2) (nu t) ∧
      ∫ z, (z * Real.artanh z) ^ 2 ∂nu t ≤ B)
    (hint : Integrable (fun ω => X ω * Real.tanh (X ω)) P)
    (hc : ∀ a : ℕ, 1 ≤ a → AEStronglyMeasurable (fun ω => c₁ a (q ω)) P)
    (hid : ∀ a : ℕ, 1 ≤ a → ∫ ω, Real.tanh (X ω) ^ a ∂P = ∫ ω, c₁ a (q ω) ∂P) :
    Integrable (fun ω => ∫ z, z * Real.artanh z ∂nu (q ω)) P ∧
      ∫ ω, X ω * Real.tanh (X ω) ∂P = ∫ ω, ∫ z, z * Real.artanh z ∂nu (q ω) ∂P := by
  have hs : ∀ᵐ ω ∂P, HasSum (fun j : ℕ => c₁ (2 * j + 2) (q ω) / (2 * j + 1))
      (∫ z, z * Real.artanh z ∂nu (q ω)) := hq.mono fun ω hω =>
    (hasSum_nu (hprob _ hω) (hmem _ hω) (fun a ha => hmom a ha _ hω) (hart _ hω).1).2
  have hsm : ∀ j : ℕ, AEStronglyMeasurable (fun ω => c₁ (2 * j + 2) (q ω) / (2 * j + 1)) P :=
    fun j => ((hc (2 * j + 2) (by omega)).aemeasurable.div_const _).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun ω => ∫ z, z * Real.artanh z ∂nu (q ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ => hsm j)
      (hs.mono fun ω hω => hω.tendsto_sum_nat)
  have hgi : Integrable (fun ω => ∫ z, z * Real.artanh z ∂nu (q ω)) P := by
    refine Integrable.of_bound hgm (1 + B) (hq.mono fun ω hω => ?_)
    have := hprob _ hω
    obtain ⟨hi, hB⟩ := hart _ hω
    refine (norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).add hi)
      (Eventually.of_forall fun z => ?_)).trans ?_
    · rw [Real.norm_eq_abs, Pi.add_apply, ← sq_abs]
      nlinarith [sq_nonneg (|z * Real.artanh z| - 1), abs_nonneg (z * Real.artanh z)]
    · rw [Pi.add_def, integral_add (integrable_const _) hi]
      simpa using hB
  refine ⟨hgi, ?_⟩
  have h1 : HasSum (fun j : ℕ => ∫ ω, Real.tanh (X ω) ^ (2 * j + 2) / (2 * (j : ℝ) + 1) ∂P)
      (∫ ω, X ω * Real.tanh (X ω) ∂P) := by
    have htm : Measurable Real.tanh := by
      have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [this]
      exact Real.measurable_sinh.div Real.measurable_cosh
    refine hasSum_integral_of_nonneg
      (fun j => (((htm.comp_aemeasurable hX).pow_const _).div_const _).aestronglyMeasurable)
      (Eventually.of_forall fun ω j => term_nonneg _ j) (Eventually.of_forall fun ω => ?_) hint
    have h := hasSum_mul_artanh (Real.abs_tanh_lt_one (X ω))
    rwa [Real.artanh_tanh, mul_comm] at h
  have h2 := hasSum_integral_of_nonneg hsm (hq.mono fun ω hω j => by
    rw [← hmom _ (by omega) _ hω, ← integral_div]
    exact integral_nonneg fun z => term_nonneg z j) hs hgi
  refine h1.unique (h2.congr_fun fun j => ?_)
  rw [integral_div, integral_div, hid _ (by omega)]

end OneSpin

/-! ## The norms -/

section Norms

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ] {X : α → E → ℝ}
  {β Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ}
  {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

theorem ae_norm_le (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ≤ 1) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ i, ‖p.2 i‖ ≤ 1 :=
  ae_sampleLaw_of_ae (C := fun _ v => ‖v‖ ≤ 1)
    (measurableSet_le (by fun_prop) measurable_const) h

theorem sq_norm_mem {v : E} (h : ‖v‖ ≤ 1) : ‖v‖ ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (norm_nonneg _) h⟩

theorem measurable_sq_norm (i : ℕ) : Measurable fun p : α × (ℕ → E) => ‖p.2 i‖ ^ 2 :=
  ((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2

theorem measurable_inner_pair (i j : ℕ) : Measurable fun p : α × (ℕ → E) => ⟪p.2 i, p.2 j⟫ :=
  Measurable.inner ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_pi_apply j).comp measurable_snd)

theorem abs_inner_le_one {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |⟪x, y⟫| ≤ 1 :=
  (abs_real_inner_le_norm x y).trans (mul_le_one_of_le hx (norm_nonneg _) hy)

/-- The site identity with the overlap itself as a test. -/
theorem integral_inner_mul_spins (h : IsSpinSystem P κ (fun a v => Real.tanh (X a v)) c₁ c₂) :
    ∫ p, ⟪p.2 0, p.2 1⟫ * (Real.tanh (X p.1 (p.2 0)) * Real.tanh (X p.1 (p.2 1))) ∂sampleLaw P κ
      = ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂sampleLaw P κ := by
  let Φ : Arr → ℝ := fun R => max (-1) (min 1 (R 0 1))
  have hΦ : Measurable Φ := by
    have h01 : Measurable fun R : Arr => R 0 1 :=
      (measurable_pi_apply 1).comp (measurable_pi_apply 0)
    exact measurable_const.max (measurable_const.min h01)
  have hb : ∃ B, ∀ R, |Φ R| ≤ B := ⟨1, fun R => abs_le.2
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have he : ∀ᵐ p ∂sampleLaw P κ, Φ (gram p.2) = ⟪p.2 0, p.2 1⟫ := by
    filter_upwards [ae_norm_le h.ball] with p hp
    have h1 := abs_le.1 (abs_inner_le_one (hp 0) (hp 1))
    simp only [Φ, gram_ne zero_ne_one, min_eq_right h1.2, max_eq_right h1.1]
  have hs := h.site Φ hΦ hb 0 1 zero_ne_one
  refine Eq.trans (integral_congr_ae (he.mono fun p hp => ?_))
    (hs.trans (integral_congr_ae (he.mono fun p hp => ?_)))
  · simp only [hp]
  · simp only [hp, sq]

/-- **The norms are at least `Q`, and fixed points of the second moment.** -/
theorem ae_sq_norm_mem (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
    (h : IsSpinSystem P κ (fun a v => Real.tanh (X a v)) c₁ c₂)
    (hX : Measurable fun p : α × E => X p.1 p.2)
    (hint : Integrable (fun p : α × (ℕ → E) => X p.1 (p.2 0) * Real.tanh (X p.1 (p.2 0)))
      (sampleLaw P κ))
    (hibp : ∫ p, X p.1 (p.2 0) * Real.tanh (X p.1 (p.2 0)) ∂sampleLaw P κ
      = β ^ 2 * ∫ p, (‖p.2 0‖ ^ 2 - ⟪p.2 0, p.2 1⟫ *
          (Real.tanh (X p.1 (p.2 0)) * Real.tanh (X p.1 (p.2 1)))) ∂sampleLaw P κ)
    (henergy : ∫ p, ⟪p.2 0, p.2 1⟫ ^ 2 ∂sampleLaw P κ = ∫ t, t ^ 2 ∂μ) :
    ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ^ 2 ∈ {S | S ∈ Icc Q 1 ∧ c₁ 2 S = S} := by
  have hn := ae_norm_le h.ball
  have hq : ∀ᵐ p ∂sampleLaw P κ, ‖p.2 0‖ ^ 2 ∈ Icc (0 : ℝ) 1 := hn.mono fun p hp =>
    sq_norm_mem (hp 0)
  have hX0 : ∀ i : ℕ, Measurable fun p : α × (ℕ → E) => X p.1 (p.2 i) := fun i =>
    hX.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  obtain ⟨B, hB⟩ := hs.nu_artanh
  obtain ⟨hgi, hg⟩ := integral_mul_tanh_eq (P := sampleLaw P κ) (hX0 0).aemeasurable hq
    hs.nu_prob hs.nu_mem hs.nu_moment hB hint
    (fun a ha => aesm_comp_Icc zero_le_one (h.cont_one a ha) (measurable_sq_norm 0).aemeasurable hq)
    (fun a ha => by
      simpa using moment_single h (Φ := fun _ => 1) measurable_const ⟨1, by simp⟩ 0 a ha)
  set g : α × (ℕ → E) → ℝ := fun p => ∫ z, z * Real.artanh z ∂nu (‖p.2 0‖ ^ 2) with hgdef
  have hqi : Integrable (fun p : α × (ℕ → E) => ‖p.2 0‖ ^ 2) (sampleLaw P κ) :=
    Integrable.of_bound (measurable_sq_norm 0).aestronglyMeasurable 1 (hq.mono fun p hp => by
      rw [Real.norm_of_nonneg hp.1]; exact hp.2)
  have hti : Integrable (fun p : α × (ℕ → E) => ⟪p.2 0, p.2 1⟫ *
      (Real.tanh (X p.1 (p.2 0)) * Real.tanh (X p.1 (p.2 1)))) (sampleLaw P κ) := by
    have hM : ∀ i : ℕ, Measurable fun p : α × (ℕ → E) => Real.tanh (X p.1 (p.2 i)) := fun i =>
      h.meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    refine Integrable.of_bound
      ((measurable_inner_pair 0 1).mul ((hM 0).mul (hM 1))).aestronglyMeasurable 1 ?_
    filter_upwards [hn] with p hp
    rw [norm_mul, norm_mul]
    exact mul_le_one_of_le (abs_inner_le_one (hp 0) (hp 1)) (by positivity)
      (mul_le_one_of_le (h.bound _ _) (norm_nonneg _) (h.bound _ _))
  rw [integral_sub hqi hti, integral_inner_mul_spins h, henergy, hg] at hibp
  -- the radial function does not exceed its maximum, and its mean is the maximum
  let F : α × (ℕ → E) → ℝ := fun p => β ^ 2 * ∫ t, t ^ 2 ∂μ - (β ^ 2 * ‖p.2 0‖ ^ 2 - g p)
  have hF0 : 0 ≤ᵐ[sampleLaw P κ] F := by
    filter_upwards [hq] with p hp
    rcases lt_or_ge (‖p.2 0‖ ^ 2) Q with hlt | hge
    · exact sub_nonneg.2 (hs.radial_lt _ ⟨hp.1, hlt⟩).le
    · exact sub_nonneg.2 (hs.radial_eq _ ⟨hge, hp.2⟩).le
  have hsub : Integrable (fun p => β ^ 2 * ‖p.2 0‖ ^ 2 - g p) (sampleLaw P κ) :=
    (hqi.const_mul _).sub hgi
  have hFi : Integrable F (sampleLaw P κ) := (integrable_const _).sub hsub
  have hqc : ∫ p, β ^ 2 * ‖p.2 0‖ ^ 2 ∂sampleLaw P κ = β ^ 2 * ∫ p, ‖p.2 0‖ ^ 2 ∂sampleLaw P κ :=
    integral_const_mul _ _
  have hF : ∫ p, F p ∂sampleLaw P κ = 0 := by
    simp only [F]
    rw [integral_sub (integrable_const _) hsub,
      integral_sub (hqi.const_mul _) hgi, hqc]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hQ : ∀ᵐ p ∂sampleLaw P κ, Q ≤ ‖p.2 0‖ ^ 2 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hF0 hFi).1 hF, hq] with p hp hp'
    by_contra! hlt
    exact (sub_pos.2 (hs.radial_lt _ ⟨hp'.1, hlt⟩)).ne' hp
  have h1 := ae_of_ae_sampleLaw (C := fun _ v => Q ≤ ‖v‖ ^ 2)
    (measurableSet_le measurable_const (by fun_prop)) 0 hQ
  have hc : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, c₁ 2 (‖v‖ ^ 2) = ‖v‖ ^ 2 := by
    filter_upwards [Measure.ae_ae_of_ae_compProd (norm_fixed h), h.ball] with a ha hball
    have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => κ a) 0
    have hae : AEMeasurable (fun v : E => c₁ 2 (‖v‖ ^ 2)) (κ a) :=
      (aesm_comp_Icc zero_le_one (h.cont_one 2 one_le_two) (by fun_prop)
        (hball.mono fun v hv => sq_norm_mem hv)).aemeasurable
    have hns : NullMeasurableSet {v : E | c₁ 2 (‖v‖ ^ 2) = ‖v‖ ^ 2} (κ a) :=
      nullMeasurableSet_eq_fun hae (by fun_prop)
    have h0 : (Measure.infinitePi fun _ : ℕ => κ a)
        (Function.eval 0 ⁻¹' {v : E | c₁ 2 (‖v‖ ^ 2) = ‖v‖ ^ 2}ᶜ) = 0 :=
      ha.mono fun v hv => hv 0
    rwa [hm.measure_preimage hns.compl] at h0
  filter_upwards [h1, hc, h.ball] with a ha1 ha2 ha3
  filter_upwards [ha1, ha2, ha3] with v h1 h2 h3
  exact ⟨⟨h1, (sq_norm_mem h3).2⟩, h2⟩

end Norms

end KacSpinGlass.Limit.Assembly
