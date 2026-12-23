-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DiffusionStep

/-!
# The Parisi diffusion: the exponent of its density

For a path `y` on `[0, K]` the exponent is `tiltE c s q y = a(q) φ(q, y_q) + pastE c s q y`. This
file has the deterministic estimates for one step `q ≤ q'`. `midE c s q q' y` is the exponent at the
time `q'` with the mass and the drift of the step frozen at the time `q`:
* `abs_tiltE_sub_midE_le`: `tiltE c s q' y - midE c s q q' y` is at most
  `((a(q') + q') - (a(q) + q)) * stepOsc c (q' - q) y`, and `stepOsc c h y → 0` for `h → 0`;
* `abs_tiltE_le`, `abs_midE_le`: both grow at most linearly in `‖y‖`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-- `∫_s^q a(p) u(p, y_p) dp`, the drift of the diffusion along the path `y`. -/
noncomputable def driftI (ρ : Measure ℝ) (u : ℝ → ℝ → ℝ) (s : Icc (0 : ℝ) K) (y : PathC K)
    (q : ℝ) : ℝ :=
  ∫ p in (s : ℝ)..q, distFun ρ p * u (projIcc 0 K (s.2.1.trans s.2.2) p)
    (y (projIcc 0 K (s.2.1.trans s.2.2) p))

/-- The part of the exponent that is a function of the path up to the time `q`:
`-∫_(s,q] φ(p, y_p) ρ(dp) + c (y_q - y_s - ∫_s^q a(p) u(p, y_p) dp) - c² (q - s) / 2`. -/
noncomputable def pastE (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (c : ℝ) (s q : Icc (0 : ℝ) K)
    (y : PathC K) : ℝ :=
  -(∫ p in Ioc s q, φ p (y p) ∂rhoT K ρ) + c * (y q - y s - driftI ρ u s y q)
    - c ^ 2 * (q - s) / 2

/-- The exponent `a(q) φ(q, y_q) + pastE c s q y`. -/
noncomputable def tiltE (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (c : ℝ) (s q : Icc (0 : ℝ) K)
    (y : PathC K) : ℝ :=
  distFun ρ q * φ q (y q) + pastE ρ φ u c s q y

/-- The exponent at the time `q'` with the mass and the drift of the step frozen at `q`. -/
noncomputable def midE (ρ : Measure ℝ) (φ u : ℝ → ℝ → ℝ) (c : ℝ) (s q q' : Icc (0 : ℝ) K)
    (y : PathC K) : ℝ :=
  pastE ρ φ u c s q y + (distFun ρ q * φ q' (y q') + c * (y q' - y q) - c ^ 2 * (q' - q) / 2)
    + -(c * (q' - q) * (distFun ρ q * u q (y q)))

/-! ### Two estimates for a path -/

/-- The mass of `ρ` in the step `(q, q']` times the oscillation. -/
theorem abs_mass_step_le [IsFiniteMeasure ρ] (hρ : IsFiniteMeasure (rhoT K ρ))
    {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q) (hq : q ≤ q') (g : PathC K) :
    |(distFun ρ q' - distFun ρ q) * g q' - (∫ p in Ioc s q', g p ∂rhoT K ρ)
        + ∫ p in Ioc s q, g p ∂rhoT K ρ|
      ≤ (distFun ρ q' - distFun ρ q) * osc ((q' : ℝ) - q) g := by
  have hgi : ∀ A : Set (Icc (0 : ℝ) K), IntegrableOn (fun p => g p) A (rhoT K ρ) := fun A =>
    (integrable_cont g.continuous).integrableOn
  have h1 : ∫ p in Ioc s q', g p ∂rhoT K ρ = ∫ p in Ioc s q, g p ∂rhoT K ρ
      + ∫ p in Ioc q q', g p ∂rhoT K ρ := by
    rw [← setIntegral_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'.1)
      measurableSet_Ioc (hgi _) (hgi _), Ioc_union_Ioc_eq_Ioc hs hq]
  have h2 : (distFun ρ q' - distFun ρ q) * g q' - (∫ p in Ioc s q', g p ∂rhoT K ρ)
      + ∫ p in Ioc s q, g p ∂rhoT K ρ = ∫ p in Ioc q q', (g q' - g p) ∂rhoT K ρ := by
    rw [integral_sub (integrable_const _).integrableOn (hgi _), setIntegral_const,
      rhoT_real_Ioc hq, h1, smul_eq_mul]
    ring
  rw [h2]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc q q')
    (measure_lt_top _ _) (f := fun p => g q' - g p) (C := osc ((q' : ℝ) - q) g) fun p hp => by
      rw [Real.norm_eq_abs]
      refine le_osc _ ?_
      have h4 : (q : ℝ) ≤ p := (show q < p from hp.1).le
      have h5 : (p : ℝ) ≤ q' := hp.2
      rw [abs_of_nonneg (sub_nonneg.2 h5)]
      linarith
  rw [Real.norm_eq_abs, rhoT_real_Ioc hq] at h3
  rwa [mul_comm]

/-- The drift of the step against the drift frozen at the time `q`. -/
theorem abs_drift_step_le [IsProbabilityMeasure ρ] (s : Icc (0 : ℝ) K) {q q' : Icc (0 : ℝ) K}
    (hq : q ≤ q') {f : PathC K} (hf : ∀ p, |f p| ≤ 1) :
    |aInt ρ s f q' - aInt ρ s f q - (q' - q) * (distFun ρ q * f q)|
      ≤ (q' - q) * (distFun ρ q' - distFun ρ q + osc ((q' : ℝ) - q) f) := by
  have hq' : (q : ℝ) ≤ q' := hq
  have h1 : aInt ρ s f q' - aInt ρ s f q - (q' - q) * (distFun ρ q * f q)
      = ∫ p in (q : ℝ)..q', (distFun ρ p * f (projIcc 0 K (s.2.1.trans s.2.2) p)
        - distFun ρ q * f q) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_aInt _ f _ _) intervalIntegrable_const,
      aInt_sub, intervalIntegral.integral_const, smul_eq_mul]
  rw [h1, ← Real.norm_eq_abs]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (q : ℝ)) (b := q')
    (f := fun p => distFun ρ p * f (projIcc 0 K (s.2.1.trans s.2.2) p) - distFun ρ q * f q)
    (C := distFun ρ q' - distFun ρ q + osc ((q' : ℝ) - q) f) fun p hp => ?_
  · rwa [abs_of_nonneg (sub_nonneg.2 hq'), mul_comm _ ((q' : ℝ) - q)] at h2
  · rw [uIoc_of_le hq'] at hp
    have hp' : p ∈ Icc 0 K := ⟨q.2.1.trans hp.1.le, hp.2.trans q'.2.2⟩
    rw [projIcc_of_mem _ hp', Real.norm_eq_abs]
    have h3 : distFun ρ p * f ⟨p, hp'⟩ - distFun ρ q * f q
        = (distFun ρ p - distFun ρ q) * f ⟨p, hp'⟩ + distFun ρ q * (f ⟨p, hp'⟩ - f q) := by ring
    have h4 : 0 ≤ distFun ρ p - distFun ρ q := sub_nonneg.2 (distFun_mono hp.1.le)
    have h5 : |f ⟨p, hp'⟩ - f q| ≤ osc ((q' : ℝ) - q) f := by
      refine le_osc _ ?_
      rw [abs_of_nonneg (sub_nonneg.2 hp.1.le)]
      exact sub_le_sub_right hp.2 _
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg h4]
      exact (mul_le_of_le_one_right h4 (hf _)).trans (sub_le_sub_right (distFun_mono hp.2) _)
    · rw [abs_mul, abs_of_nonneg (distFun_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one _)).trans h5

/-! ### The exponent -/

section

variable [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
include sol

/-- The path `q ↦ φ(q, y_q)`. -/
def phiPath (sol : ParisiSolution K ρ φ u V φ₃) (y : PathC K) : PathC K :=
  along (f := fun s x => φ s x) sol.tailPotential.cont_phi y

/-- The path `q ↦ u(q, y_q)`. -/
def uPath (sol : ParisiSolution K ρ φ u V φ₃) (y : PathC K) : PathC K :=
  along (f := fun s x => u s x) sol.tailPotential.cont_u y

omit [IsProbabilityMeasure ρ] in
theorem continuous_phiPath : Continuous (phiPath sol) :=
  continuous_along (f := fun s x => φ s x) sol.tailPotential.cont_phi

omit [IsProbabilityMeasure ρ] in
theorem continuous_uPath : Continuous (uPath sol) :=
  continuous_along (f := fun s x => u s x) sol.tailPotential.cont_u

/-- The oscillation of `φ(q, y_q)` and `u(q, y_q)` over the times of a step of length `h`. -/
noncomputable def stepOsc (sol : ParisiSolution K ρ φ u V φ₃) (c h : ℝ) (y : PathC K) : ℝ :=
  osc h (phiPath sol y)
    + |c| * (|h| + osc h (uPath sol y))

omit [IsProbabilityMeasure ρ] in
theorem driftI_eq (s : Icc (0 : ℝ) K) (y : PathC K) :
    driftI ρ u s y = aInt ρ s (uPath sol y) := rfl

omit [IsProbabilityMeasure ρ] in
theorem abs_uPath_le (y : PathC K) (p : Icc (0 : ℝ) K) :
    |uPath sol y p| ≤ 1 := sol.tailPotential.abs_u_le p (y p)

/-- **The error of one step.** -/
theorem abs_tiltE_sub_midE_le (hρ : IsFiniteMeasure (rhoT K ρ)) (c : ℝ) {s q q' : Icc (0 : ℝ) K}
    (hs : s ≤ q) (hq : q ≤ q') (y : PathC K) :
    |tiltE ρ φ u c s q' y - midE ρ φ u c s q q' y|
      ≤ ((distFun ρ q' + q') - (distFun ρ q + q)) * stepOsc sol c ((q' : ℝ) - q) y := by
  have hq' : (0 : ℝ) ≤ q' - q := sub_nonneg.2 hq
  set g := phiPath sol y with hg
  set f := uPath sol y with hf
  set Δ := distFun ρ q' - distFun ρ q with hΔ
  set h := (q' : ℝ) - q with hh
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (distFun_mono hq)
  have h1 := abs_mass_step_le hρ hs hq g
  have h2 := abs_drift_step_le (ρ := ρ) s hq (abs_uPath_le sol y)
  rw [← hf, ← hΔ, ← hh] at h2
  rw [← hΔ, ← hh] at h1
  have h3 : tiltE ρ φ u c s q' y - midE ρ φ u c s q q' y
      = (Δ * g q' - (∫ p in Ioc s q', g p ∂rhoT K ρ) + ∫ p in Ioc s q, g p ∂rhoT K ρ)
        + -(c * (aInt ρ s f q' - aInt ρ s f q - h * (distFun ρ q * f q))) := by
    have h4 : ∀ p, g p = φ p (y p) := fun _ => rfl
    have h5 : f q = u q (y q) := rfl
    simp only [tiltE, midE, pastE, driftI_eq sol, h4, h5, hΔ, hh, ← hf]
    ring
  have ho1 := osc_nonneg h g
  have ho2 := osc_nonneg h f
  have hc := abs_nonneg c
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  have h6 : distFun ρ q' + q' - (distFun ρ q + q) = Δ + h := by rw [hΔ, hh]; ring
  rw [h6, stepOsc, ← hg, ← hf, abs_of_nonneg hq']
  calc _ ≤ Δ * osc h g + |c| * (h * (Δ + osc h f)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc)
    _ ≤ _ := by
        have h7 : 0 ≤ h * osc h g := mul_nonneg hq' ho1
        have h8 : 0 ≤ |c| * (h * h + Δ * osc h f) := by positivity
        nlinarith

/-! ### Linear growth -/

/-- The constant of the linear bounds. -/
noncomputable def linC (K C c : ℝ) : ℝ := 2 * C + 2 * (|c| * K) + c ^ 2 * K

omit [IsProbabilityMeasure ρ] sol in
theorem abs_path_le (y : PathC K) (q : Icc (0 : ℝ) K) : |y q| ≤ ‖y‖ := by
  simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm q

omit [IsProbabilityMeasure ρ] in
theorem norm_phiPath_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|)
    (y : PathC K) : ‖phiPath sol y‖ ≤ C + ‖y‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
  exact (hC q q.2 _).trans (by linarith [abs_path_le y q])

theorem abs_pastE_le (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c : ℝ) {s q : Icc (0 : ℝ) K} (hs : s ≤ q)
    (y : PathC K) :
    |pastE ρ φ u c s q y| ≤ (C + |c| * K + c ^ 2 * K / 2) + (1 + 2 * |c|) * ‖y‖ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hs' : (0 : ℝ) ≤ q - s := sub_nonneg.2 hs
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc s q)
    (measure_lt_top _ _) (f := fun p => phiPath sol y p)
    (C := C + ‖y‖) fun p _ => (ContinuousMap.norm_coe_le_norm _ p).trans
      (norm_phiPath_le sol hC0 hC y)
  rw [Real.norm_eq_abs] at h1
  have h2 := h1.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have h3 : |driftI ρ u s y q| ≤ K := by
    have h := abs_aInt_le (ρ := ρ) s (abs_uPath_le sol y) q
    rwa [one_mul] at h
  have h4 : |y q - y s - driftI ρ u s y q| ≤ 2 * ‖y‖ + K :=
    (abs_sub _ _).trans (add_le_add (abs_sub_le_norm y q s) h3)
  have h5 : |c * (y q - y s - driftI ρ u s y q)| ≤ |c| * (2 * ‖y‖ + K) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  have h6 : |c ^ 2 * ((q : ℝ) - s) / 2| ≤ c ^ 2 * K / 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h7 : (q : ℝ) - s ≤ K := by linarith [q.2.2, s.2.1]
    gcongr
  unfold pastE
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_neg _).trans_le h2) h5)) h6).trans (le_of_eq ?_))
  ring

omit sol in
/-- `|a(q) φ(q', x)| ≤ C + |x|`. -/
theorem abs_mul_phi_le {C : ℝ} (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (p : ℝ)
    (q : Icc (0 : ℝ) K) (x : ℝ) : |distFun ρ p * φ q x| ≤ C + |x| := by
  rw [abs_mul, abs_of_nonneg (distFun_nonneg p)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one p)).trans (hC q q.2 x)

theorem abs_tiltE_le (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c : ℝ) {s q : Icc (0 : ℝ) K} (hs : s ≤ q)
    (y : PathC K) : |tiltE ρ φ u c s q y| ≤ linC K C c + (2 + 4 * |c|) * ‖y‖ := by
  have hK : 0 ≤ K := s.2.1.trans s.2.2
  have h1 := abs_pastE_le sol hsupp hC0 hC c hs y
  have h2 := abs_mul_phi_le (ρ := ρ) hC q q (y q)
  have h3 := abs_path_le y q
  have h4 : 0 ≤ |c| * ‖y‖ := by positivity
  have h5 : 0 ≤ |c| * K := by positivity
  have h6 : 0 ≤ c ^ 2 * K := by positivity
  unfold tiltE linC
  refine (abs_add_le _ _).trans ?_
  nlinarith

theorem abs_midE_le (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc 0 K, ∀ x, |φ s x| ≤ C + |x|) (c : ℝ) {s q q' : Icc (0 : ℝ) K} (hs : s ≤ q)
    (hq : q ≤ q') (y : PathC K) :
    |midE ρ φ u c s q q' y| ≤ linC K C c + (2 + 4 * |c|) * ‖y‖ := by
  have hK : 0 ≤ K := s.2.1.trans s.2.2
  have hq0 : (0 : ℝ) ≤ q' - q := sub_nonneg.2 hq
  have hqK : (q' : ℝ) - q ≤ K := by linarith [q'.2.2, q.2.1]
  have h1 := abs_pastE_le sol hsupp hC0 hC c hs y
  have h2 := abs_mul_phi_le (ρ := ρ) hC q q' (y q')
  have h3 := abs_path_le y q'
  have h4 : |c * (y q' - y q)| ≤ |c| * (2 * ‖y‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub_le_norm y q' q) (abs_nonneg _)
  have h5 : |c ^ 2 * ((q' : ℝ) - q) / 2| ≤ c ^ 2 * K / 2 := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have h6 : |-(c * ((q' : ℝ) - q) * (distFun ρ q * u q (y q)))| ≤ |c| * K := by
    rw [abs_neg, abs_mul, abs_mul c, abs_of_nonneg hq0, abs_mul, abs_of_nonneg (distFun_nonneg _)]
    have h7 : distFun ρ q * |u q (y q)| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one _)).trans
        (sol.tailPotential.abs_u_le q (y q))
    exact (mul_le_of_le_one_right (by positivity) h7).trans
      (mul_le_mul_of_nonneg_left hqK (abs_nonneg _))
  unfold midE linC
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h4)) h5)))) h6).trans
    ?_)
  nlinarith

/-! ### Measurability and the past -/

theorem measurable_pastE (hρ : IsFiniteMeasure (rhoT K ρ)) (c : ℝ) (s q : Icc (0 : ℝ) K) :
    Measurable (pastE ρ φ u c s q) := by
  have h1 : Measurable fun y : PathC K => ∫ p in Ioc s q, φ p (y p) ∂rhoT K ρ :=
    measurable_pathInt (ρ := (rhoT K ρ).restrict (Ioc s q))
      (ψ := fun (p : Icc (0 : ℝ) K) x => φ p x) sol.tailPotential.cont_phi.measurable
  have h2 : Measurable fun y : PathC K => driftI ρ u s y q :=
    ((continuous_aInt s q).comp (continuous_uPath sol)).measurable
  have h3 : Measurable fun y : PathC K => y q - y s := Continuous.measurable (by fun_prop)
  exact (h1.neg.add ((h3.sub h2).const_mul c)).sub_const _

omit [IsProbabilityMeasure ρ] sol in
theorem pastE_stop (c : ℝ) {s q : Icc (0 : ℝ) K} (hs : s ≤ q) (y : PathC K) :
    pastE ρ φ u c s q (stop q y) = pastE ρ φ u c s q y := by
  have h1 : driftI ρ u s (stop q y) q = driftI ρ u s y q := by
    have hsq : (s : ℝ) ≤ q := hs
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [uIcc_of_le hsq] at hp
    have hp' : p ∈ Icc 0 K := ⟨s.2.1.trans hp.1, hp.2.trans q.2.2⟩
    have hpq : (⟨p, hp'⟩ : Icc (0 : ℝ) K) ≤ q := hp.2
    simp only [projIcc_of_mem _ hp', stop_apply, min_eq_left hpq]
  have h2 : ∫ p in Ioc s q, φ p (stop q y p) ∂rhoT K ρ = ∫ p in Ioc s q, φ p (y p) ∂rhoT K ρ :=
    setIntegral_congr_fun measurableSet_Ioc fun p hp => by
      simp only [stop_apply, min_eq_left hp.2]
  unfold pastE
  rw [h1, h2, stop_apply, stop_apply, min_self, min_eq_left hs]

end

end KacSpinGlass.Limit
