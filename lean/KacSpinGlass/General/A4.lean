-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.A2

/-!
# Proposition C.2, Step 4: the exact formula for the main term

The Cameron-Martin shift by `s ↦ -2 min(t, s)` gives formula (3) directly. No Gaussian variable `G`
and no independence are needed. `mainQ` is the factor that does not depend on `t`; `mainQ_bounds` is
its size (4).
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {K C : ℝ} {φ u : Icc (0 : ℝ) K → ℝ → ℝ} {ρ : Measure (Icc (0 : ℝ) K)}
  {μ : Measure (PathC K)} {ζ : Icc (0 : ℝ) K → ℝ} {ε : ℝ}

/-- `linPot` after the shift by `-2 s` on `[0, ε)`. -/
noncomputable def shiftPot (φ : Icc (0 : ℝ) K → ℝ → ℝ) (ζ : Icc (0 : ℝ) K → ℝ) (ε : ℝ)
    (s : Icc (0 : ℝ) K) (x : ℝ) : ℝ := if (s : ℝ) < ε then φ s (x - 2 * s) else x + ζ s

/-- The factor of the main term that does not depend on `t`. -/
noncomputable def mainQ (ρ : Measure (Icc (0 : ℝ) K)) (μ : Measure (PathC K)) (e : Icc (0 : ℝ) K)
    (φ : Icc (0 : ℝ) K → ℝ → ℝ) (ζ : Icc (0 : ℝ) K → ℝ) (ε θ : ℝ) : ℝ :=
  ∫ w, dens ρ e (shiftPot φ ζ ε) (w + linPath K θ) ∂μ

/-- `∫_{[ε,K]} min(s, t) ρ(ds)`. -/
noncomputable def minInt (ρ : Measure (Icc (0 : ℝ) K)) (ε : ℝ) (t : ℝ) : ℝ :=
  ∫ s : Icc (0 : ℝ) K, (if (s : ℝ) < ε then 0 else min (s : ℝ) t) ∂ρ

theorem integrable_shiftPot [IsFiniteMeasure ρ] (h : TailPotential K C φ u) (hζ : Continuous ζ)
    (ε : ℝ) {p : Icc (0 : ℝ) K → ℝ} (hp : Continuous p) :
    Integrable (fun s => shiftPot φ ζ ε s (p s)) ρ :=
  integrable_ite (f := fun s => φ s (p s - 2 * s)) (g := fun s => p s + ζ s)
    (h.cont_along (by fun_prop)) (hp.add hζ) ε

theorem measurable_shiftPot (h : TailPotential K C φ u) (hζ : Continuous ζ) (ε : ℝ) :
    Measurable fun p : Icc (0 : ℝ) K × ℝ => shiftPot φ ζ ε p.1 p.2 := by
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_
    (Continuous.measurable (by fun_prop))
  have h1 : Continuous fun p : Icc (0 : ℝ) K × ℝ => (p.1, p.2 - 2 * (p.1 : ℝ)) := by fun_prop
  exact (h.cont_phi.comp h1).measurable

/-- **Step 4, the exact formula (3)**, for every `t ∈ [ε, K]`. -/
theorem main_term_eq [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ) (h : TailPotential K C φ u)
    (hζ : Continuous ζ) {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {t : Icc (0 : ℝ) K} (ht : ε ≤ t)
    (θ : ℝ) :
    ∫ w, dens ρ e (linPot φ ζ ε) (w + linPath K θ) * Real.exp (-2 * (w t + θ * t)) ∂μ
      = mainQ ρ μ e φ ζ ε θ * (Real.exp (-2 * θ * t) * Real.exp (2 * minInt ρ ε t)) := by
  have hεe : ε ≤ e := ht.trans (t.2.2.trans he.ge)
  set F : PathC K → ℝ := fun w => dens ρ e (linPot φ ζ ε) (w + linPath K θ) with hF
  have hFm : Measurable F := (measurable_dens (measurable_linPot h hζ ε)).comp (by fun_prop)
  have hsh := hμ.shift t (-2) F hFm
  have hpt : ∀ w : PathC K, F (w + (-2 : ℝ) • minPath K (t : ℝ).toNNReal)
      = dens ρ e (shiftPot φ ζ ε) (w + linPath K θ)
        * Real.exp (-2 * t + 2 * minInt ρ ε t) := by
    intro w
    simp only [hF, dens]
    rw [← Real.exp_add]
    congr 1
    have hv : ∀ s : Icc (0 : ℝ) K, (w + (-2 : ℝ) • minPath K (t : ℝ).toNNReal + linPath K θ) s
        = (w + linPath K θ) s - 2 * min (t : ℝ) s := by
      intro s
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, minPath, linPath,
        ContinuousMap.coe_mk, Real.coe_toNNReal _ t.2.1, smul_eq_mul]
      ring
    set p := w + linPath K θ with hp
    have h1 : ∀ s : Icc (0 : ℝ) K, linPot φ ζ ε s (p s - 2 * min (t : ℝ) s)
        = shiftPot φ ζ ε s (p s) - 2 * (if (s : ℝ) < ε then 0 else min (s : ℝ) t) := by
      intro s
      unfold linPot shiftPot
      split_ifs with hs
      · rw [min_eq_right (hs.le.trans ht)]; ring
      · rw [min_comm]; ring
    have h2 : linPot φ ζ ε e (p e - 2 * min (t : ℝ) e) = shiftPot φ ζ ε e (p e) - 2 * t := by
      rw [h1, ite_eq_right (not_lt.2 hεe), min_eq_right (t.2.2.trans he.ge)]
    simp only [hv]
    rw [h2]
    simp_rw [h1]
    rw [integral_sub (integrable_shiftPot h hζ ε p.continuous)
      ((integrable_ite (f := fun _ => 0) (g := fun s => min (s : ℝ) t) continuous_const
        (by fun_prop) ε).const_mul 2), integral_const_mul]
    unfold minInt
    ring
  simp_rw [hpt] at hsh
  rw [integral_mul_const] at hsh
  have hl : ∀ w : PathC K, F w * Real.exp (-2 * (w t + θ * t))
      = Real.exp (2 * t - 2 * θ * t)
        * (Real.exp (-2 * w t - (-2) ^ 2 * t / 2) * F w) := by
    intro w
    rw [← mul_assoc, ← Real.exp_add, mul_comm]
    ring_nf
  refine (integral_congr_ae (Eventually.of_forall hl)).trans ?_
  rw [integral_const_mul, hsh, mainQ, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The value of the linearised density at the straight path `s ↦ θ s`. -/
noncomputable def lineDens (ρ : Measure (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K)
    (φ : Icc (0 : ℝ) K → ℝ → ℝ) (ζ : Icc (0 : ℝ) K → ℝ) (ε θ : ℝ) : ℝ :=
  dens ρ e (linPot φ ζ ε) (linPath K θ)

theorem linDens_bounds [IsProbabilityMeasure ρ] (h : TailPotential K C φ u) (hζ : Continuous ζ)
    (e t : Icc (0 : ℝ) K) (ε θ : ℝ) (w : PathC K) :
    lineDens ρ e φ ζ ε θ * Real.exp (-pathN ρ e t w)
        ≤ dens ρ e (linPot φ ζ ε) (w + linPath K θ) ∧
      dens ρ e (linPot φ ζ ε) (w + linPath K θ)
        ≤ lineDens ρ e φ ζ ε θ * Real.exp (pathN ρ e t w) := by
  have h1 := dens_bounds (ρ := ρ) (ψ := linPot φ ζ ε) (ψ' := linPot φ ζ ε) (b := 0) e t w
    (linPath K θ)
    ((linPot_lipschitz h e _ _).trans (le_of_eq (by congr 1; ring)))
    (fun s => (linPot_lipschitz h s _ _).trans (le_of_eq (by rw [add_zero]; congr 1; ring)))
    (integrable_linPot h hζ ε (by fun_prop)) (integrable_linPot h hζ ε (by fun_prop))
  simpa only [add_zero, lineDens] using h1

theorem shiftDens_bounds [IsProbabilityMeasure ρ] (h : TailPotential K C φ u) (hζ : Continuous ζ)
    {e : Icc (0 : ℝ) K} (hεe : ε ≤ e) (θ : ℝ) (w : PathC K) :
    lineDens ρ e φ ζ ε θ * Real.exp (-(pathN ρ e e w + 2 * K))
        ≤ dens ρ e (shiftPot φ ζ ε) (w + linPath K θ) ∧
      dens ρ e (shiftPot φ ζ ε) (w + linPath K θ)
        ≤ lineDens ρ e φ ζ ε θ * Real.exp (pathN ρ e e w + 2 * K) := by
  refine dens_bounds (ρ := ρ) (ψ := shiftPot φ ζ ε) (ψ' := linPot φ ζ ε) (b := 2 * K) e e w
    (linPath K θ) ?_ (fun s => ?_) (integrable_shiftPot h hζ ε (by fun_prop))
    (integrable_linPot h hζ ε (by fun_prop))
  · rw [shiftPot, linPot, ite_eq_right (not_lt.2 hεe), ite_eq_right (not_lt.2 hεe)]
    exact le_of_eq (by congr 1; ring)
  · have h0 := s.2.1
    have h1 := s.2.2
    unfold shiftPot linPot
    split_ifs
    · refine (h.lipschitz s _ _).trans ?_
      have h2 : w s + linPath K θ s - 2 * (s : ℝ) - linPath K θ s = w s - 2 * s := by ring
      rw [h2]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * s)]
      linarith
    · have h2 : w s + linPath K θ s + ζ s - (linPath K θ s + ζ s) = w s := by ring
      rw [h2]
      linarith

/-- `exp (-c N)` is integrable with a positive integral. -/
theorem exp_neg_pathN_pos [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ) {c : ℝ} (hc : 0 ≤ c)
    (e t : Icc (0 : ℝ) K) : Integrable (fun w => Real.exp (-(c * pathN ρ e t w))) μ ∧
      0 < ∫ w, Real.exp (-(c * pathN ρ e t w)) ∂μ := by
  have := hμ.prob
  have hi : Integrable (fun w => Real.exp (-(c * pathN ρ e t w))) μ := by
    refine Integrable.of_bound (C := 1)
      ((measurable_pathN e t).const_mul c).neg.exp.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (pathN_nonneg e t w)))
  exact ⟨hi, integral_exp_pos hi⟩

/-- **Step 4, the size (4)**: `c d_θ ≤ Q_θ ≤ C d_θ` with constants that do not depend on `θ`. -/
theorem mainQ_bounds [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ) (h : TailPotential K C φ u)
    (hζ : Continuous ζ) {e : Icc (0 : ℝ) K} (hεe : ε ≤ e) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ θ : ℝ, c * lineDens ρ e φ ζ ε θ ≤ mainQ ρ μ e φ ζ ε θ ∧
      mainQ ρ μ e φ ζ ε θ ≤ C' * lineDens ρ e φ ζ ε θ := by
  obtain ⟨i1, h1⟩ := exp_neg_pathN_pos (ρ := ρ) hμ zero_le_one e e
  obtain ⟨i2, h2⟩ := exp_pathN_moment (ρ := ρ) hμ zero_le_one e e
  simp only [one_mul] at i1 h1 i2 h2
  refine ⟨Real.exp (-(2 * K)) * ∫ w, Real.exp (-pathN ρ e e w) ∂μ,
    Real.exp (2 * K) * (6 * Real.exp ((3 * 1) ^ 2 * K / 2)), by positivity, by positivity,
    fun θ => ?_⟩
  have hd : 0 < lineDens ρ e φ ζ ε θ := dens_pos _ _ _
  have hm : Measurable fun w : PathC K => dens ρ e (shiftPot φ ζ ε) (w + linPath K θ) :=
    (measurable_dens (measurable_shiftPot h hζ ε)).comp (by fun_prop)
  have hup : ∀ w, dens ρ e (shiftPot φ ζ ε) (w + linPath K θ)
      ≤ lineDens ρ e φ ζ ε θ * Real.exp (2 * K) * Real.exp (pathN ρ e e w) := fun w => by
    have := (shiftDens_bounds (ρ := ρ) h hζ hεe θ w).2
    rwa [Real.exp_add, mul_comm (Real.exp _), ← mul_assoc] at this
  have hlo : ∀ w, lineDens ρ e φ ζ ε θ * Real.exp (-(2 * K)) * Real.exp (-pathN ρ e e w)
      ≤ dens ρ e (shiftPot φ ζ ε) (w + linPath K θ) := fun w => by
    have := (shiftDens_bounds (ρ := ρ) h hζ hεe θ w).1
    rwa [neg_add, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc] at this
  have hi : Integrable (fun w => dens ρ e (shiftPot φ ζ ε) (w + linPath K θ)) μ := by
    refine (i2.const_mul (lineDens ρ e φ ζ ε θ * Real.exp (2 * K))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (dens_pos _ _ _)]
    exact hup w
  constructor
  · have h3 := integral_mono (i1.const_mul (lineDens ρ e φ ζ ε θ * Real.exp (-(2 * K)))) hi hlo
    rw [integral_const_mul] at h3
    calc _ = lineDens ρ e φ ζ ε θ * Real.exp (-(2 * K)) * ∫ w, Real.exp (-pathN ρ e e w) ∂μ := by
          ring
      _ ≤ _ := h3
  · have h3 := integral_mono hi (i2.const_mul (lineDens ρ e φ ζ ε θ * Real.exp (2 * K))) hup
    rw [integral_const_mul] at h3
    calc _ ≤ lineDens ρ e φ ζ ε θ * Real.exp (2 * K) * ∫ w, Real.exp (pathN ρ e e w) ∂μ := h3
      _ ≤ lineDens ρ e φ ζ ε θ * Real.exp (2 * K) * (6 * Real.exp ((3 * 1) ^ 2 * K / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

end KacSpinGlass.General
