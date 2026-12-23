-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DiffusionPathLaw
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The Parisi diffusion on the path space: uniqueness, existence and law

* `eqOn_of_solves`: two continuous solutions of `z_s = x + ∫_r^s a(q) u(q, z_q) dq + b_s` agree.
* `solL r x`: a measurable left inverse of `solR r x`. For almost every Brownian path `w` the path
  `flowC r x w = solL r x (w - stop r w)` solves the diffusion equation (`ae_flowC`). Existence
  follows from the change of measure: the increments of `w` have the law of `solR r x` of a random
  path, so almost surely they are in the range of `solR r x`.
* `map_flowC_eval`: the law of `flowC r x w` at the time `t` has the density `pDens ρ φ r x t`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### Uniqueness -/

/-- Gronwall: a continuous `d` with `|d_s| ≤ ∫_r^s |d|` on `[r, t]` is zero. -/
theorem eq_zero_of_le_integral {r t : ℝ} (hrt : r ≤ t) {d : ℝ → ℝ} (hd : ContinuousOn d (Icc r t))
    (h : ∀ s ∈ Icc r t, |d s| ≤ ∫ q in r..s, |d q|) : ∀ s ∈ Icc r t, d s = 0 := by
  set D : ℝ → ℝ := fun q => |d (projIcc r t hrt q)| with hD
  have hDc : Continuous D :=
    (hd.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun q => (projIcc r t hrt q).2).abs
  have hDe : ∀ q ∈ Icc r t, D q = |d q| := fun q hq => by
    simp only [hD, projIcc_of_mem hrt hq]
  have hint : ∀ s ∈ Icc r t, ∫ q in r..s, |d q| = ∫ q in r..s, D q := fun s hs =>
    intervalIntegral.integral_congr fun q hq => by
      rw [uIcc_of_le hs.1] at hq
      exact (hDe q ⟨hq.1, hq.2.trans hs.2⟩).symm
  have hder : ∀ s, HasDerivAt (fun s => ∫ q in r..s, D q) (D s) s := fun s =>
    (hDc.integral_hasStrictDerivAt r s).hasDerivAt
  have hE := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => ∫ q in r..s, D q)
    (f' := D) (δ := 0) (K := 1) (ε := 0) (a := r) (b := t)
    (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => (hder s).hasDerivWithinAt)
    (by simp) fun s hs => by
      have hs' : s ∈ Icc r t := ⟨hs.1, hs.2.le⟩
      rw [one_mul, add_zero, Real.norm_eq_abs, hDe s hs', abs_abs, ← hint s hs']
      exact (h s hs').trans (le_abs_self _)
  intro s hs
  have h1 := hE s hs
  rw [gronwallBound_ε0_δ0, ← hint s hs] at h1
  exact abs_nonpos_iff.1 ((h s hs).trans ((le_abs_self _).trans h1))

section Unique

variable [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
include sol

omit [IsProbabilityMeasure ρ] in
theorem abs_u_sub_le {q : ℝ} (hq : q ∈ Icc 0 K) (y y' : ℝ) : |u q y - u q y'| ≤ |y - y'| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ => (sol.deriv_u q hq x).hasDerivWithinAt)
    (fun x _ => sol.V_bounds hq x) (mem_univ y') (mem_univ y)

theorem intervalIntegrable_drift {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ K) {z : ℝ → ℝ}
    (hz : ContinuousOn z (Icc r s)) :
    IntervalIntegrable (fun q => distFun ρ q * u q (z q)) volume r s := by
  refine (intervalIntegrable_distFun r s).mul_continuousOn ?_
  rw [uIcc_of_le hrs]
  exact sol.cont_u.comp (continuousOn_id.prodMk hz) fun q hq =>
    ⟨⟨hr.trans hq.1, hq.2.trans hs⟩, mem_univ _⟩

/-- **Uniqueness**, up to any time `t ≤ K`. -/
theorem eqOn_of_solves {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ K) {x : ℝ} {b z z' : ℝ → ℝ}
    (hz : ContinuousOn z (Icc r t)) (hz' : ContinuousOn z' (Icc r t))
    (h : ∀ s ∈ Icc r t, z s = x + (∫ q in r..s, distFun ρ q * u q (z q)) + b s)
    (h' : ∀ s ∈ Icc r t, z' s = x + (∫ q in r..s, distFun ρ q * u q (z' q)) + b s) :
    ∀ s ∈ Icc r t, z s = z' s := by
  rcases lt_or_ge t r with htr | hrt
  · intro s hs
    exact absurd (hs.1.trans hs.2) (not_le.2 htr)
  intro s hs
  refine sub_eq_zero.1 (eq_zero_of_le_integral hrt (hz.sub hz') (fun s hs => ?_) s hs)
  have hsub : Icc r s ⊆ Icc r t := Icc_subset_Icc_right hs.2
  have h1 : z s - z' s = ∫ q in r..s, (distFun ρ q * u q (z q) - distFun ρ q * u q (z' q)) := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_drift sol hr hs.1 (hs.2.trans ht) (hz.mono hsub))
      (intervalIntegrable_drift sol hr hs.1 (hs.2.trans ht) (hz'.mono hsub)), h s hs, h' s hs]
    ring
  rw [Pi.sub_apply, h1]
  refine (Real.norm_eq_abs _).symm.trans_le (intervalIntegral.norm_integral_le_of_norm_le hs.1
    (Eventually.of_forall fun q hq => ?_) ?_)
  · have hqK : q ∈ Icc 0 K := ⟨hr.trans hq.1.le, hq.2.trans (hs.2.trans ht)⟩
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (distFun_nonneg q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (distFun_le_one q)).trans
      (abs_u_sub_le sol hqK _ _)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1]
    exact ((hz.sub hz').mono hsub).abs

omit [IsProbabilityMeasure ρ] sol in
/-- The drift along a path, with a real time variable. -/
theorem driftI_eq_integral {r s : Icc (0 : ℝ) K} (hrs : r ≤ s) (y : PathC K) {z : ℝ → ℝ}
    (hz : ∀ q : Icc (0 : ℝ) K, r ≤ q → q ≤ s → z q = y q) :
    driftI ρ u r y s = ∫ q in (r : ℝ)..s, distFun ρ q * u q (z q) := by
  have hrs' : (r : ℝ) ≤ s := hrs
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le hrs'] at hq
  have hq' : q ∈ Icc 0 K := ⟨r.2.1.trans hq.1, hq.2.trans s.2.2⟩
  simp only [projIcc_of_mem _ hq', ← hz ⟨q, hq'⟩ hq.1 hq.2]

/-- A path solves the diffusion equation driven by `solR r x y`. -/
theorem solves_of_solR (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) (y : PathC K) :
    ∀ s ∈ Icc (r : ℝ) K, y (projIcc 0 K hK s)
      = x + (∫ q in (r : ℝ)..s, distFun ρ q * u q (y (projIcc 0 K hK q)))
        + solR sol r x y (projIcc 0 K hK s) := by
  intro s hs
  have hs' : s ∈ Icc 0 K := ⟨r.2.1.trans hs.1, hs.2⟩
  have hrs : r ≤ ⟨s, hs'⟩ := hs.1
  rw [projIcc_of_mem hK hs', solR_apply, max_eq_right hrs,
    driftI_eq_integral hrs y (z := fun q => y (projIcc 0 K hK q))
      fun q _ _ => by rw [projIcc_val]]
  ring

theorem solR_injective (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) :
    Function.Injective (solR sol r x) := by
  intro y y' h
  ext s
  have hc : ∀ v : PathC K, ContinuousOn (fun q => v (projIcc 0 K hK q)) (Icc (r : ℝ) K) := fun v =>
    (v.continuous.comp continuous_projIcc).continuousOn
  rcases le_total s r with hs | hs
  · have h1 := congrArg (fun v : PathC K => v s) h
    simp only [solR_apply, max_eq_left hs] at h1
    simpa [driftI] using h1
  · have h1 := eqOn_of_solves sol r.2.1 le_rfl (hc y) (hc y') (solves_of_solR sol hK r x y)
      (h ▸ solves_of_solR sol hK r x y') s ⟨hs, s.2.2⟩
    simpa only [projIcc_val] using h1

theorem measurableEmbedding_solR (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) :
    MeasurableEmbedding (solR sol r x) :=
  (continuous_solR sol r x).measurableEmbedding (solR_injective sol hK r x)

/-! ### The solution map -/

/-- The solution of the diffusion equation as a function of the driving path; it is `0` if there is
no solution. -/
noncomputable def solL (r : Icc (0 : ℝ) K) (x : ℝ) : PathC K → PathC K :=
  Function.extend (solR sol r x) id fun _ => 0

theorem measurable_solL (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) : Measurable (solL sol r x) :=
  (measurableEmbedding_solR sol hK r x).measurable_extend measurable_id measurable_const

theorem solL_solR (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) (y : PathC K) :
    solL sol r x (solR sol r x y) = y :=
  (solR_injective sol hK r x).extend_apply _ _ _

/-- The diffusion started at `(r, x)` as a function of the Brownian path. -/
noncomputable def flowC (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) : PathC K :=
  solL sol r x (incP r w)

theorem measurable_flowC (hK : 0 ≤ K) (r : Icc (0 : ℝ) K) (x : ℝ) : Measurable (flowC sol r x) :=
  (measurable_solL sol hK r x).comp (continuous_incP r).measurable

end Unique

/-! ### Existence and law -/

section Law

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol hμ

/-- **Existence:** almost surely `flowC r x w` is driven by the increments of `w`. -/
theorem ae_solR_flowC (r : Icc (0 : ℝ) K) (x : ℝ) :
    ∀ᵐ w ∂μ, solR sol r x (flowC sol r x w) = incP r w := by
  have hR := (continuous_solR sol r x).measurable
  have hL := measurable_solL sol hK.le r x
  have hm : Measurable fun w => solR sol r x (startC r x w) := (continuous_drv sol r x).measurable
  have hS : MeasurableSet {v : PathC K | solR sol r x (solL sol r x v) = v} :=
    measurableSet_eq_fun (hR.comp hL) measurable_id
  have h1 : ∀ᵐ v ∂μ.map (incP r), solR sol r x (solL sol r x v) = v := by
    rw [← map_solR_startC hK hsupp sol hμ (e := ⟨K, hK.le, le_rfl⟩) rfl x,
      ae_map_iff hm.aemeasurable hS]
    exact Eventually.of_forall fun w => by rw [solL_solR sol hK.le]
  exact ae_of_ae_map (continuous_incP r).measurable.aemeasurable h1

/-- **Existence:** almost surely `flowC r x w` solves the diffusion equation on `[r, K]`. -/
theorem ae_flowC (r : Icc (0 : ℝ) K) (x : ℝ) :
    ∀ᵐ w ∂μ, ∀ s ∈ Icc (r : ℝ) K, flowC sol r x w (projIcc 0 K hK.le s)
      = x + (∫ q in (r : ℝ)..s, distFun ρ q * u q (flowC sol r x w (projIcc 0 K hK.le q)))
        + (w (projIcc 0 K hK.le s) - w r) := by
  filter_upwards [ae_solR_flowC hK hsupp sol hμ r x] with w hw s hs
  have hs' : s ∈ Icc 0 K := ⟨r.2.1.trans hs.1, hs.2⟩
  have hrs : r ≤ ⟨s, hs'⟩ := hs.1
  have h1 := solves_of_solR sol hK.le r x (flowC sol r x w) s hs
  rw [hw] at h1
  rw [h1, projIcc_of_mem hK.le hs', incP_of_ge hrs]

/-- **The law of the whole diffusion** has the density `pDens ρ φ r x K` with respect to the
Brownian path `startC r x w`. -/
theorem map_flowC {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    μ.map (flowC sol r x)
      = (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x e w)).map (startC r x) := by
  have hL := measurable_solL sol hK.le r x
  have hs : Measurable (startC r x) :=
    ((continuous_startC r).comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable fun w => solR sol r x (startC r x w) := (continuous_drv sol r x).measurable
  have h1 : μ.map (flowC sol r x) = (μ.map (incP r)).map (solL sol r x) :=
    (Measure.map_map hL (continuous_incP r).measurable).symm
  rw [h1, ← map_solR_startC hK hsupp sol hμ he x, Measure.map_map hL hm]
  congr 1
  funext w
  exact solL_solR sol hK.le r x _

/-- For the value at the time `t` the density at the time `K` may be replaced by the density at the
time `t`. -/
theorem map_pDens_eval {r t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hr : r ≤ t) (x : ℝ) :
    (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x e w)).map (fun w => startC r x w t)
      = (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x t w)).map
        fun w => startC r x w t := by
  classical
  have hte : t ≤ e := by
    have h : (t : ℝ) ≤ e := by rw [he]; exact t.2.2
    exact h
  have hsc : Continuous fun w => startC r x w t :=
    (by fun_prop : Continuous fun v : PathC K => v t).comp
      ((continuous_startC r).comp (continuous_const.prodMk continuous_id))
  have hm := hsc.measurable
  have h1 := isProbabilityMeasure_pDens hK hsupp sol hμ hr x
  have h2 := isProbabilityMeasure_pDens hK hsupp sol hμ (hr.trans hte) x
  ext A hA
  have hAm := hm hA
  set G : PathC K → ℝ := ((fun w => startC r x w t) ⁻¹' A).indicator fun _ => 1 with hG
  have hGg : ExpGrowth G := ExpGrowth.of_bounded (measurable_const.indicator hAm) (M := 1)
    fun w => by rw [hG, indicator_apply]; split_ifs <;> simp
  have hGt : ∀ w, G (stop t w) = G w := fun w => by
    simp only [hG, indicator_apply, mem_preimage, startC_stop, stop_apply, min_self]
  rw [Measure.map_apply hm hA, Measure.map_apply hm hA, ← ofReal_measureReal, ← ofReal_measureReal,
    ← integral_indicator_one hAm, ← integral_indicator_one hAm]
  congr 1
  have h3 := integral_withDensity_pDens (μ := μ) hK hsupp sol hr x G
  have h4 := integral_withDensity_pDens (μ := μ) hK hsupp sol (hr.trans hte) x G
  exact h4.trans ((integral_pDens_mul hK hsupp sol hμ he hr x hGg hGt).trans h3.symm)

/-- **The law of the diffusion at the time `t`.** -/
theorem map_flowC_eval {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ) :
    μ.map (fun w => flowC sol r x w t)
      = (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x t w)).map
        fun w => startC r x w t := by
  have he : ((⟨K, hK.le, le_rfl⟩ : Icc (0 : ℝ) K) : ℝ) = K := rfl
  have hev : Measurable fun v : PathC K => v t := Continuous.measurable (by fun_prop)
  have hs : Measurable (startC r x) :=
    ((continuous_startC r).comp (continuous_const.prodMk continuous_id)).measurable
  rw [← map_pDens_eval hK hsupp sol hμ he hr x]
  have h1 : μ.map (fun w => flowC sol r x w t) = (μ.map (flowC sol r x)).map fun v => v t :=
    (Measure.map_map hev (measurable_flowC sol hK.le r x)).symm
  rw [h1, map_flowC hK hsupp sol hμ he x, Measure.map_map hev hs]
  rfl

end Law

end KacSpinGlass.Limit
