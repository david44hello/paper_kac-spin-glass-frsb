-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.PathSpace
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The law of Brownian motion on `C([0, K])`: Markov property and moments of the norm

`PathLaw K μ` adds to `WienerLaw K μ` three facts that Theorem C.1, Step 2 needs:
* `splice`: the path after time `t` may be replaced by an independent copy of its increments;
* `incr`: the increments are Gaussian;
* `exp_norm`: `exp (c ‖w‖)` is integrable for every `c` (Fernique).
`pathLaw_map` proves them for every Brownian motion.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

variable {K : ℝ}

/-- `s ↦ min s t` on `[0, K]`. -/
def minMap (t : Icc (0 : ℝ) K) : C(Icc (0 : ℝ) K, Icc (0 : ℝ) K) := ⟨fun s => min s t, by fun_prop⟩

/-- The path stopped at time `t`. -/
def stop (t : Icc (0 : ℝ) K) (w : PathC K) : PathC K := w.comp (minMap t)

@[simp] theorem stop_apply (t s : Icc (0 : ℝ) K) (w : PathC K) : stop t w s = w (min s t) := rfl

@[fun_prop] theorem continuous_stop (t : Icc (0 : ℝ) K) : Continuous (stop t) :=
  ContinuousMap.continuous_precomp _

theorem stop_stop {s t : Icc (0 : ℝ) K} (hst : s ≤ t) (w : PathC K) :
    stop s (stop t w) = stop s w := by
  ext r
  simp only [stop_apply]
  rw [min_eq_left ((min_le_right r s).trans hst)]

/-- The path `w` up to time `t`, then the increments of `w'`. -/
def splice (t : Icc (0 : ℝ) K) (w w' : PathC K) : PathC K := stop t w + (w' - stop t w')

theorem splice_of_le {t s : Icc (0 : ℝ) K} (h : s ≤ t) (w w' : PathC K) :
    splice t w w' s = w s := by
  simp [splice, min_eq_left h]

theorem splice_of_ge {t s : Icc (0 : ℝ) K} (h : t ≤ s) (w w' : PathC K) :
    splice t w w' s = w t + (w' s - w' t) := by
  simp [splice, min_eq_right h]

theorem stop_splice (t : Icc (0 : ℝ) K) (w w' : PathC K) : stop t (splice t w w') = stop t w := by
  ext s
  simp only [stop_apply, splice_of_le (min_le_right s t)]

@[fun_prop] theorem continuous_splice (t : Icc (0 : ℝ) K) :
    Continuous fun p : PathC K × PathC K => splice t p.1 p.2 := by
  unfold splice
  fun_prop

/-- The facts about Brownian motion on `[0, K]` that Theorem C.1, Step 2 uses. -/
structure PathLaw (K : ℝ) (μ : Measure (PathC K)) : Prop where
  wiener : WienerLaw K μ
  splice_map : ∀ t : Icc (0 : ℝ) K, (μ.prod μ).map (fun p => splice t p.1 p.2) = μ
  incr : ∀ s t : Icc (0 : ℝ) K, s ≤ t →
    μ.map (fun w => w t - w s) = (gaussianReal 0 1).map fun z => √((t : ℝ) - s) * z
  exp_norm : ∀ c : ℝ, Integrable (fun w : PathC K => Real.exp (c * ‖w‖)) μ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The product of the law with itself is invariant under rotations. -/
theorem map_rotation_eq (hK : 0 ≤ K) (hB : IsPreBrownianReal B P) {W : Ω → PathC K}
    (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (θ : ℝ) :
    ((P.map W).prod (P.map W)).map (ContinuousLinearMap.rotation θ) = (P.map W).prod (P.map W) := by
  have : Nonempty (Icc (0 : ℝ) K) := ⟨⟨0, le_rfl, hK⟩⟩
  have hμ := wienerLaw_map hK hB hWm hW
  have := hμ.prob
  set μ := P.map W with hμdef
  set d := denseSeq (Icc (0 : ℝ) K) with hd
  -- evaluation of a pair of paths at a dense sequence
  have hΦ : MeasurableEmbedding fun (p : PathC K × PathC K) (n : ℕ) => (p.1 (d n), p.2 (d n)) := by
    refine Continuous.measurableEmbedding (by fun_prop) ?_
    intro p q h
    have h1 : ∀ n, p.1 (d n) = q.1 (d n) ∧ p.2 (d n) = q.2 (d n) := fun n =>
      Prod.mk.injEq _ _ _ _ ▸ congrFun h n
    refine Prod.ext ?_ ?_
    · exact ContinuousMap.coe_injective ((denseRange_denseSeq _).equalizer p.1.continuous
        q.1.continuous (funext fun n => (h1 n).1))
    · exact ContinuousMap.coe_injective ((denseRange_denseSeq _).equalizer p.2.continuous
        q.2.continuous (funext fun n => (h1 n).2))
  set R := ContinuousLinearMap.rotation (E := PathC K) θ with hR
  have hkey : (μ.prod μ).map (fun p n => ((R p).1 (d n), (R p).2 (d n)))
      = (μ.prod μ).map (fun p n => (p.1 (d n), p.2 (d n))) := by
    refine (map_eq_iff_forall_finset_map_restrict_eq (P := μ.prod μ)
      (X := fun n p => ((R p).1 (d n), (R p).2 (d n))) (Y := fun n p => (p.1 (d n), p.2 (d n)))
      (Continuous.aemeasurable (by fun_prop)) (Continuous.aemeasurable (by fun_prop))).2 fun I => ?_
    -- the finite-dimensional law is a centred Gaussian
    set ev : PathC K → I → ℝ := fun w i => w (d i) with hev
    have hevm : Measurable ev := Continuous.measurable (by fun_prop)
    have hG : IsGaussian (μ.map ev) := by
      have h1 := (hB.isGaussianProcess.comp_right fun n => (d n : ℝ).toNNReal).hasGaussianLaw I
      have h2 := h1.isGaussian_map
      have h3 : μ.map ev = P.map fun ω => I.restrict fun n => B (d n : ℝ).toNNReal ω := by
        rw [hμdef, AEMeasurable.map_map_of_aemeasurable hevm.aemeasurable hWm]
        refine Measure.map_congr ?_
        filter_upwards [hW] with ω hω
        funext i
        exact hω _
      rw [h3]
      exact h2
    have hcent : ∀ L : StrongDual ℝ (I → ℝ), (μ.map ev)[L] = 0 := by
      intro L
      have h1 : ∫ x, L x ∂μ.map ev = ∫ w, L (ev w) ∂μ :=
        integral_map hevm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
      have h2 : ∫ w, L (ev w) ∂μ = -∫ w, L (ev w) ∂μ := by
        conv_lhs => rw [← hμ.neg_inv]
        have hc : Continuous fun w => L (ev w) := by fun_prop
        rw [integral_map (Continuous.aemeasurable (by fun_prop)) hc.aestronglyMeasurable,
          ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        have h3 : ev (-w) = -ev w := by ext i; simp [hev]
        simp only [h3, map_neg]
      rw [h1]; linarith
    have hrot := IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero hcent θ
    set pr : (I → ℝ) × (I → ℝ) → I → ℝ × ℝ := fun p i => (p.1 i, p.2 i) with hpr
    have hprm : Measurable pr := by fun_prop
    have h4 : (μ.prod μ).map (Prod.map ev ev) = (μ.map ev).prod (μ.map ev) :=
      (Measure.map_prod_map μ μ hevm hevm).symm
    have h5 : (μ.prod μ).map (fun p => I.restrict fun n => (p.1 (d n), p.2 (d n)))
        = ((μ.map ev).prod (μ.map ev)).map pr := by
      rw [← h4, Measure.map_map hprm (by fun_prop)]
      rfl
    have h6 : (μ.prod μ).map (fun p => I.restrict fun n => ((R p).1 (d n), (R p).2 (d n)))
        = (((μ.map ev).prod (μ.map ev)).map (ContinuousLinearMap.rotation θ)).map pr := by
      have hrm : Measurable (ContinuousLinearMap.rotation (E := I → ℝ) θ) := by fun_prop
      rw [← h4, Measure.map_map hprm hrm, Measure.map_map (hprm.comp hrm) (by fun_prop)]
      rfl
    rw [h5, h6, hrot]
  have hRm : Measurable R := R.continuous.measurable
  have hkey' : ((μ.prod μ).map R).map (fun p n => (p.1 (d n), p.2 (d n)))
      = (μ.prod μ).map (fun p n => (p.1 (d n), p.2 (d n))) := by
    rw [Measure.map_map hΦ.measurable hRm]
    exact hkey
  rw [← hΦ.comap_map ((μ.prod μ).map R), hkey', hΦ.comap_map]

/-- **The law of a Brownian motion is a `PathLaw`.** -/
theorem pathLaw_map (hK : 0 ≤ K) (hB : IsPreBrownianReal B P) {W : Ω → PathC K}
    (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) :
    PathLaw K (P.map W) := by
  have hμ := wienerLaw_map hK hB hWm hW
  have := hμ.prob
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hsub : ∀ t : Icc (0 : ℝ) K, Continuous fun w : PathC K => w - stop t w := fun t =>
      by fun_prop
  refine ⟨hμ, fun t => ?_, fun s t hst => ?_, fun c => ?_⟩
  · -- the stopped path and the increments after `t` are independent
    have h0 := hB.indepFun_shift (t : ℝ).toNNReal
    have h1 : IndepFun (fun ω => W ω - stop t (W ω)) (fun ω => stop t (W ω)) P := by
      refine indepFun_of_coe ?_
      refine (indepFun_of_coe (Y := fun ω (s : Icc (0 : ℝ) K) => (W ω - stop t (W ω)) s) ?_).symm
      refine IndepFun.symm ?_
      have hf : Measurable fun (x : ℝ≥0 → ℝ) (s : Icc (0 : ℝ) K) =>
          x ((s : ℝ).toNNReal - (t : ℝ).toNNReal) := by fun_prop
      have hg : Measurable fun (x : Iic (t : ℝ).toNNReal → ℝ) (s : Icc (0 : ℝ) K) =>
          x ⟨((min s t : Icc (0 : ℝ) K) : ℝ).toNNReal, Real.toNNReal_le_toNNReal
            (min_le_right s t)⟩ := by fun_prop
      refine (h0.comp hf hg).congr ?_ ?_
      · filter_upwards [hW] with ω hω
        funext s
        simp only [Function.comp_apply, ContinuousMap.sub_apply, stop_apply, hω]
        rcases le_total s t with h | h
        · have h2 : (s : ℝ).toNNReal ≤ (t : ℝ).toNNReal := Real.toNNReal_le_toNNReal h
          rw [min_eq_left h, tsub_eq_zero_of_le h2, add_zero, sub_self, sub_self]
        · have h2 : (t : ℝ).toNNReal ≤ (s : ℝ).toNNReal := Real.toNNReal_le_toNNReal h
          rw [min_eq_right h, add_tsub_cancel_of_le h2]
      · filter_upwards [hW] with ω hω
        funext s
        simp only [Function.comp_apply, stop_apply, hω]
    have hm1 : AEMeasurable (fun ω => W ω - stop t (W ω)) P :=
      (hsub t).measurable.comp_aemeasurable hWm
    have hm2 : AEMeasurable (fun ω => stop t (W ω)) P :=
      (continuous_stop t).measurable.comp_aemeasurable hWm
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hm2 hm1).1 h1.symm
    have hadd : Measurable fun p : PathC K × PathC K => p.1 + p.2 := by fun_prop
    calc ((P.map W).prod (P.map W)).map (fun p => splice t p.1 p.2)
        = (((P.map W).prod (P.map W)).map (Prod.map (stop t) fun w => w - stop t w)).map
            fun p => p.1 + p.2 := by
          rw [Measure.map_map hadd (by fun_prop)]; rfl
      _ = (((P.map W).map (stop t)).prod ((P.map W).map fun w => w - stop t w)).map
            fun p => p.1 + p.2 := by
          rw [Measure.map_prod_map _ _ (by fun_prop) (hsub t).measurable]
      _ = (P.map fun ω => (stop t (W ω), W ω - stop t (W ω))).map fun p => p.1 + p.2 := by
          rw [h2, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hWm,
            AEMeasurable.map_map_of_aemeasurable (hsub t).measurable.aemeasurable hWm]
          rfl
      _ = P.map W := by
          rw [AEMeasurable.map_map_of_aemeasurable hadd.aemeasurable (hm2.prodMk hm1)]
          congr 1
          funext ω
          simp
  · have h1 := (hB.hasLaw_sub (t : ℝ).toNNReal (s : ℝ).toNNReal).map_eq
    rw [AEMeasurable.map_map_of_aemeasurable (Continuous.aemeasurable (by fun_prop)) hWm]
    have h2 : (fun w : PathC K => w t - w s) ∘ W
        =ᵐ[P] B (t : ℝ).toNNReal - B (s : ℝ).toNNReal := by
      filter_upwards [hW] with ω hω
      simp [hω]
    rw [Measure.map_congr h2, h1]
    have h3 := gaussianReal_map_const_mul (μ := 0) (v := 1) √((t : ℝ) - s)
    rw [h3, mul_zero, mul_one]
    congr 1
    ext
    have hst' : (s : ℝ) ≤ t := hst
    have h4 : (0 : ℝ) ≤ t - s := sub_nonneg.2 hst'
    simp only [NNReal.coe_mk, Real.sq_sqrt h4, coe_nndist, Real.dist_eq]
    rw [Real.toNNReal_of_nonneg t.2.1, Real.toNNReal_of_nonneg s.2.1]
    exact abs_of_nonneg h4
  · obtain ⟨C, hC, hi⟩ := exists_integrable_exp_sq_of_map_rotation_eq_self
      (map_rotation_eq hK hB hWm hW _)
    refine (hi.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (Continuous.aestronglyMeasurable
      (by fun_prop)) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : c ^ 2 / (4 * C) + C * ‖w‖ ^ 2 - c * ‖w‖ = (c - 2 * C * ‖w‖) ^ 2 / (4 * C) := by
      field_simp
      ring
    have h2 : 0 ≤ (c - 2 * C * ‖w‖) ^ 2 / (4 * C) := by positivity
    linarith

end KacSpinGlass.General
