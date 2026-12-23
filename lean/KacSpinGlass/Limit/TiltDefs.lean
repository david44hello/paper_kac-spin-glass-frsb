-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.WithDensity

/-!
# The cavity reweighting as a random law

`tiltKernel G a Y (ω, g)` is the law `a(v) cosh(Y(v, g)) G ω (dv) / Z`, and `cavityLaw Q γ G a Y` is
the joint law of the environment `ω ~ Q`, the field `g ~ γ` and i.i.d. vectors from it.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A weight: measurable, positive, and between `1` and a constant on the unit ball. -/
structure IsTiltWeight (a : E → ℝ) : Prop where
  meas : Measurable a
  pos : ∀ v, 0 < a v
  one_le : ∀ v, ‖v‖ ≤ 1 → 1 ≤ a v
  bdd : ∃ A, ∀ v, ‖v‖ ≤ 1 → a v ≤ A

theorem isTiltWeight_radial [BorelSpace E] (β : ℝ) : IsTiltWeight (radial β : E → ℝ) where
  meas := by unfold radial; fun_prop
  pos v := Real.exp_pos _
  one_le v hv := by
    refine Real.one_le_exp ?_
    have h : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
    have := mul_nonneg (sq_nonneg β) (sub_nonneg.2 h)
    linarith
  bdd := ⟨Real.exp (β ^ 2 / 2), fun v _ => by
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg (sq_nonneg β) (sq_nonneg ‖v‖)
    linarith⟩

theorem isTiltWeight_one : IsTiltWeight (fun _ : E => (1 : ℝ)) where
  meas := measurable_const
  pos _ := one_pos
  one_le _ _ := le_rfl
  bdd := ⟨1, fun _ _ => le_rfl⟩

theorem isProbabilityMeasure_tiltMeasure (G : Measure E) [IsProbabilityMeasure G] {a y : E → ℝ}
    (ha : ∀ v, 0 < a v) : IsProbabilityMeasure (tiltMeasure G a y) := by
  unfold tiltMeasure
  split_ifs with h
  · have hpos : ∀ v, 0 < a v * Real.cosh (y v) := fun v => mul_pos (ha v) (Real.cosh_pos _)
    have hZ : 0 < tiltZ G a y := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) h).2 ?_
      rw [show Function.support (fun v => a v * Real.cosh (y v)) = Set.univ from
        Set.eq_univ_of_forall fun v => (hpos v).ne']
      simp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Filter.Eventually.of_forall fun v => (div_pos (hpos v) hZ).le), integral_div]
    change ENNReal.ofReal (tiltZ G a y / tiltZ G a y) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

variable (G : Kernel Ω₀ E) [IsMarkovKernel G] (a : E → ℝ) (Y : E → Γ → ℝ)

/-- The reweighted random law. -/
noncomputable def tiltKernel (ha : Measurable a) (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Kernel (Ω₀ × Γ) E where
  toFun p := tiltMeasure (G p.1) a fun v => Y v p.2
  measurable' := by
    classical
    let G' : Kernel (Ω₀ × Γ) E := G.comap Prod.fst measurable_fst
    let f : Ω₀ × Γ → E → ℝ := fun p v => a v * Real.cosh (Y v p.2)
    have hf : Measurable (Function.uncurry f) :=
      (ha.comp measurable_snd).mul (Real.measurable_cosh.comp
        (hY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    have hs : MeasurableSet {p | Integrable (f p) (G' p)} := by
      have h : {p | Integrable (f p) (G' p)} = {p | ∫⁻ v, ‖f p v‖ₑ ∂G' p < ⊤} := by
        ext p
        exact ⟨fun h => h.2, fun h => ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
      rw [h]
      exact measurableSet_lt (Measurable.lintegral_kernel_prod_right hf.enorm) measurable_const
    have hZ : Measurable fun p => ∫ v, f p v ∂G' p :=
      (StronglyMeasurable.integral_kernel_prod_right (κ := G') hf.stronglyMeasurable).measurable
    let D : Ω₀ × Γ → E → ENNReal := fun p v => ENNReal.ofReal (f p v / ∫ w, f p w ∂G' p)
    have hD : Measurable (Function.uncurry D) :=
      (hf.div (hZ.comp measurable_fst)).ennreal_ofReal
    have key : (fun p : Ω₀ × Γ => tiltMeasure (G p.1) a fun v => Y v p.2)
        = Kernel.piecewise hs (Kernel.withDensity G' D) G' := by
      funext p
      rw [Kernel.piecewise_apply, Kernel.withDensity_apply _ hD]
      rfl
    rw [key]
    exact Kernel.measurable _

variable {a Y}

theorem tiltKernel_apply (ha : Measurable a) (hY : Measurable fun p : E × Γ => Y p.1 p.2)
    (p : Ω₀ × Γ) : tiltKernel G a Y ha hY p = tiltMeasure (G p.1) a fun v => Y v p.2 := rfl

theorem isMarkovKernel_tiltKernel (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) : IsMarkovKernel (tiltKernel G a Y ha.meas hY) :=
  ⟨fun p => isProbabilityMeasure_tiltMeasure _ ha.pos⟩

/-- The joint law of the environment, the field and i.i.d. vectors from the reweighted law. -/
noncomputable def cavityLaw (Q : Measure Ω₀) (γ : Measure Γ) (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) : Measure ((Ω₀ × Γ) × (ℕ → E)) :=
  haveI := isMarkovKernel_tiltKernel G ha hY
  sampleLaw (Q.prod γ) (tiltKernel G a Y ha.meas hY)

end KacSpinGlass.Limit
