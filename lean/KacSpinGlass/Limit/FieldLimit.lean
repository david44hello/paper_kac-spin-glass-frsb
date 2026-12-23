-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldLaw
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# Integrals of the field over the vectors

The joint law of finitely many values of the field and of an integral `∫ φ(w, Y(w)) μ(dw)` depends
on the covariance only (`IsFieldLaw.map_integral_eq`): such an integral is the limit of averages
over independent draws `w` from `μ`, by the strong law of large numbers, and the averages depend on
finitely many values of the field.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

section Average

variable {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- The strong law of large numbers for independent draws from `μ`. -/
theorem ae_tendsto_average (μ : Measure E) [IsProbabilityMeasure μ] {ψ : E → V}
    (hψ : Measurable ψ) (hi : Integrable ψ μ) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, ψ (w k)) atTop
        (𝓝 (∫ w, ψ w ∂μ)) := by
  have hp : ∀ k : ℕ, MeasurePreserving (Function.eval k) (Measure.infinitePi fun _ : ℕ => μ) μ :=
    fun k => measurePreserving_eval_infinitePi _ k
  have h0 : ∫ w, ψ (w 0) ∂Measure.infinitePi (fun _ : ℕ => μ) = ∫ w, ψ w ∂μ := by
    have := integral_map (μ := Measure.infinitePi fun _ : ℕ => μ) (hp 0).measurable.aemeasurable
      (f := ψ) hψ.aestronglyMeasurable
    rw [(hp 0).map_eq] at this
    exact this.symm
  rw [← h0]
  refine strong_law_ae (fun k (w : ℕ → E) => ψ (w k)) ?_ ?_ fun k => ?_
  · exact ((hp 0).integrable_comp hψ.aestronglyMeasurable).2 hi
  · intro k l hkl
    exact (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => ψ) fun _ => hψ).indepFun hkl
  · refine ⟨(hψ.comp (measurable_pi_apply k)).aemeasurable,
      (hψ.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hk : ∀ k : ℕ, Measure.map (fun w : ℕ → E => ψ (w k)) (Measure.infinitePi fun _ => μ)
        = μ.map ψ := fun k => by
      rw [← (hp k).map_eq, Measure.map_map hψ (hp k).measurable, (hp k).map_eq]; rfl
    rw [hk k, hk 0]

end Average

variable {E Γ Γ' V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Γ] [MeasurableSpace Γ'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- The average of `φ(w, Y(w))` over the first `m` vectors. -/
noncomputable def average (φ : E → ℝ → V) (Y : E → Γ → ℝ) (m : ℕ) (w : ℕ → E) (g : Γ) : V :=
  (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, φ (w k) (Y (w k) g)

namespace IsFieldLaw

variable {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} {γ' : Measure Γ'} {Y' : E → Γ' → ℝ}
  {φ : E → ℝ → V}

theorem measurable_average (h : IsFieldLaw β γ Y) (hφ : Measurable (Function.uncurry φ)) (m : ℕ) :
    Measurable fun p : (ℕ → E) × Γ => average φ Y m p.1 p.2 := by
  refine Measurable.const_smul (Finset.measurable_sum _ fun k _ => ?_) _
  have h1 : Measurable fun p : (ℕ → E) × Γ => p.1 k := (measurable_pi_apply k).comp measurable_fst
  exact hφ.comp (h1.prodMk (h.meas.comp (h1.prodMk measurable_snd)))

theorem measurable_integral (h : IsFieldLaw β γ Y) (hφ : Measurable (Function.uncurry φ))
    (μ : Measure E) [IsProbabilityMeasure μ] : Measurable fun g => ∫ w, φ w (Y w g) ∂μ := by
  have h1 : Measurable fun p : Γ × E => φ p.2 (Y p.2 p.1) :=
    hφ.comp (measurable_snd.prodMk (h.meas.comp (measurable_snd.prodMk measurable_fst)))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- The expectation of a function of the values and of an average is the same for two fields. -/
theorem integral_average_eq (h : IsFieldLaw β γ Y) (h' : IsFieldLaw β γ' Y')
    (hφ : Measurable (Function.uncurry φ)) {n : ℕ} (v : Fin n → E)
    (H : (Fin n → ℝ) × V →ᵇ ℝ) (m : ℕ) (w : ℕ → E) :
    ∫ g, H (fun l => Y (v l) g, average φ Y m w g) ∂γ
      = ∫ g, H (fun l => Y' (v l) g, average φ Y' m w g) ∂γ' := by
  let u : Fin n ⊕ Fin m → E := Sum.elim v fun k => w k
  let K : (Fin n ⊕ Fin m → ℝ) → ℝ := fun x =>
    H (fun l => x (.inl l), (m : ℝ)⁻¹ • ∑ k : Fin m, φ (w k) (x (.inr k)))
  have hK : Measurable K := by
    refine H.continuous.measurable.comp ((Measurable.of_eval fun l => measurable_pi_apply _).prodMk
      (Measurable.const_smul (Finset.measurable_sum _ fun k _ => ?_) _))
    exact hφ.comp (measurable_const.prodMk (measurable_pi_apply _))
  have hu : Measurable fun g j => Y (u j) g := Measurable.of_eval fun j => h.measurable_eval _
  have hu' : Measurable fun g j => Y' (u j) g := Measurable.of_eval fun j => h'.measurable_eval _
  have key : ∫ g, K (fun j => Y (u j) g) ∂γ = ∫ g, K (fun j => Y' (u j) g) ∂γ' := by
    rw [← integral_map (φ := fun g j => Y (u j) g) hu.aemeasurable hK.aestronglyMeasurable,
      h.map_eq h' u, integral_map hu'.aemeasurable hK.aestronglyMeasurable]
  simpa only [K, u, average, Sum.elim_inl, Sum.elim_inr, Finset.sum_range] using key

/-- The averages converge to the integral, in the mean over the field and the vectors. -/
theorem tendsto_integral_average (h : IsFieldLaw β γ Y) (hφ : Measurable (Function.uncurry φ))
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hi : ∀ᵐ g ∂γ, Integrable (fun w => φ w (Y w g)) μ) {n : ℕ} (v : Fin n → E)
    (H : (Fin n → ℝ) × V →ᵇ ℝ) :
    Tendsto (fun m => ∫ w, ∫ g, H (fun l => Y (v l) g, average φ Y m w g) ∂γ
        ∂Measure.infinitePi (fun _ : ℕ => μ)) atTop
      (𝓝 (∫ g, H (fun l => Y (v l) g, ∫ w, φ w (Y w g) ∂μ) ∂γ)) := by
  have := h.prob
  have hv : Measurable fun g l => Y (v l) g := Measurable.of_eval fun l => h.measurable_eval _
  have hm : ∀ m, Measurable fun p : (ℕ → E) × Γ =>
      H (fun l => Y (v l) p.2, average φ Y m p.1 p.2) := fun m =>
    H.continuous.measurable.comp ((hv.comp measurable_snd).prodMk (h.measurable_average hφ m))
  have hswap : ∀ m, ∫ w, ∫ g, H (fun l => Y (v l) g, average φ Y m w g) ∂γ
        ∂Measure.infinitePi (fun _ : ℕ => μ)
      = ∫ g, ∫ w, H (fun l => Y (v l) g, average φ Y m w g)
        ∂Measure.infinitePi (fun _ : ℕ => μ) ∂γ := fun m =>
    integral_integral_swap (f := fun w g => H (fun l => Y (v l) g, average φ Y m w g))
      (Integrable.of_bound (hm m).aestronglyMeasurable ‖H‖
        (.of_forall fun p => H.norm_coe_le_norm _))
  simp only [hswap]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖H‖) (fun m => ?_)
    (integrable_const _) (fun m => .of_forall fun g => ?_) ?_
  · exact ((hm m).comp measurable_swap).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun w => H.norm_coe_le_norm _)).trans ?_
    simp
  · filter_upwards [hi] with g hg
    have hψ : Measurable fun w => φ w (Y w g) :=
      hφ.comp (measurable_id.prodMk (h.meas.comp (measurable_id.prodMk measurable_const)))
    have hlim : ∫ _w, H (fun l => Y (v l) g, ∫ w, φ w (Y w g) ∂μ)
        ∂Measure.infinitePi (fun _ : ℕ => μ) = H (fun l => Y (v l) g, ∫ w, φ w (Y w g) ∂μ) := by
      simp
    rw [← hlim]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖H‖) (fun m => ?_)
      (integrable_const _) (fun m => .of_forall fun w => H.norm_coe_le_norm _) ?_
    · exact ((hm m).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_tendsto_average μ hψ hg] with w hw
      exact (H.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hw)

/-- **The joint law** of finitely many values and of an integral over the vectors depends on the
covariance only. -/
theorem map_integral_eq (h : IsFieldLaw β γ Y) (h' : IsFieldLaw β γ' Y')
    (hφ : Measurable (Function.uncurry φ)) (μ : Measure E) [IsProbabilityMeasure μ]
    (hi : ∀ᵐ g ∂γ, Integrable (fun w => φ w (Y w g)) μ)
    (hi' : ∀ᵐ g ∂γ', Integrable (fun w => φ w (Y' w g)) μ) {n : ℕ} (v : Fin n → E) :
    γ.map (fun g => ((fun l => Y (v l) g : Fin n → ℝ), ∫ w, φ w (Y w g) ∂μ))
      = γ'.map (fun g => ((fun l => Y' (v l) g : Fin n → ℝ), ∫ w, φ w (Y' w g) ∂μ)) := by
  have := h.prob
  have := h'.prob
  have hm : Measurable fun g => ((fun l => Y (v l) g : Fin n → ℝ), ∫ w, φ w (Y w g) ∂μ) :=
    (Measurable.of_eval fun l => h.measurable_eval _).prodMk (h.measurable_integral hφ μ)
  have hm' : Measurable fun g => ((fun l => Y' (v l) g : Fin n → ℝ), ∫ w, φ w (Y' w g) ∂μ) :=
    (Measurable.of_eval fun l => h'.measurable_eval _).prodMk (h'.measurable_integral hφ μ)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun H => ?_
  rw [integral_map hm.aemeasurable H.continuous.measurable.aestronglyMeasurable,
    integral_map hm'.aemeasurable H.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique (h.tendsto_integral_average hφ μ hi v H) ?_
  simp only [h.integral_average_eq h' hφ v H]
  exact h'.tendsto_integral_average hφ μ hi' v H

/-- The expectation of a function of finitely many values and of an integral over the vectors. -/
theorem integral_comp_eq (h : IsFieldLaw β γ Y) (h' : IsFieldLaw β γ' Y')
    (hφ : Measurable (Function.uncurry φ)) (μ : Measure E) [IsProbabilityMeasure μ]
    (hi : ∀ᵐ g ∂γ, Integrable (fun w => φ w (Y w g)) μ)
    (hi' : ∀ᵐ g ∂γ', Integrable (fun w => φ w (Y' w g)) μ) {n : ℕ} (v : Fin n → E)
    {H : (Fin n → ℝ) × V → ℝ} (hH : Measurable H) :
    ∫ g, H (fun l => Y (v l) g, ∫ w, φ w (Y w g) ∂μ) ∂γ
      = ∫ g, H (fun l => Y' (v l) g, ∫ w, φ w (Y' w g) ∂μ) ∂γ' := by
  have hm : Measurable fun g => ((fun l => Y (v l) g : Fin n → ℝ), ∫ w, φ w (Y w g) ∂μ) :=
    (Measurable.of_eval fun l => h.measurable_eval _).prodMk (h.measurable_integral hφ μ)
  have hm' : Measurable fun g => ((fun l => Y' (v l) g : Fin n → ℝ), ∫ w, φ w (Y' w g) ∂μ) :=
    (Measurable.of_eval fun l => h'.measurable_eval _).prodMk (h'.measurable_integral hφ μ)
  rw [← integral_map (φ := fun g => ((fun l => Y (v l) g : Fin n → ℝ), ∫ w, φ w (Y w g) ∂μ))
    hm.aemeasurable hH.aestronglyMeasurable, h.map_integral_eq h' hφ μ hi hi' v,
    integral_map hm'.aemeasurable hH.aestronglyMeasurable]

end IsFieldLaw

end KacSpinGlass.Limit
