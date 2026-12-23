-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsLine

/-!
# Integrals over the environment, the field and the samples

`P` is the law of an environment `ω ~ Q` and an i.i.d. sequence from `κ ω`, the field `g ~ γ` is
independent of both.

* `integral_env_field`: the field can be integrated first.
* `integrable_env_field`: the integrability test, an exponential bound in finitely many values of
  the field at vectors of the unit ball.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

section Swap

variable {Ω₀ Γ X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace X]
  {κ : Kernel Ω₀ X} [IsMarkovKernel κ] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  [IsProbabilityMeasure γ]

/-- The environment with the field and the samples, in the other order. -/
theorem env_field_eq_map : (Q.prod γ) ⊗ₘ κ.comap Prod.fst measurable_fst
    = ((Q ⊗ₘ κ).prod γ).map fun q => ((q.1.1, q.2), q.1.2) := by
  have hm : Measurable fun q : (Ω₀ × X) × Γ => ((q.1.1, q.2), q.1.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm,
    lintegral_prod (fun q : (Ω₀ × X) × Γ => f ((q.1.1, q.2), q.1.2)) (hf.comp hm).aemeasurable,
    Measure.lintegral_compProd (f := fun q => ∫⁻ g, f ((q.1, g), q.2) ∂γ)
      (hf.comp hm).lintegral_prod_right', Measure.lintegral_compProd hf,
    lintegral_prod _ hf.lintegral_kernel_prod_right'.aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [Kernel.comap_apply]
  exact lintegral_lintegral_swap (hf.comp (by fun_prop : Measurable fun q : Γ × X =>
    ((ω, q.1), q.2))).aemeasurable

variable {H : (Ω₀ × Γ) × X → ℝ}

theorem integrable_env_iff (hH : Measurable H) :
    Integrable H ((Q.prod γ) ⊗ₘ κ.comap Prod.fst measurable_fst)
      ↔ Integrable (fun q : (Ω₀ × X) × Γ => H ((q.1.1, q.2), q.1.2)) ((Q ⊗ₘ κ).prod γ) := by
  rw [env_field_eq_map, integrable_map_measure hH.aestronglyMeasurable (by fun_prop)]
  rfl

/-- **The field can be integrated first.** -/
theorem integral_env_field (hH : Measurable H)
    (hi : Integrable (fun q : (Ω₀ × X) × Γ => H ((q.1.1, q.2), q.1.2)) ((Q ⊗ₘ κ).prod γ)) :
    ∫ q, ∫ x, H (q, x) ∂κ q.1 ∂(Q.prod γ)
      = ∫ p, ∫ g, H ((p.1, g), p.2) ∂γ ∂(Q ⊗ₘ κ) := by
  have h1 := Measure.integral_compProd ((integrable_env_iff (κ := κ) hH).2 hi)
  simp only [Kernel.comap_apply] at h1
  rw [← h1, env_field_eq_map, integral_map (by fun_prop) hH.aestronglyMeasurable,
    integral_prod _ hi]

/-- For almost every environment and field the slice is integrable. -/
theorem ae_integrable_env (hH : Measurable H)
    (hi : Integrable (fun q : (Ω₀ × X) × Γ => H ((q.1.1, q.2), q.1.2)) ((Q ⊗ₘ κ).prod γ)) :
    ∀ᵐ q ∂Q.prod γ, Integrable (fun x => H (q, x)) (κ q.1) := by
  have h1 := (integrable_env_iff (κ := κ) hH).2 hi
  rw [Measure.integrable_compProd_iff hH.aestronglyMeasurable] at h1
  exact h1.1

end Swap

/-! ## The integrability test -/

section Test

variable {Ξ E Γ ι : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MeasurableSpace Γ] [Fintype ι] {γ : Measure Γ} {z : E → Γ → ℝ}
  {P : Measure Ξ} [IsProbabilityMeasure P]

/-- A function with an exponential bound in finitely many values of the field at vectors of the
unit ball is integrable. -/
theorem integrable_env_field (h : IsFieldLaw 1 γ z) (b : ι → ℝ) (v : Ξ → ι → E) {K : Ξ × Γ → ℝ}
    (hK : Measurable K) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hv : ∀ᵐ p ∂P, ∀ l, ‖v p l‖ ≤ 1)
    (hb : ∀ᵐ p ∂P, ∀ g, |K (p, g)| ≤ C * Real.exp (c * ∑ l, |b l * z (v p l) g|)) :
    Integrable K (P.prod γ) := by
  have := h.prob
  have hs : ∀ᵐ p ∂P, Integrable (fun g => K (p, g)) γ := by
    filter_upwards [hb] with p hp
    exact ((integrable_exp_scaled h b (v p) hc).const_mul C).mono'
      (hK.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall hp)
  refine (integrable_prod_iff hK.aestronglyMeasurable).2 ⟨hs, ?_⟩
  refine Integrable.of_bound hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (C * expBound 1 (c * ∑ l, |b l|) (Fintype.card ι)) ?_
  filter_upwards [hv, hb, hs] with p hvp hbp hsp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc _ ≤ ∫ g, C * Real.exp (c * ∑ l, |b l * z (v p l) g|) ∂γ :=
        integral_mono hsp.norm ((integrable_exp_scaled h b (v p) hc).const_mul C) hbp
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_exp_scaled_le h b hc hvp) hC

end Test

end KacSpinGlass.Limit
