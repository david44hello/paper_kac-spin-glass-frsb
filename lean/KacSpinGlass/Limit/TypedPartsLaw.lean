-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsTilt

/-!
# Typed means of functions of finitely many samples

For a function `H` of the environment, the field and the samples of the labels `t l`, with an
exponential bound in the fields of these samples:

* `ae_integrable_tiltLaw`: `H` is integrable for almost every environment and field;
* `integral_tiltLaw_env`: its mean is the integral with the density `typedW` over the environment
  and the samples from the laws `G a`, where the field is integrated first.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω₀ Γ E ι : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype ι] {z : E → Γ → ℝ} {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)]
  {β : Bool → ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ}

/-- A measurable function of the environment, the field and samples with the types `τ l`, with an
exponential bound for samples with first coordinates in the unit ball. -/
structure IsEnvTest (β : Bool → ℝ) (z : E → Γ → ℝ) (τ : ι → Bool)
    (H : (Ω₀ × Γ) × (ι → E × E) → ℝ) (C c : ℝ) : Prop where
  meas : Measurable H
  C_nonneg : 0 ≤ C
  c_nonneg : 0 ≤ c
  bound : ∀ (q : Ω₀ × Γ) (u : ι → E × E), (∀ l, ‖(u l).1‖ ≤ 1) →
    |H (q, u)| ≤ C * Real.exp (c * ∑ l, |β (τ l) * z (u l).1 q.2|)

/-! ## The samples are in the unit ball -/

theorem ae_base_first (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) :
    ∀ᵐ p ∂(Q₀ ⊗ₘ baseKer G), ∀ l : TLabel, ‖(tsample p.2 l).1‖ ≤ 1 := by
  refine Measure.ae_compProd_of_ae_ae ?_ (.of_forall fun ω => ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (measurable_norm.comp
      (measurable_fst.comp ((parts_measurable_tsample l).comp measurable_snd))) measurable_const
  · rw [baseKer_apply]
    exact ae_typedLaw_all _ (p := fun _ (w : E × E) => ‖w.1‖ ≤ 1) fun b => hG b ω

/-- A property of all samples from the reweighted laws. -/
theorem ae_tiltLaw {p : Bool → E × E → Prop} {q : Ω₀ × Γ} (hp : ∀ b, ∀ᵐ w ∂G b q.1, p b w) :
    ∀ᵐ v ∂tiltLaw β G z q, ∀ l : TLabel, p l.1 (tsample v l) :=
  ae_typedLaw_all _ fun b => (tiltBy_absolutelyContinuous _ _).ae_le (hp b)

/-! ## The weighted function -/

/-- The function `H` of the samples of the labels `t l`, with the density. -/
noncomputable def weighted (G : Bool → Kernel Ω₀ (E × E)) (β : Bool → ℝ) (z : E → Γ → ℝ)
    (t : ι → TLabel) (H : (Ω₀ × Γ) × (ι → E × E) → ℝ)
    (q : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) : ℝ :=
  typedW G β z (fun l => (t l).1) q.1 (fun l => tsample q.2 (t l))
    * H (q.1, fun l => tsample q.2 (t l))

variable {t : ι → TLabel} {H : (Ω₀ × Γ) × (ι → E × E) → ℝ} {C c : ℝ}

theorem measurable_weighted (hz : Measurable fun p : E × Γ => z p.1 p.2) (t : ι → TLabel)
    (hH : Measurable H) : Measurable (weighted G β z t H) := by
  have h1 : Measurable fun q : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      (q.1, fun l => tsample q.2 (t l)) :=
    measurable_fst.prodMk ((measurable_tsample_family t).comp measurable_snd)
  exact ((measurable_typedW hz fun l => (t l).1).comp h1).mul (hH.comp h1)

theorem integrable_weighted (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hH : IsEnvTest β z (fun l => (t l).1) H C c) :
    Integrable (fun p : (Ω₀ × (ℕ → (E × E) × (E × E))) × Γ =>
      weighted G β z t H ((p.1.1, p.2), p.1.2)) ((Q₀ ⊗ₘ baseKer G).prod γ) := by
  obtain ⟨A, hA0, hA⟩ := exists_partsW_le fun l => isTiltWeight_radial (E := E) (β (t l).1)
  have hC := hH.C_nonneg
  have hm : Measurable fun p : (Ω₀ × (ℕ → (E × E) × (E × E))) × Γ => ((p.1.1, p.2), p.1.2) := by
    fun_prop
  refine integrable_env_field h (fun l => β (t l).1) (fun p l => (tsample p.2 (t l)).1)
    ((measurable_weighted h.meas t hH.meas).comp hm) (C := A * C) (c := 1 + c)
    (mul_nonneg hA0 hC) (by linarith [hH.c_nonneg])
    ((ae_base_first hG).mono fun p hp l => hp (t l)) ?_
  filter_upwards [ae_base_first hG] with p hp g
  have h1 := hA (fun l => firstLaw (G (t l).1) p.1) inferInstance
    (fun l => ae_firstLaw (hG (t l).1 p.1)) (scaledField (fun l => β (t l).1) z g)
    (fun l => (tsample p.2 (t l)).1) fun l => hp (t l)
  have h2 := hH.bound (p.1, g) (fun l => tsample p.2 (t l)) fun l => hp (t l)
  rw [weighted, abs_mul]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [add_mul, one_mul, Real.exp_add]
  ring

/-! ## Good environments -/

theorem parts_measurable_typedWeight (hz : Measurable fun p : E × Γ => z p.1 p.2) (t : ℝ) (g : Γ) :
    Measurable (typedWeight t z g) := by
  have h1 : Measurable fun w : E × E => (w.1, g) := by fun_prop
  have h2 : Measurable fun w : E × E => typedWeight t z g w :=
    ((isTiltWeight_radial t).meas.comp measurable_fst).mul
      (Real.measurable_cosh.comp ((measurable_scaled hz t).comp h1))
  exact h2

/-- The weight of the sample `l`. -/
noncomputable def sampleWeight (t : ℝ) (z : E → Γ → ℝ) (l : TLabel)
    (q : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) : ℝ :=
  typedWeight t z q.1.2 (tsample q.2 l)

theorem measurable_sampleWeight (hz : Measurable fun p : E × Γ => z p.1 p.2) (t : ℝ) (l : TLabel) :
    Measurable (sampleWeight (Ω₀ := Ω₀) t z l) := by
  have h1 : Measurable fun q : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => (tsample q.2 l).1 :=
    measurable_fst.comp ((parts_measurable_tsample l).comp measurable_snd)
  have h2 : Measurable fun q : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      typedWeight t z q.1.2 (tsample q.2 l) :=
    ((isTiltWeight_radial t).meas.comp h1).mul (Real.measurable_cosh.comp
      ((measurable_scaled hz t).comp (h1.prodMk (measurable_snd.comp measurable_fst))))
  exact h2

theorem integrable_sampleWeight (h : IsFieldLaw 1 γ z)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) (t : ℝ) (l : TLabel) :
    Integrable (fun p : (Ω₀ × (ℕ → (E × E) × (E × E))) × Γ =>
      sampleWeight t z l ((p.1.1, p.2), p.1.2)) ((Q₀ ⊗ₘ baseKer G).prod γ) := by
  obtain ⟨A, hA⟩ := (isTiltWeight_radial (E := E) t).bdd
  have hA0 := weight_bound_nonneg (isTiltWeight_radial (E := E) t) hA
  have hs : Measurable fun p : (Ω₀ × (ℕ → (E × E) × (E × E))) × Γ => ((p.1.1, p.2), p.1.2) := by
    fun_prop
  refine integrable_env_field h (fun _ : Unit => t) (fun p _ => (tsample p.2 l).1)
    ((measurable_sampleWeight h.meas t l).comp hs) (C := A) (c := 1) hA0 zero_le_one
    ((ae_base_first hG).mono fun p hp _ => hp l) ?_
  filter_upwards [ae_base_first hG] with p hp g
  rw [one_mul, Fintype.sum_unique, sampleWeight, abs_of_pos (parts_typedWeight_pos _ _ _ _)]
  exact mul_le_mul (hA _ (hp l)) (cosh_le_exp_abs' _) (Real.cosh_pos _).le hA0

theorem ae_integrable_typedWeight (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (l : TLabel) : ∀ᵐ q ∂Q₀.prod γ, Integrable (typedWeight (β l.1) z q.2) (G l.1 q.1) := by
  have := h.prob
  filter_upwards [ae_integrable_env (measurable_sampleWeight h.meas (β l.1) l)
    (integrable_sampleWeight h hG (β l.1) l)] with q hq
  have h1 := parts_measurable_typedWeight h.meas (β l.1) q.2
  rw [baseKer_apply] at hq
  have h2 := integrable_map_measure (μ := typedLaw fun b => G b q.1)
    (f := fun v => tsample v l) h1.aestronglyMeasurable
    (parts_measurable_tsample l).aemeasurable
  rw [typedLaw_map_eval (fun b => G b q.1) l] at h2
  exact h2.2 hq

theorem ae_goodEnv (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) :
    ∀ᵐ q ∂Q₀.prod γ, GoodEnv G β z q :=
  ae_all_iff.2 fun b => ae_integrable_typedWeight h hG (b, 0)

/-! ## Typed means -/

theorem ae_integrable_tiltLaw (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (ht : Function.Injective t) (hH : IsEnvTest β z (fun l => (t l).1) H C c) :
    ∀ᵐ q ∂Q₀.prod γ, Integrable (fun v => H (q, fun l => tsample v (t l))) (tiltLaw β G z q) := by
  have := h.prob
  filter_upwards [ae_goodEnv h hG, ae_integrable_env (measurable_weighted h.meas t hH.meas)
    (integrable_weighted h hG hH)] with q hq hi
  exact (integrable_tiltLaw_iff h.meas hq ht (H := fun u => H (q, u))
    (hH.meas.comp measurable_prodMk_left)).2 hi

/-- **The mean with the density, where the field is integrated first.** -/
theorem integral_tiltLaw_env (h : IsFieldLaw 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (ht : Function.Injective t) (hH : IsEnvTest β z (fun l => (t l).1) H C c) :
    ∫ q, ∫ v, H (q, fun l => tsample v (t l)) ∂tiltLaw β G z q ∂(Q₀.prod γ)
      = ∫ p, ∫ g, weighted G β z t H ((p.1, g), p.2) ∂γ ∂(Q₀ ⊗ₘ baseKer G) := by
  have := h.prob
  rw [← integral_env_field (measurable_weighted h.meas t hH.meas) (integrable_weighted h hG hH)]
  refine integral_congr_ae ((ae_goodEnv (β := β) h hG).mono fun q hq => ?_)
  exact integral_tiltLaw h.meas hq ht (H := fun u => H (q, u))
    (hH.meas.comp measurable_prodMk_left)

end KacSpinGlass.Limit
