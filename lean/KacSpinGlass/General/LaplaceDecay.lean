-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# A Laplace transform that decays too fast vanishes

Proposition C.2, Step 6, analytic half. If two finite measures live on `[b, c)` and the difference
of their Laplace transforms at `2θ` is `O(exp (-2θc))`, then the two measures are equal. A finite
signed measure is written as a difference of two finite measures throughout.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

section OneMeasure

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {X : ℝ → ℝ} {L : ℝ}

theorem differentiable_complexMGF_of_bounded (hX : AEMeasurable X μ)
    (hb : ∀ᵐ t ∂μ, X t ∈ Icc 0 L) : Differentiable ℂ (complexMGF X μ) := by
  have huniv : integrableExpSet X μ = univ :=
    eq_univ_of_forall fun s => integrable_exp_mul_of_mem_Icc hX hb
  intro z
  exact (hasDerivAt_complexMGF (by simp [huniv])).differentiableAt

theorem norm_complexMGF_le_exp (hX : AEMeasurable X μ)
    (hb : ∀ᵐ t ∂μ, X t ∈ Icc 0 L) (z : ℂ) :
    ‖complexMGF X μ z‖ ≤ μ.real univ * Real.exp (L * ‖z‖) := by
  refine norm_complexMGF_le_mgf.trans ?_
  have hint := integrable_exp_mul_of_mem_Icc (t := z.re) hX hb
  calc mgf X μ z.re ≤ ∫ _, Real.exp (L * ‖z‖) ∂μ := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hb] with t ht
        refine Real.exp_le_exp.2 ?_
        calc z.re * X t ≤ ‖z‖ * X t :=
              mul_le_mul_of_nonneg_right (Complex.re_le_norm z) ht.1
          _ ≤ ‖z‖ * L := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z)
          _ = L * ‖z‖ := mul_comm _ _
    _ = μ.real univ * Real.exp (L * ‖z‖) := by simp

theorem norm_complexMGF_le_of_re_nonpos (hX : AEMeasurable X μ)
    (hb : ∀ᵐ t ∂μ, X t ∈ Icc 0 L) {z : ℂ} (hz : z.re ≤ 0) :
    ‖complexMGF X μ z‖ ≤ μ.real univ := by
  refine norm_complexMGF_le_mgf.trans ?_
  have hint := integrable_exp_mul_of_mem_Icc (t := z.re) hX hb
  calc mgf X μ z.re ≤ ∫ _, (1 : ℝ) ∂μ := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hb] with t ht
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hz ht.1)
    _ = μ.real univ := by simp

theorem tendsto_mgf_atBot_zero (hX : AEMeasurable X μ) (hpos : ∀ᵐ t ∂μ, 0 < X t) :
    Tendsto (mgf X μ) atBot (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => ∫ t, Real.exp (s * X t) ∂μ) atBot (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun s => by fun_prop
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      filter_upwards [hpos] with t ht
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hs ht.le)
    · filter_upwards [hpos] with t ht
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const ht)
  rw [show mgf X μ = fun s => ∫ t, Real.exp (s * X t) ∂μ from rfl]
  simpa using hlim

end OneMeasure

/-- An entire function that is bounded on the closed left half-plane and on the positive real axis,
and is of exponential type, is constant. -/
theorem apply_eq_apply_of_exponential_type {F : ℂ → ℂ} {A B L : ℝ} (hF : Differentiable ℂ F)
    (hexp : ∀ z, ‖F z‖ ≤ A * Real.exp (L * ‖z‖)) (hleft : ∀ z : ℂ, z.re ≤ 0 → ‖F z‖ ≤ A)
    (hreal : ∀ x : ℝ, 0 < x → ‖F x‖ ≤ B) (z w : ℂ) : F z = F w := by
  have hright : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ A := fun z hz =>
    PhragmenLindelof.right_half_plane_of_bounded_on_real hF.diffContOnCl
      ⟨1, by norm_num, L, Asymptotics.IsBigO.of_bound A <| Eventually.of_forall fun z => by
        simpa [Real.abs_exp] using hexp z⟩
      ⟨B, by
        simp only [eventually_map]
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hreal x hx⟩
      (fun y => hleft _ (by simp)) hz
  refine hF.apply_eq_apply_of_bounded ?_ z w
  refine isBounded_iff_forall_norm_le.2 ⟨A, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_total z.re 0 with hz | hz
  exacts [hleft z hz, hright z hz]

/-- **Proposition C.2, Step 6 (analytic half).** -/
theorem measure_eq_of_laplace_decay {b c M : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ t ∂μ, t ∈ Ico b c) (hν : ∀ᵐ t ∂ν, t ∈ Ico b c)
    (hdecay : ∀ θ : ℝ, 0 < θ →
      |∫ t, Real.exp (-2 * θ * t) ∂μ - ∫ t, Real.exp (-2 * θ * t) ∂ν|
        ≤ M * Real.exp (-2 * θ * c)) :
    μ = ν := by
  set X : ℝ → ℝ := fun t => c - t with hXdef
  have hXm : Measurable X := by fun_prop
  have hbd : ∀ {κ : Measure ℝ}, (∀ᵐ t ∂κ, t ∈ Ico b c) → ∀ᵐ t ∂κ, X t ∈ Icc 0 (c - b) :=
    fun h => h.mono fun t ht => ⟨sub_nonneg.2 ht.2.le, by simp only [hXdef]; linarith [ht.1]⟩
  have hps : ∀ {κ : Measure ℝ}, (∀ᵐ t ∂κ, t ∈ Ico b c) → ∀ᵐ t ∂κ, 0 < X t :=
    fun h => h.mono fun t ht => sub_pos.2 ht.2
  set F : ℂ → ℂ := fun z => complexMGF X μ z - complexMGF X ν z with hFdef
  have hF : Differentiable ℂ F :=
    (differentiable_complexMGF_of_bounded hXm.aemeasurable (hbd hμ)).sub
      (differentiable_complexMGF_of_bounded hXm.aemeasurable (hbd hν))
  have hexp : ∀ z, ‖F z‖ ≤ (μ.real univ + ν.real univ) * Real.exp ((c - b) * ‖z‖) := fun z => by
    rw [add_mul]
    exact (norm_sub_le _ _).trans <| add_le_add
      (norm_complexMGF_le_exp hXm.aemeasurable (hbd hμ) z)
      (norm_complexMGF_le_exp hXm.aemeasurable (hbd hν) z)
  have hleft : ∀ z : ℂ, z.re ≤ 0 → ‖F z‖ ≤ μ.real univ + ν.real univ := fun z hz =>
    (norm_sub_le _ _).trans <| add_le_add
      (norm_complexMGF_le_of_re_nonpos hXm.aemeasurable (hbd hμ) hz)
      (norm_complexMGF_le_of_re_nonpos hXm.aemeasurable (hbd hν) hz)
  have hmgf : ∀ (κ : Measure ℝ) (x : ℝ),
      mgf X κ x = Real.exp (x * c) * ∫ t, Real.exp (-2 * (x / 2) * t) ∂κ := fun κ x => by
    rw [mgf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hXdef, ← Real.exp_add]
    ring_nf
  have hreal : ∀ x : ℝ, 0 < x → ‖F x‖ ≤ M := fun x hx => by
    have hx2 := hdecay (x / 2) (half_pos hx)
    simp only [hFdef, complexMGF_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hmgf μ, hmgf ν, ← mul_sub, abs_mul, Real.abs_exp]
    calc _ ≤ Real.exp (x * c) * (M * Real.exp (-2 * (x / 2) * c)) :=
          mul_le_mul_of_nonneg_left hx2 (Real.exp_nonneg _)
      _ = M * Real.exp (x * c + -2 * (x / 2) * c) := by rw [Real.exp_add]; ring
      _ = M := by ring_nf; simp
  have hconst := apply_eq_apply_of_exponential_type hF hexp hleft hreal
  have hlim : Tendsto (fun x : ℝ => F x) atBot (𝓝 0) := by
    have h1 := (tendsto_mgf_atBot_zero hXm.aemeasurable (hps hμ)).sub
      (tendsto_mgf_atBot_zero hXm.aemeasurable (hps hν))
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    simpa [hFdef, complexMGF_ofReal, Function.comp_def] using h2
  have hzero : ∀ z, F z = 0 := fun z =>
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x : ℝ => hconst z x) hlim
  have hmap : μ.map X = ν.map X :=
    Measure.ext_of_complexMGF_eq hXm.aemeasurable hXm.aemeasurable
      (funext fun z => sub_eq_zero.1 (hzero z))
  have hback : ∀ κ : Measure ℝ, (κ.map X).map X = κ := fun κ => by
    rw [Measure.map_map hXm hXm]
    have : X ∘ X = id := by funext t; simp [hXdef]
    rw [this, Measure.map_id]
  rw [← hback μ, hmap, hback ν]

end KacSpinGlass.General
