-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.CameronMartin
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The law of Brownian motion on `C([0, K])`

`WienerLaw K μ` collects the only four facts about Brownian motion that Proposition C.2 uses: `μ` is
a probability measure, it is symmetric, it has one-time exponential moments, and it satisfies the
Cameron-Martin shift. `exists_pathVar` and `wienerLaw_map` give them for every Brownian motion.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

/-- The path space `C([0, K])`. -/
abbrev PathC (K : ℝ) := C(Icc (0 : ℝ) K, ℝ)

/-- The four facts about Brownian motion on `[0, K]` that Proposition C.2 uses. -/
structure WienerLaw (K : ℝ) (μ : Measure (PathC K)) : Prop where
  prob : IsProbabilityMeasure μ
  neg_inv : μ.map (fun w => -w) = μ
  exp_abs_int : ∀ (c : ℝ) (s : Icc (0 : ℝ) K), Integrable (fun w : PathC K => Real.exp (c * |w s|))
      μ
  exp_abs_le : ∀ (c : ℝ) (s : Icc (0 : ℝ) K),
    ∫ w, Real.exp (c * |w s|) ∂μ ≤ 2 * Real.exp (c ^ 2 * K / 2)
  shift : ∀ (t : Icc (0 : ℝ) K) (c : ℝ) (F : PathC K → ℝ), Measurable F →
    ∫ w, Real.exp (c * w t - c ^ 2 * t / 2) * F w ∂μ
      = ∫ w, F (w + c • minPath K (t : ℝ).toNNReal) ∂μ

/-- Evaluation at a dense sequence embeds `C([0, K])` in a countable product. -/
theorem measurableEmbedding_evalSeq {K : ℝ} [Nonempty (Icc (0 : ℝ) K)] :
    MeasurableEmbedding fun (w : PathC K) (n : ℕ) => w (denseSeq (Icc (0 : ℝ) K) n) := by
  refine Continuous.measurableEmbedding (by fun_prop) ?_
  intro v w h
  refine ContinuousMap.coe_injective ?_
  exact (denseRange_denseSeq _).equalizer v.continuous w.continuous (funext fun n => congrFun h n)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : ℝ}

/-- The path of a Brownian motion on `[0, K]` as a random element of `C([0, K])`. -/
theorem exists_pathVar (hK : 0 ≤ K) (hB : IsBrownianReal B P) :
    ∃ W : Ω → PathC K, AEMeasurable W P ∧ ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω := by
  classical
  have : Nonempty (Icc (0 : ℝ) K) := ⟨⟨0, le_rfl, hK⟩⟩
  set W : Ω → PathC K := fun ω => if h : Continuous (B · ω) then
    ⟨fun s => B (s : ℝ).toNNReal ω, h.comp (by fun_prop)⟩ else 0 with hW
  have hWe : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω := by
    filter_upwards [hB.cont] with ω hω s
    simp [hW, hω]
  refine ⟨W, ?_, hWe⟩
  rw [← measurableEmbedding_evalSeq.aemeasurable_comp_iff]
  refine AEMeasurable.of_eval fun n => ?_
  refine (hB.aemeasurable (denseSeq (Icc (0 : ℝ) K) n : ℝ).toNNReal).congr ?_
  filter_upwards [hWe] with ω hω
  exact (hω _).symm

/-- Two Brownian motions have the same law on `C([0, K])`. -/
theorem map_pathVar_eq (hK : 0 ≤ K) [IsProbabilityMeasure P] {B' : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P) {W W' : Ω → PathC K}
    (hWm : AEMeasurable W P) (hWm' : AEMeasurable W' P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω)
    (hW' : ∀ᵐ ω ∂P, ∀ s, W' ω s = B' (s : ℝ).toNNReal ω) : P.map W = P.map W' := by
  have : Nonempty (Icc (0 : ℝ) K) := ⟨⟨0, le_rfl, hK⟩⟩
  have he := measurableEmbedding_evalSeq (K := K)
  set d : ℕ → ℝ≥0 := fun n => (denseSeq (Icc (0 : ℝ) K) n : ℝ).toNNReal with hd
  have hproc : ∀ {A : ℝ≥0 → Ω → ℝ} {V : Ω → PathC K}, AEMeasurable V P →
      (∀ᵐ ω ∂P, ∀ s, V ω s = A (s : ℝ).toNNReal ω) → AEMeasurable (fun ω n => A (d n) ω) P ∧
      (P.map V).map (fun (w : PathC K) (n : ℕ) => w (denseSeq (Icc (0 : ℝ) K) n))
        = P.map fun ω n => A (d n) ω := by
    intro A V hV hVA
    have hae : (fun ω n => V ω (denseSeq (Icc (0 : ℝ) K) n)) =ᵐ[P] fun ω n => A (d n) ω := by
      filter_upwards [hVA] with ω hω
      funext n
      exact hω _
    refine ⟨(he.measurable.comp_aemeasurable hV).congr hae, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hV]
    exact Measure.map_congr hae
  obtain ⟨h1, h2⟩ := hproc hWm hW
  obtain ⟨h1', h2'⟩ := hproc hWm' hW'
  have hmap : P.map (fun ω n => B (d n) ω) = P.map (fun ω n => B' (d n) ω) := by
    refine (map_eq_iff_forall_finset_map_restrict_eq (X := fun n ω => B (d n) ω)
      (Y := fun n ω => B' (d n) ω) h1 h1').2 fun I => ?_
    set J : Finset ℝ≥0 := I.image d with hJ
    set g : (J → ℝ) → I → ℝ := fun x i => x ⟨d i, Finset.mem_image_of_mem d i.2⟩ with hg
    have hgm : Measurable g := by fun_prop
    have h3 : ∀ {A : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal A P →
        P.map (fun ω => I.restrict fun n => A (d n) ω)
          = (P.map fun ω => J.restrict (A · ω)).map g := by
      intro A hA
      rw [AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable (hA.hasLaw J).aemeasurable]
      rfl
    rw [h3 hB, h3 hB', (hB.hasLaw J).map_eq, (hB'.hasLaw J).map_eq]
  rw [← he.comap_map (P.map W), ← he.comap_map (P.map W'), h2, h2', hmap]

/-- The law of the path of a Brownian motion is a `WienerLaw`. -/
theorem wienerLaw_map (hK : 0 ≤ K) (hB : IsPreBrownianReal B P) {W : Ω → PathC K}
    (hWm : AEMeasurable W P) (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) :
    WienerLaw K (P.map W) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hexp : ∀ (c : ℝ) (s : Icc (0 : ℝ) K),
      Integrable (fun ω => Real.exp (c * |W ω s|)) P ∧
      ∫ ω, Real.exp (c * |W ω s|) ∂P ≤ 2 * Real.exp (c ^ 2 * K / 2) := by
    intro c s
    have hlaw := hB.hasLaw_eval (s : ℝ).toNNReal
    have hi : ∀ d : ℝ, Integrable (fun ω => Real.exp (d * B (s : ℝ).toNNReal ω)) P := fun d =>
      hlaw.integrable_comp (integrable_exp_mul_gaussianReal d)
    have hv : ∀ d : ℝ, ∫ ω, Real.exp (d * B (s : ℝ).toNNReal ω) ∂P
        = Real.exp (d ^ 2 * s / 2) := by
      intro d
      have h := mgf_gaussianReal hlaw d
      rw [mgf] at h
      rw [h, Real.coe_toNNReal _ s.2.1]
      congr 1; ring
    have hle : ∀ x : ℝ, Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
      intro x
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (-c * x)]
      · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]
    have hae : (fun ω => Real.exp (c * |W ω s|))
        =ᵐ[P] fun ω => Real.exp (c * |B (s : ℝ).toNNReal ω|) := by
      filter_upwards [hW] with ω hω
      rw [hω]
    have hint : Integrable (fun ω => Real.exp (c * |B (s : ℝ).toNNReal ω|)) P := by
      refine ((hi c).add (hi (-c))).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · have := hB.aemeasurable (s : ℝ).toNNReal
        exact AEMeasurable.aestronglyMeasurable (by fun_prop)
      · rw [Real.norm_eq_abs, Real.abs_exp]
        exact hle _
    refine ⟨hint.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    calc _ ≤ ∫ ω, (Real.exp (c * B (s : ℝ).toNNReal ω) + Real.exp (-c * B (s : ℝ).toNNReal ω)) ∂P :=
          integral_mono hint ((hi c).add (hi (-c))) fun ω => hle _
      _ = 2 * Real.exp (c ^ 2 * s / 2) := by
          rw [integral_add (hi c) (hi (-c)), hv, hv]; ring_nf
      _ ≤ _ := by
          have := s.2.2
          gcongr
  refine ⟨(Measure.isProbabilityMeasure_map_iff hWm).2 inferInstance, ?_, fun c s => ?_, fun c s =>
      ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hWm]
    refine map_pathVar_eq hK hB.neg hB (by fun_prop) hWm ?_ hW
    filter_upwards [hW] with ω hω s
    simp [hω s]
  · exact (integrable_map_measure (Continuous.aestronglyMeasurable
      (by fun_prop)) hWm).2 (hexp c s).1
  · rw [integral_map hWm (Continuous.aestronglyMeasurable (by fun_prop))]
    exact (hexp c s).2
  · intro t c F hF
    have hm1 : Measurable fun w : PathC K => Real.exp (c * w t - c ^ 2 * t / 2) * F w :=
      Measurable.mul (Continuous.measurable (by fun_prop)) hF
    have hm2 : Measurable fun w : PathC K => F (w + c • minPath K (t : ℝ).toNNReal) :=
      hF.comp (by fun_prop)
    rw [integral_map hWm hm1.aestronglyMeasurable, integral_map hWm hm2.aestronglyMeasurable,
      ← integral_cameronMartin hB hWm hW _ c hF]
    refine integral_congr_ae ?_
    filter_upwards [hW] with ω hω
    rw [hω t, Real.coe_toNNReal _ t.2.1]

/-! ### Exponential moments along the path -/

section Moments

variable {μ : Measure (PathC K)} {ρ : Measure (Icc (0 : ℝ) K)}

/-- `|w_t| + |w_e| + ∫ |w_s| ρ(ds)`; it replaces the supremum of the path. -/
noncomputable def pathN (ρ : Measure (Icc (0 : ℝ) K)) (e t : Icc (0 : ℝ) K) (w : PathC K) : ℝ :=
  |w t| + |w e| + ∫ s, |w s| ∂ρ

/-- `exp (c|w_t|) + exp (c|w_e|) + ∫ exp (c|w_s|) ρ(ds)`. -/
noncomputable def pathT (ρ : Measure (Icc (0 : ℝ) K)) (e t : Icc (0 : ℝ) K) (c : ℝ) (w : PathC K) :
    ℝ :=
  Real.exp (c * |w t|) + Real.exp (c * |w e|) + ∫ s, Real.exp (c * |w s|) ∂ρ

/-- Every continuous function on `[0, K]` is integrable for a finite measure. -/
theorem integrable_cont [IsFiniteMeasure ρ] {f : Icc (0 : ℝ) K → ℝ} (hf : Continuous f) :
    Integrable f ρ := by
  simpa using hf.continuousOn.integrableOn_compact (μ := ρ) isCompact_univ

theorem measurable_pathInt [IsFiniteMeasure ρ] {ψ : Icc (0 : ℝ) K → ℝ → ℝ}
    (hψ : Measurable fun p : Icc (0 : ℝ) K × ℝ => ψ p.1 p.2) :
    Measurable fun w : PathC K => ∫ s, ψ s (w s) ∂ρ := by
  have h : Measurable fun p : PathC K × Icc (0 : ℝ) K => ψ p.2 (p.1 p.2) :=
    hψ.comp (Measurable.prodMk measurable_snd (Continuous.measurable (by fun_prop)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

theorem measurable_pathN [IsFiniteMeasure ρ] (e t : Icc (0 : ℝ) K) : Measurable (pathN ρ e t) :=
  Measurable.add (Continuous.measurable (by fun_prop))
    (measurable_pathInt (ψ := fun _ x => |x|) (by fun_prop))

theorem measurable_pathT [IsFiniteMeasure ρ] (e t : Icc (0 : ℝ) K) (c : ℝ) :
    Measurable (pathT ρ e t c) :=
  Measurable.add (Continuous.measurable (by fun_prop))
    (measurable_pathInt (ψ := fun _ x => Real.exp (c * |x|)) (by fun_prop))

theorem pathN_nonneg (e t : Icc (0 : ℝ) K) (w : PathC K) : 0 ≤ pathN ρ e t w := by
  have : 0 ≤ ∫ s, |w s| ∂ρ := integral_nonneg fun _ => abs_nonneg _
  unfold pathN; positivity

theorem exp_pathN_le [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 ≤ c) (e t : Icc (0 : ℝ) K)
    (w : PathC K) : Real.exp (c * pathN ρ e t w) ≤ pathT ρ e t (3 * c) w := by
  have hJ : Real.exp (∫ s, 3 * c * |w s| ∂ρ) ≤ ∫ s, Real.exp (3 * c * |w s|) ∂ρ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp)
      (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))
  rw [integral_const_mul] at hJ
  unfold pathN pathT
  set x := |w t|
  set y := |w e|
  set z := ∫ s, |w s| ∂ρ
  have h1 := Real.exp_pos (3 * c * x)
  have h2 := Real.exp_pos (3 * c * y)
  have h3 := Real.exp_pos (3 * c * z)
  rcases le_total x y with hxy | hxy
  · rcases le_total y z with hyz | hyz
    · have : Real.exp (c * (x + y + z)) ≤ Real.exp (3 * c * z) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (c * (x + y + z)) ≤ Real.exp (3 * c * y) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
  · rcases le_total x z with hyz | hyz
    · have : Real.exp (c * (x + y + z)) ≤ Real.exp (3 * c * z) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (c * (x + y + z)) ≤ Real.exp (3 * c * x) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith

theorem pathT_moment (hμ : WienerLaw K μ) [IsProbabilityMeasure ρ] (e t : Icc (0 : ℝ) K) (c : ℝ) :
    Integrable (pathT ρ e t c) μ ∧ ∫ w, pathT ρ e t c w ∂μ ≤ 6 * Real.exp (c ^ 2 * K / 2) := by
  have := hμ.prob
  have hcont : Continuous fun p : PathC K × Icc (0 : ℝ) K => Real.exp (c * |p.1 p.2|) := by
    fun_prop
  have hprod : Integrable (fun p : PathC K × Icc (0 : ℝ) K => Real.exp (c * |p.1 p.2|))
      (μ.prod ρ) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => hμ.exp_abs_int c s, ?_⟩
    simp only [Real.norm_eq_abs, Real.abs_exp]
    refine Integrable.of_bound (C := 2 * Real.exp (c ^ 2 * K / 2))
      ((hcont.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact hμ.exp_abs_le c s
  have h1 := (hμ.exp_abs_int c t).add (hμ.exp_abs_int c e)
  have h2 := hprod.integral_prod_left
  refine ⟨h1.add h2, ?_⟩
  have h3 : ∫ w, ∫ s, Real.exp (c * |w s|) ∂ρ ∂μ ≤ 2 * Real.exp (c ^ 2 * K / 2) := by
    rw [integral_integral_swap hprod]
    calc _ ≤ ∫ _, 2 * Real.exp (c ^ 2 * K / 2) ∂ρ :=
          integral_mono hprod.integral_prod_right (integrable_const _) fun s => hμ.exp_abs_le c s
      _ = _ := by simp
  calc ∫ w, pathT ρ e t c w ∂μ
      = ∫ w, Real.exp (c * |w t|) ∂μ + ∫ w, Real.exp (c * |w e|) ∂μ
        + ∫ w, ∫ s, Real.exp (c * |w s|) ∂ρ ∂μ := by
        rw [← integral_add (hμ.exp_abs_int c t) (hμ.exp_abs_int c e)]
        exact integral_add h1 h2
    _ ≤ _ := by linarith [hμ.exp_abs_le c t, hμ.exp_abs_le c e]

/-- `exp (c N)` has a moment bounded uniformly in the time `t`. -/
theorem exp_pathN_moment (hμ : WienerLaw K μ) [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 ≤ c)
    (e t : Icc (0 : ℝ) K) :
    Integrable (fun w => Real.exp (c * pathN ρ e t w)) μ ∧
      ∫ w, Real.exp (c * pathN ρ e t w) ∂μ ≤ 6 * Real.exp ((3 * c) ^ 2 * K / 2) := by
  obtain ⟨h1, h2⟩ := pathT_moment (ρ := ρ) hμ e t (3 * c)
  have hi : Integrable (fun w => Real.exp (c * pathN ρ e t w)) μ := by
    refine h1.mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((measurable_pathN e t).const_mul c).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.abs_exp]
      exact exp_pathN_le hc e t w
  exact ⟨hi, (integral_mono hi h1 fun w => exp_pathN_le hc e t w).trans h2⟩

/-- The product `T₂ exp (c N)` has a moment bounded uniformly in the time `t`. -/
theorem pathT_mul_exp_moment (hμ : WienerLaw K μ) [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 ≤ c)
    (e : Icc (0 : ℝ) K) : ∃ M : ℝ, ∀ t : Icc (0 : ℝ) K,
      Integrable (fun w => pathT ρ e t 2 w * Real.exp (c * pathN ρ e t w)) μ ∧
      ∫ w, pathT ρ e t 2 w * Real.exp (c * pathN ρ e t w) ∂μ ≤ M := by
  refine ⟨3 * (6 * Real.exp (4 ^ 2 * K / 2)) + 6 * Real.exp ((3 * (2 * c)) ^ 2 * K / 2),
    fun t => ?_⟩
  obtain ⟨h1, h2⟩ := pathT_moment (ρ := ρ) hμ e t 4
  obtain ⟨h3, h4⟩ := exp_pathN_moment (ρ := ρ) hμ (c := 2 * c) (by positivity) e t
  have hTnn : ∀ w, 0 ≤ pathT ρ e t 2 w := fun w => by
    have : 0 ≤ ∫ s, Real.exp (2 * |w s|) ∂ρ := integral_nonneg fun _ => (Real.exp_pos _).le
    unfold pathT; positivity
  have hle : ∀ w, pathT ρ e t 2 w * Real.exp (c * pathN ρ e t w)
      ≤ 3 * pathT ρ e t 4 w + Real.exp (2 * c * pathN ρ e t w) := by
    intro w
    have hsq : ∀ x : ℝ, Real.exp (4 * x) = Real.exp (2 * x) ^ 2 := fun x => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hJ : (∫ s, Real.exp (2 * |w s|) ∂ρ) ^ 2 ≤ ∫ s, Real.exp (4 * |w s|) ∂ρ := by
      simp_rw [hsq]
      exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_univ (by simp)
        (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))
    have h5 : Real.exp (2 * c * pathN ρ e t w) = Real.exp (c * pathN ρ e t w) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h5]
    unfold pathT
    rw [hsq, hsq]
    set x := Real.exp (2 * |w t|)
    set y := Real.exp (2 * |w e|)
    set z := ∫ s, Real.exp (2 * |w s|) ∂ρ
    set q := Real.exp (c * pathN ρ e t w)
    nlinarith [sq_nonneg (x + y + z - q), sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z),
      sq_nonneg (x + y + z), sq_nonneg q]
  have hi : Integrable (fun w => pathT ρ e t 2 w * Real.exp (c * pathN ρ e t w)) μ := by
    refine ((h1.const_mul 3).add h3).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((measurable_pathT e t 2).mul
        ((measurable_pathN e t).const_mul c).exp).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hTnn w) (Real.exp_pos _).le)]
      exact hle w
  refine ⟨hi, ?_⟩
  calc _ ≤ ∫ w, (3 * pathT ρ e t 4 w + Real.exp (2 * c * pathN ρ e t w)) ∂μ :=
        integral_mono hi ((h1.const_mul 3).add h3) hle
    _ = 3 * ∫ w, pathT ρ e t 4 w ∂μ + ∫ w, Real.exp (2 * c * pathN ρ e t w) ∂μ := by
        rw [integral_add (h1.const_mul 3) h3, integral_const_mul]
    _ ≤ _ := by linarith

end Moments

end KacSpinGlass.General
