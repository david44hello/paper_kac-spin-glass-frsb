-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TiltDefs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Samples from a random law: almost sure statements, exchangeability, and a geometric fact

* `ae_sampleLaw_of_ae`, `ae_of_ae_sampleLaw`: a property holds for almost every vector of the random
  law if and only if it holds for the vectors of the sample.
* `gramK K c v` is the array `c ⟪v i, v j⟫` with diagonal `K`; `isExchArray_gramK` says that it is
  an exchangeable array under every sample law.
* `le_of_inner_le`: if the vectors lie on the sphere `‖v‖² = S` and two independent ones have almost
  surely `⟪v 0, v 1⟫ ≤ Q`, then `S ≤ Q`.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

section Sample

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E] {P : Measure α}
  [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]

theorem iidKernel_apply (a : α) : iidKernel κ a = Measure.infinitePi fun _ : ℕ => κ a := rfl

/-- Every vector of the sample has an almost sure property of the random law. -/
theorem ae_sampleLaw_of_ae {C : α → E → Prop} (hC : MeasurableSet {q : α × E | C q.1 q.2})
    (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, C a v) : ∀ᵐ p ∂sampleLaw P κ, ∀ i, C p.1 (p.2 i) := by
  refine ae_all_iff.2 fun i => Measure.ae_compProd_of_ae_ae ?_ ?_
  · have hm : Measurable fun p : α × (ℕ → E) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm hC
  · filter_upwards [h] with a ha
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => κ a) i).quasiMeasurePreserving.ae ha

/-- An almost sure property of one vector of the sample is one of the random law. -/
theorem ae_of_ae_sampleLaw {C : α → E → Prop} (hC : MeasurableSet {q : α × E | C q.1 q.2}) (i : ℕ)
    (h : ∀ᵐ p ∂sampleLaw P κ, C p.1 (p.2 i)) : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, C a v := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with a ha
  have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => κ a) i
  rw [← hm.map_eq]
  exact (ae_map_iff hm.measurable.aemeasurable (measurable_prodMk_left hC)).2 ha

theorem infinitePi_map_perm (π : Measure E) [IsProbabilityMeasure π] (s : Equiv.Perm ℕ) :
    (Measure.infinitePi fun _ : ℕ => π).map (fun v i => v (s i))
      = Measure.infinitePi fun _ : ℕ => π := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ => π) s.symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => E) s.symm) = fun v i => v (s i) := by
    funext v i
    obtain ⟨j, rfl⟩ := s.symm.surjective i
    rw [Equiv.apply_symm_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ℕ => E) s.symm v j
  rwa [he] at h

/-- The sample law does not change when the labels are permuted. -/
theorem measurePreserving_perm (s : Equiv.Perm ℕ) :
    MeasurePreserving (fun p : α × (ℕ → E) => (p.1, fun i => p.2 (s i))) (sampleLaw P κ)
      (sampleLaw P κ) := by
  have hs : Measurable fun (v : ℕ → E) i => v (s i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm : Measurable fun p : α × (ℕ → E) => (p.1, fun i => p.2 (s i)) :=
    measurable_fst.prodMk (hs.comp measurable_snd)
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, sampleLaw, Measure.compProd_apply (hm hA),
    Measure.compProd_apply hA]
  refine lintegral_congr fun a => ?_
  rw [iidKernel_apply]
  conv_rhs => rw [← infinitePi_map_perm (κ a) s, Measure.map_apply hs (measurable_prodMk_left hA)]
  rfl

end Sample

section GramK

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The array `c ⟪v i, v j⟫` with diagonal `K`. -/
noncomputable def gramK (K c : ℝ) (v : ℕ → E) : Arr :=
  fun i j => if i = j then K else c * ⟪v i, v j⟫

theorem gramK_diag (K c : ℝ) (v : ℕ → E) (i : ℕ) : gramK K c v i i = K := ite_eq_left rfl

theorem gramK_ne {i j : ℕ} (h : i ≠ j) (K c : ℝ) (v : ℕ → E) :
    gramK K c v i j = c * ⟪v i, v j⟫ := ite_eq_right h

theorem gram_ne {i j : ℕ} (h : i ≠ j) (v : ℕ → E) : gram v i j = ⟪v i, v j⟫ := ite_eq_right h

theorem gram_eq_gramK : (gram : (ℕ → E) → Arr) = gramK 1 1 := by
  funext v i j
  simp only [gram, gramK, one_mul]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_gramK (K c : ℝ) : Measurable (gramK K c : (ℕ → E) → Arr) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  by_cases h : i = j
  · simp only [gramK, h, ite_true]
    exact measurable_const
  · simp only [gramK, h, ite_false]
    exact (Measurable.inner (measurable_pi_apply i) (measurable_pi_apply j)).const_mul c

theorem measurable_gram : Measurable (gram : (ℕ → E) → Arr) := by
  rw [gram_eq_gramK]
  exact measurable_gramK 1 1

variable {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]

/-- Cauchy–Schwarz for two vectors of a ball. -/
theorem abs_inner_le_of_sq {S : ℝ} {x y : E} (hx : ‖x‖ ^ 2 ≤ S) (hy : ‖y‖ ^ 2 ≤ S) :
    |⟪x, y⟫| ≤ S := by
  have h := abs_real_inner_le_norm x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem ae_abs_gramK_le {K c : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, c * ‖v‖ ^ 2 ≤ K) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ i j, |gramK K c p.2 i j| ≤ K := by
  have hm : MeasurableSet {q : α × E | c * ‖q.2‖ ^ 2 ≤ K} :=
    measurableSet_le (by fun_prop) measurable_const
  filter_upwards [ae_sampleLaw_of_ae (C := fun _ v => c * ‖v‖ ^ 2 ≤ K) hm h] with p hp i j
  by_cases hij : i = j
  · rw [hij, gramK_diag, abs_of_nonneg hK]
  · rw [gramK_ne hij, abs_mul, abs_of_nonneg hc]
    have h1 := abs_real_inner_le_norm (p.2 i) (p.2 j)
    have h2 : 2 * (‖p.2 i‖ * ‖p.2 j‖) ≤ ‖p.2 i‖ ^ 2 + ‖p.2 j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.2 i‖ - ‖p.2 j‖)]
    nlinarith [hp i, hp j, mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc]

theorem isExchArray_gramK {K c : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, c * ‖v‖ ^ 2 ≤ K) :
    IsExchArray K (sampleLaw P κ) (fun p => gramK K c p.2) where
  meas := (measurable_gramK K c).comp measurable_snd
  symm p i j := by simp only [gramK, eq_comm (a := i), real_inner_comm]
  diag p i := gramK_diag K c p.2 i
  bound := ae_abs_gramK_le hc hK h
  exch s := by
    have hT : Measurable fun p : α × (ℕ → E) => gramK K c p.2 :=
      (measurable_gramK K c).comp measurable_snd
    have he : (fun (p : α × (ℕ → E)) i j => gramK K c p.2 (s i) (s j))
        = (fun p : α × (ℕ → E) => gramK K c p.2) ∘ fun p => (p.1, fun i => p.2 (s i)) := by
      funext p i j
      simp only [gramK, Function.comp, s.injective.eq_iff]
    have hs := measurePreserving_perm (P := P) (κ := κ) s
    rw [he, ← Measure.map_map hT hs.measurable, hs.map_eq]

/-- One random law on a sphere: two independent points come close to each other. -/
theorem le_of_inner_le_law (π : Measure E) [IsProbabilityMeasure π] {S Q : ℝ}
    (hS : ∀ᵐ v ∂π, ‖v‖ ^ 2 = S)
    (hQ : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), ⟪v 0, v 1⟫ ≤ Q) : S ≤ Q := by
  by_contra! hlt
  obtain ⟨x, -, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure
    (μ := π) (s := univ) (by simp)
  set ε : ℝ := √((S - Q) / 4) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε2 : ε ^ 2 = (S - Q) / 4 := Real.sq_sqrt (by linarith)
  have hB : 0 < π (Metric.ball x ε) :=
    hx _ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε0))
  let A : Set (ℕ → E) := Set.pi (Finset.range 2 : Set ℕ) fun _ => Metric.ball x ε
  have hA : (Measure.infinitePi fun _ : ℕ => π) A ≠ 0 := by
    rw [Measure.infinitePi_pi _ fun _ _ => Metric.isOpen_ball.measurableSet]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hB.ne'
  have hS' : ∀ i : ℕ, ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), ‖v i‖ ^ 2 = S := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).quasiMeasurePreserving.ae hS
  obtain ⟨v, hv, hvQ, hv0, hv1⟩ := ((frequently_ae_mem_iff.2 hA).and_eventually
    (hQ.and ((hS' 0).and (hS' 1)))).exists
  have h0 : ‖v 0 - x‖ < ε := by simpa [dist_eq_norm] using hv 0 (by simp)
  have h1 : ‖v 1 - x‖ < ε := by simpa [dist_eq_norm] using hv 1 (by simp)
  have h2 : ‖v 0 - v 1‖ < 2 * ε := by
    have := norm_sub_le (v 0 - x) (v 1 - x)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h3 := norm_sub_sq_real (v 0) (v 1)
  have h4 : ‖v 0 - v 1‖ ^ 2 < (2 * ε) ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  nlinarith

/-- If the vectors lie on the sphere `‖v‖² = S` and `⟪v 0, v 1⟫ ≤ Q` almost surely, then `S ≤ Q`. -/
theorem le_of_inner_le {S Q : ℝ} (hS : ∀ᵐ a ∂P, ∀ᵐ v ∂κ a, ‖v‖ ^ 2 = S)
    (hQ : ∀ᵐ p ∂sampleLaw P κ, ⟪p.2 0, p.2 1⟫ ≤ Q) : S ≤ Q := by
  obtain ⟨a, ha, ha'⟩ := (hS.and (Measure.ae_ae_of_ae_compProd hQ)).exists
  exact le_of_inner_le_law (κ a) ha ha'

end GramK

end KacSpinGlass.Limit.Assembly
