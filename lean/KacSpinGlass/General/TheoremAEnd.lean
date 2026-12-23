-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.LaplaceDecay
public import Mathlib.Topology.Order.ProjIcc

/-!
# The end of Proposition C.2 (Step 6)

`LaplaceBound C b K` is what Steps 1 to 5 of Proposition C.2 give at the left end `b`.
`eq_of_annihilates` says: if it holds at every left end `b' ∈ [b, K]`, then two finite measures on
`[b, K]` with the same integrals of all `C θ`, `θ > 0`, are equal.
The same statement for one finite signed measure is in `TheoremAEndSigned.lean`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- What Steps 1 to 5 of Proposition C.2 give at the left end `b`, for a pair of finite measures
(the signed measure is `μ - ν`): for every `ε ∈ (0, b)` there are a continuous positive weight `g`
on `[b, K]` and a constant `M` with
`|∫ exp(-2θt) g(t) (μ - ν)(dt)| ≤ M (‖μ‖ + ‖ν‖) exp(-2θ(b + ε))`. -/
def LaplaceBound (C : ℝ → ℝ → ℝ) (b K : ℝ) : Prop :=
  ∀ ε ∈ Ioo 0 b, ∃ g : ℝ → ℝ, ∃ M : ℝ, ContinuousOn g (Icc b K) ∧ (∀ t ∈ Icc b K, 0 < g t) ∧
    ∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ᵐ t ∂μ, t ∈ Icc b K) → (∀ᵐ t ∂ν, t ∈ Icc b K) →
      (∀ θ : ℝ, 0 < θ → ∫ t, C θ t ∂μ = ∫ t, C θ t ∂ν) →
      ∀ θ : ℝ, 0 < θ →
        |∫ t, Real.exp (-2 * θ * t) * g t ∂μ - ∫ t, Real.exp (-2 * θ * t) * g t ∂ν|
          ≤ M * (μ.real univ + ν.real univ) * Real.exp (-2 * θ * (b + ε))

/-- A continuous function on `[b, K]` is integrable for a finite measure carried by `[b, K]`. -/
theorem integrable_of_continuousOn_Icc {b K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc b K) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc b K)) : Integrable f μ := by
  have h := hf.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The part of `∫ exp(-2θt) g(t)` over `[c, K]` is `O(exp(-2θc))`. -/
theorem abs_setIntegral_tail_le {b c K G θ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc b K) {g : ℝ → ℝ} (hG : ∀ t ∈ Icc b K, |g t| ≤ G) (hG0 : 0 ≤ G)
    (hθ : 0 < θ) :
    |∫ t in Ici c, Real.exp (-2 * θ * t) * g t ∂μ| ≤ G * μ.real univ * Real.exp (-2 * θ * c) := by
  have hae : ∀ᵐ t ∂μ.restrict (Ici c),
      ‖Real.exp (-2 * θ * t) * g t‖ ≤ Real.exp (-2 * θ * c) * G := by
    filter_upwards [ae_restrict_of_ae hμ, ae_restrict_mem measurableSet_Ici] with t ht htc
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hG t ht) (abs_nonneg _) (Real.exp_nonneg _)
    nlinarith [mem_Ici.1 htc]
  have h := norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hm : (μ.restrict (Ici c)).real univ ≤ μ.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  calc _ ≤ Real.exp (-2 * θ * c) * G * μ.real univ :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.exp_nonneg _) hG0)
    _ = _ := by ring

/-- **Proposition C.2, Step 6.** The bound for one left end `b` removes `[b, b + ε)`. -/
theorem restrict_eq_of_weighted_bound {b K ε M : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc b K))
    (hgpos : ∀ t ∈ Icc b K, 0 < g t)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc b K) (hν : ∀ᵐ t ∂ν, t ∈ Icc b K)
    (hbound : ∀ θ : ℝ, 0 < θ →
      |∫ t, Real.exp (-2 * θ * t) * g t ∂μ - ∫ t, Real.exp (-2 * θ * t) * g t ∂ν|
        ≤ M * Real.exp (-2 * θ * (b + ε))) :
    μ.restrict (Iio (b + ε)) = ν.restrict (Iio (b + ε)) := by
  set c := b + ε with hc
  -- the weight as a measurable density
  set w : ℝ → ENNReal := (Icc b K).indicator fun t => ENNReal.ofReal (g t) with hw
  have hwm : Measurable w := by
    have h1 : Measurable ((Icc b K).indicator g) := by
      classical
      rw [← piecewise_eq_indicator]
      exact hg.measurable_piecewise continuousOn_const measurableSet_Icc
    have h2 : w = fun t => ENNReal.ofReal ((Icc b K).indicator g t) := by
      funext t
      by_cases ht : t ∈ Icc b K <;> simp [hw, ht]
    rw [h2]
    exact h1.ennreal_ofReal
  obtain ⟨G, hG⟩ : ∃ G, ∀ t ∈ Icc b K, ‖g t‖ ≤ G := isCompact_Icc.exists_bound_of_continuousOn hg
  have hG' : ∀ t ∈ Icc b K, |g t| ≤ max G 0 := fun t ht => (hG t ht).trans (le_max_left _ _)
  have key : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc b K) →
      IsFiniteMeasure ((κ.restrict (Iio c)).withDensity w) ∧
      (∀ᵐ t ∂(κ.restrict (Iio c)).withDensity w, t ∈ Ico b c) ∧
      ((κ.restrict (Iio c)).withDensity w).withDensity (fun t => (w t)⁻¹) = κ.restrict (Iio c) ∧
      ∀ θ : ℝ, ∫ t, Real.exp (-2 * θ * t) ∂(κ.restrict (Iio c)).withDensity w
        = ∫ t, Real.exp (-2 * θ * t) * g t ∂κ
          - ∫ t in Ici c, Real.exp (-2 * θ * t) * g t ∂κ := by
    intro κ _ hκ
    have hκr : ∀ᵐ t ∂κ.restrict (Iio c), t ∈ Icc b K := ae_restrict_of_ae hκ
    refine ⟨?_, ?_, ?_, fun θ => ?_⟩
    · refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      calc ∫⁻ t, w t ∂κ.restrict (Iio c) ≤ ∫⁻ _, ENNReal.ofReal (max G 0) ∂κ.restrict (Iio c) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hκr] with t ht
            simp only [hw, indicator_of_mem ht]
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hG' t ht))
        _ < ⊤ := by
            rw [lintegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hκr, ae_restrict_mem measurableSet_Iio] with t ht htc using ⟨ht.1, htc⟩
    · refine withDensity_inv_same hwm ?_ ?_
      · filter_upwards [hκr] with t ht
        simp only [hw, indicator_of_mem ht, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hgpos t ht
      · filter_upwards [hκr] with t ht
        simp [hw, indicator_of_mem ht]
    · have hint : Integrable (fun t => Real.exp (-2 * θ * t) * g t) κ :=
        integrable_of_continuousOn_Icc hκ (by fun_prop)
      have hsplit := integral_add_compl (μ := κ) (measurableSet_Iio (a := c)) hint
      rw [compl_Iio] at hsplit
      rw [← hsplit, add_sub_cancel_right,
        integral_withDensity_eq_integral_toReal_smul hwm
          (hκr.mono fun t ht => by simp [hw, indicator_of_mem ht])]
      refine integral_congr_ae ?_
      filter_upwards [hκr] with t ht
      simp only [hw, indicator_of_mem ht, ENNReal.toReal_ofReal (hgpos t ht).le, smul_eq_mul]
      ring
  obtain ⟨hf1, hs1, hi1, he1⟩ := key μ hμ
  obtain ⟨hf2, hs2, hi2, he2⟩ := key ν hν
  have heq : (μ.restrict (Iio c)).withDensity w = (ν.restrict (Iio c)).withDensity w := by
    refine measure_eq_of_laplace_decay
      (M := M + max G 0 * μ.real univ + max G 0 * ν.real univ) hs1 hs2 fun θ hθ => ?_
    rw [he1 θ, he2 θ]
    have t1 := abs_setIntegral_tail_le (c := c) hμ hG' (le_max_right _ _) hθ
    have t2 := abs_setIntegral_tail_le (c := c) hν hG' (le_max_right _ _) hθ
    have t3 := hbound θ hθ
    rw [add_mul, add_mul]
    rw [abs_le] at t1 t2 t3 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  rw [← hi1, ← hi2, heq]

/-- **Proposition C.2, Step 6, for a pair of finite measures.** -/
theorem eq_of_annihilates {b K : ℝ} (hb : 0 < b) {C : ℝ → ℝ → ℝ}
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc b K))
    (hsteps : ∀ b' ∈ Icc b K, LaplaceBound C b' K)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc b K) (hν : ∀ᵐ t ∂ν, t ∈ Icc b K)
    (hann : ∀ θ : ℝ, 0 < θ → ∫ t, C θ t ∂μ = ∫ t, C θ t ∂ν) : μ = ν := by
  -- after `n` rounds the two measures agree below `b (3/2)^n`
  have hround : ∀ n : ℕ,
      μ.restrict (Iio (b * (3 / 2) ^ n)) = ν.restrict (Iio (b * (3 / 2) ^ n)) := by
    intro n
    induction n with
    | zero =>
      have hzero : ∀ κ : Measure ℝ, (∀ᵐ t ∂κ, t ∈ Icc b K) →
          κ.restrict (Iio (b * (3 / 2) ^ 0)) = 0 := fun κ hκ => by
        rw [Measure.restrict_eq_zero, pow_zero, mul_one]
        exact measure_mono_null (t := (Icc b K)ᶜ) (fun t ht hmem => (not_le.2 ht) hmem.1) hκ
      rw [hzero μ hμ, hzero ν hν]
    | succ n ih =>
      set d := b * (3 / 2) ^ n with hd
      have hdb : b ≤ d := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
      have hd0 : 0 < d := hb.trans_le hdb
      have hnext : b * (3 / 2) ^ (n + 1) = d + d / 2 := by rw [hd]; ring
      rw [hnext]
      -- integrals over `[d, ∞)` still agree
      have hsplit : ∀ {f : ℝ → ℝ}, Integrable f μ → Integrable f ν →
          ∫ t, f t ∂μ = ∫ t, f t ∂ν → ∫ t in Ici d, f t ∂μ = ∫ t in Ici d, f t ∂ν := by
        intro f h1 h2 h12
        have e1 := integral_add_compl (measurableSet_Iio (a := d)) h1
        have e2 := integral_add_compl (measurableSet_Iio (a := d)) h2
        rw [compl_Iio] at e1 e2
        rw [ih] at e1
        linarith
      have hmono : Icc d K ⊆ Icc b K := Icc_subset_Icc_left hdb
      have hsupp : ∀ κ : Measure ℝ, (∀ᵐ t ∂κ, t ∈ Icc b K) →
          ∀ᵐ t ∂κ.restrict (Ici d), t ∈ Icc d K := fun κ hκ => by
        filter_upwards [ae_restrict_of_ae hκ, ae_restrict_mem measurableSet_Ici] with t ht htd
          using ⟨htd, ht.2⟩
      have hupper : (μ.restrict (Ici d)).restrict (Iio (d + d / 2))
          = (ν.restrict (Ici d)).restrict (Iio (d + d / 2)) := by
        rcases le_or_gt d K with hdK | hdK
        · obtain ⟨g, M, hg, hgpos, hbd⟩ :=
            hsteps d ⟨hdb, hdK⟩ (d / 2) ⟨half_pos hd0, half_lt_self hd0⟩
          exact restrict_eq_of_weighted_bound hg hgpos (hsupp μ hμ) (hsupp ν hν)
            (hbd _ _ inferInstance inferInstance (hsupp μ hμ) (hsupp ν hν) fun θ hθ =>
              hsplit (integrable_of_continuousOn_Icc hμ (hC θ hθ))
                (integrable_of_continuousOn_Icc hν (hC θ hθ)) (hann θ hθ))
        · have hzero : ∀ κ : Measure ℝ, (∀ᵐ t ∂κ, t ∈ Icc b K) → κ.restrict (Ici d) = 0 :=
            fun κ hκ => by
              rw [Measure.restrict_eq_zero]
              exact measure_mono_null (t := (Icc b K)ᶜ)
                (fun t ht hmem => (hdK.trans_le ht).not_ge hmem.2) hκ
          rw [hzero μ hμ, hzero ν hν]
      -- glue `(-∞, d)` and `[d, 3d/2)`
      have hglue : ∀ κ : Measure ℝ, κ.restrict (Iio (d + d / 2))
          = κ.restrict (Iio d) + (κ.restrict (Ici d)).restrict (Iio (d + d / 2)) := fun κ => by
        have hdisj : Disjoint (Iio d) (Iio (d + d / 2) ∩ Ici d) :=
          Set.disjoint_left.2 fun t ht ht' => (not_le.2 ht) ht'.2
        rw [Measure.restrict_restrict measurableSet_Iio, ← Measure.restrict_union hdisj
          (measurableSet_Iio.inter measurableSet_Ici)]
        congr 1
        ext t
        simp only [mem_Iio, mem_union, mem_inter_iff, mem_Ici]
        constructor
        · intro ht
          rcases lt_or_ge t d with h | h
          exacts [Or.inl h, Or.inr ⟨ht, h⟩]
        · rintro (h | h)
          exacts [by linarith, h.1]
      rw [hglue μ, hglue ν, ih, hupper]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K < b * (3 / 2) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / b) (by norm_num : (1 : ℝ) < 3 / 2)
    exact ⟨n, by rwa [div_lt_iff₀' hb] at hn⟩
  have hall : ∀ κ : Measure ℝ, (∀ᵐ t ∂κ, t ∈ Icc b K) → κ.restrict (Iio (b * (3 / 2) ^ n)) = κ :=
    fun κ hκ => Measure.restrict_eq_self_of_ae_mem (hκ.mono fun t ht => ht.2.trans_lt hn)
  rw [← hall μ hμ, hround n, hall ν hν]

end KacSpinGlass.General
