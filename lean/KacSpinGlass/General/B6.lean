-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B7
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Theorem C.1, Step 6: the conclusion when `ρ` charges every interval `(0, ε)`

The conditional laws enter only through one abstract kernel. Fix the old overlaps of `n` replicas.
* `P` is the law of the data of replica `n+1`, and `q = |T_{1,n+1}|`;
* `κ` is the law of `|T_{1,n+2}|` given these data;
* `ν = ρ + ∑_{j=2}^n δ_{|T_1j|}`, a finite measure on `[0, K]` of mass `n`.
Input: the exchange of the labels `n+1` and `n+2` (`hex`), (6.18) for `n` and for `n+1` old replicas
(`h1`, `h2`), and Step 5 for `n+1` old replicas (`h5`). Output: `n · law(q) = ν`, that is
conclusion 1 of Theorem C.1.

Proof. Put `χ(t) = t (1 - C_θ(t)) / ∫ s (1 - C_θ(s)) ν(ds)` and `g = 1_(τ,∞)`. (6.25) minus (6.18)
gives `n E χ(q) = 1` and `(n+1) κ(χ) = 1 + χ(q)`. The exchange gives
`E[χ(q) ((n+1) κ(g) - g(q))] = P(q > τ)`. On `0 < q ≤ τ` the bracket is `ν(g)` by Step 5, and
`χ(0) = 0`. So `P(q > τ) = ν(g) / n + O(sup_[τ,K] χ)`, and the supremum tends to `0` as `θ → ∞`,
because `ν` charges `(0, τ)`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {K : ℝ} {C : ℝ → ℝ → ℝ}

/-- `t (1 - C_θ(t))` is integrable, and its integral is the first moment minus `∫ t C_θ(t)`. -/
theorem ScalarFamily.integral_defect (hC : ScalarFamily K C) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ t ∂κ, t ∈ Icc 0 K) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun t => t * (1 - C θ t)) κ ∧
      ∫ t, t * (1 - C θ t) ∂κ = ∫ t, t ∂κ - ∫ t, t * C θ t ∂κ := by
  have h1 := integrable_of_continuousOn_Icc hκ continuousOn_id
  have h2 := integrable_of_continuousOn_Icc hκ (continuousOn_id.mul (hC.cont θ hθ))
  have h3 : (fun t => t * (1 - C θ t)) = fun t => t - t * C θ t := by funext t; ring
  rw [h3]
  exact ⟨h1.sub h2, integral_sub h1 h2⟩

/-- **The scalar part of Step 6:** `sup_[τ,K] χ_θ → 0` if `ν` charges `(0, τ)`. -/
theorem exists_sup_bound (hC : ScalarFamily K C) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) {τ : ℝ} (hτ : τ ∈ Ioo 0 K) (hcharge : ν (Ioo 0 τ) ≠ 0) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ θ : ℝ, 0 < θ → 0 < ∫ t, t * (1 - C θ t) ∂ν ∧
      ∀ t ∈ Icc τ K, t * (1 - C θ t) / ∫ s, s * (1 - C θ s) ∂ν ≤ b θ := by
  have hK : 0 < K := hτ.1.trans hτ.2
  -- a compact interval below `τ` that is charged
  obtain ⟨a₀, s, ha₀, hsτ, hpos⟩ : ∃ a₀ s : ℝ, 0 < a₀ ∧ s < τ ∧ ν (Icc a₀ s) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hcharge ?_
    have hsub : Ioo 0 τ ⊆ ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) (τ - 1 / ((n : ℝ) + 1)) := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
      refine mem_iUnion.2 ⟨n, (hn.trans_le (min_le_left _ _)).le, ?_⟩
      linarith [hn.trans_le (min_le_right _ _)]
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact hcon _ _ hn (by linarith)
  have has : a₀ ≤ s := by
    by_contra h
    exact hpos (by rw [Icc_eq_empty h, measure_empty])
  have hs0 : 0 < s := ha₀.trans_le has
  have hsI : s ∈ Icc 0 K := ⟨hs0.le, (hsτ.trans hτ.2).le⟩
  have hτI : τ ∈ Icc 0 K := ⟨hτ.1.le, hτ.2.le⟩
  set c := ν.real (Icc a₀ s) with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hlow : ∀ θ : ℝ, 0 < θ → a₀ * (1 - C θ s) * c ≤ ∫ t, t * (1 - C θ t) ∂ν := by
    intro θ hθ
    have hi := (hC.integral_defect hν hθ).1
    have hδ : 0 < 1 - C θ s := sub_pos.2 (hC.lt_one θ hθ s ⟨hs0.le, hsτ.trans hτ.2⟩)
    calc a₀ * (1 - C θ s) * c = ∫ _ in Icc a₀ s, a₀ * (1 - C θ s) ∂ν := by simp [hc, mul_comm]
      _ ≤ ∫ t in Icc a₀ s, t * (1 - C θ t) ∂ν := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
            measurableSet_Icc fun t ht => ?_
          have htI : t ∈ Icc 0 K := ⟨ha₀.le.trans ht.1, ht.2.trans hsI.2⟩
          exact mul_le_mul ht.1 (sub_le_sub_left (hC.mono θ hθ htI hsI ht.2) 1) hδ.le htI.1
      _ ≤ _ := by
          refine setIntegral_le_integral hi ?_
          filter_upwards [hν] with t ht
          exact mul_nonneg ht.1 (sub_nonneg.2 (hC.le_one hθ ht))
  refine ⟨fun θ => K / (a₀ * c) * ((1 - C θ τ) / (1 - C θ s)), ?_, fun θ hθ => ?_⟩
  · simpa using (hC.ratio s τ hs0.le hsτ hτ.2.le).const_mul (K / (a₀ * c))
  · have hδ : 0 < 1 - C θ s := sub_pos.2 (hC.lt_one θ hθ s ⟨hs0.le, hsτ.trans hτ.2⟩)
    have hlow' := hlow θ hθ
    have hlp : 0 < a₀ * (1 - C θ s) * c := by positivity
    refine ⟨hlp.trans_le hlow', fun t ht => ?_⟩
    have htI : t ∈ Icc 0 K := ⟨hτ.1.le.trans ht.1, ht.2⟩
    have h1 : t * (1 - C θ t) ≤ K * (1 - C θ τ) :=
      mul_le_mul ht.2 (sub_le_sub_left (hC.mono θ hθ hτI htI ht.1) 1)
        (sub_nonneg.2 (hC.le_one hθ htI)) hK.le
    have h2 : 0 ≤ K * (1 - C θ τ) := mul_nonneg hK.le (sub_nonneg.2 (hC.le_one hθ hτI))
    calc _ ≤ K * (1 - C θ τ) / (a₀ * (1 - C θ s) * c) := div_le_div₀ h2 h1 hlp hlow'
      _ = _ := by field_simp

/-- Two finite measures on `[0, K]` of the same mass that agree on `(τ, ∞)` for `0 < τ < K` are
equal. -/
theorem measure_eq_of_Ioi {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 K) (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) (hmass : μ univ = ν univ)
    (h : ∀ τ ∈ Ioo 0 K, μ (Ioi τ) = ν (Ioi τ)) : μ = ν := by
  have hbig : ∀ (κ : Measure ℝ), (∀ᵐ t ∂κ, t ∈ Icc 0 K) → ∀ τ, K ≤ τ → κ (Ioi τ) = 0 := by
    intro κ hκ τ hτ
    refine measure_eq_zero_iff_ae_notMem.2 (hκ.mono fun t ht ht' => ?_)
    exact absurd (hτ.trans_lt ht') (not_lt.2 ht.2)
  have hsmall : ∀ (κ : Measure ℝ), (∀ᵐ t ∂κ, t ∈ Icc 0 K) → ∀ τ < 0, κ (Ioi τ) = κ univ := by
    intro κ hκ τ hτ
    refine measure_congr ?_
    filter_upwards [hκ] with t ht
    exact propext ⟨fun _ => mem_univ _, fun _ => hτ.trans_le ht.1⟩
  have hpos : ∀ τ, 0 < τ → μ (Ioi τ) = ν (Ioi τ) := fun τ hτ => by
    rcases lt_or_ge τ K with h1 | h1
    · exact h τ ⟨hτ, h1⟩
    · rw [hbig μ hμ τ h1, hbig ν hν τ h1]
  have hun : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
    ext t
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨fun ht => exists_nat_one_div_lt ht, fun ⟨n, hn⟩ => lt_trans (by positivity) hn⟩
  have hmono : Monotone fun n : ℕ => Ioi (1 / ((n : ℝ) + 1)) := fun n m hnm =>
    Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.2 hnm) 1))
  have hzero : μ (Ioi 0) = ν (Ioi 0) := by
    rw [hun, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun n => hpos _ (by positivity)
  refine Measure.ext_of_Iic μ ν fun τ => ?_
  have hall : μ (Ioi τ) = ν (Ioi τ) := by
    rcases lt_trichotomy τ 0 with h1 | rfl | h1
    · rw [hsmall μ hμ τ h1, hsmall ν hν τ h1, hmass]
    · exact hzero
    · exact hpos τ h1
  have hc : (Iic τ) = (Ioi τ)ᶜ := compl_Ioi.symm
  rw [hc, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), hall, hmass]

/-- **Theorem C.1, Step 6,** with one abstract kernel. -/
theorem step6_kernel (hK : 0 < K) (hC : ScalarFamily K C) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : Ω → ℝ} (hqm : Measurable q)
    (hq : ∀ᵐ ω ∂P, q ω ∈ Icc 0 K) {κ : Kernel Ω ℝ} [IsMarkovKernel κ]
    (hκ : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ ω, y ∈ Icc 0 K) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) {n : ℕ} (hn : 0 < n) (hmass : ν univ = n)
    (hcharge : ∀ ε : ℝ, 0 < ε → ν (Ioo 0 ε) ≠ 0)
    (hex : (P ⊗ₘ κ).map (fun p => (q p.1, p.2)) = (P ⊗ₘ κ).map fun p => (p.2, q p.1))
    (h1 : ∀ θ : ℝ, 0 < θ → n * ∫ ω, q ω * C θ (q ω) ∂P = ∫ t, t * C θ t ∂ν)
    (h2 : ∀ᵐ ω ∂P, ∀ θ : ℝ, 0 < θ →
      (n + 1) * ∫ y, y * C θ y ∂κ ω = ∫ t, t * C θ t ∂ν + q ω * C θ (q ω))
    (h5 : ∀ᵐ ω ∂P, 0 < q ω → ∀ τ : ℝ, q ω ≤ τ → (n + 1) * (κ ω).real (Ioi τ) = ν.real (Ioi τ)) :
    (n : ℝ≥0∞) • P.map q = ν := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hprob : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 inferInstance
  have hqlaw : ∀ᵐ t ∂P.map q, t ∈ Icc 0 K := (ae_map_iff hqm.aemeasurable measurableSet_Icc).2 hq
  have hνr : ν.real univ = n := by rw [measureReal_def, hmass]; simp
  have hfin : IsFiniteMeasure ((n : ℝ≥0∞) • P.map q) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  refine measure_eq_of_Ioi (K := K) (Measure.ae_smul_measure hqlaw _) hν ?_ fun τ hτ => ?_
  · rw [Measure.smul_apply, measure_univ, hmass, smul_eq_mul, mul_one]
  -- it is enough to compare real numbers
  suffices hreal : n * P.real {ω | τ < q ω} = ν.real (Ioi τ) by
    have h3 : ((n : ℝ≥0∞) • P.map q) (Ioi τ) = ENNReal.ofReal (n * P.real {ω | τ < q ω}) := by
      rw [Measure.smul_apply, Measure.map_apply hqm measurableSet_Ioi, smul_eq_mul,
        ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast, ofReal_measureReal]
      rfl
    rw [h3, hreal, ofReal_measureReal]
  obtain ⟨b, hb0, hb⟩ := exists_sup_bound hC hν hτ (hcharge τ hτ.1)
  set G := ν.real (Ioi τ) with hG
  have hG0 : 0 ≤ G := measureReal_nonneg
  have hGn : G ≤ n := by rw [← hνr]; exact measureReal_mono (subset_univ _)
  set S : Set Ω := {ω | τ < q ω} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hqm
  have hcont : ∀ θ : ℝ, 0 < θ → ContinuousOn (fun t => t * C θ t) (Icc 0 K) := fun θ hθ =>
    continuousOn_id.mul (hC.cont θ hθ)
  -- the first moments
  have hm1 : n * ∫ ω, q ω ∂P = ∫ t, t ∂ν := by
    have h3 := first_moment_eq (μ := (n : ℝ≥0∞) • P.map q) hC (Measure.ae_smul_measure hqlaw _) hν
      fun θ hθ => by
        have hi := integrable_of_continuousOn_Icc hqlaw (hcont θ hθ)
        rw [integral_smul_measure, integral_map hqm.aemeasurable hi.aestronglyMeasurable, ← h1 θ hθ]
        simp
    rw [integral_smul_measure, integral_map hqm.aemeasurable (by fun_prop)] at h3
    simpa using h3
  have hm2 : ∀ᵐ ω ∂P, (n + 1) * ∫ y, y ∂κ ω = ∫ t, t ∂ν + q ω := by
    filter_upwards [hκ, hq, h2] with ω hω hqω h2ω
    have hdir : ∀ᵐ t ∂Measure.dirac (q ω), t ∈ Icc 0 K := (ae_dirac_iff measurableSet_Icc).2 hqω
    have hc1 : ((n + 1 : ℕ) : ℝ≥0∞).toReal = (n : ℝ) + 1 := by
      rw [ENNReal.toReal_natCast]; push_cast; rfl
    have hfin2 : IsFiniteMeasure (((n + 1 : ℕ) : ℝ≥0∞) • κ ω) :=
      Measure.smul_finite _ (ENNReal.natCast_ne_top _)
    have h3 := first_moment_eq (μ := ((n + 1 : ℕ) : ℝ≥0∞) • κ ω) (ν := ν + Measure.dirac (q ω)) hC
      (Measure.ae_smul_measure hω _) (ae_add_measure_iff.2 ⟨hν, hdir⟩) fun θ hθ => by
        have hcc := hcont θ hθ
        rw [integral_smul_measure, integral_add_measure (integrable_of_continuousOn_Icc hν hcc)
          (integrable_of_continuousOn_Icc hdir hcc), integral_dirac, ← h2ω θ hθ, hc1, smul_eq_mul]
    have hidc : ContinuousOn (fun t : ℝ => t) (Icc 0 K) := continuousOn_id
    rw [integral_smul_measure, integral_add_measure (integrable_of_continuousOn_Icc hν hidc)
      (integrable_of_continuousOn_Icc hdir hidc), integral_dirac, hc1, smul_eq_mul] at h3
    exact h3
  -- the estimate for one `θ`
  have hest : ∀ θ : ℝ, 0 < θ → |n * P.real S - G| ≤ n * (2 * n + 2) * b θ := by
    intro θ hθ
    obtain ⟨hZ0, hZb⟩ := hb θ hθ
    set Z := ∫ t, t * (1 - C θ t) ∂ν with hZ
    -- a measurable version of `χ`
    have hcc : Continuous fun x : ℝ => C θ (projIcc 0 K hK.le x) :=
      (hC.cont θ hθ).comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
    set χ : ℝ → ℝ := fun t =>
      (projIcc 0 K hK.le t : ℝ) * (1 - C θ (projIcc 0 K hK.le t)) / Z with hχ
    have hχm : Measurable χ := by
      have h3 : Continuous χ := by
        have h4 : Continuous fun t : ℝ => (projIcc 0 K hK.le t : ℝ) := by fun_prop
        exact (h4.mul (continuous_const.sub hcc)).div_const Z
      exact h3.measurable
    have hχv : ∀ t ∈ Icc 0 K, χ t = t * (1 - C θ t) / Z := fun t ht => by
      simp only [hχ, projIcc_of_mem hK.le ht]
    have hχ0 : ∀ t, 0 ≤ χ t := fun t => by
      have h3 := (projIcc 0 K hK.le t).2
      exact div_nonneg (mul_nonneg h3.1 (sub_nonneg.2 (hC.le_one hθ h3))) hZ0.le
    have hχb : ∀ t, |χ t| ≤ K / Z := fun t => by
      have h3 := (projIcc 0 K hK.le t).2
      rw [abs_of_nonneg (hχ0 t)]
      refine div_le_div_of_nonneg_right ?_ hZ0.le
      have h4 := hC.nonneg θ hθ _ h3
      have h5 := hC.le_one hθ h3
      nlinarith [h3.1, h3.2]
    have hint : ∀ (m₁ : Measure ℝ) [IsFiniteMeasure m₁], (∀ᵐ t ∂m₁, t ∈ Icc 0 K) →
        ∫ t, χ t ∂m₁ = (∫ t, t ∂m₁ - ∫ t, t * C θ t ∂m₁) / Z := by
      intro m₁ _ hm₁
      rw [← (hC.integral_defect hm₁ hθ).2, ← integral_div]
      exact integral_congr_ae (hm₁.mono fun t ht => hχv t ht)
    have hχq : Measurable fun ω => χ (q ω) := hχm.comp hqm
    have hiχ : Integrable (fun ω => χ (q ω)) P :=
      Integrable.of_bound hχq.aestronglyMeasurable (K / Z) (Eventually.of_forall fun ω => hχb _)
    -- (6.40) for `n` and for `n + 1` old replicas
    have e1 : n * ∫ ω, χ (q ω) ∂P = 1 := by
      have h3 := hint (P.map q) hqlaw
      have hi := integrable_of_continuousOn_Icc hqlaw (hcont θ hθ)
      rw [integral_map hqm.aemeasurable hχm.aestronglyMeasurable,
        integral_map hqm.aemeasurable (by fun_prop),
        integral_map hqm.aemeasurable hi.aestronglyMeasurable] at h3
      rw [h3, mul_div_assoc', mul_sub, hm1, h1 θ hθ, ← (hC.integral_defect hν hθ).2]
      exact div_self hZ0.ne'
    have e2 : ∀ᵐ ω ∂P, (n + 1) * ∫ y, χ y ∂κ ω = 1 + χ (q ω) := by
      filter_upwards [hκ, hq, h2, hm2] with ω hω hqω h2ω hm2ω
      rw [hint (κ ω) hω, mul_div_assoc', mul_sub, hm2ω, h2ω θ hθ, hχv _ hqω]
      have h3 := (hC.integral_defect hν hθ).2
      rw [← hZ] at h3
      field_simp
      rw [h3]
      ring
    -- the exchange of the two labels
    set g : ℝ → ℝ := (Ioi τ).indicator fun _ => 1 with hg
    have hgm : Measurable g := measurable_const.indicator measurableSet_Ioi
    have hg01 : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t => by
      simp only [hg, indicator_apply]; split_ifs <;> simp
    have hκg : ∀ ω, ∫ y, g y ∂κ ω = (κ ω).real (Ioi τ) := fun ω => by
      rw [hg, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
    have hFm : Measurable fun p : ℝ × ℝ => χ p.1 * g p.2 :=
      (hχm.comp measurable_fst).mul (hgm.comp measurable_snd)
    have hm3 : Measurable fun p : Ω × ℝ => (q p.1, p.2) :=
      (hqm.comp measurable_fst).prodMk measurable_snd
    have hm4 : Measurable fun p : Ω × ℝ => (p.2, q p.1) :=
      measurable_snd.prodMk (hqm.comp measurable_fst)
    have hbF : ∀ x y, |χ x * g y| ≤ K / Z := fun x y => by
      rw [abs_mul, abs_of_nonneg (hg01 y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg01 y).2).trans (hχb x)
    have e3 : ∫ ω, χ (q ω) * (κ ω).real (Ioi τ) ∂P = ∫ ω, g (q ω) * ∫ y, χ y ∂κ ω ∂P := by
      have h3 : ∫ p, χ p.1 * g p.2 ∂(P ⊗ₘ κ).map (fun p => (q p.1, p.2))
          = ∫ p, χ p.1 * g p.2 ∂(P ⊗ₘ κ).map fun p => (p.2, q p.1) := by rw [hex]
      rw [integral_map hm3.aemeasurable hFm.aestronglyMeasurable,
        integral_map hm4.aemeasurable hFm.aestronglyMeasurable] at h3
      have i1 : Integrable (fun p : Ω × ℝ => χ (q p.1) * g p.2) (P ⊗ₘ κ) :=
        Integrable.of_bound (hFm.comp hm3).aestronglyMeasurable (K / Z)
          (Eventually.of_forall fun p => hbF _ _)
      have i2 : Integrable (fun p : Ω × ℝ => χ p.2 * g (q p.1)) (P ⊗ₘ κ) :=
        Integrable.of_bound (hFm.comp hm4).aestronglyMeasurable (K / Z)
          (Eventually.of_forall fun p => hbF _ _)
      rw [Measure.integral_compProd i1, Measure.integral_compProd i2] at h3
      simp only [integral_const_mul, integral_mul_const, hκg] at h3
      rw [h3]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    -- the main identity `E[χ(q) ((n+1) κ(g) - g(q))] = P(q > τ)`
    have hκm : Measurable fun ω => (κ ω).real (Ioi τ) :=
      (κ.measurable_coe measurableSet_Ioi).ennreal_toReal
    have hgS : ∀ ω, g (q ω) = S.indicator (fun _ => 1) ω := fun ω => by
      simp only [hg, hS, indicator_apply, mem_Ioi, mem_ofPred_eq]
    have i3 : Integrable (fun ω => χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ))) P := by
      refine Integrable.of_bound (hχq.mul (hκm.const_mul _)).aestronglyMeasurable
        (K / Z * (n + 1)) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg (by positivity) measureReal_nonneg : 0 ≤ ((n : ℝ) + 1) * (κ ω).real (Ioi τ))]
      exact mul_le_mul (hχb _) (mul_le_of_le_one_right (by positivity) measureReal_le_one)
        (mul_nonneg (by positivity) measureReal_nonneg) ((abs_nonneg _).trans (hχb 0))
    have i4 : Integrable (fun ω => χ (q ω) * g (q ω)) P :=
      Integrable.of_bound (hχq.mul (hgm.comp hqm)).aestronglyMeasurable (K / Z)
        (Eventually.of_forall fun ω => hbF _ _)
    have i5 : Integrable (fun ω => g (q ω)) P :=
      Integrable.of_bound (hgm.comp hqm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
    have hPS : ∫ ω, g (q ω) ∂P = P.real S := by
      simp_rw [hgS]
      rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one]
    have e4 : ∫ ω, χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) ∂P
        = P.real S + ∫ ω, χ (q ω) * g (q ω) ∂P := by
      have h3 : ∫ ω, χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) ∂P
          = (n + 1) * ∫ ω, χ (q ω) * (κ ω).real (Ioi τ) ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω => by beta_reduce; ring)
      rw [h3, e3, ← integral_const_mul, ← hPS, ← integral_add i5 i4]
      refine integral_congr_ae (e2.mono fun ω hω => ?_)
      beta_reduce
      calc (n + 1) * (g (q ω) * ∫ y, χ y ∂κ ω) = g (q ω) * ((n + 1) * ∫ y, χ y ∂κ ω) := by ring
        _ = _ := by rw [hω]; ring
    -- compare with `ν(g) E χ(q) = ν(g) / n`
    have hdiff : |∫ ω, (χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) - χ (q ω) * g (q ω)
        - G * χ (q ω)) ∂P| ≤ (2 * n + 2) * b θ := by
      have hb1 : 0 ≤ b θ := by
        have h3 := hZb τ ⟨le_rfl, hτ.2.le⟩
        rw [← hχv τ ⟨hτ.1.le, hτ.2.le⟩] at h3
        exact (hχ0 τ).trans h3
      have h3 := norm_integral_le_of_norm_le_const (μ := P) (C := (2 * n + 2) * b θ) (f := fun ω =>
        χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) - χ (q ω) * g (q ω) - G * χ (q ω)) (by
          filter_upwards [hq, h5] with ω hqω h5ω
          have h6 : χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) - χ (q ω) * g (q ω) - G * χ (q ω)
              = χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ) - g (q ω) - G) := by ring
          rw [h6, Real.norm_eq_abs]
          rcases hqω.1.eq_or_lt with h0 | h0
          · have h7 : χ (q ω) = 0 := by rw [hχv _ hqω, ← h0]; simp
            rw [h7, zero_mul, abs_zero]
            positivity
          rcases le_or_gt (q ω) τ with hle | hlt
          · have h7 : g (q ω) = 0 := indicator_of_notMem (not_lt.2 hle) _
            rw [h5ω h0 τ hle, h7, sub_zero, sub_self, mul_zero, abs_zero]
            positivity
          · rw [abs_mul, abs_of_nonneg (hχ0 _), mul_comm]
            have h7 : χ (q ω) ≤ b θ := by rw [hχv _ hqω]; exact hZb _ ⟨hlt.le, hqω.2⟩
            refine mul_le_mul ?_ h7 (hχ0 _) (by positivity)
            have h8 : 0 ≤ ((n : ℝ) + 1) * (κ ω).real (Ioi τ) :=
              mul_nonneg (by positivity) measureReal_nonneg
            have h9 : ((n : ℝ) + 1) * (κ ω).real (Ioi τ) ≤ n + 1 :=
              mul_le_of_le_one_right (by positivity) measureReal_le_one
            have h10 := hg01 (q ω)
            rw [abs_le]
            constructor <;> linarith [h10.1, h10.2])
      simpa using h3
    have hsum : ∫ ω, (χ (q ω) * ((n + 1) * (κ ω).real (Ioi τ)) - χ (q ω) * g (q ω)
        - G * χ (q ω)) ∂P = P.real S - G * ∫ ω, χ (q ω) ∂P := by
      have e5 := integral_sub (i3.sub i4) (hiχ.const_mul G)
      have e6 := integral_sub i3 i4
      simp only [Pi.sub_apply] at e5
      rw [e5, e6, e4, integral_const_mul]
      ring
    rw [hsum] at hdiff
    have hfin3 : n * P.real S - G = n * (P.real S - G * ∫ ω, χ (q ω) ∂P) := by
      calc n * P.real S - G = n * P.real S - G * 1 := by ring
        _ = n * P.real S - G * (n * ∫ ω, χ (q ω) ∂P) := by rw [e1]
        _ = _ := by ring
    rw [hfin3, abs_mul, abs_of_pos hn0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff hn0.le
  -- `θ → ∞`
  have hlim : Tendsto (fun θ => n * (2 * n + 2) * b θ) atTop (𝓝 0) := by
    simpa using hb0.const_mul ((n : ℝ) * (2 * n + 2))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hlim
    ((eventually_gt_atTop 0).mono hest)))

end KacSpinGlass.General
