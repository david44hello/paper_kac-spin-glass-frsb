-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B4

/-!
# Theorem C.1, Step 7: the conclusion when `ρ` does not charge `(0, a)`

For one fixed conditional law. In the application `μ = n Π_n` and `ν = ρ + ∑_{j=2}^n δ_{U_1j}`, two
finite measures on `[0, K]` of the same mass. The input is (6.18) for all `θ > 0`. The case
`ρ = δ_0` needs no separate treatment: take `a = K`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {K : ℝ} {C : ℝ → ℝ → ℝ}

/-- `C_θ(t) → 1` for `t ∈ (0, K]`, a consequence of the ratio property at the time `0`. -/
theorem ScalarFamily.tendsto_one (hC : ScalarFamily K C) {t : ℝ} (ht : t ∈ Ioc 0 K) :
    Tendsto (fun θ => C θ t) atTop (𝓝 1) := by
  have hK : 0 < K := ht.1.trans_le ht.2
  have h1 : Tendsto (fun θ => 1 - C θ t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hC.ratio 0 t le_rfl ht.1 ht.2) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      exact sub_nonneg.2 (hC.le_one hθ ⟨ht.1.le, ht.2⟩)
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      have h2 := hC.lt_one θ hθ 0 ⟨le_rfl, hK⟩
      have h3 := hC.nonneg θ hθ 0 ⟨le_rfl, hK.le⟩
      have h4 := hC.le_one hθ ⟨ht.1.le, ht.2⟩
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  simpa using h1.const_sub 1

/-- (6.25): the first moments agree. It is the limit `θ → ∞` of (6.18). -/
theorem first_moment_eq (hC : ScalarFamily K C) {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 K) (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K)
    (h : ∀ θ : ℝ, 0 < θ → ∫ t, t * C θ t ∂μ = ∫ t, t * C θ t ∂ν) :
    ∫ t, t ∂μ = ∫ t, t ∂ν := by
  have key : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc 0 K) →
      Tendsto (fun θ : ℝ => ∫ t, t * C θ t ∂κ) atTop (𝓝 (∫ t, t ∂κ)) := by
    intro κ _ hκ
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      exact (integrable_of_continuousOn_Icc hκ
        (continuousOn_id.mul (hC.cont θ hθ))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      filter_upwards [hκ] with t ht
      have h1 := hC.nonneg θ hθ t ht
      have h2 := hC.le_one hθ ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 h1)]
      nlinarith [ht.1, ht.2]
    · filter_upwards [hκ] with t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · simpa using (hC.tendsto_one ⟨h0, ht.2⟩).const_mul t
  refine tendsto_nhds_unique (key μ hμ) ((key ν hν).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with θ hθ using (h θ hθ).symm

/-- If `ν` does not charge `(0, a)` and (6.18) holds, then `μ` does not charge `(0, a)`. -/
theorem measure_gap_eq_zero (hC : ScalarFamily K C) {a : ℝ} (ha : a ∈ Ioc 0 K) {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 K)
    (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) (hgap : ν (Ioo 0 a) = 0)
    (h : ∀ θ : ℝ, 0 < θ → ∫ t, t * C θ t ∂μ = ∫ t, t * C θ t ∂ν) : μ (Ioo 0 a) = 0 := by
  have hK : 0 < K := ha.1.trans_le ha.2
  have hint : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc 0 K) → ∀ θ : ℝ, 0 < θ →
      Integrable (fun t => t * (1 - C θ t)) κ ∧
        ∫ t, t * (1 - C θ t) ∂κ = ∫ t, t ∂κ - ∫ t, t * C θ t ∂κ := by
    intro κ _ hκ θ hθ
    have h1 := integrable_of_continuousOn_Icc hκ continuousOn_id
    have h2 := integrable_of_continuousOn_Icc hκ (continuousOn_id.mul (hC.cont θ hθ))
    have h3 : (fun t => t * (1 - C θ t)) = fun t => t - t * C θ t := by funext t; ring
    rw [h3]
    exact ⟨h1.sub h2, integral_sub h1 h2⟩
  have heq : ∀ θ : ℝ, 0 < θ → ∫ t, t * (1 - C θ t) ∂μ = ∫ t, t * (1 - C θ t) ∂ν := fun θ hθ => by
    rw [(hint μ hμ θ hθ).2, (hint ν hν θ hθ).2, first_moment_eq hC hμ hν h, h θ hθ]
  have hup : ∀ θ : ℝ, 0 < θ →
      ∫ t, t * (1 - C θ t) ∂ν ≤ K * (1 - C θ a) * ν.real univ := by
    intro θ hθ
    have hb : ∀ᵐ t ∂ν, ‖t * (1 - C θ t)‖ ≤ K * (1 - C θ a) := by
      have hg : ∀ᵐ t ∂ν, t ∉ Ioo 0 a := measure_eq_zero_iff_ae_notMem.1 hgap
      filter_upwards [hν, hg] with t ht htg
      have h1 : 0 ≤ 1 - C θ t := sub_nonneg.2 (hC.le_one hθ ht)
      have h2 : 0 ≤ 1 - C θ a := sub_nonneg.2 (hC.le_one hθ ⟨ha.1.le, ha.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 h1)]
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; positivity
      · have h3 : a ≤ t := by
          by_contra h4
          exact htg ⟨h0, not_le.1 h4⟩
        exact mul_le_mul ht.2 (sub_le_sub_left (hC.mono θ hθ ⟨ha.1.le, ha.2⟩ ht h3) 1) h1 hK.le
    exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const hb)
  have hpiece : ∀ a₀ s : ℝ, 0 < a₀ → s < a → μ (Icc a₀ s) = 0 := by
    intro a₀ s ha₀ hsa
    rcases lt_or_ge s a₀ with hlt | hle
    · simp [Icc_eq_empty (not_le.2 hlt)]
    have hs0 : 0 < s := ha₀.trans_le hle
    have hsI : s ∈ Icc 0 K := ⟨hs0.le, hsa.le.trans ha.2⟩
    have hbd : ∀ θ : ℝ, 0 < θ → a₀ * μ.real (Icc a₀ s)
        ≤ K * ν.real univ * ((1 - C θ a) / (1 - C θ s)) := by
      intro θ hθ
      have hδ : 0 < 1 - C θ s := sub_pos.2 (hC.lt_one θ hθ s ⟨hs0.le, hsa.trans_le ha.2⟩)
      have h1 : a₀ * (1 - C θ s) * μ.real (Icc a₀ s) ≤ ∫ t, t * (1 - C θ t) ∂μ := by
        calc a₀ * (1 - C θ s) * μ.real (Icc a₀ s)
            = ∫ _ in Icc a₀ s, a₀ * (1 - C θ s) ∂μ := by simp [mul_comm]
          _ ≤ ∫ t in Icc a₀ s, t * (1 - C θ t) ∂μ := by
              refine setIntegral_mono_on (integrable_const _).integrableOn
                (hint μ hμ θ hθ).1.integrableOn measurableSet_Icc fun t ht => ?_
              have htI : t ∈ Icc 0 K := ⟨ha₀.le.trans ht.1, ht.2.trans hsI.2⟩
              exact mul_le_mul ht.1 (sub_le_sub_left (hC.mono θ hθ htI hsI ht.2) 1) hδ.le htI.1
          _ ≤ _ := by
              refine setIntegral_le_integral (hint μ hμ θ hθ).1 ?_
              filter_upwards [hμ] with t ht
              exact mul_nonneg ht.1 (sub_nonneg.2 (hC.le_one hθ ht))
      have h2 := (h1.trans (heq θ hθ).le).trans (hup θ hθ)
      rw [← mul_div_assoc, le_div_iff₀ hδ]
      linarith
    have hlim := (hC.ratio s a hs0.le hsa ha.2).const_mul (K * ν.real univ)
    rw [mul_zero] at hlim
    have h3 : a₀ * μ.real (Icc a₀ s) ≤ 0 :=
      ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hbd)
    have h4 : μ.real (Icc a₀ s) = 0 :=
      le_antisymm (by nlinarith [measureReal_nonneg (μ := μ) (s := Icc a₀ s)]) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h4
  have hsub : Ioo 0 a ⊆ ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) (a - 1 / ((n : ℝ) + 1)) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
    refine mem_iUnion.2 ⟨n, (hn.trans_le (min_le_left _ _)).le, ?_⟩
    linarith [hn.trans_le (min_le_right _ _)]
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact hpiece _ _ hn (by linarith)

/-- Two finite measures on `{0} ∪ [a, K]` of the same mass with the same integrals of `t C_θ(t)`
are equal, by Proposition C.2 on `[a, K]`. -/
theorem eq_of_gap {a : ℝ} (ha : a ∈ Ioc 0 K)
    (hA : TheoremAOn C a K) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 K) (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) (hμgap : μ (Ioo 0 a) = 0)
    (hνgap : ν (Ioo 0 a) = 0) (hmass : μ univ = ν univ)
    (h : ∀ θ : ℝ, 0 < θ → ∫ t, t * C θ t ∂μ = ∫ t, t * C θ t ∂ν) : μ = ν := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t with hw
  have hwm : Measurable w := by fun_prop
  have hdich : ∀ (κ : Measure ℝ), (∀ᵐ t ∂κ, t ∈ Icc 0 K) → κ (Ioo 0 a) = 0 →
      ∀ᵐ t ∂κ, t = 0 ∨ t ∈ Icc a K := by
    intro κ hκ hg
    have hg' : ∀ᵐ t ∂κ, t ∉ Ioo 0 a := measure_eq_zero_iff_ae_notMem.1 hg
    filter_upwards [hκ, hg'] with t ht htg
    rcases ht.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · refine Or.inr ⟨?_, ht.2⟩
      by_contra h4
      exact htg ⟨h0, not_le.1 h4⟩
  have key : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t = 0 ∨ t ∈ Icc a K) →
      IsFiniteMeasure ((κ.restrict (Ici a)).withDensity w) ∧
      (∀ᵐ t ∂(κ.restrict (Ici a)).withDensity w, t ∈ Icc a K) ∧
      ((κ.restrict (Ici a)).withDensity w).withDensity (fun t => (w t)⁻¹) = κ.restrict (Ici a) ∧
      (∀ θ : ℝ, ∫ t, C θ t ∂(κ.restrict (Ici a)).withDensity w = ∫ t, t * C θ t ∂κ) ∧
      ∀ s : Set ℝ, MeasurableSet s → κ s = κ.restrict (Ici a) s
        + s.indicator (fun _ => κ univ - κ.restrict (Ici a) univ) 0 := by
    intro κ _ hκ
    have hκr : ∀ᵐ t ∂κ.restrict (Ici a), t ∈ Icc a K := by
      filter_upwards [ae_restrict_of_ae hκ, ae_restrict_mem measurableSet_Ici] with t ht hta
      rcases ht with h0 | h0
      · exact absurd hta (by rw [h0]; exact not_le.2 ha.1)
      · exact h0
    refine ⟨?_, ?_, ?_, fun θ => ?_, fun s hs => ?_⟩
    · refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      calc ∫⁻ t, w t ∂κ.restrict (Ici a) ≤ ∫⁻ _, ENNReal.ofReal K ∂κ.restrict (Ici a) :=
            lintegral_mono_ae (hκr.mono fun t ht => ENNReal.ofReal_le_ofReal ht.2)
        _ < ⊤ := by
            rw [lintegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    · exact (withDensity_absolutelyContinuous _ _).ae_le hκr
    · refine withDensity_inv_same hwm ?_ (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
      filter_upwards [hκr] with t ht
      simpa [hw] using ha.1.trans_le ht.1
    · rw [integral_withDensity_eq_integral_toReal_smul hwm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have h1 : ∫ t in Ici a, (w t).toReal • C θ t ∂κ = ∫ t in Ici a, t * C θ t ∂κ := by
        refine integral_congr_ae ?_
        filter_upwards [hκr] with t ht
        simp [hw, ENNReal.toReal_ofReal (ha.1.le.trans ht.1)]
      rw [h1]
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hκ] with t ht hta
      rcases ht with h0 | h0
      · simp [h0]
      · exact absurd h0.1 hta
    · have hsplit : κ s = κ (s ∩ Ici a) + κ (s \ Ici a) :=
        (measure_inter_add_sdiff s measurableSet_Ici).symm
      have huniv : κ univ - κ.restrict (Ici a) univ = κ (Iio a) := by
        rw [Measure.restrict_apply_univ, ← measure_compl measurableSet_Ici (measure_ne_top _ _),
          compl_Ici]
      rw [hsplit, Measure.restrict_apply hs, huniv]
      congr 1
      by_cases h0 : (0 : ℝ) ∈ s
      · rw [indicator_of_mem h0]
        refine measure_congr ?_
        filter_upwards [hκ] with t ht
        refine propext ⟨fun hts => not_le.1 hts.2, fun hts => ?_⟩
        rcases ht with h1 | h1
        · exact ⟨h1 ▸ h0, not_le.2 hts⟩
        · exact absurd h1.1 (not_le.2 hts)
      · rw [indicator_of_notMem h0, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hκ] with t ht hts
        rcases ht with h1 | h1
        · exact h0 (h1 ▸ hts.1)
        · exact hts.2 h1.1
  obtain ⟨m1, m2, m3, m4, m5⟩ := key μ (hdich μ hμ hμgap)
  obtain ⟨n1, n2, n3, n4, n5⟩ := key ν (hdich ν hν hνgap)
  have hres : μ.restrict (Ici a) = ν.restrict (Ici a) := by
    rw [← m3, ← n3, hA _ _ m1 n1 m2 n2 fun θ hθ => by rw [m4, n4, h θ hθ]]
  ext s hs
  rw [m5 s hs, n5 s hs, hres, hmass]

/-- **Theorem C.1, Step 7**, for one fixed conditional law: `n Π_n = ρ + ∑ δ_{U_1j}`. -/
theorem eq_of_identity_of_gap (hC : ScalarFamily K C) {a : ℝ} (ha : a ∈ Ioc 0 K)
    (hA : TheoremAOn C a K) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc 0 K) (hν : ∀ᵐ t ∂ν, t ∈ Icc 0 K) (hgap : ν (Ioo 0 a) = 0)
    (hmass : μ univ = ν univ)
    (h : ∀ θ : ℝ, 0 < θ → ∫ t, t * C θ t ∂μ = ∫ t, t * C θ t ∂ν) : μ = ν :=
  eq_of_gap ha hA hμ hν (measure_gap_eq_zero hC ha hμ hν hgap h) hgap hmass h

end KacSpinGlass.General
