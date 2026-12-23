-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.OverlapVanish

/-!
# Theorem C.1, Step 4: ultrametricity from the identity (6.27), for one fixed conditional law

`P` is the law of `(X, Y) = (U₁₃, U₂₃)` given `T₁₂`, and `r = U₁₂`. The input is (6.27) for all
`θ > 0` and the properties of the normalised scalar family in Lemma 6.3 (`ScalarFamily`).
The output is that a strict unique minimum below `r` has probability `0`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- The properties in Lemma 6.3 of the overlap paper, for a family `C_θ`. `Lemma63.lean` proves them
for `C_θ = C_f / C_f(K)` with `f = sinh(θ ·)`. -/
structure ScalarFamily (K : ℝ) (C : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K)
  mono : ∀ θ : ℝ, 0 < θ → MonotoneOn (C θ) (Icc 0 K)
  nonneg : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Icc 0 K, 0 ≤ C θ t
  top : ∀ θ : ℝ, 0 < θ → C θ K = 1
  lt_one : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Ico 0 K, C θ t < 1
  ratio : ∀ t s : ℝ, 0 ≤ t → t < s → s ≤ K →
    Tendsto (fun θ => (1 - C θ s) / (1 - C θ t)) atTop (𝓝 0)

namespace ScalarFamily

variable {K : ℝ} {C : ℝ → ℝ → ℝ}

theorem le_one (hC : ScalarFamily K C) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : t ∈ Icc 0 K) :
    C θ t ≤ 1 := by
  rw [← hC.top θ hθ]
  exact hC.mono θ hθ ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2

theorem integrand_nonneg (hC : ScalarFamily K C) {θ : ℝ} (hθ : 0 < θ) {x y : ℝ}
    (hx : x ∈ Icc 0 K) (hy : y ∈ Icc 0 K) : 0 ≤ (x - y) * (C θ x - C θ y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hC.mono θ hθ hx hy h))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hC.mono θ hθ hy hx h))

/-- The integrand of (6.27) blows up relative to `1 - C θ r` when the smaller value is below `r`. -/
theorem tendsto_atTop (hC : ScalarFamily K C) {r z w : ℝ} (hz : 0 ≤ z) (hzw : z < w) (hw : w ≤ K)
    (hzr : z < r) (hrK : r < K) :
    Tendsto (fun θ => (w - z) * (C θ w - C θ z) / (1 - C θ r)) atTop atTop := by
  have h1 := hC.ratio z r hz hzr hrK.le
  have h2 := hC.ratio z w hz hzw hw
  have hpos : ∀ᶠ θ : ℝ in atTop, 0 < 1 - C θ z ∧ 0 < 1 - C θ r := by
    filter_upwards [eventually_gt_atTop 0] with θ hθ
    exact ⟨sub_pos.2 (hC.lt_one θ hθ z ⟨hz, hzr.trans hrK⟩),
      sub_pos.2 (hC.lt_one θ hθ r ⟨hz.trans hzr.le, hrK⟩)⟩
  have h3 : Tendsto (fun θ => ((1 - C θ r) / (1 - C θ z))⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [hpos] with θ hθ using div_pos hθ.2 hθ.1
  have h4 : Tendsto (fun θ => (w - z) * (1 - (1 - C θ w) / (1 - C θ z))) atTop
      (𝓝 ((w - z) * (1 - 0))) := (h2.const_sub 1).const_mul _
  refine (h3.atTop_mul_pos (by simpa using sub_pos.2 hzw) h4).congr' ?_
  filter_upwards [hpos] with θ hθ
  have h5 := hθ.1.ne'
  have h6 := hθ.2.ne'
  field_simp
  ring

end ScalarFamily

/-- **Theorem C.1, Step 4**, for one fixed conditional law: if `U₁₂ = r > 0`, then almost surely
`U₁₃ ≠ U₂₃` implies `min(U₁₃, U₂₃) ≥ r`. -/
theorem le_min_of_identity {K r : ℝ} {C : ℝ → ℝ → ℝ} (hC : ScalarFamily K C) (hr : r ∈ Ioc 0 K)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p.1 ∈ Icc 0 K ∧ p.2 ∈ Icc 0 K)
    (hid : ∀ θ : ℝ, 0 < θ → ∫ p, (p.1 - p.2) * (C θ p.1 - C θ p.2) ∂P
      = ∫ t, max (t - r) 0 * (C θ t - C θ r) ∂ρ) :
    ∀ᵐ p ∂P, p.1 ≠ p.2 → r ≤ min p.1 p.2 := by
  have hK : 0 < K := hr.1.trans_le hr.2
  have hrI : r ∈ Icc 0 K := ⟨hr.1.le, hr.2⟩
  set θ : ℕ → ℝ := fun n => n + 1 with hθdef
  have hθ : ∀ n, 0 < θ n := fun n => by positivity
  have hθlim : Tendsto θ atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  set G : ℕ → ℝ × ℝ → ℝ := fun n p => (p.1 - p.2) * (C (θ n) p.1 - C (θ n) p.2) with hG
  have hGnn : ∀ n, ∀ᵐ p ∂P, 0 ≤ G n p := fun n => by
    filter_upwards [hP] with p hp using hC.integrand_nonneg (hθ n) hp.1 hp.2
  have hGm : ∀ n, AEStronglyMeasurable (G n) P := by
    intro n
    have hc : Continuous fun x : ℝ => C (θ n) (projIcc 0 K hK.le x) :=
      (hC.cont _ (hθ n)).comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
    have hc' : Continuous fun p : ℝ × ℝ => (p.1 - p.2)
        * (C (θ n) (projIcc 0 K hK.le p.1) - C (θ n) (projIcc 0 K hK.le p.2)) :=
      (continuous_fst.sub continuous_snd).mul
        ((hc.comp continuous_fst).sub (hc.comp continuous_snd))
    refine hc'.aestronglyMeasurable.congr ?_
    filter_upwards [hP] with p hp
    simp only [hG, projIcc_of_mem hK.le hp.1, projIcc_of_mem hK.le hp.2]
  have hGi : ∀ n, Integrable (G n) P := by
    intro n
    refine Integrable.of_bound (hGm n) (K * 1) ?_
    filter_upwards [hP] with p hp
    rw [hG, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hC.nonneg _ (hθ n) _ hp.1
    have h2 := hC.nonneg _ (hθ n) _ hp.2
    have h3 := hC.le_one (hθ n) hp.1
    have h4 := hC.le_one (hθ n) hp.2
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hK.le <;>
      linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rcases hr.2.lt_or_eq with hrK | hrK
  · -- the case `r < K`: Fatou
    have hδ : ∀ n, 0 < 1 - C (θ n) r := fun n => sub_pos.2 (hC.lt_one _ (hθ n) r ⟨hr.1.le, hrK⟩)
    set F : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p => ENNReal.ofReal (G n p / (1 - C (θ n) r)) with hF
    have hFm : ∀ n, AEMeasurable (F n) P := fun n =>
      ((hGm n).aemeasurable.div_const _).ennreal_ofReal
    have hFle : ∀ n, ∫⁻ p, F n p ∂P ≤ ENNReal.ofReal K := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal ((hGi n).div_const _)
        ((hGnn n).mono fun p hp => div_nonneg hp (hδ n).le), integral_div]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hδ n)).2 ?_)
      rw [hid _ (hθ n)]
      calc _ ≤ ∫ _, K * (1 - C (θ n) r) ∂ρ := by
            refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
            · filter_upwards [hρ] with t ht
              rcases le_total t r with h | h
              · simp [max_eq_right (sub_nonpos.2 h)]
              · exact mul_nonneg (le_max_right _ _)
                  (sub_nonneg.2 (hC.mono _ (hθ n) hrI ht h))
            · filter_upwards [hρ] with t ht
              rcases le_total t r with h | h
              · simp only [max_eq_right (sub_nonpos.2 h), zero_mul]
                exact mul_nonneg hK.le (hδ n).le
              · refine mul_le_mul (max_le ?_ hK.le) ?_
                  (sub_nonneg.2 (hC.mono _ (hθ n) hrI ht h)) hK.le
                · linarith [ht.2, hr.1]
                · linarith [hC.le_one (hθ n) ht]
        _ = _ := by simp
    have hfat : ∫⁻ p, liminf (fun n => F n p) atTop ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_liminf_le' hFm).trans ?_ : _ ≤ ENNReal.ofReal K)
      exact liminf_le_of_frequently_le' (Frequently.of_forall hFle)
    have hlt := ae_lt_top' (AEMeasurable.liminf hFm) hfat
    filter_upwards [hP, hlt] with p hp hlim hne
    by_contra hmin
    have htop : Tendsto (fun n => F n p) atTop (𝓝 ⊤) := by
      refine ENNReal.tendsto_ofReal_atTop.comp ?_
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, not_le] at hmin
        refine ((hC.tendsto_atTop hp.1.1 h hp.2.2 hmin hrK).comp hθlim).congr fun n => ?_
        simp only [Function.comp, hG]
        ring
      · rw [min_eq_right h.le, not_le] at hmin
        exact (hC.tendsto_atTop hp.2.1 h hp.1.2 hmin hrK).comp hθlim
    rw [htop.liminf_eq] at hlim
    exact lt_irrefl _ hlim
  · -- the case `r = K`: the right side is zero
    have hzero : ∀ n, ∀ᵐ p ∂P, G n p = 0 := by
      intro n
      refine (integral_eq_zero_iff_of_nonneg_ae (hGnn n) (hGi n)).1 ?_
      refine (hid _ (hθ n)).trans (integral_eq_zero_of_ae ?_)
      filter_upwards [hρ] with t ht
      simp [max_eq_right (sub_nonpos.2 (ht.2.trans hrK.ge))]
    filter_upwards [hP, ae_all_iff.2 hzero] with p hp hp0 hne
    exfalso
    have hcon : ∀ z w : ℝ, 0 ≤ z → z < w → w ≤ K → (∀ n, C (θ n) w - C (θ n) z = 0) → False := by
      intro z w hz hzw hw h0
      have h1 := (hC.ratio z w hz hzw hw).comp hθlim
      have h2 : ∀ n, ((fun ϑ => (1 - C ϑ w) / (1 - C ϑ z)) ∘ θ) n = 1 := fun n => by
        have h3 := hC.lt_one _ (hθ n) z ⟨hz, hzw.trans_le hw⟩
        simp only [Function.comp]
        rw [sub_eq_zero.1 (h0 n)]
        exact div_self (sub_pos.2 h3).ne'
      have h4 := tendsto_nhds_unique (h1.congr h2) tendsto_const_nhds
      exact zero_ne_one h4
    rcases lt_or_gt_of_ne hne with h | h
    · refine hcon p.1 p.2 hp.1.1 h hp.2.2 fun n => ?_
      have := (mul_eq_zero.1 (hp0 n)).resolve_left (sub_ne_zero.2 hne)
      linarith
    · exact hcon p.2 p.1 hp.2.1 h hp.1.2 fun n =>
        (mul_eq_zero.1 (hp0 n)).resolve_left (sub_ne_zero.2 hne)

end KacSpinGlass.General
