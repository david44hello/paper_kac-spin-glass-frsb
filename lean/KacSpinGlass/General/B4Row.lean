-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.ScalarRatio

/-!
# Theorem C.1, Step 4: from the overlap identities (6.17) and the sign rule to ultrametricity

Two old replicas, one fixed conditional law `P` of the new row `(T₁₃, T₂₃)`. `identity_627` is
(6.27), derived from (6.17) for the four pairs of labels. `tailInt_eq` is
`K - r - A(r) = ∫ (t - r)⁺ ρ(dt)`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set

/-- `A(r) = K - r - ∫ (t - r)⁺ ρ(dt)` for `0 ≤ r ≤ K`. -/
theorem tailInt_eq {K r : ℝ} (hr : r ∈ Icc 0 K) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) : tailInt ρ K r = K - r - ∫ t, max (t - r) 0 ∂ρ := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd
      measurable_fst
  have hi : Integrable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) p)
      ((volume.restrict (Ioc r K)).prod ρ) := (integrable_const 1).indicator hset
  have h1 : ∀ s, distFun ρ s
      = ∫ t, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (s, t) ∂ρ := by
    intro s
    have h2 : (fun t => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (s, t))
        = (Iic s).indicator fun _ => 1 := by
      funext t; simp [indicator_apply]
    rw [h2, integral_indicator_const _ measurableSet_Iic]
    simp [distFun]
  rw [tailInt, intervalIntegral.integral_of_le hr.2]
  simp_rw [h1]
  rw [integral_integral_swap (f := fun s t =>
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (s, t)) hi]
  have h3 : ∀ᵐ t ∂ρ, ∫ s in Ioc r K, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (s, t)
      = K - r - max (t - r) 0 := by
    filter_upwards [hρ] with t ht
    have h2 : (fun s => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (s, t))
        = (Ici t).indicator fun _ => 1 := by
      funext s; simp [indicator_apply]
    rw [h2, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Ici]
    rcases le_total t r with h | h
    · have h4 : Ici t ∩ Ioc r K = Ioc r K :=
        inter_eq_right.2 fun s hs => h.trans hs.1.le
      rw [h4, Real.volume_real_Ioc_of_le hr.2, max_eq_right (sub_nonpos.2 h), sub_zero]
    · have h4 : volume.real (Ici t ∩ Ioc r K) = volume.real (Icc t K) := by
        refine measureReal_congr ?_
        have h5 : ∀ᵐ s : ℝ, s ≠ r := by simp [ae_iff]
        filter_upwards [h5] with s hs
        refine propext ⟨fun h6 => ⟨h6.1, h6.2.2⟩, fun h6 => ⟨h6.1, ?_, h6.2⟩⟩
        exact lt_of_le_of_ne (h.trans h6.1) (Ne.symm hs)
      rw [h4, Real.volume_real_Icc_of_le ht.2, max_eq_left (sub_nonneg.2 h)]
      ring
  have hmax : Integrable (fun t => max (t - r) 0) ρ :=
    integrable_of_continuousOn_Icc hρ (by fun_prop)
  rw [integral_congr_ae h3, integral_sub (integrable_const _) hmax]
  simp

/-- (6.27) from the two diagonal and the two cross identities of Step 2 and Step 3. -/
theorem identity_627 {K r : ℝ} (hr : r ∈ Icc 0 K) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p.1 ∈ Icc 0 K ∧ p.2 ∈ Icc 0 K) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 K))
    (h11 : 2 * ∫ p, p.1 * c p.1 ∂P = ∫ t, t * c t ∂ρ + r * c r)
    (h22 : 2 * ∫ p, p.2 * c p.2 ∂P = ∫ t, t * c t ∂ρ + r * c r)
    (h12 : 2 * ∫ p, p.2 * c p.1 ∂P = (K - tailInt ρ K r) * c r + ∫ t, min r t * c t ∂ρ)
    (h21 : 2 * ∫ p, p.1 * c p.2 ∂P = (K - tailInt ρ K r) * c r + ∫ t, min r t * c t ∂ρ) :
    ∫ p, (p.1 - p.2) * (c p.1 - c p.2) ∂P = ∫ t, max (t - r) 0 * (c t - c r) ∂ρ := by
  have hK : 0 ≤ K := hr.1.trans hr.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hcc : Continuous fun x : ℝ => c (projIcc 0 K hK x) :=
    hc.comp_continuous (by fun_prop) fun x => (projIcc 0 K hK x).2
  have hint : ∀ {π σ : ℝ × ℝ → ℝ}, Continuous π → Continuous σ →
      (∀ᵐ p ∂P, π p ∈ Icc 0 K) → (∀ᵐ p ∂P, σ p ∈ Icc 0 K) →
      Integrable (fun p => π p * c (σ p)) P := by
    intro π σ hπ hσ hπI hσI
    refine Integrable.of_bound (C := K * M) ?_ ?_
    · refine ((hπ.mul (hcc.comp hσ)).aestronglyMeasurable (μ := P)).congr ?_
      filter_upwards [hσI] with p hp
      simp [projIcc_of_mem hK hp]
    · filter_upwards [hπI, hσI] with p hp1 hp2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp1.1]
      exact mul_le_mul hp1.2 (hM _ hp2) (norm_nonneg _) hK
  have hP1 := hP.mono fun p hp => hp.1
  have hP2 := hP.mono fun p hp => hp.2
  have i11 := hint continuous_fst continuous_fst hP1 hP1
  have i22 := hint continuous_snd continuous_snd hP2 hP2
  have i12 := hint continuous_snd continuous_fst hP2 hP1
  have i21 := hint continuous_fst continuous_snd hP1 hP2
  have hL : ∫ p, (p.1 - p.2) * (c p.1 - c p.2) ∂P
      = ∫ p, p.1 * c p.1 ∂P + ∫ p, p.2 * c p.2 ∂P
        - (∫ p, p.2 * c p.1 ∂P + ∫ p, p.1 * c p.2 ∂P) := by
    have e1 := integral_add i11 i22
    have e2 := integral_add i12 i21
    have e3 := integral_sub (i11.add i22) (i12.add i21)
    simp only [Pi.add_apply] at e3
    rw [← e1, ← e2, ← e3]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    ring
  have j1 : Integrable (fun t => t * c t) ρ := integrable_of_continuousOn_Icc hρ (by fun_prop)
  have j2 : Integrable (fun t => min r t * c t) ρ := integrable_of_continuousOn_Icc hρ (by fun_prop)
  have j3 : Integrable (fun t => max (t - r) 0) ρ := integrable_of_continuousOn_Icc hρ (by fun_prop)
  have hR : ∫ t, max (t - r) 0 * (c t - c r) ∂ρ
      = ∫ t, t * c t ∂ρ - ∫ t, min r t * c t ∂ρ - (∫ t, max (t - r) 0 ∂ρ) * c r := by
    have e1 := integral_sub j1 j2
    have e2 := integral_sub (j1.sub j2) (j3.mul_const (c r))
    simp only [Pi.sub_apply] at e2
    rw [← e1, ← integral_mul_const, ← e2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rcases le_total t r with h | h
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_right h]; ring
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_left h]; ring
  have hA := tailInt_eq hr hρ
  rw [hL, hR]
  rw [hA] at h12 h21
  linarith

/-- **Theorem C.1, Step 4, for two old replicas and one fixed conditional law.** Input: the overlap
identities (6.17) for all `θ > 0`, the sign rule of Step 3, and Lemma 6.3 (`ScalarFamily`).
Output: with `r = |T₁₂| > 0`, almost surely `|T₁₃| ≠ |T₂₃|` implies `min(|T₁₃|, |T₂₃|) ≥ r`. -/
theorem step4_row {K : ℝ} (hK : 0 < K) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {C : ℝ → ℝ → ℝ} (hC : ScalarFamily K C)
    {T : Fin 2 → Fin 2 → ℝ} (hsymm : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = K)
    (hle : |T 0 1| ≤ K) (hT : T 0 1 ≠ 0) {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P]
    (hnew : ∀ᵐ ω ∂P, ∀ i, |ω i| ≤ K)
    (hsign : ∀ᵐ ω ∂P, SignType.sign (ω 1) = SignType.sign (T 0 1) * SignType.sign (ω 0))
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ T P (C θ)) :
    ∀ᵐ ω ∂P, |ω 0| ≠ |ω 1| → |T 0 1| ≤ min |ω 0| |ω 1| := by
  set r := |T 0 1| with hr
  have hr0 : 0 < r := abs_pos.2 hT
  set s : ℝ := (SignType.sign (T 0 1) : ℝ) with hs
  have hss : s * s = 1 := by rcases lt_or_gt_of_ne hT with h | h <;> simp [hs, h]
  have hsr : s * T 0 1 = r := sign_mul_self _
  have hsT : ∀ c : ℝ → ℝ, s * oddExt c (T 0 1) = c r := fun c => by
    rw [oddExt, ← mul_assoc, hss, one_mul]
  have hoK : ∀ c : ℝ → ℝ, oddExt c K = c K := fun c => by
    simp [oddExt, sign_pos hK, abs_of_pos hK]
  have hAK : tailInt ρ K K = 0 := intervalIntegral.integral_same
  have h10 : T 1 0 = T 0 1 := hsymm 1 0
  have hm : Measurable fun ω : Fin 2 → ℝ => (|ω 0|, |ω 1|) := by fun_prop
  have hprob : IsProbabilityMeasure (P.map fun ω : Fin 2 → ℝ => (|ω 0|, |ω 1|)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hP : ∀ᵐ p ∂P.map (fun ω : Fin 2 → ℝ => (|ω 0|, |ω 1|)),
      p.1 ∈ Icc 0 K ∧ p.2 ∈ Icc 0 K := by
    refine (ae_map_iff hm.aemeasurable ((measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd))).2 ?_
    filter_upwards [hnew] with ω hω
    exact ⟨⟨abs_nonneg _, hω 0⟩, ⟨abs_nonneg _, hω 1⟩⟩
  have hmap : ∀ {π σ : ℝ × ℝ → ℝ}, Continuous π → Continuous σ →
      (∀ p : ℝ × ℝ, (p.1 ∈ Icc 0 K ∧ p.2 ∈ Icc 0 K) → σ p ∈ Icc 0 K) → ∀ θ : ℝ, 0 < θ →
      ∫ p, π p * C θ (σ p) ∂P.map (fun ω : Fin 2 → ℝ => (|ω 0|, |ω 1|))
        = ∫ ω, π (|ω 0|, |ω 1|) * C θ (σ (|ω 0|, |ω 1|)) ∂P := by
    intro π σ hπ hσ hσI θ hθ
    refine integral_map hm.aemeasurable ?_
    have hcc : Continuous fun x : ℝ => C θ (projIcc 0 K hK.le x) :=
      (hC.cont θ hθ).comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
    refine (hπ.mul (hcc.comp hσ)).aestronglyMeasurable.congr ?_
    filter_upwards [hP] with p hp
    simp [projIcc_of_mem hK.le (hσI p hp)]
  have hdiagId : ∀ θ : ℝ, 0 < θ → ∀ i : Fin 2, 2 * ∫ ω, |ω i| * C θ |ω i| ∂P
      = ∫ t, t * C θ t ∂ρ + r * C θ r := by
    intro θ hθ i
    have h := hid θ hθ i i
    have hmin : ∫ t, min K t * C θ t ∂ρ = ∫ t, t * C θ t ∂ρ :=
      integral_congr_ae (hρ.mono fun t ht => by simp only [min_eq_right ht.2])
    simp only [self_mul_oddExt] at h
    rw [hdiag i, abs_of_pos hK, sign_pos hK, scalarK, hAK, hmin, Fin.sum_univ_two] at h
    fin_cases i
    · simp only [Fin.zero_eta, hdiag, abs_of_pos hK, SignType.coe_one, Nat.cast_ofNat] at h ⊢
      rw [h]; ring
    · simp only [Fin.mk_one, hdiag, h10, abs_of_pos hK, SignType.coe_one, Nat.cast_ofNat] at h ⊢
      rw [h]; ring
  have hrhs : ∀ θ : ℝ, 0 < θ → ∀ I : ℝ, 2 * I = T 0 1 * oddExt (C θ) K + K * oddExt (C θ) (T 0 1)
      - s * scalarK K (tailInt ρ K) ρ (C θ) r →
      2 * (s * I) = (K - tailInt ρ K r) * C θ r + ∫ t, min r t * C θ t ∂ρ := by
    intro θ _ I hI
    calc 2 * (s * I) = s * (2 * I) := by ring
      _ = (s * T 0 1) * oddExt (C θ) K + K * (s * oddExt (C θ) (T 0 1))
          - (s * s) * scalarK K (tailInt ρ K) ρ (C θ) r := by rw [hI]; ring
      _ = _ := by rw [hsr, hoK, hsT, hss, scalarK]; ring
  have hc10 : ∀ θ : ℝ, 0 < θ → 2 * ∫ ω, |ω 1| * C θ |ω 0| ∂P
      = (K - tailInt ρ K r) * C θ r + ∫ t, min r t * C θ t ∂ρ := by
    intro θ hθ
    have h := hid θ hθ 1 0
    rw [Fin.sum_univ_two, h10, hdiag 0, hdiag 1, Nat.cast_ofNat] at h
    rw [← hrhs θ hθ _ h, ← integral_const_mul s]
    congr 1
    refine integral_congr_ae (hsign.mono fun ω hω => ?_)
    exact (sign_mul_mul_oddExt hω (C θ)).symm
  have hc01 : ∀ θ : ℝ, 0 < θ → 2 * ∫ ω, |ω 0| * C θ |ω 1| ∂P
      = (K - tailInt ρ K r) * C θ r + ∫ t, min r t * C θ t ∂ρ := by
    intro θ hθ
    have h := hid θ hθ 0 1
    rw [Fin.sum_univ_two, h10, hdiag 0, hdiag 1, Nat.cast_ofNat] at h
    rw [← hrhs θ hθ _ (h.trans (by ring)), ← integral_const_mul s]
    congr 1
    refine integral_congr_ae (hsign.mono fun ω hω => ?_)
    have hω' : SignType.sign (ω 0) = SignType.sign (T 0 1) * SignType.sign (ω 1) := by
      rw [hω, ← mul_assoc]
      rcases lt_or_gt_of_ne hT with h | h <;> simp [h]
    exact (sign_mul_mul_oddExt hω' (C θ)).symm
  have hfin := le_min_of_identity hC ⟨hr0, hle⟩ hρ hP fun θ hθ =>
    identity_627 ⟨hr0.le, hle⟩ hρ hP (hC.cont θ hθ)
      (by rw [hmap continuous_fst continuous_fst (fun p hp => hp.1) θ hθ]; exact hdiagId θ hθ 0)
      (by rw [hmap continuous_snd continuous_snd (fun p hp => hp.2) θ hθ]; exact hdiagId θ hθ 1)
      (by rw [hmap continuous_snd continuous_fst (fun p hp => hp.1) θ hθ]; exact hc10 θ hθ)
      (by rw [hmap continuous_fst continuous_snd (fun p hp => hp.2) θ hθ]; exact hc01 θ hθ)
  exact ae_of_ae_map hm.aemeasurable hfin

end KacSpinGlass.General
