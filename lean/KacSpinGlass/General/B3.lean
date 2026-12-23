-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B4Row

/-!
# Theorem C.1, Step 3: the sign rule, for one fixed conditional law and `n` old replicas

`T` is the matrix of the old overlaps and `P` the conditional law of the new row
`ω = (T_{1,n+1}, …, T_{n,n+1})`. From (6.17) for all `θ > 0`, Lemma 6.3 (`ScalarFamily`) and the
sign rule for the old overlaps: almost surely `sgn ω_j = sgn T_ij · sgn ω_i` whenever `T_ij ≠ 0`.
This is the field `sign_new` of `RowGeometry` and the hypothesis `hsign` of `step4_row`.

Proof: let `θ → ∞` in `sgn(T_ij) · (6.17)` for `(i, j)` and in (6.17) for `(i, i)`. Both right sides
have the limit `∑_l |T_il| - K + ∫ t ρ(dt)`, because `A(r) + r - ∫ min(r, t) ρ(dt) = K - ∫ t ρ(dt)`
for every `r`. So `E[|ω_i| - sgn(T_ij) ω_i sgn(ω_j)] = 0`, and the integrand is nonnegative.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set

variable {K : ℝ} {C : ℝ → ℝ → ℝ}

/-- `H_θ(x) → sgn x` for `|x| ≤ K`. -/
theorem ScalarFamily.tendsto_oddExt (hC : ScalarFamily K C) {x : ℝ} (hx : |x| ≤ K) :
    Tendsto (fun θ => oddExt (C θ) x) atTop (𝓝 (SignType.sign x : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [oddExt]
  · simpa [oddExt] using (hC.tendsto_one ⟨abs_pos.2 h0, hx⟩).const_mul (SignType.sign x : ℝ)

theorem abs_coe_sign_le (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_neg h]
  · simp
  · simp [sign_pos h]

theorem ScalarFamily.abs_oddExt_le (hC : ScalarFamily K C) {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : |x| ≤ K) : |oddExt (C θ) x| ≤ 1 := by
  have hI : |x| ∈ Icc 0 K := ⟨abs_nonneg _, hx⟩
  rw [oddExt, abs_mul, abs_of_nonneg (hC.nonneg θ hθ _ hI)]
  exact (mul_le_of_le_one_left (hC.nonneg θ hθ _ hI) (abs_coe_sign_le x)).trans (hC.le_one hθ hI)

theorem measurable_coe_sign : Measurable fun x : ℝ => (SignType.sign x : ℝ) := by
  have h : (fun x : ℝ => (SignType.sign x : ℝ))
      = fun x => (Ioi (0 : ℝ)).indicator (fun _ => 1) x - (Iio (0 : ℝ)).indicator (fun _ => 1) x :=
          by
    funext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [sign_neg h, h, h.le]
    · simp
    · simp [sign_pos h, h, h.le]
  rw [h]
  exact (measurable_const.indicator measurableSet_Ioi).sub
    (measurable_const.indicator measurableSet_Iio)

section Row

variable {n : ℕ} {ρ : Measure ℝ} {T : Fin n → Fin n → ℝ} {P : Measure (Fin n → ℝ)}

/-- (6.17) for `C` implies (6.17) for `C / Z`: the passage to the normalised family. -/
theorem OverlapIdentity.div {A c : ℝ → ℝ} (hid : OverlapIdentity K A ρ T P c) (Z : ℝ) :
    OverlapIdentity K A ρ T P fun t => c t / Z := by
  intro i j
  have h1 : ∀ x, oddExt (fun t => c t / Z) x = oddExt c x / Z := fun x => by
    simp only [oddExt]; ring
  have h2 : ∀ r, scalarK K A ρ (fun t => c t / Z) r = scalarK K A ρ c r / Z := fun r => by
    simp only [scalarK, ← mul_div_assoc, integral_div]; ring
  simp only [h1, h2, ← mul_div_assoc, integral_div, ← Finset.sum_div]
  rw [hid i j]
  ring

/-- The limit `θ → ∞` of the left side of (6.17). -/
theorem tendsto_left (hK : 0 < K) (hC : ScalarFamily K C) [IsProbabilityMeasure P]
    (hnew : ∀ᵐ ω ∂P, ∀ i, |ω i| ≤ K) (i j : Fin n) :
    Tendsto (fun θ => ∫ ω, ω i * oddExt (C θ) (ω j) ∂P) atTop
      (𝓝 (∫ ω, ω i * (SignType.sign (ω j) : ℝ) ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [eventually_gt_atTop 0] with θ hθ
    have hcc : Continuous fun x : ℝ => C θ (projIcc 0 K hK.le x) :=
      (hC.cont θ hθ).comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
    have hm : Measurable fun ω : Fin n → ℝ =>
        ω i * ((SignType.sign (ω j) : ℝ) * C θ (projIcc 0 K hK.le |ω j|)) :=
      (measurable_pi_apply i).mul ((measurable_coe_sign.comp (measurable_pi_apply j)).mul
        (hcc.measurable.comp (continuous_abs.measurable.comp (measurable_pi_apply j))))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hnew] with ω hω
    rw [oddExt, projIcc_of_mem hK.le ⟨abs_nonneg _, hω j⟩]
  · filter_upwards [eventually_gt_atTop 0] with θ hθ
    filter_upwards [hnew] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hC.abs_oddExt_le hθ (hω j))).trans (hω i)
  · filter_upwards [hnew] with ω hω
    exact (hC.tendsto_oddExt (hω j)).const_mul _

/-- The limit of `𝒦 C_θ` does not depend on `r > 0`: it is `K - ∫ t ρ(dt)`, that is `A(0)`. -/
theorem tendsto_scalarK (hC : ScalarFamily K C) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {r : ℝ} (hr : r ∈ Ioc 0 K) :
    Tendsto (fun θ => scalarK K (tailInt ρ K) ρ (C θ) r) atTop (𝓝 (K - ∫ t, t ∂ρ)) := by
  have hK : 0 < K := hr.1.trans_le hr.2
  have hrI : r ∈ Icc 0 K := ⟨hr.1.le, hr.2⟩
  have h1 : Tendsto (fun θ => ∫ t, min r t * C θ t ∂ρ) atTop (𝓝 (∫ t, min r t ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      have := hC.cont θ hθ
      exact (integrable_of_continuousOn_Icc hρ
        (f := fun t => min r t * C θ t) (by fun_prop)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      filter_upwards [hρ] with t ht
      have h2 := hC.nonneg θ hθ t ht
      have h3 : 0 ≤ min r t := le_min hr.1.le ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 h2)]
      exact (mul_le_of_le_one_right h3 (hC.le_one hθ ht)).trans ((min_le_left _ _).trans hr.2)
    · filter_upwards [hρ] with t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0, min_eq_right hr.1.le]
      · simpa using (hC.tendsto_one ⟨h0, ht.2⟩).const_mul (min r t)
  have h2 : Tendsto (fun θ => scalarK K (tailInt ρ K) ρ (C θ) r) atTop
      (𝓝 (tailInt ρ K r * 1 + r * 1 - ∫ t, min r t ∂ρ)) :=
    (((hC.tendsto_one hr).const_mul _).add ((hC.tendsto_one ⟨hK, le_rfl⟩).const_mul _)).sub h1
  have i1 : Integrable (fun t => max (t - r) 0) ρ :=
    integrable_of_continuousOn_Icc hρ (by fun_prop)
  have i2 : Integrable (fun t => min r t) ρ := integrable_of_continuousOn_Icc hρ (by fun_prop)
  have h3 : ∫ t, t ∂ρ = ∫ t, max (t - r) 0 ∂ρ + ∫ t, min r t ∂ρ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rcases le_total t r with h | h
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_right h, zero_add]
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_left h, sub_add_cancel]
  convert h2 using 2
  rw [h3, tailInt_eq hrI hρ]
  ring

/-- **Theorem C.1, Step 3,** for one fixed conditional law: the sign rule for the new row. -/
theorem step3_row (hK : 0 < K) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hC : ScalarFamily K C) (hsymm : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = K)
    (hle : ∀ i j, |T i j| ≤ K)
    (hold : ∀ i j l, T i j ≠ 0 →
      SignType.sign (T j l) = SignType.sign (T i j) * SignType.sign (T i l))
    [IsProbabilityMeasure P] (hnew : ∀ᵐ ω ∂P, ∀ i, |ω i| ≤ K)
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ T P (C θ)) :
    ∀ᵐ ω ∂P, ∀ i j, T i j ≠ 0 →
      SignType.sign (ω j) = SignType.sign (T i j) * SignType.sign (ω i) := by
  -- the limit of the identity for `(i, j)`, multiplied by the sign of `T i j`
  have hlim : ∀ i j, T i j ≠ 0 → n * ((SignType.sign (T i j) : ℝ)
      * ∫ ω, ω i * (SignType.sign (ω j) : ℝ) ∂P) = ∑ l, |T i l| - (K - ∫ t, t ∂ρ) := by
    intro i j hT
    set s : ℝ := (SignType.sign (T i j) : ℝ) with hs
    have hss : s * s = 1 := by rcases lt_or_gt_of_ne hT with h | h <;> simp [hs, h]
    have h1 : Tendsto (fun θ => n * (s * ∫ ω, ω i * oddExt (C θ) (ω j) ∂P)) atTop
        (𝓝 (n * (s * ∫ ω, ω i * (SignType.sign (ω j) : ℝ) ∂P))) :=
      ((tendsto_left hK hC hnew i j).const_mul s).const_mul _
    have h2 : Tendsto (fun θ => s * ∑ l, T i l * oddExt (C θ) (T j l)
        - scalarK K (tailInt ρ K) ρ (C θ) |T i j|) atTop
        (𝓝 (s * ∑ l, T i l * (SignType.sign (T j l) : ℝ) - (K - ∫ t, t ∂ρ))) :=
      ((tendsto_finsetSum _ fun l _ => (hC.tendsto_oddExt (hle j l)).const_mul _).const_mul s).sub
        (tendsto_scalarK hC hρ ⟨abs_pos.2 hT, hle i j⟩)
    have h3 : s * ∑ l, T i l * (SignType.sign (T j l) : ℝ) = ∑ l, |T i l| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hold i j l hT, SignType.coe_mul, ← hs]
      calc s * (T i l * (s * (SignType.sign (T i l) : ℝ)))
          = (s * s) * (T i l * (SignType.sign (T i l) : ℝ)) := by ring
        _ = |T i l| := by rw [hss, one_mul, self_mul_sign]
    rw [h3] at h2
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [eventually_gt_atTop 0] with θ hθ
    have h4 := hid θ hθ i j
    rw [← hs] at h4
    calc n * (s * ∫ ω, ω i * oddExt (C θ) (ω j) ∂P)
        = s * (n * ∫ ω, ω i * oddExt (C θ) (ω j) ∂P) := by ring
      _ = s * ∑ l, T i l * oddExt (C θ) (T j l)
          - (s * s) * scalarK K (tailInt ρ K) ρ (C θ) |T i j| := by rw [h4]; ring
      _ = _ := by rw [hss, one_mul]
  -- the nonnegative integrand has integral `0`
  have hpair : ∀ i j, T i j ≠ 0 → ∀ᵐ ω ∂P,
      |ω i| = (SignType.sign (T i j) : ℝ) * (ω i * (SignType.sign (ω j) : ℝ)) := by
    intro i j hT
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    have hii : T i i ≠ 0 := by rw [hdiag i]; exact hK.ne'
    have h1 := (hlim i j hT).trans (hlim i i hii).symm
    rw [hdiag i, sign_pos hK, SignType.coe_one, one_mul] at h1
    simp only [self_mul_sign] at h1
    have h2 := mul_left_cancel₀ hn h1
    have hint : ∀ k : Fin n, Integrable (fun ω : Fin n → ℝ => ω i * (SignType.sign (ω k) : ℝ)) P :=
        by
      intro k
      refine Integrable.of_bound (C := K) ((measurable_pi_apply i).mul
        (measurable_coe_sign.comp (measurable_pi_apply k))).aestronglyMeasurable ?_
      filter_upwards [hnew] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coe_sign_le _)).trans (hω i)
    have i1 : Integrable (fun ω : Fin n → ℝ => |ω i|) P := by
      simpa only [self_mul_sign] using hint i
    have i2 := (hint j).const_mul (SignType.sign (T i j) : ℝ)
    have h3 : ∫ ω, (|ω i| - (SignType.sign (T i j) : ℝ) * (ω i * (SignType.sign (ω j) : ℝ))) ∂P =
        0 := by
      rw [integral_sub i1 i2, integral_const_mul, h2, sub_self]
    have hnn : ∀ ω : Fin n → ℝ,
        0 ≤ |ω i| - (SignType.sign (T i j) : ℝ) * (ω i * (SignType.sign (ω j) : ℝ)) := fun ω => by
      refine sub_nonneg.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (abs_coe_sign_le _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (abs_coe_sign_le _))
    have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => hnn ω) (i1.sub i2)).1 h3
    filter_upwards [h4] with ω hω
    exact sub_eq_zero.1 hω
  have hall : ∀ᵐ ω ∂P, ∀ i j, T i j ≠ 0 →
      |ω i| = (SignType.sign (T i j) : ℝ) * (ω i * (SignType.sign (ω j) : ℝ)) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hT : T i j = 0
      · exact Eventually.of_forall fun _ h => absurd hT h
      · filter_upwards [hpair i j hT] with ω hω _ using hω
  filter_upwards [hall] with ω hω i j hT
  have h1 := hω i j hT
  have h2 := hω j i (by rwa [hsymm j i])
  rw [hsymm j i] at h2
  rcases lt_or_gt_of_ne hT with hs | hs <;> rcases lt_trichotomy (ω i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (ω j) 0 with hj | hj | hj <;>
    simp [hs, hi, hj, abs_of_neg, abs_of_pos] at h1 h2 ⊢ <;> linarith

end Row

end KacSpinGlass.General
