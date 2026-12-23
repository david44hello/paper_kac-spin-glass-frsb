-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.TheoremA
public import KacSpinGlass.General.B7

/-!
# Lemma 6.3 of the overlap paper: the ratio limit, from the expansion of Step 5

With `C_θ(t) = scalarC`, `f = sinh(θ ·)`: `C_θ(K) > 0` for large `θ`, and
`(C_θ(K) - C_θ(s)) / (C_θ(K) - C_θ(t)) → 0` for `0 ≤ t < s ≤ K`. This is the field `ratio` of
`ScalarFamily`. That `C_θ` is monotone in `t` and that `C_θ(t) < C_θ(K)` for every `θ > 0` is proved
in `General/Lemma63.lean`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

theorem tendsto_exp_neg_mul {η : ℝ} (hη : 0 < η) (c : ℝ) :
    Tendsto (fun θ : ℝ => c * Real.exp (-2 * θ * η)) atTop (𝓝 0) := by
  have h : Tendsto (fun θ : ℝ => -2 * θ * η) atTop atBot := by
    have h1 : (fun θ : ℝ => -2 * θ * η) = fun θ => (-2 * η) * θ := by funext θ; ring
    rw [h1]
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  simpa using (Real.tendsto_exp_atBot.comp h).const_mul c

/-- A quotient with small numerator and denominator bounded below tends to `0`. -/
theorem tendsto_div_zero_of_bounds {f g E : ℝ → ℝ} {c₁ c₂ d : ℝ} (hd : 0 < d)
    (hE : Tendsto E atTop (𝓝 0)) (hf : ∀ᶠ θ in atTop, |f θ| ≤ c₁ * E θ)
    (hg : ∀ᶠ θ in atTop, d - c₂ * E θ ≤ g θ) :
    Tendsto (fun θ => f θ / g θ) atTop (𝓝 0) ∧ ∀ᶠ θ in atTop, 0 < g θ := by
  have h1 : Tendsto (fun θ => c₂ * E θ) atTop (𝓝 0) := by simpa using hE.const_mul c₂
  have h2 : ∀ᶠ θ in atTop, d / 2 ≤ g θ := by
    filter_upwards [hg, h1.eventually_lt_const (half_pos hd)] with θ h3 h4
    linarith
  refine ⟨?_, h2.mono fun θ h => (half_pos hd).trans_le h⟩
  have h3 : Tendsto (fun θ => c₁ * E θ / (d / 2)) atTop (𝓝 0) := by
    simpa using (hE.const_mul c₁).div_const (d / 2)
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [hf, h2] with θ h4 h5
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ((half_pos hd).trans_le h5)]
  exact div_le_div₀ ((abs_nonneg _).trans h4) h4 (half_pos hd) h5

/-- What (5) says about `J = m - F/a`, relative to `Q exp(-2θb)`. -/
theorem ExpansionBound.scaled {F : ℝ → ℝ → ℝ} {b K : ℝ} (hb : 0 < b) (h : ExpansionBound F b K) :
    ∃ (g : ℝ → ℝ) (M c ε : ℝ), 0 < ε ∧ 0 < c ∧ 0 ≤ M ∧ (∀ t ∈ Icc b K, 0 < g t) ∧
      ∀ θ : ℝ, 0 < θ → ∃ q : ℝ, 0 < q ∧ ∃ j : ℝ → ℝ, ∃ m : ℝ, c ≤ m * Real.exp (-2 * θ * b) ∧
        ∀ t ∈ Icc b K, F θ t = q * (m - j t) ∧
          |j t - Real.exp (-2 * θ * (t - b)) * g t| ≤ M * Real.exp (-2 * θ * ε) := by
  obtain ⟨g, M, c, -, hgpos, hc, hθ⟩ := h (b / 2) ⟨half_pos hb, half_lt_self hb⟩
  refine ⟨g, |M|, c, b / 2, half_pos hb, hc, abs_nonneg _, hgpos, fun θ h0 => ?_⟩
  obtain ⟨a, m, Q, J, ha, hQ, hm, -, hJ⟩ := hθ θ h0
  set E := Real.exp (-2 * θ * b) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hQE : 0 < Q * E := mul_pos hQ hE0
  refine ⟨a * (Q * E), by positivity, fun t => J t / (Q * E), m / (Q * E), ?_, fun t ht => ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hQE]
    calc c * (Q * E) = c * Q * E := by ring
      _ ≤ m * E := mul_le_mul_of_nonneg_right hm hE0.le
  · obtain ⟨h1, h2⟩ := hJ t ht
    constructor
    · rw [h1]; field_simp
    · have h3 : Real.exp (-2 * θ * t) = E * Real.exp (-2 * θ * (t - b)) := by
        rw [hE, ← Real.exp_add]; ring_nf
      have h4 : Real.exp (-2 * θ * (b + b / 2)) = E * Real.exp (-2 * θ * (b / 2)) := by
        rw [hE, ← Real.exp_add]; ring_nf
      have h5 : J t / (Q * E) - Real.exp (-2 * θ * (t - b)) * g t
          = (J t - Q * (Real.exp (-2 * θ * t) * g t)) / (Q * E) := by
        rw [h3]; field_simp
      rw [h5, abs_div, abs_of_pos hQE, div_le_iff₀ hQE]
      refine h2.trans ?_
      rw [h4]
      calc M * Q * (E * Real.exp (-2 * θ * (b / 2)))
          ≤ |M| * Q * (E * Real.exp (-2 * θ * (b / 2))) := by gcongr; exact le_abs_self M
        _ = _ := by ring

/-- The ratio limit at a time `b > 0`. -/
theorem ExpansionBound.ratio {F : ℝ → ℝ → ℝ} {b s K : ℝ} (hb : 0 < b) (h : ExpansionBound F b K)
    (hbs : b < s) (hsK : s ≤ K) :
    Tendsto (fun θ => (F θ K - F θ s) / (F θ K - F θ b)) atTop (𝓝 0) := by
  obtain ⟨g, M, c, ε, hε, -, hM, hgpos, hθ⟩ := h.scaled hb
  choose! q hq j m hm hj using hθ
  have hKI : K ∈ Icc b K := ⟨hbs.le.trans hsK, le_rfl⟩
  have hsI : s ∈ Icc b K := ⟨hbs.le, hsK⟩
  have hbI : b ∈ Icc b K := ⟨le_rfl, hKI.1⟩
  set η := min ε (s - b) with hη
  have hη0 : 0 < η := lt_min hε (sub_pos.2 hbs)
  have hsmall : ∀ t ∈ Icc s K, ∀ θ : ℝ, 0 < θ →
      |j θ t| ≤ (g t + M) * Real.exp (-2 * θ * η) := by
    intro t ht θ h0
    have htI : t ∈ Icc b K := ⟨hbs.le.trans ht.1, ht.2⟩
    have h1 := (hj θ h0 t htI).2
    have h2 : Real.exp (-2 * θ * (t - b)) ≤ Real.exp (-2 * θ * η) := by
      refine Real.exp_le_exp.2 ?_
      have : η ≤ t - b := (min_le_right _ _).trans (by linarith [ht.1])
      nlinarith
    have h3 : Real.exp (-2 * θ * ε) ≤ Real.exp (-2 * θ * η) := by
      refine Real.exp_le_exp.2 ?_
      have : η ≤ ε := min_le_left _ _
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2 (hgpos t htI).le
    have h5 := mul_le_mul_of_nonneg_left h3 hM
    have h6 : 0 ≤ Real.exp (-2 * θ * (t - b)) * g t :=
      mul_nonneg (Real.exp_pos _).le (hgpos t htI).le
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]
  have hlim := (tendsto_div_zero_of_bounds (f := fun θ => j θ s - j θ K)
    (g := fun θ => j θ b - j θ K) (E := fun θ => Real.exp (-2 * θ * η))
    (c₁ := (g s + M) + (g K + M)) (c₂ := M + (g K + M)) (hgpos b hbI)
    (by simpa using tendsto_exp_neg_mul hη0 1) ?_ ?_).1
  · refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with θ h0
    have h7 := (hq θ h0).ne'
    rw [(hj θ h0 K hKI).1, (hj θ h0 s hsI).1, (hj θ h0 b hbI).1, ← mul_sub, ← mul_sub,
      mul_div_mul_left _ _ h7]
    congr 1 <;> ring
  · filter_upwards [eventually_gt_atTop 0] with θ h0
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hsmall s ⟨le_rfl, hsK⟩ θ h0) (hsmall K ⟨hsK, le_rfl⟩ θ h0)
  · filter_upwards [eventually_gt_atTop 0] with θ h0
    have h1 := (abs_le.1 (hj θ h0 b hbI).2).1
    have h2 := (abs_le.1 (hsmall K ⟨hsK, le_rfl⟩ θ h0)).2
    have h3 : Real.exp (-2 * θ * ε) ≤ Real.exp (-2 * θ * η) := by
      refine Real.exp_le_exp.2 ?_
      have : η ≤ ε := min_le_left _ _
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hM
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at h1
    rw [add_mul]
    linarith

/-- The ratio limit at the time `0`, and `F θ K > 0` for large `θ`. -/
theorem ExpansionBound.ratio_zero {F : ℝ → ℝ → ℝ} {s K : ℝ} (hs : 0 < s) (h : ExpansionBound F s K)
    (hsK : s ≤ K) :
    Tendsto (fun θ => (F θ K - F θ s) / F θ K) atTop (𝓝 0) ∧ ∀ᶠ θ in atTop, 0 < F θ K := by
  obtain ⟨g, M, c, ε, hε, hc, hM, hgpos, hθ⟩ := h.scaled hs
  choose! q hq j m hm hj using hθ
  have hKI : K ∈ Icc s K := ⟨hsK, le_rfl⟩
  have hsI : s ∈ Icc s K := ⟨le_rfl, hsK⟩
  have hbd : ∀ t ∈ Icc s K, ∀ θ : ℝ, 0 < θ → |j θ t| ≤ g t + M := by
    intro t ht θ h0
    have h1 := (hj θ h0 t ht).2
    have h2 : Real.exp (-2 * θ * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h3 : Real.exp (-2 * θ * ε) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right h2 (hgpos t ht).le
    have h5 := mul_le_mul_of_nonneg_left h3 hM
    have h6 : 0 ≤ Real.exp (-2 * θ * (t - s)) * g t :=
      mul_nonneg (Real.exp_pos _).le (hgpos t ht).le
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  have hlim := tendsto_div_zero_of_bounds
    (f := fun θ => (j θ s - j θ K) * Real.exp (-2 * θ * s))
    (g := fun θ => (m θ - j θ K) * Real.exp (-2 * θ * s)) (E := fun θ => Real.exp (-2 * θ * s))
    (c₁ := (g s + M) + (g K + M)) (c₂ := g K + M) hc
    (by simpa using tendsto_exp_neg_mul hs 1) ?_ ?_
  · constructor
    · refine hlim.1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with θ h0
      rw [mul_div_mul_right _ _ (Real.exp_pos _).ne', (hj θ h0 K hKI).1, (hj θ h0 s hsI).1,
        ← mul_sub, mul_div_mul_left _ _ (hq θ h0).ne']
      congr 1; ring
    · filter_upwards [eventually_gt_atTop 0, hlim.2] with θ h0 h1
      rw [(hj θ h0 K hKI).1]
      exact mul_pos (hq θ h0) (pos_of_mul_pos_left h1 (Real.exp_pos _).le)
  · filter_upwards [eventually_gt_atTop 0] with θ h0
    rw [abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
    exact add_le_add (hbd s hsI θ h0) (hbd K hKI θ h0)
  · filter_upwards [eventually_gt_atTop 0] with θ h0
    have h1 := (abs_le.1 (hbd K hKI θ h0)).2
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * θ * s)).le
    rw [sub_mul]
    linarith [hm θ h0]

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : ℝ} {ρ : Measure ℝ}
  {φ u V φ₃ : ℝ → ℝ → ℝ}

/-- `C_f(0) = 0`, because `B_0 = 0` and `u(0, 0) = 0`. -/
theorem scalarC_zero (hB : IsBrownianReal B P) (hK : 0 ≤ K) (sol : ParisiSolution K ρ φ u V φ₃)
    (f : ℝ → ℝ) : scalarC K ρ φ u P B f 0 = 0 := by
  have h0 : u 0 0 = 0 := by
    have h := sol.tailPotential.odd ⟨0, le_rfl, hK⟩ 0
    simp only [neg_zero] at h
    linarith
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  simp [driftPath, hω, h0]

/-- **Lemma 6.3, the ratio limit**, for the real family and all `0 ≤ t < s ≤ K`. -/
theorem scalarC_ratio (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t < s) (hsK : s ≤ K) :
    Tendsto (fun θ => (scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K
        - scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) s)
      / (scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K
        - scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t)) atTop (𝓝 0) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp_rw [scalarC_zero hB hK.le sol, sub_zero]
    exact ((expansionBound_scalarC hB hK hsupp sol ⟨hts, hsK⟩).ratio_zero hts hsK).1
  · exact (expansionBound_scalarC hB hK hsupp sol ⟨ht0, hts.le.trans hsK⟩).ratio ht0 hts hsK

/-- `C_f(K) > 0` for `f = sinh(θ ·)` and large `θ`. -/
theorem scalarC_top_pos (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) :
    ∀ᶠ θ in atTop, 0 < scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K :=
  ((expansionBound_scalarC hB hK hsupp sol ⟨hK, le_rfl⟩).ratio_zero hK le_rfl).2

/-- `ScalarFamily` for the real normalised family, from two facts that `General/Lemma63.lean`
proves: monotonicity in `t`, and `C_θ(t) < C_θ(K)` for `t < K`, both for every `θ > 0`. -/
theorem scalarFamily_of_mono (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃)
    (hmono : ∀ θ : ℝ, 0 < θ →
      MonotoneOn (scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) (Icc 0 K))
    (hlt : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Ico 0 K, scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t
      < scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K) :
    ScalarFamily K fun θ t => scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t
      / scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K := by
  have hpos : ∀ θ : ℝ, 0 < θ → 0 < scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) K :=
    fun θ hθ => by
      have h := hlt θ hθ 0 ⟨le_rfl, hK⟩
      rwa [scalarC_zero hB hK.le sol] at h
  refine ⟨fun θ hθ => (continuousOn_scalarC_sinh hB hK.le hsupp sol θ).div_const _,
    fun θ hθ x hx y hy hxy => div_le_div_of_nonneg_right (hmono θ hθ hx hy hxy) (hpos θ hθ).le,
    fun θ hθ t ht => div_nonneg ?_ (hpos θ hθ).le, fun θ hθ => div_self (hpos θ hθ).ne',
    fun θ hθ t ht => (div_lt_one (hpos θ hθ)).2 (hlt θ hθ t ht), fun t s ht hts hsK => ?_⟩
  · have h := hmono θ hθ ⟨le_rfl, hK.le⟩ ht ht.1
    rwa [scalarC_zero hB hK.le sol] at h
  · refine (scalarC_ratio hB hK hsupp sol ht hts hsK).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with θ hθ
    have h1 := (hpos θ hθ).ne'
    rw [one_sub_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1]

end Main

end KacSpinGlass.General
