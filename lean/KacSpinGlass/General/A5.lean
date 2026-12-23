-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.A4
public import KacSpinGlass.General.TheoremAEnd

/-!
# Proposition C.2, Step 5: the errors

`expansion`: `E[D(W) v(t, W_t)] = Q_θ (exp(-2θt) g(t) + O(exp(-2θ(t+ε))))` uniformly in
`t ∈ [ε, K]`, and `E[D(W)] ≥ c Q_θ`. `laplaceBound_of_expansion` turns this into (6), which is the
input `LaplaceBound` of Step 6; the proof that `λ₀ = 0` is there.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

section Expansion

variable {K C : ℝ} {φ u : Icc (0 : ℝ) K → ℝ → ℝ} {ρ : Measure (Icc (0 : ℝ) K)}
  {μ : Measure (PathC K)} {ε : ℝ}

/-- The pointwise error of Step 5, before the expectation. -/
theorem pointwise_error [IsProbabilityMeasure ρ] (h : TailPotential K C φ u)
    {ζ : Icc (0 : ℝ) K → ℝ} (hζc : Continuous ζ)
    (hζ : ∀ s x, 0 ≤ φ s x - x - ζ s ∧ φ s x - x - ζ s ≤ C / 2 * Real.exp (-2 * x) ∧
      φ s x - x - ζ s ≤ C / 2 + 2 * max (-x) 0)
    {c₁ : Icc (0 : ℝ) K → ℝ} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hc₁ : ∀ s x, |1 - u s x - c₁ s * Real.exp (-2 * x)| ≤ C₂ * Real.exp (-4 * x))
    {e : Icc (0 : ℝ) K} (hεe : ε ≤ e) {θ : ℝ} (hθ : 0 < θ) {t : Icc (0 : ℝ) K} (ht : ε ≤ t)
    (w : PathC K) :
    |dens ρ e φ (w + linPath K θ) * (1 - u t (w t + θ * t))
        - dens ρ e (linPot φ ζ ε) (w + linPath K θ)
          * (c₁ t * Real.exp (-2 * (w t + θ * t)))|
      ≤ lineDens ρ e φ ζ ε θ * Real.exp (-2 * θ * (t + ε)) * (C ^ 2 / 2 * Real.exp (C / 2) + C₂)
        * (pathT ρ e t 2 w * Real.exp (5 * pathN ρ e t w)) := by
  have hC := h.const_nonneg e
  obtain ⟨R, hR, -, hR2⟩ := density_compare (ρ := ρ) h hζc hζ hεe hθ t w
  have hδ := (linDens_bounds (ρ := ρ) h hζc e t ε θ w).2
  have hδ0 : 0 < dens ρ e (linPot φ ζ ε) (w + linPath K θ) := dens_pos _ _ _
  have hd0 : 0 < lineDens ρ e φ ζ ε θ := dens_pos _ _ _
  have hwt := (abs_le_pathN (ρ := ρ) e t w).1
  have hwt' := neg_abs_le (w t)
  rw [hR]
  set N := pathN ρ e t w
  set T := pathT ρ e t 2 w with hT
  set δ := dens ρ e (linPot φ ζ ε) (w + linPath K θ)
  set d := lineDens ρ e φ ζ ε θ
  set x := w t + θ * t with hx
  set E := Real.exp (-2 * θ * (t + ε)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hT1 : 1 ≤ T := by
    have h1 : 1 ≤ Real.exp (2 * |w t|) := Real.one_le_exp (by positivity)
    have h2 := Real.exp_pos (2 * |w e|)
    have h3 : 0 ≤ ∫ s, Real.exp (2 * |w s|) ∂ρ := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [hT, pathT]; linarith
  have hv : |1 - u t x| ≤ C * (Real.exp (-2 * θ * t) * Real.exp (2 * N)) := by
    rw [abs_of_nonneg (h.one_sub_nonneg t x)]
    refine (h.tail t x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [hx]; linarith)
  have h4 : Real.exp (-4 * x) ≤ E * Real.exp (4 * N) := by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ht hθ.le
    rw [hx]; nlinarith
  have hE' : E = Real.exp (-2 * θ * ε) * Real.exp (-2 * θ * t) := by
    rw [hE, ← Real.exp_add]; ring_nf
  have h44 : Real.exp (4 * N) = Real.exp (2 * N) * Real.exp (2 * N) := by
    rw [← Real.exp_add]; ring_nf
  have h55 : Real.exp (5 * N) = Real.exp N * Real.exp (4 * N) := by
    rw [← Real.exp_add]; ring_nf
  have hin : |(Real.exp R - 1) * (1 - u t x) + (1 - u t x - c₁ t * Real.exp (-2 * x))|
      ≤ E * (C ^ 2 / 2 * Real.exp (C / 2) + C₂) * (T * Real.exp (4 * N)) := by
    calc _ ≤ |Real.exp R - 1| * |1 - u t x| + |1 - u t x - c₁ t * Real.exp (-2 * x)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (C / 2 * Real.exp (C / 2) * Real.exp (-2 * θ * ε) * (T * Real.exp (2 * N)))
            * (C * (Real.exp (-2 * θ * t) * Real.exp (2 * N))) + C₂ * (E * Real.exp (4 * N)) := by
          refine add_le_add (mul_le_mul hR2 hv (abs_nonneg _) (by positivity)) ?_
          exact (hc₁ t x).trans (mul_le_mul_of_nonneg_left h4 hC₂)
      _ = E * (C ^ 2 / 2 * Real.exp (C / 2)) * (T * Real.exp (4 * N))
            + E * C₂ * (1 * Real.exp (4 * N)) := by rw [hE', h44]; ring
      _ ≤ E * (C ^ 2 / 2 * Real.exp (C / 2)) * (T * Real.exp (4 * N))
            + E * C₂ * (T * Real.exp (4 * N)) := by gcongr
      _ = _ := by ring
  have hfac : δ * Real.exp R * (1 - u t x) - δ * (c₁ t * Real.exp (-2 * x))
      = δ * ((Real.exp R - 1) * (1 - u t x) + (1 - u t x - c₁ t * Real.exp (-2 * x))) := by ring
  rw [hfac, abs_mul, abs_of_pos hδ0]
  calc _ ≤ (d * Real.exp N) * (E * (C ^ 2 / 2 * Real.exp (C / 2) + C₂) * (T * Real.exp (4 * N))) :=
        mul_le_mul hδ hin (abs_nonneg _) (by positivity)
    _ = _ := by rw [h55]; ring

/-- **Step 5, equation (5)** for one time `t`, uniformly in `t ∈ [ε, K]` and `θ > 0`. -/
theorem expansion [IsProbabilityMeasure ρ] (hμ : WienerLaw K μ) (h : TailPotential K C φ u)
    {c₁ : Icc (0 : ℝ) K → ℝ} {C₂ : ℝ}
    (hc₁ : ∀ s x, |1 - u s x - c₁ s * Real.exp (-2 * x)| ≤ C₂ * Real.exp (-4 * x))
    {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hε : ε ≤ K) :
    ∃ M c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ Q : ℝ, 0 < Q ∧
      c * Q ≤ ∫ w, dens ρ e φ (w + linPath K θ) ∂μ ∧
      ∀ t : Icc (0 : ℝ) K, ε ≤ t →
        |∫ w, dens ρ e φ (w + linPath K θ) * (1 - u t (w t + θ * t)) ∂μ
          - Q * (Real.exp (-2 * θ * t) * (c₁ t * Real.exp (2 * minInt ρ ε t)))|
          ≤ M * Q * Real.exp (-2 * θ * (t + ε)) := by
  obtain ⟨ζ, hζc, hζ⟩ := h.exists_linearization
  have hεe : ε ≤ e := by rw [he]; exact hε
  obtain ⟨c₀, C₀, hc₀, hC₀, hQ⟩ := mainQ_bounds (ρ := ρ) hμ h hζc hεe
  obtain ⟨M₁, hM₁⟩ := pathT_mul_exp_moment (ρ := ρ) hμ (c := 5) (by norm_num) e
  obtain ⟨i3, h3⟩ := exp_neg_pathN_pos (ρ := ρ) hμ (c := 3) (by norm_num) e e
  have hC := h.const_nonneg e
  have hC₂ : 0 ≤ C₂ := by simpa using (abs_nonneg _).trans (hc₁ e 0)
  set κ := ∫ w, Real.exp (-(3 * pathN ρ e e w)) ∂μ
  set M₀ := C ^ 2 / 2 * Real.exp (C / 2) + C₂ with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨M₀ * M₁ / c₀, Real.exp (-(C / 2)) * κ / C₀, by positivity, fun θ hθ =>
    ⟨mainQ ρ μ e φ ζ ε θ, ?_, ?_, fun t ht => ?_⟩⟩
  · exact (mul_pos hc₀ (dens_pos _ _ _)).trans_le (hQ θ).1
  · have hlow : ∀ w, lineDens ρ e φ ζ ε θ * Real.exp (-(C / 2))
        * Real.exp (-(3 * pathN ρ e e w)) ≤ dens ρ e φ (w + linPath K θ) := by
      intro w
      obtain ⟨R, hR, hR1, -⟩ := density_compare (ρ := ρ) h hζc hζ hεe hθ e w
      rw [hR]
      have h1 := (linDens_bounds (ρ := ρ) h hζc e e ε θ w).1
      have h2 : Real.exp (-(C / 2 + 2 * pathN ρ e e w)) ≤ Real.exp R :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 hR1).1])
      calc _ = (lineDens ρ e φ ζ ε θ * Real.exp (-pathN ρ e e w))
            * Real.exp (-(C / 2 + 2 * pathN ρ e e w)) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (dens_pos _ _ _).le
    have h4 := integral_mono (i3.const_mul _) (integrable_dens (ρ := ρ) hμ h e _) hlow
    rw [integral_const_mul] at h4
    calc _ ≤ Real.exp (-(C / 2)) * κ / C₀ * (C₀ * lineDens ρ e φ ζ ε θ) :=
          mul_le_mul_of_nonneg_left (hQ θ).2 (by positivity)
      _ = lineDens ρ e φ ζ ε θ * Real.exp (-(C / 2)) * κ := by field_simp
      _ ≤ _ := h4
  · obtain ⟨i5, h5⟩ := hM₁ t
    have hd0 : 0 < lineDens ρ e φ ζ ε θ := dens_pos _ _ _
    have hcu : Continuous fun w : PathC K => u t (w t + θ * t) :=
      h.cont_u.comp (continuous_const.prodMk (by fun_prop))
    have I1 : Integrable (fun w => dens ρ e φ (w + linPath K θ) * (1 - u t (w t + θ * t))) μ := by
      have i1 := integrable_dens (ρ := ρ) hμ h e (linPath K θ)
      refine (i1.mul_const 2).mono' (i1.aestronglyMeasurable.mul
        (continuous_const.sub hcu).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (dens_pos _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (dens_pos _ _ _).le
      have := abs_le.1 (h.abs_u_le t (w t + θ * t))
      rw [abs_le]; constructor <;> linarith
    have hm2 : Measurable fun w : PathC K => dens ρ e (linPot φ ζ ε) (w + linPath K θ)
        * (c₁ t * Real.exp (-2 * (w t + θ * t))) :=
      ((measurable_dens (measurable_linPot h hζc ε)).comp (by fun_prop)).mul
        (Continuous.measurable (by fun_prop))
    have I3 := (i5.const_mul (lineDens ρ e φ ζ ε θ * Real.exp (-2 * θ * (t + ε)) * M₀)).mono'
      (I1.aestronglyMeasurable.sub hm2.aestronglyMeasurable)
      (Eventually.of_forall fun w => pointwise_error (ρ := ρ) h hζc hζ hC₂ hc₁ hεe hθ ht w)
    have I2 : Integrable (fun w => dens ρ e (linPot φ ζ ε) (w + linPath K θ)
        * (c₁ t * Real.exp (-2 * (w t + θ * t)))) μ := by
      refine (I1.sub I3).congr (Eventually.of_forall fun w => ?_)
      simp
    have hmain : ∫ w, dens ρ e (linPot φ ζ ε) (w + linPath K θ)
        * (c₁ t * Real.exp (-2 * (w t + θ * t))) ∂μ
        = mainQ ρ μ e φ ζ ε θ
          * (Real.exp (-2 * θ * t) * (c₁ t * Real.exp (2 * minInt ρ ε t))) := by
      have h6 := main_term_eq (ρ := ρ) hμ h hζc he ht θ
      simp_rw [mul_left_comm _ (c₁ t)]
      rw [integral_const_mul, h6]
    rw [← hmain, ← integral_sub I1 I2]
    have h7 := norm_integral_le_of_norm_le (i5.const_mul _)
      (f := fun w => dens ρ e φ (w + linPath K θ) * (1 - u t (w t + θ * t))
        - dens ρ e (linPot φ ζ ε) (w + linPath K θ) * (c₁ t * Real.exp (-2 * (w t + θ * t))))
      (Eventually.of_forall fun w => pointwise_error (ρ := ρ) h hζc hζ hC₂ hc₁ hεe hθ ht w)
    rw [integral_const_mul, Real.norm_eq_abs] at h7
    have hM₁0 : 0 ≤ M₁ := by
      refine (integral_nonneg fun w => mul_nonneg ?_ (Real.exp_pos _).le).trans h5
      have h8 : 0 ≤ ∫ s, Real.exp (2 * |w s|) ∂ρ := integral_nonneg fun _ => (Real.exp_pos _).le
      rw [pathT]; positivity
    refine h7.trans ?_
    calc _ ≤ lineDens ρ e φ ζ ε θ * Real.exp (-2 * θ * (t + ε)) * M₀ * M₁ :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = M₀ * M₁ / c₀ * (c₀ * lineDens ρ e φ ζ ε θ) * Real.exp (-2 * θ * (t + ε)) := by
          field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (hQ θ).1 (by positivity)

end Expansion

/-- Equation (5) for a family `F`, at the left end `b`:
`F θ t = a (m - J t)` with `J t = Q (exp(-2θt) g(t) + O(exp(-2θ(b+ε))))` and `m ≥ c Q`. -/
def ExpansionBound (F : ℝ → ℝ → ℝ) (b K : ℝ) : Prop :=
  ∀ ε ∈ Ioo 0 b, ∃ g : ℝ → ℝ, ∃ M c : ℝ, ContinuousOn g (Icc b K) ∧
    (∀ t ∈ Icc b K, 0 < g t) ∧ 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ (a m Q : ℝ) (J : ℝ → ℝ),
      0 < a ∧ 0 < Q ∧ c * Q ≤ m ∧ ContinuousOn J (Icc b K) ∧ ∀ t ∈ Icc b K,
        F θ t = a * (m - J t) ∧
        |J t - Q * (Real.exp (-2 * θ * t) * g t)| ≤ M * Q * Real.exp (-2 * θ * (b + ε))

/-- **Step 5, from (5) to (6)**, with the proof that the total mass `λ₀` is `0`. -/
theorem laplaceBound_of_expansion {F : ℝ → ℝ → ℝ} {b K : ℝ} (hb : 0 < b)
    (h : ExpansionBound F b K) : LaplaceBound F b K := by
  intro ε hε
  obtain ⟨g, M, c, hg, hgpos, hc, hexp⟩ := h ε hε
  refine ⟨g, M, hg, hgpos, ?_⟩
  intro μ ν _ _ hμ hν hF
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set S := μ.real univ + ν.real univ with hS
  have hS0 : 0 ≤ S := add_nonneg measureReal_nonneg measureReal_nonneg
  set l := μ.real univ - ν.real univ with hl
  set I : ℝ → ℝ := fun θ => ∫ t, Real.exp (-2 * θ * t) * g t ∂μ
    - ∫ t, Real.exp (-2 * θ * t) * g t ∂ν with hI
  have key : ∀ θ : ℝ, 0 < θ → ∃ Q m : ℝ, 0 < Q ∧ c * Q ≤ m ∧
      |m * l - Q * I θ| ≤ M * Q * Real.exp (-2 * θ * (b + ε)) * S := by
    intro θ hθ
    obtain ⟨a, m, Q, J, ha, hQ, hm, hJ, hJt⟩ := hexp θ hθ
    have hone : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc b K) →
        ∫ t, F θ t ∂κ = a * (m * κ.real univ - ∫ t, J t ∂κ) ∧
        |∫ t, J t ∂κ - Q * ∫ t, Real.exp (-2 * θ * t) * g t ∂κ|
          ≤ M * Q * Real.exp (-2 * θ * (b + ε)) * κ.real univ := by
      intro κ _ hκ
      have iJ := integrable_of_continuousOn_Icc hκ hJ
      have ig : Integrable (fun t => Real.exp (-2 * θ * t) * g t) κ :=
        integrable_of_continuousOn_Icc hκ (by fun_prop)
      constructor
      · rw [integral_congr_ae (hκ.mono fun t ht => (hJt t ht).1), integral_const_mul,
          integral_sub (integrable_const _) iJ]
        simp [mul_comm]
      · rw [← integral_const_mul, ← integral_sub iJ (ig.const_mul Q)]
        have h6 := norm_integral_le_of_norm_le_const (μ := κ)
          (f := fun t => J t - Q * (Real.exp (-2 * θ * t) * g t))
          (hκ.mono fun t ht => (hJt t ht).2)
        exact h6
    obtain ⟨h1, h2⟩ := hone μ hμ
    obtain ⟨h3, h4⟩ := hone ν hν
    have h5 : m * μ.real univ - ∫ t, J t ∂μ = m * ν.real univ - ∫ t, J t ∂ν := by
      refine mul_left_cancel₀ ha.ne' ?_
      rw [← h1, ← h3]; exact hF θ hθ
    refine ⟨Q, m, hQ, hm, ?_⟩
    rw [abs_le] at h2 h4 ⊢
    rw [hl, hS, hI]
    constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2, h5]
  have hIb : ∀ θ : ℝ, 0 < θ → |I θ| ≤ max G 0 * S * Real.exp (-2 * θ * b) := by
    intro θ hθ
    have hone : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc b K) →
        |∫ t, Real.exp (-2 * θ * t) * g t ∂κ|
          ≤ Real.exp (-2 * θ * b) * max G 0 * κ.real univ := by
      intro κ _ hκ
      have h6 : ∀ᵐ t ∂κ, ‖Real.exp (-2 * θ * t) * g t‖ ≤ Real.exp (-2 * θ * b) * max G 0 := by
        filter_upwards [hκ] with t ht
        rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
        refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hG t ht).trans (le_max_left _ _))
          (norm_nonneg _) (Real.exp_pos _).le
        nlinarith [ht.1]
      exact norm_integral_le_of_norm_le_const h6
    have h1 := hone μ hμ
    have h2 := hone ν hν
    calc |I θ| ≤ |∫ t, Real.exp (-2 * θ * t) * g t ∂μ| + |∫ t, Real.exp (-2 * θ * t) * g t ∂ν| :=
          abs_sub _ _
      _ ≤ _ := by rw [hS]; linarith
  -- the total mass vanishes
  have hl0 : l = 0 := by
    have hle : ∀ θ : ℝ, 0 < θ →
        c * |l| ≤ (max G 0 * S + |M| * S) * Real.exp (-2 * θ * b) := by
      intro θ hθ
      obtain ⟨Q, m, hQ, hm, h1⟩ := key θ hθ
      have h2 := hIb θ hθ
      have hE : Real.exp (-2 * θ * (b + ε)) ≤ Real.exp (-2 * θ * b) :=
        Real.exp_le_exp.2 (by nlinarith [hε.1])
      have hm0 : 0 < m := (mul_pos hc hQ).trans_le hm
      have h3 : m * |l| ≤ Q * |I θ| + M * Q * Real.exp (-2 * θ * (b + ε)) * S := by
        calc m * |l| = |m * l| := by rw [abs_mul, abs_of_pos hm0]
          _ = |Q * I θ + (m * l - Q * I θ)| := by congr 1; ring
          _ ≤ |Q * I θ| + |m * l - Q * I θ| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_of_pos hQ]; linarith
      have h4 : M * Real.exp (-2 * θ * (b + ε)) * S ≤ |M| * Real.exp (-2 * θ * b) * S := by
        gcongr
        exact le_abs_self M
      have h5 : Q * (c * |l|) ≤ Q * ((max G 0 * S + |M| * S) * Real.exp (-2 * θ * b)) := by
        calc Q * (c * |l|) = c * Q * |l| := by ring
          _ ≤ m * |l| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
          _ ≤ Q * (|I θ| + M * Real.exp (-2 * θ * (b + ε)) * S) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hQ.le
      exact le_of_mul_le_mul_left h5 hQ
    have hlim : Tendsto (fun θ : ℝ => (max G 0 * S + |M| * S) * Real.exp (-2 * θ * b)) atTop
        (𝓝 ((max G 0 * S + |M| * S) * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      have h1 : (fun θ : ℝ => -2 * θ * b) = fun θ => (-2 * b) * θ := by funext θ; ring
      rw [h1]
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [mul_zero] at hlim
    have h1 : c * |l| ≤ 0 := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hle)
    have h2 : |l| ≤ 0 := by nlinarith [abs_nonneg l]
    exact abs_nonpos_iff.1 h2
  intro θ hθ
  obtain ⟨Q, m, hQ, hm, h1⟩ := key θ hθ
  rw [hl0, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hQ] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hQ
  ring

end KacSpinGlass.General
