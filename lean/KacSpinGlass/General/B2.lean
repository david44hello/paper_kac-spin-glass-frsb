-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.PathMarkov
public import KacSpinGlass.General.B2Heat
public import KacSpinGlass.General.ScalarRatio
public import Mathlib.Probability.Martingale.Basic

/-!
# Theorem C.1, Step 2: the density `D` is a martingale, and so is `u(t, w_t)` under `D`

`D(w) = exp (φ(K, w_K) - ∫_[0,K] φ(s, w_s) ρ(ds))`, `a(t) = ρ([0,t])`,
`D_t(w) = exp (a(t) φ(t, w_t) - ∫_[0,t] φ(s, w_s) ρ(ds))`. For `G` a function of the path up to `t`:

  `E[D G] = E[D_t G]`   and   `E[D tanh(w_K) G] = E[D_t u(t, w_t) G]`.

**The proof on paper, checked before it was written in Lean.** Put
`M(r) = E[D_r η(r, w_r) G]` for `r ≥ t`, with `η = 1` or `η = u`. Take one step `r < r'` and put
`a₀ = a(r)`, `Δ = a(r') - a(r)`, `h = r' - r`.
* (i) `log D_{r'} = -∫_[0,r] φ dρ + a₀ φ(r', w_{r'}) + R` with
  `R = ∫_(r,r'] (φ(r', w_{r'}) - φ(q, w_q)) ρ(dq)`. So `|R| ≤ Δ · osc_h`, where `osc_h` is the
  oscillation of the path `q ↦ φ(q, w_q)` over time distances at most `h`. Replacing `exp R` by `1`
  costs at most `Δ · E[osc_h · Z]` with an integrable `Z`, and `E[osc_h Z] → 0` as `h → 0`.
* (ii) What is left is `E[L_r (H(r', w_{r'}) - H(r, w_r))]` with `H = exp (a₀ φ) η` and `L_r` a
  function of the path up to `r`. Since `w_{r'} - w_r` is independent of that path, `heatStep_one`
  and `heatStep_u` bound it by `Δ · h · const`.
* So `|M(r') - M(r)| ≤ Δ · ω(h)` with `ω(h) → 0`. Over a partition of `[t, K]` the `Δ`'s add up to
  `a(K) - a(t) ≤ 1`, so `|M(K) - M(t)| ≤ ω(mesh) → 0`, and `M(K) = M(t)`. The factor `Δ` in both
  parts is essential: an error of order `h` or `√h` alone would not be summable.

`tower` is stated for the path `s ↦ ξ + w_s` with a start `ξ` that depends on the path up to `t`.
With `ξ = 0` it is the martingale property, with `ξ = x - w_t` it is a start at `x` at the time `t`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### Functionals of the path with exponential growth -/

/-- Measurable, with at most exponential growth in the norm of the path. -/
def ExpGrowth (F : PathC K → ℝ) : Prop :=
  Measurable F ∧ ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ w, |F w| ≤ M * Real.exp (c * ‖w‖)

namespace ExpGrowth

variable {F G : PathC K → ℝ}

theorem integrable (hF : ExpGrowth F) (hμ : PathLaw K μ) : Integrable F μ := by
  obtain ⟨hm, M, c, -, -, h⟩ := hF
  exact ((hμ.exp_norm c).const_mul M).mono' hm.aestronglyMeasurable (Eventually.of_forall h)

theorem of_abs_le (hG : ExpGrowth G) (hF : Measurable F) (h : ∀ w, |F w| ≤ |G w|) :
    ExpGrowth F := by
  obtain ⟨-, M, c, hM, hc, h1⟩ := hG
  exact ⟨hF, M, c, hM, hc, fun w => (h w).trans (h1 w)⟩

theorem mul (hF : ExpGrowth F) (hG : ExpGrowth G) : ExpGrowth fun w => F w * G w := by
  obtain ⟨hm, M, c, hM, hc, h⟩ := hF
  obtain ⟨hm', M', c', hM', hc', h'⟩ := hG
  refine ⟨hm.mul hm', M * M', c + c', mul_nonneg hM hM', add_nonneg hc hc', fun w => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  calc |F w| * |G w| ≤ (M * Real.exp (c * ‖w‖)) * (M' * Real.exp (c' * ‖w‖)) :=
        mul_le_mul (h w) (h' w) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem add (hF : ExpGrowth F) (hG : ExpGrowth G) : ExpGrowth fun w => F w + G w := by
  obtain ⟨hm, M, c, hM, hc, h⟩ := hF
  obtain ⟨hm', M', c', hM', hc', h'⟩ := hG
  refine ⟨hm.add hm', M + M', c + c', add_nonneg hM hM', add_nonneg hc hc', fun w => ?_⟩
  have h1 : Real.exp (c * ‖w‖) ≤ Real.exp ((c + c') * ‖w‖) :=
    Real.exp_le_exp.2 (by nlinarith [norm_nonneg w])
  have h2 : Real.exp (c' * ‖w‖) ≤ Real.exp ((c + c') * ‖w‖) :=
    Real.exp_le_exp.2 (by nlinarith [norm_nonneg w])
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h w).trans (mul_le_mul_of_nonneg_left h1 hM))
    ((h' w).trans (mul_le_mul_of_nonneg_left h2 hM')))

theorem of_bounded (hF : Measurable F) {M : ℝ} (h : ∀ w, |F w| ≤ M) : ExpGrowth F :=
  ⟨hF, |M|, 0, abs_nonneg _, le_rfl, fun w => by simpa using (h w).trans (le_abs_self M)⟩

theorem const (c : ℝ) :
    ExpGrowth fun _ : PathC K => c := of_bounded measurable_const fun _ => le_rfl

theorem neg (hF : ExpGrowth F) : ExpGrowth fun w => -F w := by
  obtain ⟨hm, M, c, hM, hc, h⟩ := hF
  exact ⟨hm.neg, M, c, hM, hc, fun w => by rw [abs_neg]; exact h w⟩

theorem sub (hF : ExpGrowth F) (hG : ExpGrowth G) : ExpGrowth fun w => F w - G w := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem abs (hF : ExpGrowth F) : ExpGrowth fun w => |F w| := by
  obtain ⟨hm, M, c, hM, hc, h⟩ := hF
  exact ⟨by fun_prop, M, c, hM, hc, fun w => by rw [abs_abs]; exact h w⟩

/-- `exp F` for `F` of linear growth. -/
theorem exp_of_le (hF : Measurable F) {A c : ℝ} (hc : 0 ≤ c) (h : ∀ w, F w ≤ A + c * ‖w‖) :
    ExpGrowth fun w => Real.exp (F w) :=
  ⟨hF.exp, Real.exp A, c, (Real.exp_pos _).le, hc, fun w => by
    rw [Real.abs_exp, ← Real.exp_add]; exact Real.exp_le_exp.2 (h w)⟩

end ExpGrowth

/-! ### Oscillation of a path -/

/-- The oscillation of the path over time distances at most `h`. -/
noncomputable def osc (h : ℝ) (g : PathC K) : ℝ :=
  ⨆ p : {p : Icc (0 : ℝ) K × Icc (0 : ℝ) K // |(p.1 : ℝ) - p.2| ≤ h}, |g p.1.1 - g p.1.2|

theorem abs_sub_le_norm (g : PathC K) (p q : Icc (0 : ℝ) K) : |g p - g q| ≤ 2 * ‖g‖ := by
  have h1 := g.norm_coe_le_norm p
  have h2 := g.norm_coe_le_norm q
  rw [Real.norm_eq_abs] at h1 h2
  linarith [abs_sub (g p) (g q)]

theorem bddAbove_osc (h : ℝ) (g : PathC K) : BddAbove (range fun p : {p : Icc (0 : ℝ) K ×
    Icc (0 : ℝ) K // |(p.1 : ℝ) - p.2| ≤ h} => |g p.1.1 - g p.1.2|) :=
  ⟨2 * ‖g‖, by rintro _ ⟨p, rfl⟩; exact abs_sub_le_norm g _ _⟩

theorem le_osc {h : ℝ} (g : PathC K) {p q : Icc (0 : ℝ) K} (hpq : |(p : ℝ) - q| ≤ h) :
    |g p - g q| ≤ osc h g :=
  le_ciSup (bddAbove_osc h g) ⟨(p, q), hpq⟩

theorem osc_nonneg (h : ℝ) (g : PathC K) : 0 ≤ osc h g := Real.iSup_nonneg fun _ => abs_nonneg _

theorem osc_le (h : ℝ) (g : PathC K) : osc h g ≤ 2 * ‖g‖ :=
  Real.iSup_le (fun _ => abs_sub_le_norm g _ _) (by positivity)

theorem measurable_osc (h : ℝ) : Measurable (osc (K := K) h) :=
  (lowerSemicontinuous_ciSup (fun g => bddAbove_osc h g)
    fun p => (by fun_prop : Continuous fun g : PathC K => |g p.1.1 - g p.1.2|).lowerSemicontinuous).measurable

theorem tendsto_osc (g : PathC K) : Tendsto (fun h => osc h g) (𝓝 0) (𝓝 0) := by
  have hu : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (osc_nonneg h g)]
  refine (Real.iSup_le (fun p => ?_) (half_pos hε).le).trans_lt (half_lt_self hε)
  have h2 : dist p.1.1 p.1.2 < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (p.2.trans (le_abs_self h)).trans_lt hh
  have h3 := h1 h2
  rw [Real.dist_eq] at h3
  exact h3.le

/-! ### The path `q ↦ φ(q, x + w_q)` -/

/-- The path `q ↦ φ(q, x + w_q)`. -/
def potPath {f : Icc (0 : ℝ) K → ℝ → ℝ} (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2)
    (x : ℝ) (w : PathC K) : PathC K :=
  ⟨fun q => f q (x + w q), hf.comp (continuous_id.prodMk (by fun_prop))⟩

theorem continuous_potPath {f : Icc (0 : ℝ) K → ℝ → ℝ}
    (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2) :
    Continuous fun p : ℝ × PathC K => potPath hf p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : (ℝ × PathC K) × Icc (0 : ℝ) K => (q.2, q.1.1 + q.1.2 q.2) :=
      by fun_prop
  exact hf.comp h

theorem norm_potPath_le {f : Icc (0 : ℝ) K → ℝ → ℝ}
    (hf : Continuous fun p : Icc (0 : ℝ) K × ℝ => f p.1 p.2) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s x, |f s x| ≤ C + |x|) (x : ℝ) (w : PathC K) :
    ‖potPath hf x w‖ ≤ C + |x| + ‖w‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_
  have h1 := w.norm_coe_le_norm q
  rw [Real.norm_eq_abs] at h1
  exact (hC q _).trans (by linarith [abs_add_le x (w q)])

/-! ### The measure `ρ` on `[0, K]` -/

/-- `ρ` as a measure on the subtype `[0, K]`. -/
noncomputable abbrev rhoT (K : ℝ) (ρ : Measure ℝ) : Measure (Icc (0 : ℝ) K) := ρ.comap (↑)

theorem rhoT_real_Ioc [IsFiniteMeasure ρ] {r r' : Icc (0 : ℝ) K} (h : r ≤ r') :
    (rhoT K ρ).real (Ioc r r') = distFun ρ r' - distFun ρ r := by
  have h1 : ((↑) : Icc (0 : ℝ) K → ℝ) '' Ioc r r' = Ioc (r : ℝ) r' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, hy.2⟩
    · intro hx
      exact ⟨⟨x, r.2.1.trans hx.1.le, hx.2.trans r'.2.2⟩, ⟨hx.1, hx.2⟩, rfl⟩
  have h2 : (rhoT K ρ).real (Ioc r r') = ρ.real (Ioc (r : ℝ) r') := by
    rw [measureReal_def, measureReal_def, Measure.comap_apply _ Subtype.val_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) _ measurableSet_Ioc, h1]
  have h' : (r : ℝ) ≤ r' := h
  have h3 : Iic (r' : ℝ) = Iic (r : ℝ) ∪ Ioc (r : ℝ) r' := (Iic_union_Ioc_eq_Iic h').symm
  have h4 : ρ.real (Iic (r : ℝ) ∪ Ioc (r : ℝ) r') = ρ.real (Iic (r : ℝ)) + ρ.real
      (Ioc (r : ℝ) r') :=
    measureReal_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1) measurableSet_Ioc
  rw [h2, distFun, distFun, h3, h4]
  ring

theorem distFun_top [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) : distFun ρ K = 1 := by
  have h : ρ (Iic K) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_Iic).1 (mem_ae_iff.1 (hsupp.mono fun t ht => ht.2))
  rw [distFun, measureReal_def, h]; rfl

/-! ### Independence of one increment, and the sum over a partition -/

/-- The increment `w_{r'} - w_r` may be integrated out first. -/
theorem PathLaw.integral_incr (hμ : PathLaw K μ) {r r' : Icc (0 : ℝ) K} (h : r ≤ r')
    {F : PathC K → ℝ → ℝ} (hF : Measurable fun p : PathC K × ℝ => F p.1 p.2)
    (hi : Integrable (fun w => F (stop r w) (w r' - w r)) μ) :
    Integrable (fun w => ∫ g, F (stop r w) (√((r' : ℝ) - r) * g) ∂gaussianReal 0 1) μ ∧
      ∫ w, F (stop r w) (w r' - w r) ∂μ
        = ∫ w, ∫ g, F (stop r w) (√((r' : ℝ) - r) * g) ∂gaussianReal 0 1 ∂μ := by
  have := hμ.wiener.prob
  have hsm : Measurable fun p : PathC K × PathC K => splice r p.1 p.2 :=
    (continuous_splice r).measurable
  have hfm : Measurable fun w : PathC K => F (stop r w) (w r' - w r) :=
    hF.comp ((continuous_stop r).measurable.prodMk (Continuous.measurable (by fun_prop)))
  have h1 : ∀ p : PathC K × PathC K, F (stop r (splice r p.1 p.2))
      (splice r p.1 p.2 r' - splice r p.1 p.2 r) = F (stop r p.1) (p.2 r' - p.2 r) := fun p => by
    rw [stop_splice, splice_of_ge h, splice_of_le le_rfl]
    congr 1; ring
  have h2 : Integrable (fun p : PathC K × PathC K => F (stop r p.1) (p.2 r' - p.2 r)) (μ.prod μ) :=
      by
    have h3 : Integrable (fun w => F (stop r w) (w r' - w r)) ((μ.prod μ).map
        fun p => splice r p.1 p.2) := by rwa [hμ.splice_map r]
    have h4 := (integrable_map_measure hfm.aestronglyMeasurable hsm.aemeasurable).1 h3
    exact h4.congr (Eventually.of_forall h1)
  have hin : ∀ w : PathC K, ∫ w', F (stop r w) (w' r' - w' r) ∂μ
      = ∫ g, F (stop r w) (√((r' : ℝ) - r) * g) ∂gaussianReal 0 1 := by
    intro w
    have hFw : Measurable (F (stop r w)) := hF.comp (measurable_const.prodMk measurable_id)
    have h5 : Measurable fun w' : PathC K => w' r' - w' r := Continuous.measurable (by fun_prop)
    rw [← integral_map (f := F (stop r w)) h5.aemeasurable hFw.aestronglyMeasurable, hμ.incr r r' h,
      integral_map (by fun_prop) hFw.aestronglyMeasurable]
  constructor
  · exact h2.integral_prod_left.congr (Eventually.of_forall hin)
  · calc ∫ w, F (stop r w) (w r' - w r) ∂μ
        = ∫ w, F (stop r w) (w r' - w r) ∂((μ.prod μ).map fun p => splice r p.1 p.2) := by
          rw [hμ.splice_map r]
      _ = ∫ p : PathC K × PathC K, F (stop r p.1) (p.2 r' - p.2 r) ∂μ.prod μ := by
          rw [integral_map hsm.aemeasurable hfm.aestronglyMeasurable]
          exact integral_congr_ae (Eventually.of_forall h1)
      _ = _ := by
          rw [integral_prod _ h2]
          exact integral_congr_ae (Eventually.of_forall hin)

/-- If each step costs at most `(a(r') - a(r)) ω(r' - r)` with `ω(0+) = 0`, nothing changes. -/
theorem eq_of_steps {M a ω : ℝ → ℝ} {s e : ℝ} (hse : s ≤ e) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ r r', s ≤ r → r ≤ r' → r' ≤ e → |M r' - M r| ≤ (a r' - a r) * ω (r' - r)) :
    M e = M s := by
  rcases hse.eq_or_lt with rfl | hlt
  · rfl
  have hbd : ∀ n : ℕ, |M e - M s| ≤ (a e - a s) * ω ((e - s) / (n + 1)) := by
    intro n
    set δ := (e - s) / (n + 1) with hδ
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hδ0 : 0 < δ := div_pos (sub_pos.2 hlt) hn
    have hδe : (n + 1 : ℝ) * δ = e - s := by rw [hδ]; field_simp
    have key : ∀ i : ℕ, i ≤ n + 1 → |M (s + i * δ) - M s| ≤ (a (s + i * δ) - a s) * ω δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.2 hi
        push_cast at hi' ⊢
        have h2 := h (s + i * δ) (s + (i + 1) * δ)
            (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
          (by nlinarith) (by nlinarith)
        have h3 : s + (i + 1) * δ - (s + i * δ) = δ := by ring
        rw [h3] at h2
        have h4 := abs_sub_le (M (s + (i + 1) * δ)) (M (s + i * δ)) (M s)
        nlinarith
    have h1 := key (n + 1) le_rfl
    push_cast at h1
    rwa [hδe, add_sub_cancel] at h1
  have hlim : Tendsto (fun n : ℕ => (a e - a s) * ω ((e - s) / (n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (e - s) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        div_pos (sub_pos.2 hlt) (by positivity)⟩
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (e - s)
      simpa only [mul_one_div, mul_zero] using h2
    simpa using (hω.comp h1).const_mul (a e - a s)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim hbd))

theorem abs_exp_sub_one_le_mul (R : ℝ) : |Real.exp R - 1| ≤ |R| * Real.exp |R| := by
  have h1 := Real.add_one_le_exp R
  have h2 := Real.add_one_le_exp (-R)
  have h3 : Real.exp (-R) * Real.exp R = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos R
  rcases le_total 0 R with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    nlinarith [Real.one_le_exp_iff.2 (neg_nonneg.2 h)]

/-! ### The tower property -/

/-- What `tower` asks of the start `ξ` of the path at the time `t`. -/
structure StartAt (t : Icc (0 : ℝ) K) (ξ : PathC K → ℝ) : Prop where
  meas : Measurable ξ
  past : ∀ w, ξ (stop t w) = ξ w
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ w, |ξ w| ≤ A + ‖w‖

theorem StartAt.zero (t : Icc (0 : ℝ) K) : StartAt t fun _ => 0 :=
  ⟨measurable_const, fun _ => rfl, 0, le_rfl, fun w => by simp⟩

/-- The start at the point `x` at the time `t`. -/
theorem StartAt.point (t : Icc (0 : ℝ) K) (x : ℝ) : StartAt t fun w => x - w t :=
  ⟨Continuous.measurable (by fun_prop), fun w => by simp, |x|, abs_nonneg _, fun w => by
    have h1 := w.norm_coe_le_norm t
    rw [Real.norm_eq_abs] at h1
    linarith [abs_sub x (w t)]⟩

theorem StartAt.mono {t s : Icc (0 : ℝ) K} (hts : t ≤ s) {ξ : PathC K → ℝ} (h : StartAt t ξ) :
    StartAt s ξ :=
  ⟨h.meas, fun w => by rw [← h.past, stop_stop hts, h.past], h.bound⟩

theorem past_mono {t s : Icc (0 : ℝ) K} (hts : t ≤ s) {G : PathC K → ℝ}
    (h : ∀ w, G (stop t w) = G w) (w : PathC K) : G (stop s w) = G w := by
  rw [← h, stop_stop hts, h]

/-- The weight `exp (φ(K, y_K) - ∫_(t,K] φ(q, y_q) ρ(dq))` of the path after `t`, `y = ξ + w`. -/
noncomputable def futW (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (t e : Icc (0 : ℝ) K)
    (ξ : PathC K → ℝ) (w : PathC K) : ℝ :=
  Real.exp (φ e (ξ w + w e) - ∫ q in Ioc t e, φ q (ξ w + w q) ∂rhoT K ρ)

section Tower

variable (hK : 0 < K) (hμ : PathLaw K μ) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hK hμ hsupp sol

/-- **The tower property for one function `η` that satisfies the one-step estimate.** -/
theorem tower_of_heatStep {η : ℝ → ℝ → ℝ} (hη : HeatStep K ρ φ η)
    (cη : Continuous fun p : Icc (0 : ℝ) K × ℝ => η p.1 p.2)
    (bη : ∀ (s : Icc (0 : ℝ) K) x, |η s x| ≤ 1) {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K)
    {ξ Γ : PathC K → ℝ} (hξ : StartAt t ξ) (hΓ : ExpGrowth Γ) (hΓt : ∀ w, Γ (stop t w) = Γ w) :
    ∫ w, futW K ρ φ t e ξ w * η e (ξ w + w e) * Γ w ∂μ
      = ∫ w, Real.exp (distFun ρ t * φ t (ξ w + w t)) * η t (ξ w + w t) * Γ w ∂μ := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hμp := hμ.wiener.prob
  have hte : t ≤ e := by
    have h : (t : ℝ) ≤ e := by rw [he]; exact t.2.2
    exact h
  have cφ := sol.tailPotential.cont_phi
  obtain ⟨Cφ, hCφ0, hCφ⟩ := sol.exists_phi_bound hK.le
  obtain ⟨CH, hCH0, hCH⟩ := hη
  obtain ⟨A, hA0, hA⟩ := hξ.bound
  set a := distFun ρ with ha
  set g : PathC K → PathC K := fun w =>
    potPath (f := fun s x => φ s x) cφ (ξ w) w with hg
  have hgm : Measurable g := (continuous_potPath cφ).measurable.comp (hξ.meas.prodMk measurable_id)
  have hgv : ∀ w q, g w q = φ q (ξ w + w q) := fun w q => rfl
  have hgn : ∀ w, ‖g w‖ ≤ (Cφ + A) + 2 * ‖w‖ := fun w =>
    (norm_potPath_le cφ hCφ0 (fun s x => hCφ s s.2 x) _ _).trans (by linarith [hA w])
  have hge : ∀ c : ℝ, 0 ≤ c → ExpGrowth fun w => Real.exp (c * ‖g w‖) := fun c hc =>
    ExpGrowth.exp_of_le (hgm.norm.const_mul c) (A := c * (Cφ + A)) (c := c * 2) (by positivity)
      fun w => by nlinarith [mul_le_mul_of_nonneg_left (hgn w) hc]
  set I : Icc (0 : ℝ) K → PathC K → ℝ := fun r w => ∫ q in Ioc t r, g w q ∂rhoT K ρ with hI
  have hIm : ∀ r, Measurable (I r) := fun r =>
    (measurable_pathInt (ρ := (rhoT K ρ).restrict (Ioc t r)) (ψ := fun _ x => x)
      measurable_snd).comp hgm
  have hIb : ∀ r w, |I r w| ≤ ‖g w‖ := by
    intro r w
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc t r)
      (measure_lt_top _ _) (f := fun q => g w q) (C := ‖g w‖) fun q _ => (g w).norm_coe_le_norm q
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one)
  have hgb : ∀ w q, |g w q| ≤ ‖g w‖ := fun w q => by
    simpa only [Real.norm_eq_abs] using (g w).norm_coe_le_norm q
  have ha0 : ∀ r : ℝ, 0 ≤ a r := fun r => distFun_nonneg r
  have ha1 : ∀ r : ℝ, a r ≤ 1 := fun r => distFun_le_one r
  have hagb : ∀ (r : ℝ) w q, |a r * g w q| ≤ ‖g w‖ := fun r w q => by
    rw [abs_mul, abs_of_nonneg (ha0 r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha1 r)).trans (hgb w q)
  have hgqm : ∀ q, Measurable fun w => g w q := fun q =>
    (Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v q)).comp hgm
  have hηm : ∀ q : Icc (0 : ℝ) K, Measurable fun w : PathC K => η q (ξ w + w q) := fun q =>
    cη.measurable.comp (measurable_const.prodMk
      (hξ.meas.add (Continuous.measurable (by fun_prop))))
  -- every functional below has exponential growth
  have hEG : ∀ (c : ℝ) (q r : Icc (0 : ℝ) K),
      ExpGrowth fun w => Real.exp (a c * g w q - I r w) * η q (ξ w + w q) * Γ w := by
    intro c q r
    refine ((hge 2 zero_le_two).mul hΓ).of_abs_le
      ((((hgqm q).const_mul _).sub (hIm r)).exp.mul (hηm q) |>.mul hΓ.1) fun w => ?_
    rw [abs_mul, abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (bη _ _)).trans (Real.exp_le_exp.2 ?_)
    linarith [abs_le.1 (hagb c w q), abs_le.1 (hIb r w), (abs_le.1 (hagb c w q)).2,
      (abs_le.1 (hIb r w)).1]
  set M : Icc (0 : ℝ) K → ℝ := fun r =>
    ∫ w, Real.exp (a r * g w r - I r w) * η r (ξ w + w r) * Γ w ∂μ with hM
  set Z : PathC K → ℝ := fun w => |Γ w| * Real.exp (4 * ‖g w‖) with hZ
  have hZG : ExpGrowth Z := hΓ.abs.mul (hge 4 (by norm_num))
  set Z2 : PathC K → ℝ := fun w => Real.exp ‖g w‖ * |Γ w| * (CH * Real.exp (A + 2 * ‖w‖)) with hZ2
  have hZ2G : ExpGrowth Z2 := by
    have h1 := hge 1 zero_le_one
    simp only [one_mul] at h1
    refine (h1.mul hΓ.abs).mul ((ExpGrowth.const CH).mul ?_)
    exact ExpGrowth.exp_of_le (Continuous.measurable (by fun_prop)) zero_le_two fun w => le_rfl
  set ω : ℝ → ℝ := fun h => ∫ w, osc h (g w) * Z w ∂μ + h * ∫ w, Z2 w ∂μ with hω
  have hωlim : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h => ∫ w, osc h (g w) * Z w ∂μ) (𝓝[>] 0) (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w => 2 * ‖g w‖ * Z w)
        (Eventually.of_forall fun h => ((measurable_osc h).comp hgm).mul
            hZG.1 |>.aestronglyMeasurable)
        (Eventually.of_forall fun h => Eventually.of_forall fun w => ?_) ?_
        (Eventually.of_forall fun w => ?_)
      · have h2 : 0 ≤ Z w := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (osc_nonneg _ _) h2)]
        exact mul_le_mul_of_nonneg_right (osc_le _ _) h2
      · refine ExpGrowth.integrable (ExpGrowth.mul ?_ hZG) hμ
        refine (hge 2 zero_le_two).of_abs_le (hgm.norm.const_mul 2) fun w => ?_
        rw [Real.abs_exp, abs_of_nonneg (by positivity)]
        linarith [Real.add_one_le_exp (2 * ‖g w‖)]
      · simpa using ((tendsto_osc (g w)).mono_left nhdsWithin_le_nhds).mul_const (Z w)
    have h2 : Tendsto (fun h : ℝ => h * ∫ w, Z2 w ∂μ) (𝓝[>] 0) (𝓝 (0 * ∫ w, Z2 w ∂μ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    simpa using h1.add h2
  -- one step
  have hstep : ∀ r r' : Icc (0 : ℝ) K, t ≤ r → r ≤ r' →
      |M r' - M r| ≤ (a r' - a r) * ω ((r' : ℝ) - r) := by
    intro r r' htr hrr
    have hrr' : (r : ℝ) ≤ r' := hrr
    set Δ := a r' - a r with hΔ
    have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (distFun_mono hrr')
    have hΔ1 : Δ ≤ 1 := by linarith [ha0 r, ha1 r']
    set h := (r' : ℝ) - r with hh
    have hh0 : 0 ≤ h := sub_nonneg.2 hrr'
    -- the functional with the mass of `(r, r']` removed
    set M1 := ∫ w, Real.exp (a r * g w r' - I r w) * η r' (ξ w + w r') * Γ w ∂μ with hM1
    have hpart1 : |M r' - M1| ≤ Δ * ∫ w, osc h (g w) * Z w ∂μ := by
      rw [hM, hM1]
      beta_reduce
      rw [← integral_sub ((hEG r' r' r').integrable hμ) ((hEG r r' r).integrable hμ),
        ← integral_const_mul]
      have hoZ : Integrable (fun w => Δ * (osc h (g w) * Z w)) μ := by
        have h2 : ExpGrowth fun w => osc h (g w) := by
          refine (hge 2 zero_le_two).of_abs_le ((measurable_osc h).comp hgm) fun w => ?_
          rw [Real.abs_exp, abs_of_nonneg (osc_nonneg _ _)]
          linarith [osc_le h (g w), Real.add_one_le_exp (2 * ‖g w‖)]
        exact ((h2.mul hZG).integrable hμ).const_mul Δ
      have h1 := norm_integral_le_of_norm_le (f := fun w =>
        Real.exp (a r' * g w r' - I r' w) * η r' (ξ w + w r') * Γ w
          - Real.exp (a r * g w r' - I r w) * η r' (ξ w + w r') * Γ w) hoZ
        (Eventually.of_forall fun w => ?_)
      · rwa [Real.norm_eq_abs] at h1
      -- the exponent
      have hgi : ∀ s : Set (Icc (0 : ℝ) K), IntegrableOn (fun q => g w q) s (rhoT K ρ) := fun s =>
        (integrable_cont (g w).continuous).integrableOn
      set R := ∫ q in Ioc r r', (g w r' - g w q) ∂rhoT K ρ with hR
      have hIs : I r' w = I r w + ∫ q in Ioc r r', g w q ∂rhoT K ρ := by
        simp only [hI]
        rw [← setIntegral_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'.1)
          measurableSet_Ioc (hgi _) (hgi _), Ioc_union_Ioc_eq_Ioc htr hrr]
      have hRe : a r' * g w r' - I r' w = (a r * g w r' - I r w) + R := by
        rw [hR, integral_sub (integrable_const _).integrableOn (hgi _), setIntegral_const,
          rhoT_real_Ioc hrr, hIs, smul_eq_mul]
        ring
      have hRb : |R| ≤ Δ * osc h (g w) := by
        have h2 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := Ioc r r')
          (measure_lt_top _ _) (f := fun q => g w r' - g w q) (C := osc h (g w)) fun q hq => by
            rw [Real.norm_eq_abs]
            refine le_osc _ ?_
            have h3 : (r : ℝ) ≤ q := (show r < q from hq.1).le
            have h4 : (q : ℝ) ≤ r' := hq.2
            rw [abs_of_nonneg (sub_nonneg.2 h4), hh]
            linarith
        rw [Real.norm_eq_abs, rhoT_real_Ioc hrr] at h2
        rw [mul_comm]
        exact h2
      have ho0 := osc_nonneg h (g w)
      have hR2 : |R| ≤ 2 * ‖g w‖ :=
        (hRb.trans (mul_le_of_le_one_left ho0 hΔ1)).trans (osc_le _ _)
      rw [hRe, Real.exp_add]
      set E := Real.exp (a r * g w r' - I r w) with hE
      have hE1 : E ≤ Real.exp (2 * ‖g w‖) := Real.exp_le_exp.2 (by
        linarith [(abs_le.1 (hagb r w r')).2, (abs_le.1 (hIb r w)).1])
      have h5 : E * Real.exp R * η r' (ξ w + w r') * Γ w - E * η r' (ξ w + w r') * Γ w
          = E * (Real.exp R - 1) * η r' (ξ w + w r') * Γ w := by ring
      rw [h5, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h6 : |Real.exp R - 1| ≤ Δ * osc h (g w) * Real.exp (2 * ‖g w‖) :=
        (abs_exp_sub_one_le_mul R).trans (mul_le_mul hRb (Real.exp_le_exp.2 hR2) (Real.exp_pos _).le
          (mul_nonneg hΔ0 ho0))
      calc E * |Real.exp R - 1| * |η r' (ξ w + w r')| * |Γ w|
          ≤ Real.exp (2 * ‖g w‖) * (Δ * osc h (g w) * Real.exp (2 * ‖g w‖)) * 1 * |Γ w| := by
            gcongr
            exact bη _ _
        _ = Δ * (osc h (g w) * (|Γ w| * (Real.exp (2 * ‖g w‖) * Real.exp (2 * ‖g w‖)))) := by ring
        _ = _ := by rw [← Real.exp_add, hZ]; ring_nf
    have hpart2 : |M1 - M r| ≤ Δ * (h * ∫ w, Z2 w ∂μ) := by
      -- integrate out the increment
      set F : PathC K → ℝ → ℝ := fun v δ => Real.exp (a r * φ r' (ξ v + v r + δ) - I r v)
        * η r' (ξ v + v r + δ) * Γ v with hF
      have hξr : ∀ w, ξ (stop r w) = ξ w := (hξ.mono htr).past
      have hΓr : ∀ w, Γ (stop r w) = Γ w := past_mono htr hΓt
      have hIr : ∀ w, I r (stop r w) = I r w := by
        intro w
        simp only [hI]
        refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
        simp only [hgv, hξr, stop_apply, min_eq_left hq.2]
      have hFw : ∀ w, F (stop r w) (w r' - w r)
          = Real.exp (a r * g w r' - I r w) * η r' (ξ w + w r') * Γ w := by
        intro w
        simp only [hF, hξr, hΓr, hIr, stop_apply, min_self, hgv]
        have h1 : ξ w + w r + (w r' - w r) = ξ w + w r' := by ring
        rw [h1]
      have hym : Measurable fun p : PathC K × ℝ => ξ p.1 + p.1 r + p.2 :=
        ((hξ.meas.comp measurable_fst).add (Continuous.measurable (by fun_prop))).add measurable_snd
      have hFm : Measurable fun p : PathC K × ℝ => F p.1 p.2 := by
        have h1 : Measurable fun p : PathC K × ℝ => φ r' (ξ p.1 + p.1 r + p.2) :=
          cφ.measurable.comp (measurable_const.prodMk hym)
        have h2 : Measurable fun p : PathC K × ℝ => η r' (ξ p.1 + p.1 r + p.2) :=
          cη.measurable.comp (measurable_const.prodMk hym)
        exact (((h1.const_mul _).sub ((hIm r).comp measurable_fst)).exp.mul h2).mul
          (hΓ.1.comp measurable_fst)
      obtain ⟨h3, h4⟩ := hμ.integral_incr hrr hFm
        (((hEG r r' r).integrable hμ).congr (Eventually.of_forall fun w => (hFw w).symm))
      have h5 : M1 = ∫ w, ∫ z, F (stop r w) (√((r' : ℝ) - r) * z) ∂gaussianReal 0 1 ∂μ := by
        rw [← h4, hM1]
        exact integral_congr_ae (Eventually.of_forall fun w => (hFw w).symm)
      rw [h5, hM]
      beta_reduce
      rw [← integral_sub h3 ((hEG r r r).integrable hμ), ← integral_const_mul, ← integral_const_mul]
      have h6 := norm_integral_le_of_norm_le (f := fun w =>
        (∫ z, F (stop r w) (√((r' : ℝ) - r) * z) ∂gaussianReal 0 1)
          - Real.exp (a r * g w r - I r w) * η r (ξ w + w r) * Γ w)
        (((hZ2G.integrable hμ).const_mul h).const_mul Δ) (Eventually.of_forall fun w => ?_)
      · rwa [Real.norm_eq_abs] at h6
      set y := ξ w + w r with hy
      have h7 := hCH r r' r.2.1 hrr' r'.2.2 y
      have h8 : (∫ z, F (stop r w) (√((r' : ℝ) - r) * z) ∂gaussianReal 0 1)
          - Real.exp (a r * g w r - I r w) * η r (ξ w + w r) * Γ w
          = Real.exp (-I r w) * Γ w
            * (∫ z, Real.exp (a r * φ r' (y + √((r' : ℝ) - r) * z)) * η r' (y + √((r' : ℝ) - r) * z)
              ∂gaussianReal 0 1 - Real.exp (a r * φ r y) * η r y) := by
        rw [mul_sub, ← integral_const_mul]
        congr 1
        · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [hF, hξr, hΓr, hIr, stop_apply, min_self]
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        · rw [sub_eq_add_neg, Real.exp_add, hgv]
          ring
      rw [h8, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
      have h9 : Real.exp (-I r w) ≤ Real.exp ‖g w‖ :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (hIb r w)).1])
      have h10 : Real.exp |y| ≤ Real.exp (A + 2 * ‖w‖) := by
        refine Real.exp_le_exp.2 ((abs_add_le _ _).trans ?_)
        have h11 := w.norm_coe_le_norm r
        rw [Real.norm_eq_abs] at h11
        linarith [hA w]
      calc _ ≤ Real.exp ‖g w‖ * |Γ w| * (Δ * h * (CH * Real.exp (A + 2 * ‖w‖))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h9 (abs_nonneg _)) (h7.trans ?_)
              (abs_nonneg _) (by positivity)
            gcongr
        _ = _ := by simp only [hZ2]; ring
    calc |M r' - M r| ≤ |M r' - M1| + |M1 - M r| := abs_sub_le _ _ _
      _ ≤ Δ * ∫ w, osc h (g w) * Z w ∂μ + Δ * (h * ∫ w, Z2 w ∂μ) := add_le_add hpart1 hpart2
      _ = _ := by simp only [hω]; ring
  -- the sum over a partition
  have hfin := eq_of_steps (M := fun s => M (projIcc 0 K hK.le s)) (a := a) (s := t) (e := e) hte
    hωlim fun r r' h1 h2 h3 => by
      have hr : r ∈ Icc 0 K := ⟨t.2.1.trans h1, (h2.trans h3).trans e.2.2⟩
      have hr' : r' ∈ Icc 0 K := ⟨hr.1.trans h2, h3.trans e.2.2⟩
      have h4 := hstep ⟨r, hr⟩ ⟨r', hr'⟩ h1 h2
      rwa [projIcc_of_mem hK.le hr, projIcc_of_mem hK.le hr']
  simp only [projIcc_val] at hfin
  have hae : a e = 1 := by rw [ha, he]; exact distFun_top hsupp
  have hMe : M e = ∫ w, futW K ρ φ t e ξ w * η e (ξ w + w e) * Γ w ∂μ := by
    simp only [hM, hae, one_mul]
    rfl
  have hMt : M t = ∫ w, Real.exp (a t * φ t (ξ w + w t)) * η t (ξ w + w t) * Γ w ∂μ := by
    simp only [hM, hI, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero]
    rfl
  rw [← hMe, ← hMt, hfin]

/-- **Theorem C.1, Step 2, `D` is a martingale**, for the path after `t` with any start. -/
theorem tower_one {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {ξ Γ : PathC K → ℝ} (hξ : StartAt t ξ)
    (hΓ : ExpGrowth Γ) (hΓt : ∀ w, Γ (stop t w) = Γ w) :
    ∫ w, futW K ρ φ t e ξ w * Γ w ∂μ
      = ∫ w, Real.exp (distFun ρ t * φ t (ξ w + w t)) * Γ w ∂μ := by
  simpa using tower_of_heatStep hK hμ hsupp sol (heatStep_one hK sol) continuous_const
    (fun _ _ => by simp) he hξ hΓ hΓt

/-- **Theorem C.1, Step 2, `u(t, y_t)` is a martingale under `D`**, for the path after `t`. -/
theorem tower_u {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {ξ Γ : PathC K → ℝ} (hξ : StartAt t ξ)
    (hΓ : ExpGrowth Γ) (hΓt : ∀ w, Γ (stop t w) = Γ w) :
    ∫ w, futW K ρ φ t e ξ w * u e (ξ w + w e) * Γ w ∂μ
      = ∫ w, Real.exp (distFun ρ t * φ t (ξ w + w t)) * u t (ξ w + w t) * Γ w ∂μ :=
  tower_of_heatStep hK hμ hsupp sol (heatStep_u hK sol) sol.tailPotential.cont_u
    sol.tailPotential.abs_u_le he hξ hΓ hΓt

end Tower

/-! ### The density `D` itself -/

/-- `exp (-∫_s φ(q, y_q) ρ(dq))`, `y = ξ + w`: the weight of the times in `s`. -/
noncomputable def intW (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (s : Set (Icc (0 : ℝ) K))
    (ξ : PathC K → ℝ) (w : PathC K) : ℝ :=
  Real.exp (-∫ q in s, φ q (ξ w + w q) ∂rhoT K ρ)

/-- `D_t(w) = exp (a(t) φ(t, w_t) - ∫_[0,t] φ(q, w_q) ρ(dq))`. -/
noncomputable def densAt (K : ℝ) (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (t : Icc (0 : ℝ) K)
    (w : PathC K) : ℝ :=
  Real.exp (distFun ρ t * φ t (w t) - ∫ q in Iic t, φ q (w q) ∂rhoT K ρ)

theorem intW_past {t r : Icc (0 : ℝ) K} (htr : t ≤ r) {ξ : PathC K → ℝ} (hξ : StartAt t ξ)
    {s : Set (Icc (0 : ℝ) K)} (hs : MeasurableSet s) (hsr : ∀ q ∈ s, q ≤ r) (w : PathC K) :
    intW K ρ φ s ξ (stop r w) = intW K ρ φ s ξ w := by
  unfold intW
  congr 2
  refine setIntegral_congr_fun hs fun q hq => ?_
  simp only [(hξ.mono htr).past, stop_apply, min_eq_left (hsr q hq)]

section Density

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hK sol

omit hK [IsProbabilityMeasure ρ] in
theorem integrable_pot (x : ℝ) (w : PathC K) (s : Set (Icc (0 : ℝ) K))
    (hρ : IsFiniteMeasure (rhoT K ρ)) :
    IntegrableOn (fun q : Icc (0 : ℝ) K => φ q (x + w q)) s (rhoT K ρ) :=
  (integrable_cont (sol.tailPotential.cont_phi.comp
    (continuous_id.prodMk
        (by fun_prop : Continuous fun q : Icc (0 : ℝ) K => x + w q)))).integrableOn

include hsupp

/-- Every weight of this file has exponential growth. -/
theorem expGrowth_weight {t : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : StartAt t ξ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r : Icc (0 : ℝ) K) (s : Set (Icc (0 : ℝ) K)) :
    ExpGrowth fun w => Real.exp (c * φ r (ξ w + w r) - ∫ q in s, φ q (ξ w + w q) ∂rhoT K ρ) := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have cφ := sol.tailPotential.cont_phi
  obtain ⟨Cφ, hCφ0, hCφ⟩ := sol.exists_phi_bound hK.le
  obtain ⟨A, hA0, hA⟩ := hξ.bound
  set g : PathC K → PathC K := fun w =>
    potPath (f := fun s x => φ s x) cφ (ξ w) w with hg
  have hgm : Measurable g := (continuous_potPath cφ).measurable.comp (hξ.meas.prodMk measurable_id)
  have hgn : ∀ w, ‖g w‖ ≤ (Cφ + A) + 2 * ‖w‖ := fun w =>
    (norm_potPath_le cφ hCφ0 (fun s x => hCφ s s.2 x) _ _).trans (by linarith [hA w])
  have hgqm : Measurable fun w => g w r :=
    (Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v r)).comp hgm
  have hIm : Measurable fun w => ∫ q in s, g w q ∂rhoT K ρ :=
    (measurable_pathInt (ρ := (rhoT K ρ).restrict s) (ψ := fun _ x => x) measurable_snd).comp hgm
  refine ExpGrowth.exp_of_le ((hgqm.const_mul c).sub hIm) (A := 2 * (Cφ + A)) (c := 4) (by norm_num)
    fun w => ?_
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := rhoT K ρ) (s := s)
    (measure_lt_top _ _) (f := fun q => g w q) (C := ‖g w‖) fun q _ => (g w).norm_coe_le_norm q
  rw [Real.norm_eq_abs] at h1
  have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one)
  have h3 := (g w).norm_coe_le_norm r
  rw [Real.norm_eq_abs] at h3
  have h4 : c * g w r ≤ ‖g w‖ := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) hc0).trans
    (mul_le_of_le_one_left (norm_nonneg _) hc1)
  have h5 : c * φ r (ξ w + w r) - ∫ q in s, φ q (ξ w + w q) ∂rhoT K ρ
      = c * g w r - ∫ q in s, g w q ∂rhoT K ρ := rfl
  rw [h5]
  linarith [hgn w, (abs_le.1 h2).1]

theorem expGrowth_intW {t : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : StartAt t ξ)
    (s : Set (Icc (0 : ℝ) K)) : ExpGrowth (intW K ρ φ s ξ) := by
  have h := expGrowth_weight hK hsupp sol hξ le_rfl zero_le_one t s
  simp only [zero_mul, zero_sub] at h
  exact h

theorem expGrowth_futW {t r e : Icc (0 : ℝ) K} {ξ : PathC K → ℝ} (hξ : StartAt r ξ) :
    ExpGrowth (futW K ρ φ t e ξ) := by
  have h := expGrowth_weight hK hsupp sol hξ zero_le_one le_rfl e (Ioc t e)
  simp only [one_mul] at h
  exact h

omit hK in
/-- The weight after `t` is the weight of `(t, s]` times the weight after `s`. -/
theorem futW_split {t s e : Icc (0 : ℝ) K} (hts : t ≤ s) (hse : s ≤ e) (ξ : PathC K → ℝ)
    (w : PathC K) : futW K ρ φ t e ξ w = intW K ρ φ (Ioc t s) ξ w * futW K ρ φ s e ξ w := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hi := fun s => integrable_pot sol (ξ w) w s inferInstance
  unfold futW intW
  rw [← Real.exp_add, ← Ioc_union_Ioc_eq_Ioc hts hse, setIntegral_union (disjoint_left.2
    fun x hx hx' => not_lt.2 hx.2 hx'.1) measurableSet_Ioc (hi _) (hi _)]
  congr 1; ring

omit hK in
/-- `D` is the weight of `[0, t]` times the weight after `t`. -/
theorem dens_eq_mul {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (w : PathC K) :
    dens (rhoT K ρ) e (fun s x => φ s x) w
      = intW K ρ φ (Iic t) (fun _ => 0) w * futW K ρ φ t e (fun _ => 0) w := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hi : ∀ s, IntegrableOn (fun q : Icc (0 : ℝ) K => φ q (w q)) s (rhoT K ρ) := fun s => by
    simpa only [zero_add] using integrable_pot sol 0 w s inferInstance
  have hle : ∀ q : Icc (0 : ℝ) K, q ≤ e := fun q => by
    have h : (q : ℝ) ≤ e := by rw [he]; exact q.2.2
    exact h
  have hu : (univ : Set (Icc (0 : ℝ) K)) = Iic t ∪ Ioc t e := by
    rw [Iic_union_Ioc_eq_Iic (hle t)]
    exact (eq_univ_of_forall hle).symm
  unfold dens futW intW
  have h1 : ∫ q : Icc (0 : ℝ) K, φ q (w q) ∂rhoT K ρ = ∫ q in Iic t, φ q (w q) ∂rhoT K ρ
      + ∫ q in Ioc t e, φ q (w q) ∂rhoT K ρ := by
    rw [← setIntegral_univ, hu]
    exact setIntegral_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1) measurableSet_Ioc
      (hi _) (hi _)
  rw [← Real.exp_add]
  simp only [zero_add, h1]
  congr 1; ring

omit hK [IsProbabilityMeasure ρ] hsupp sol in
theorem densAt_eq_mul (t : Icc (0 : ℝ) K) (w : PathC K) : densAt K ρ φ t w
    = intW K ρ φ (Iic t) (fun _ => 0) w * Real.exp (distFun ρ t * φ t (0 + w t)) := by
  unfold densAt intW
  rw [← Real.exp_add]
  simp only [zero_add]
  congr 1; ring

theorem expGrowth_densAt (t : Icc (0 : ℝ) K) : ExpGrowth (densAt K ρ φ t) := by
  have h := expGrowth_weight hK hsupp sol (StartAt.zero t) (distFun_nonneg _)
    (distFun_le_one (ρ := ρ) t) t (Iic t)
  simp only [zero_add] at h
  exact h

omit hK [IsProbabilityMeasure ρ] hsupp sol in
theorem densAt_past (t : Icc (0 : ℝ) K) (w : PathC K) :
    densAt K ρ φ t (stop t w) = densAt K ρ φ t w := by
  rw [densAt_eq_mul, densAt_eq_mul,
    intW_past le_rfl (StartAt.zero t) measurableSet_Iic fun q hq => hq]
  simp

theorem expGrowth_dens {e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) :
    ExpGrowth (dens (rhoT K ρ) e fun s x => φ s x) := by
  have h := (expGrowth_intW hK hsupp sol (StartAt.zero e) (Iic e)).mul
    (expGrowth_futW (t := e) (e := e) hK hsupp sol (StartAt.zero e))
  have h2 : (dens (rhoT K ρ) e fun s x => φ s x) = fun w => intW K ρ φ (Iic e) (fun _ => 0) w
      * futW K ρ φ e e (fun _ => 0) w := funext fun w => dens_eq_mul hsupp sol he w
  rwa [h2]

variable (hμ : PathLaw K μ)
include hμ

/-- **B2: `D` is a martingale.** `E[D G] = E[D_t G]` for every functional `G` of the path up to `t`
of exponential growth. -/
theorem dens_tower {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {G : PathC K → ℝ} (hG : ExpGrowth G)
    (hGt : ∀ w, G (stop t w) = G w) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * G w ∂μ = ∫ w, densAt K ρ φ t w * G w ∂μ := by
  have hL := expGrowth_intW hK hsupp sol (StartAt.zero t) (Iic t)
  have h := tower_one hK hμ hsupp sol he (StartAt.zero t) (hL.mul hG) fun w => by
    rw [hGt, intW_past le_rfl (StartAt.zero t) measurableSet_Iic fun q hq => hq]
  calc _ = ∫ w, futW K ρ φ t e (fun _ => 0) w * (intW K ρ φ (Iic t) (fun _ => 0) w * G w) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [dens_eq_mul hsupp sol (t := t) he]; ring
    _ = _ := h
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [densAt_eq_mul]; ring

/-- **B2 for `u`:** `E[D u(K, w_K) G] = E[D_t u(t, w_t) G]` for every `G` of the path up to `t`. -/
theorem dens_tower_u {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) {G : PathC K → ℝ} (hG : ExpGrowth G)
    (hGt : ∀ w, G (stop t w) = G w) :
    ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * u e (w e) * G w ∂μ
      = ∫ w, densAt K ρ φ t w * u t (w t) * G w ∂μ := by
  have hL := expGrowth_intW hK hsupp sol (StartAt.zero t) (Iic t)
  have h := tower_u hK hμ hsupp sol he (StartAt.zero t) (hL.mul hG) fun w => by
    rw [hGt, intW_past le_rfl (StartAt.zero t) measurableSet_Iic fun q hq => hq]
  calc _ = ∫ w, futW K ρ φ t e (fun _ => 0) w * u e (0 + w e)
          * (intW K ρ φ (Iic t) (fun _ => 0) w * G w) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [dens_eq_mul hsupp sol (t := t) he, zero_add]; ring
    _ = _ := h
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [densAt_eq_mul, zero_add]; ring

omit hK [IsProbabilityMeasure ρ] hsupp sol hμ in
theorem comap_stop_le {s t : Icc (0 : ℝ) K} (hst : s ≤ t) :
    MeasurableSpace.comap (stop s) (inferInstance : MeasurableSpace (PathC K))
      ≤ MeasurableSpace.comap (stop t) inferInstance := by
  have h : (stop s : PathC K → PathC K) = stop s ∘ stop t := funext fun w => (stop_stop hst w).symm
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (continuous_stop s).measurable.comap_le

/-- The filtration of the path: at time `t` it is generated by the path stopped at `t`. -/
def pastFiltration (K : ℝ) :
    Filtration (Icc (0 : ℝ) K) (inferInstance : MeasurableSpace (PathC K)) where
  seq t := MeasurableSpace.comap (stop t) inferInstance
  mono' _ _ hst := comap_stop_le hst
  le' t := (continuous_stop t).measurable.comap_le

/-- **B2 in the language of Mathlib:** `(D_t)` is a martingale for the filtration of the path. -/
theorem martingale_densAt : Martingale (densAt K ρ φ) (pastFiltration K) μ := by
  classical
  have := hμ.wiener.prob
  have hms : ∀ t, StronglyMeasurable[pastFiltration K t] (densAt K ρ φ t) := by
    intro t
    have h1 : densAt K ρ φ t = densAt K ρ φ t ∘ stop t :=
      funext fun w => (densAt_past t w).symm
    rw [h1]
    exact ((expGrowth_densAt hK hsupp sol t).1.comp (comap_measurable (stop t))).stronglyMeasurable
  refine ⟨hms, fun t s hts => ?_⟩
  have hi := fun r => (expGrowth_densAt hK hsupp sol r).integrable hμ
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pastFiltration K).le t) (hi s)
    (fun A _ _ => (hi t).integrableOn) (fun A hA _ => ?_) (hms t).aestronglyMeasurable).symm
  obtain ⟨A', hA', rfl⟩ := hA
  have hA2 : MeasurableSet (stop t ⁻¹' A') := (continuous_stop t).measurable hA'
  set G : PathC K → ℝ := (stop t ⁻¹' A').indicator fun _ => 1 with hG
  have hGg : ExpGrowth G := ExpGrowth.of_bounded (measurable_const.indicator hA2) (M := 1) fun w =>
      by
    rw [hG, indicator_apply]; split_ifs <;> simp
  have hGt : ∀ w, G (stop t w) = G w := fun w => by
    simp only [hG, indicator_apply, mem_preimage, stop_stop le_rfl]
  have hset : ∀ F : PathC K → ℝ, ∫ w in stop t ⁻¹' A', F w ∂μ = ∫ w, F w * G w ∂μ := fun F => by
    rw [← integral_indicator hA2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hG, indicator_apply]
    split_ifs <;> simp
  rw [hset, hset, ← dens_tower hK hsupp sol hμ (e := ⟨K, hK.le, le_rfl⟩) rfl hGg hGt,
    ← dens_tower hK hsupp sol hμ (e := ⟨K, hK.le, le_rfl⟩) rfl hGg (past_mono hts hGt)]

end Density

end KacSpinGlass.General
