-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityPair

/-!
# Two temperatures: the conditional mean of a function of two fields, given both arrays

`TwoTemp.exists_pair_fun`: for a continuous function `g` of exponential growth the conditional mean
of `g(Y₁, Y₂)`, given both arrays, is a Borel function of the overlap of the two labels.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- The overlap of the two references of type `a`. -/
def refOverlap (X : S → TArr) (a : Bool) (s : S) : ℝ := X s (a, 0) (a, 1)

theorem TwoTemp.meas_ref (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) :
    Measurable (refOverlap X a) :=
  (measurable_tentry _ _).comp h.measX

/-! ## Polynomials -/

/-- A function of the overlap with the right integrals is the conditional mean. -/
theorem TwoTemp.condOn_of_fun (h : TwoTemp β μ Q c₁ P X U M) {a : Bool} {W : S → ℝ}
    (hW : Integrable W P) {k : ℝ → ℝ} (hk : Measurable k)
    (hki : Integrable (fun s => k (refOverlap X a s)) P)
    (he : ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) →
      ∫ s, Φ (X s, U s) * W s ∂P = ∫ s, Φ (X s, U s) * k (refOverlap X a s) ∂P) :
    CondOn P X U (refOverlap X a) W := by
  have := h.prob
  have h1 := condMean_eq_of_forall (h.meas_ref a) hW hk hki fun φ hφ hb =>
    he (fun R => φ (R.1 (a, 0) (a, 1))) (hφ.comp ((measurable_tentry _ _).comp measurable_fst))
      (hb.imp fun _ hB _ => hB _)
  refine ⟨hW, fun Φ hΦ hb => (he Φ hΦ hb).trans (integral_congr_ae (h1.mono fun s hs => ?_))⟩
  simp only [← hs]

theorem TwoTemp.condOn_monomial (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) (p q : ℕ) :
    CondOn P X U (refOverlap X a) fun s => M s (a, 0) ^ p * M s (a, 1) ^ q := by
  have := h.prob
  obtain ⟨k, hk, ⟨B, hB⟩, he⟩ := h.pairs a p q
  have hm : Measurable fun s => M s (a, 0) ^ p * M s (a, 1) ^ q :=
    ((h.meas_M _).pow_const p).mul ((h.meas_M _).pow_const q)
  refine h.condOn_of_fun (Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun s => ?_)) hk (Integrable.of_bound
    (hk.comp (h.meas_ref a)).aestronglyMeasurable B (Eventually.of_forall fun s => hB _))
    fun Φ hΦ hb => he Φ hΦ hb 0 1 zero_ne_one
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (h.bound _ _).le)
    (pow_le_one₀ (abs_nonneg _) (h.bound _ _).le) (by positivity) zero_le_one).trans_eq (one_mul 1)

/-! ## Continuous functions of the magnetizations -/

section Compact

/-- The square `[-1, 1]²`. -/
abbrev MagSquare : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The two magnetizations as a point of the square. -/
noncomputable def TwoTemp.magPoint (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) (s : S) : MagSquare :=
  (⟨M s (a, 0), abs_le.1 (h.bound _ _).le⟩, ⟨M s (a, 1), abs_le.1 (h.bound _ _).le⟩)

theorem TwoTemp.meas_magPoint (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) :
    Measurable (h.magPoint a) :=
  (h.meas_M _).subtype_mk.prodMk (h.meas_M _).subtype_mk

/-- The coordinates of the square. -/
def magCoord₁ : C(MagSquare, ℝ) := ⟨fun m => m.1, by fun_prop⟩

/-- The coordinates of the square. -/
def magCoord₂ : C(MagSquare, ℝ) := ⟨fun m => m.2, by fun_prop⟩

theorem magCoord_separates (m m' : MagSquare) (hm : m ≠ m') :
    ∃ f ∈ Submonoid.closure {magCoord₁, magCoord₂}, f m ≠ f m' := by
  by_cases h1 : m.1 = m'.1
  · refine ⟨magCoord₂, Submonoid.subset_closure (by simp), fun h2 => hm ?_⟩
    exact Prod.ext h1 (Subtype.ext h2)
  · exact ⟨magCoord₁, Submonoid.subset_closure (by simp), fun h2 => h1 (Subtype.ext h2)⟩

theorem TwoTemp.condOn_span (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) {f : C(MagSquare, ℝ)}
    (hf : f ∈ Submodule.span ℝ
      ((Submonoid.closure {magCoord₁, magCoord₂} : Submonoid C(MagSquare, ℝ)) :
        Set C(MagSquare, ℝ))) :
    CondOn P X U (refOverlap X a) fun s => f (h.magPoint a s) := by
  have := h.prob
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hf
    exact h.condOn_monomial a p q
  | zero => exact CondOn.zero
  | add f g _ _ h1 h2 => exact h1.add h.meas_pair h2
  | smul c f _ h1 => exact h1.const_mul c

theorem TwoTemp.integrable_mag (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) (f : C(MagSquare, ℝ)) :
    Integrable (fun s => f (h.magPoint a s)) P := by
  have := h.prob
  exact integrable_comp_of_compact
    (f.continuous.measurable.comp (h.meas_magPoint a)).aestronglyMeasurable

theorem TwoTemp.condOn_continuous (h : TwoTemp β μ Q c₁ P X U M) (a : Bool)
    (f : C(MagSquare, ℝ)) : CondOn P X U (refOverlap X a) fun s => f (h.magPoint a s) := by
  have := h.prob
  refine CondOn.of_approx h.meas_pair (h.integrable_mag a f) fun ε hε => ?_
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1
    (mem_closure_span_of_separates magCoord_separates f) ε hε
  refine ⟨_, h.condOn_span a hg, ?_⟩
  have h1 : ∫ s, |f (h.magPoint a s) - g (h.magPoint a s)| ∂P ≤ ∫ _, ε ∂P := by
    refine integral_mono ((h.integrable_mag a f).sub (h.integrable_mag a g)).abs
      (integrable_const _) fun s => ?_
    exact ((ContinuousMap.dist_apply_le_dist _).trans hd.le :
      dist (f (h.magPoint a s)) (g (h.magPoint a s)) ≤ ε)
  simpa using h1

end Compact

/-! ## Functions of the fields -/

section Fields

theorem continuousAt_artanh {x : ℝ} (hx : |x| < 1) : ContinuousAt Real.artanh x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have h3 : (1 - x) ≠ 0 := by linarith
  have h4 : √((1 + x) / (1 - x)) ≠ 0 :=
    (Real.sqrt_pos_of_pos (div_pos (by linarith) (by linarith))).ne'
  unfold Real.artanh
  exact ((((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
    h3).sqrt).log h4)

theorem continuous_artanh_clipAt {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) :
    Continuous fun x => Real.artanh (clipAt t x) :=
  continuous_iff_continuousAt.2 fun x =>
    (continuousAt_artanh ((abs_clipAt_le h0 x).trans_lt ht)).comp (continuous_clipAt t).continuousAt

theorem abs_artanh_mono {x y : ℝ} (h : |x| ≤ |y|) (hy : |y| < 1) :
    |Real.artanh x| ≤ |Real.artanh y| := by
  have h1 : ∀ z : ℝ, |z| < 1 → |Real.artanh z| = Real.artanh |z| := fun z hz => by
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.artanh_nonneg h0)]
    · rw [abs_of_nonpos h0, abs_of_nonpos (Real.artanh_nonpos h0), artanh_neg_of_abs_lt hz]
  rw [h1 x (h.trans_lt hy), h1 y hy]
  exact Real.artanh_le_artanh (by linarith [abs_nonneg x]) hy h

/-- A continuous function of the fields of two references, cut off near `±1`. -/
noncomputable def cutFun (g : ℝ × ℝ → ℝ) (hg : Continuous g) (t : ℝ) (h0 : 0 ≤ t) (ht : t < 1) :
    C(MagSquare, ℝ) :=
  ⟨fun m => g (Real.artanh (clipAt t m.1), Real.artanh (clipAt t m.2)),
    hg.comp (((continuous_artanh_clipAt h0 ht).comp (by fun_prop)).prodMk
      ((continuous_artanh_clipAt h0 ht).comp (by fun_prop)))⟩

theorem one_sub_inv_mem (n : ℕ) : 0 ≤ 1 - ((n : ℝ) + 1)⁻¹ ∧ 1 - ((n : ℝ) + 1)⁻¹ < 1 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  exact ⟨by linarith, by linarith [inv_pos.2 h1]⟩

theorem eventually_clipAt_eq {x : ℝ} (hx : |x| < 1) :
    ∀ᶠ n : ℕ in atTop, clipAt (1 - ((n : ℝ) + 1)⁻¹) x = x := by
  have h1 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) := by
    simpa only [one_div] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h1
  exact (h1.eventually (lt_mem_nhds hx)).mono fun n hn => clipAt_of_abs_le hn.le

theorem TwoTemp.dom_pair (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ y, |g y| ≤ C * Real.exp (c * (|y.1| + |y.2|))) :
    FieldDom P M fun s => g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1))) := by
  refine ⟨(hg.measurable.comp ((h.meas_field _).prodMk (h.meas_field _))).aestronglyMeasurable,
    C, c, {(a, 0), (a, 1)}, hC, hc, Eventually.of_forall fun s => ?_⟩
  rw [Finset.sum_pair (by simp)]
  exact hb _

theorem TwoTemp.tendsto_cut (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ y, |g y| ≤ C * Real.exp (c * (|y.1| + |y.2|))) :
    Tendsto (fun n : ℕ => ∫ s, |g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1)))
      - cutFun g hg _ (one_sub_inv_mem n).1 (one_sub_inv_mem n).2 (h.magPoint a s)| ∂P)
      atTop (𝓝 0) := by
  have hi := (h.dom_pair a hg hC hc hb).integrable h
  have hD : FieldDom P M fun s => C * Real.exp (c *
      (|Real.artanh (M s (a, 0))| + |Real.artanh (M s (a, 1))|)) :=
    h.dom_pair a (g := fun y => C * Real.exp (c * (|y.1| + |y.2|))) (by fun_prop) hC hc
      fun y => (abs_of_nonneg (by positivity)).le
  have key := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) s => |g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1)))
      - cutFun g hg _ (one_sub_inv_mem n).1 (one_sub_inv_mem n).2 (h.magPoint a s)|)
    (f := fun _ => 0) (fun s => 2 * (C * Real.exp (c *
      (|Real.artanh (M s (a, 0))| + |Real.artanh (M s (a, 1))|))))
    (fun n => (hi.sub (h.integrable_mag a _)).abs.aestronglyMeasurable)
    ((hD.integrable h).const_mul 2) (fun n => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => ?_)
  · simpa using key
  · rw [Real.norm_eq_abs, abs_abs, two_mul]
    refine (abs_sub _ _).trans (add_le_add (hb _) ((hb _).trans ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (add_le_add ?_ ?_) hc)) hC
    · exact abs_artanh_mono (abs_clipAt_le_abs (one_sub_inv_mem n).1 _) (h.bound _ _)
    · exact abs_artanh_mono (abs_clipAt_le_abs (one_sub_inv_mem n).1 _) (h.bound _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_clipAt_eq (h.bound s (a, 0)),
      eventually_clipAt_eq (h.bound s (a, 1))] with n h1 h2
    change 0 = |_ - g (Real.artanh (clipAt _ (M s (a, 0))), Real.artanh (clipAt _ (M s (a, 1))))|
    rw [h1, h2, sub_self, abs_zero]

/-- **Functions of the fields of two references.** The conditional mean of `g(Y₁, Y₂)`, given both
arrays, is a Borel function of the overlap of the two labels. -/
theorem TwoTemp.exists_pair_fun (h : TwoTemp β μ Q c₁ P X U M) (a : Bool) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ y, |g y| ≤ C * Real.exp (c * (|y.1| + |y.2|))) :
    ∃ k : ℝ → ℝ, Measurable k ∧ Integrable (fun s => k (refOverlap X a s)) P ∧
      ∀ Φ : TArr × TArr → ℝ, ArrTest P X U Φ →
        ∫ s, Φ (X s, U s) * g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1))) ∂P
          = ∫ s, Φ (X s, U s) * k (refOverlap X a s) ∂P := by
  have := h.prob
  have h1 : CondOn P X U (refOverlap X a)
      fun s => g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1))) := by
    refine CondOn.of_approx h.meas_pair ((h.dom_pair a hg hC hc hb).integrable h) fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((h.tendsto_cut a hg hC hc hb).eventually (ge_mem_nhds hε)).exists
    exact ⟨_, h.condOn_continuous a _, hn⟩
  obtain ⟨k, hk, he⟩ := exists_condMean_fun (P := P) (refOverlap X a)
    fun s => g (Real.artanh (M s (a, 0)), Real.artanh (M s (a, 1)))
  refine ⟨k, hk, he ▸ integrable_condExp, fun Φ hΦ => ?_⟩
  obtain ⟨Ψ, hm, hbd, hae, -⟩ := hΦ.exists_bdd
  have h2 := h1.2 Ψ hm hbd
  rw [he] at h2
  refine (integral_congr_ae (hae.mono fun s hs => ?_)).trans (h2.trans
    (integral_congr_ae (hae.mono fun s hs => ?_)))
  · simp only [hs]
  · simp only [hs]

end Fields

end KacSpinGlass.Limit
