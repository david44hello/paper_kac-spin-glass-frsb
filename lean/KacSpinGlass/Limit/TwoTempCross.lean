-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempCrossMean
public import KacSpinGlass.Limit.TwoTempCrossSign

/-!
# Two temperatures: the cross overlaps vanish

If the overlap `X` of a label of the first and a label of the second type were not `0` with positive
probability, then there would be a level `q > 0`, an event of positive probability and two large
families of labels, one of each type, with signs, so that on the event all signed overlaps within a
type are close to `q` and all signed overlaps `U` between the types are not smaller. The means of
the magnetizations of the two families are then close in mean square, so the moments `c₁ false p q`
and `c₁ true p q` agree for all `p`, against the assumption.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- On an event with two such families the moments of the two types are close. -/
theorem TwoTemp.abs_moment_sub_le (h : TwoTemp β μ Q c₁ P X U M) {p k : ℕ} (hk : 0 < k)
    {q η lo hi θ l : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi) (hl : 0 < l)
    (hlq : q - η < lo) (hhq : hi ≤ q + η) (hsmall : 2 / k + 2 * (hi - lo) ≤ l ^ 2)
    (hgroup : ∀ a, ∀ (t : Fin p → ℕ), Function.Injective t → ∀ e : Fin p → Bool,
      ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → ∀ i j, i ≠ j →
        |spin (e i) * spin (e j) * R.1 (a, t i) (a, t j) - q| < η) →
      |∫ s, Φ (X s, U s) * ((∏ i, spin (e i) * M s (a, t i)) - c₁ a p q) ∂P|
        ≤ θ * ∫ s, Φ (X s, U s) ∂P)
    (t : Bool → Fin p × Fin k → ℕ) (ht : ∀ a, Function.Injective (t a))
    (e : Bool → Fin p × Fin k → Bool) (hpos : P {s | FamilyCond lo hi t e (X s, U s)} ≠ 0) :
    |c₁ false p q - c₁ true p q| ≤ 2 * θ + p * l := by
  classical
  have := h.prob
  have hD := measurableSet_familyCond lo hi t e
  let Φ : TArr × TArr → ℝ := {R | FamilyCond lo hi t e R}.indicator fun _ => 1
  have hΦm : Measurable Φ := measurable_const.indicator hD
  have hΦ0 : ∀ R, 0 ≤ Φ R := fun R => indicator_nonneg (fun _ _ => zero_le_one) R
  have hΦ1 : ∀ R, Φ R ≤ 1 := fun R => indicator_le_self' (fun _ _ => zero_le_one) R
  have hΦb : ∃ B, ∀ R, |Φ R| ≤ B := ⟨1, fun R => by rw [abs_of_nonneg (hΦ0 R)]; exact hΦ1 R⟩
  have hΦne : ∀ R, Φ R ≠ 0 → FamilyCond lo hi t e R := fun R hR => by
    by_contra hR'
    exact hR (indicator_of_notMem (show R ∉ {R | FamilyCond lo hi t e R} from hR') _)
  have hXU : Measurable fun s => (X s, U s) := h.measX.prodMk h.measU
  let w : S → ℝ := fun s => Φ (X s, U s)
  have hw : Measurable w := hΦm.comp hXU
  have hw0 : ∀ s, 0 ≤ w s := fun s => hΦ0 _
  have hw1 : ∀ s, w s ≤ 1 := fun s => hΦ1 _
  have hmass : 0 < ∫ s, w s ∂P := by
    have h1 : w = {s | FamilyCond lo hi t e (X s, U s)}.indicator fun _ => 1 := rfl
    have h2 : MeasurableSet {s | FamilyCond lo hi t e (X s, U s)} := hXU hD
    rw [h1, integral_indicator_const _ h2, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos hpos (measure_ne_top _ _)
  let N : Bool → Fin p × Fin k → S → ℝ := fun a i s => spin (e a i) * M s (a, t a i)
  have hNm : ∀ a i, Measurable (N a i) := fun a i => (h.measurable_M _).const_mul _
  have hspin : ∀ b : Bool, |spin b| = 1 := fun b => by cases b <;> simp [spin]
  have hN : ∀ a i s, |N a i s| ≤ 1 := fun a i s => by
    rw [abs_mul, hspin, one_mul]
    exact (h.bound s _).le
  -- the correlation of two spins is the overlap
  have hcorr : ∀ (a a' : Bool) (i j : Fin p × Fin k), (a, t a i) ≠ (a', t a' j) →
      ∫ s, w s * (N a i s * N a' j s) ∂P =
        ∫ s, w s * (spin (e a i) * spin (e a' j) * U s (a, t a i) (a', t a' j)) ∂P := by
    intro a a' i j hne
    have h1 := h.site Φ hΦm hΦb _ _ hne
    have h2 := congrArg (fun r => spin (e a i) * spin (e a' j) * r) h1
    simp only [← integral_const_mul] at h2
    refine (integral_congr_ae (Eventually.of_forall fun s => ?_)).trans
      (h2.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)))
    · simp only [w, N]
      ring
    · simp only [w]
      ring
  have hUi : ∀ (a a' : Bool) (i j : Fin p × Fin k), Integrable (fun s =>
      w s * (spin (e a i) * spin (e a' j) * U s (a, t a i) (a', t a' j))) P := by
    intro a a' i j
    refine Integrable.of_bound (hw.mul ((h.measurable_U _ _).const_mul _)).aestronglyMeasurable 1 ?_
    filter_upwards [h.ae_abs_U_le] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_spin_mul_spin_mul, abs_of_nonneg (hw0 s)]
    exact mul_le_one₀ (hw1 s) (abs_nonneg _) (hs _ _)
  have hwi := integrable_weight (P := P) hw hw0 hw1
  have key := abs_sub_le_of_blocks (P := P) (θ := θ) (c := fun a => c₁ a p q) hw hw0 hw1 hk hNm hN
    hhi hl hsmall ?_ ?_ ?_
  · exact le_of_mul_le_mul_right key hmass
  · -- within a type
    intro a i j hij
    rw [hcorr a a i j (fun h1 => hij (ht a (Prod.ext_iff.1 h1).2)), ← integral_const_mul]
    refine integral_mono_ae (hUi a a i j) (hwi.const_mul _) ?_
    filter_upwards [h.same] with s hs
    change w s * _ ≤ hi * w s
    rw [mul_comm hi]
    by_cases hR : w s = 0
    · simp [hR]
    · refine mul_le_mul_of_nonneg_left ?_ (hw0 s)
      rw [hs]
      exact ((hΦne _ hR).1 a i j hij).2.le
  · -- between the types
    intro i j
    rw [hcorr false true i j (fun h1 => by simpa using (Prod.ext_iff.1 h1).1), ← integral_const_mul]
    refine integral_mono (hwi.const_mul _) (hUi false true i j) fun s => ?_
    change lo * w s ≤ w s * _
    rw [mul_comm lo]
    by_cases hR : w s = 0
    · simp [hR]
    · exact mul_le_mul_of_nonneg_left ((hΦne _ hR).2 i j) (hw0 s)
  · -- one label from each block
    intro a τ
    refine hgroup a (fun b => t a (b, τ b)) (fun b b' hb => (Prod.ext_iff.1 (ht a hb)).1)
      (fun b => e a (b, τ b)) Φ hΦm ⟨1, hΦ1⟩ hΦ0 fun R hR b b' hb => ?_
    have h1 := (hΦne R hR).1 a (b, τ b) (b', τ b') fun h2 => hb (Prod.ext_iff.1 h2).1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2]

/-- If the scalar laws of the two temperatures differ at every level, then the overlap `X` of two
labels of different types is `0`. -/
theorem TwoTemp.cross_eq_zero (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    (hμ : ∀ a, IsProbabilityMeasure (μ a)) (hsupp : ∀ a, (μ a).support = Icc 0 (Q a))
    (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a))
    (hdet : ∀ q ∈ Ioc (0 : ℝ) 1, ∃ p : ℕ, 1 ≤ p ∧ c₁ false p q ≠ c₁ true p q) :
    ∀ᵐ s ∂P, X s (false, 0) (true, 0) = 0 := by
  by_contra hcon
  -- a lower bound for `U` on an event of positive probability
  obtain ⟨u, hu, hev⟩ : ∃ u : ℝ, 0 < u ∧
      ¬ ∀ᵐ s ∂P, ¬ (X s (false, 0) (true, 0) ≠ 0 ∧ u ≤ |U s (false, 0) (true, 0)|) := by
    by_contra hno
    push Not at hno
    refine hcon ?_
    have h1 : ∀ᵐ s ∂P, ∀ n : ℕ, ¬ (X s (false, 0) (true, 0) ≠ 0 ∧
        1 / ((n : ℝ) + 1) ≤ |U s (false, 0) (true, 0)|) :=
      ae_all_iff.2 fun n => by
        have := hno (1 / ((n : ℝ) + 1)) (by positivity)
        filter_upwards [this] with s hs hs'
        exact absurd hs'.2 (not_le.2 (hs hs'.1))
    filter_upwards [h1, h.U_ne_zero hβ hQ hμ hsupp hμQ] with s hs hs0
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (hs0 hx))
    exact hs n ⟨hx, hn.le⟩
  -- the level
  let q : ℝ := min (min (Q false) (Q true)) u / 2
  have hq0 : 0 < min (min (Q false) (Q true)) u := lt_min (lt_min (hQ false).1 (hQ true).1) hu
  have hq : 0 < q := half_pos hq0
  have hqQ : ∀ a, 2 * q ≤ Q a := fun a => by
    have h1 : 2 * q = min (min (Q false) (Q true)) u := by simp only [q]; ring
    rw [h1]
    cases a
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hqu : 2 * q ≤ u := by
    have h1 : 2 * q = min (min (Q false) (Q true)) u := by simp only [q]; ring
    rw [h1]
    exact min_le_right _ _
  have hq1 : 2 * q < 1 := (hqQ false).trans_lt (hQ false).2
  obtain ⟨p, hp, hne⟩ := hdet q ⟨hq, by linarith⟩
  refine hne (eq_of_abs_sub_nonpos ?_)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  -- the accuracies
  let θ : ℝ := ε / 4
  let l : ℝ := ε / (2 * p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hθ : 0 < θ := by positivity
  have hl : 0 < l := by positivity
  choose η hη hgroup using fun a => h.group a p hp q ⟨hq.le, by linarith⟩ θ hθ
  let δ : ℝ := min (min (η false) (η true)) (min q (l ^ 2 / 8))
  have hδ : 0 < δ := lt_min (lt_min (hη false) (hη true)) (lt_min hq (by positivity))
  have hδη : ∀ a, δ ≤ η a := fun a => by
    cases a
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδq : δ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hδl : δ ≤ l ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / l ^ 2)
  have hk0 : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 4 / l ^ 2).trans hk
  have hkl : 2 / (k : ℝ) ≤ l ^ 2 / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [div_le_iff₀ hk0]
    linarith
  -- one pair of families has positive probability
  have hfam := h.exists_families hβ hQ hμ hsupp hμQ (lo := q - δ / 2) (hi := q + δ / 2)
    (by linarith) (by linarith) (by linarith) (fun a => by linarith [hqQ a])
    (κ := Fin p × Fin k) (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding)
  obtain ⟨t, e, ht, hpos⟩ : ∃ (t : Bool → Fin p × Fin k → ℕ) (e : Bool → Fin p × Fin k → Bool),
      (∀ a, Function.Injective (t a)) ∧
        P {s | FamilyCond (q - δ / 2) (q + δ / 2) t e (X s, U s)} ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hev ?_
    have h1 : ∀ᵐ s ∂P, ∀ (t : Bool → Fin p × Fin k → ℕ) (e : Bool → Fin p × Fin k → Bool),
        (∀ a, Function.Injective (t a)) →
          ¬ FamilyCond (q - δ / 2) (q + δ / 2) t e (X s, U s) := by
      refine ae_all_iff.2 fun t => ae_all_iff.2 fun e => ?_
      by_cases ht : ∀ a, Function.Injective (t a)
      · have h2 := measure_eq_zero_iff_ae_notMem.1 (hno t e ht)
        filter_upwards [h2] with s hs _
        exact hs
      · exact Eventually.of_forall fun s h2 => absurd h2 ht
    filter_upwards [h1, hfam] with s hs hs' ⟨hx, hU⟩
    obtain ⟨t, e, ht, hc⟩ := hs' hx (by linarith)
    exact hs t e ht hc
  have hfin := h.abs_moment_sub_le (p := p) (k := k) (by exact_mod_cast hk0) (q := q) (η := δ)
    (lo := q - δ / 2) (hi := q + δ / 2) (θ := θ) (l := l) (by linarith) (by linarith) hl
    (by linarith) (by linarith) (by linarith)
    (fun a t ht e Φ h1 h2 h3 h4 => hgroup a t ht e Φ h1 h2 h3 fun R hR i j hij =>
      (h4 R hR i j hij).trans_le (hδη a)) t ht e hpos
  refine hfin.trans (le_of_eq ?_)
  simp only [θ, l]
  field_simp
  ring

end KacSpinGlass.Limit
