-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityTools
public import KacSpinGlass.Limit.QuenchedRandomLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Two temperatures: functions of the fields of the two references

`TwoTemp.exists_pair_fun`: for a continuous function `g` of exponential growth there is a Borel
function `k` with `E[Φ(X, U) g(Y₁, Y₂)] = E[Φ(X, U) k(r)]` for all test functions `Φ`, where
`Y₁, Y₂` are the fields of two labels of the same type and `r` is their overlap.

Proof. For polynomials in the magnetizations this is the field `pairs`. The class of functions `W`
with `E[Φ W] = E[Φ E[W | r]]` for all `Φ` is linear and closed in `L¹`; it contains the continuous
functions of the magnetizations by the Stone–Weierstrass theorem, and `g` by truncation.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## Conditional means as functions -/

section CondMean

variable {S : Type*} [mS : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {r : S → ℝ}

theorem comap_le_of_measurable (hr : Measurable r) :
    (inferInstance : MeasurableSpace ℝ).comap r ≤ mS := hr.comap_le

/-- The conditional mean given `r` is a Borel function of `r`. -/
theorem exists_condMean_fun (r : S → ℝ) (W : S → ℝ) : ∃ k : ℝ → ℝ, Measurable k ∧
    P[W | (inferInstance : MeasurableSpace ℝ).comap r] = fun s => k (r s) := by
  obtain ⟨k, hk, he⟩ := (stronglyMeasurable_condExp (μ := P) (f := W)
    (m := (inferInstance : MeasurableSpace ℝ).comap r)).measurable.exists_eq_measurable_comp
  exact ⟨k, hk, he⟩

/-- The defining property, for bounded functions of `r`. -/
theorem integral_mul_condMean (hr : Measurable r) {W : S → ℝ} (hW : Integrable W P) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    ∫ s, φ (r s) * P[W | (inferInstance : MeasurableSpace ℝ).comap r] s ∂P
      = ∫ s, φ (r s) * W s ∂P := by
  have hm := comap_le_of_measurable hr
  have h1 : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap r] fun s => φ (r s) :=
    (hφ.comp (comap_measurable r)).stronglyMeasurable
  have h2 := condExp_stronglyMeasurable_mul_of_bound hm h1 hW B
    (Eventually.of_forall fun s => hB (r s))
  rw [← integral_condExp hm (f := fun s => φ (r s) * W s)]
  exact (integral_congr_ae h2).symm

/-- `k(r)` is the conditional mean if it has the same integrals with functions of `r`. -/
theorem condMean_eq_of_forall (hr : Measurable r) {W : S → ℝ} (hW : Integrable W P) {k : ℝ → ℝ}
    (hk : Measurable k) (hki : Integrable (fun s => k (r s)) P)
    (h : ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      ∫ s, φ (r s) * W s ∂P = ∫ s, φ (r s) * k (r s) ∂P) :
    (fun s => k (r s)) =ᵐ[P] P[W | (inferInstance : MeasurableSpace ℝ).comap r] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (comap_le_of_measurable hr) hW
    (fun _ _ _ => hki.integrableOn) ?_ (hk.comp (comap_measurable r)).aestronglyMeasurable
  rintro _ ⟨T, hT, rfl⟩ -
  have h1 := h (T.indicator 1) (measurable_one.indicator hT) ⟨1, fun x => by
    by_cases hx : x ∈ T <;> simp [hx]⟩
  have h2 : ∀ V : S → ℝ, ∫ s, T.indicator 1 (r s) * V s ∂P = ∫ s in r ⁻¹' T, V s ∂P := fun V => by
    rw [← integral_indicator (hr hT)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hx : r s ∈ T <;> simp [Set.indicator, hx]
  rw [h2, h2] at h1
  exact h1.symm

end CondMean

/-! ## Functions with a conditional mean that depends only on the overlap -/

section PairClass

variable {S : Type*} [mS : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {X U : S → TArr} {r : S → ℝ}

/-- `E[Φ W] = E[Φ E[W | r]]` for all bounded `Φ`. -/
def CondOn (P : Measure S) (X U : S → TArr) (r : S → ℝ) (W : S → ℝ) : Prop :=
  Integrable W P ∧ ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) →
    ∫ s, Φ (X s, U s) * W s ∂P
      = ∫ s, Φ (X s, U s) * P[W | (inferInstance : MeasurableSpace ℝ).comap r] s ∂P

theorem integrable_arr_mul (hZ : Measurable fun s => (X s, U s)) {Φ : TArr × TArr → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) {W : S → ℝ} (hW : Integrable W P) :
    Integrable (fun s => Φ (X s, U s) * W s) P :=
  hW.bdd_mul (hΦ.comp hZ).aestronglyMeasurable (Eventually.of_forall fun _ => hB _)

theorem CondOn.zero : CondOn P X U r fun _ => 0 := by
  refine ⟨integrable_zero _ _ _, fun Φ _ _ => ?_⟩
  have h1 : P[(fun _ => 0 : S → ℝ) | (inferInstance : MeasurableSpace ℝ).comap r] = 0 :=
    condExp_zero
  rw [h1]; simp

theorem CondOn.add (hZ : Measurable fun s => (X s, U s)) {W W' : S → ℝ} (h : CondOn P X U r W)
    (h' : CondOn P X U r W') : CondOn P X U r fun s => W s + W' s := by
  refine ⟨h.1.add h'.1, fun Φ hΦ hb => ?_⟩
  obtain ⟨B, hB⟩ := hb
  have h1 := condExp_add h.1 h'.1 ((inferInstance : MeasurableSpace ℝ).comap r)
  have h2 : ∫ s, Φ (X s, U s) *
      P[(fun s => W s + W' s) | (inferInstance : MeasurableSpace ℝ).comap r] s ∂P
      = ∫ s, (Φ (X s, U s) * P[W | (inferInstance : MeasurableSpace ℝ).comap r] s
        + Φ (X s, U s) * P[W' | (inferInstance : MeasurableSpace ℝ).comap r] s) ∂P := by
    refine integral_congr_ae (h1.mono fun s hs => ?_)
    change Φ (X s, U s) * P[W + W' | _] s = _
    rw [hs, Pi.add_apply, mul_add]
  rw [h2, integral_add (integrable_arr_mul hZ hΦ hB integrable_condExp)
    (integrable_arr_mul hZ hΦ hB integrable_condExp), ← h.2 Φ hΦ ⟨B, hB⟩, ← h'.2 Φ hΦ ⟨B, hB⟩,
    ← integral_add (integrable_arr_mul hZ hΦ hB h.1) (integrable_arr_mul hZ hΦ hB h'.1)]
  simp only [mul_add]

theorem CondOn.const_mul {W : S → ℝ} (h : CondOn P X U r W) (c : ℝ) :
    CondOn P X U r fun s => c * W s := by
  refine ⟨h.1.const_mul c, fun Φ hΦ hb => ?_⟩
  have h1 := condExp_smul (μ := P) c W ((inferInstance : MeasurableSpace ℝ).comap r)
  have h2 : ∫ s, Φ (X s, U s) *
      P[(fun s => c * W s) | (inferInstance : MeasurableSpace ℝ).comap r] s ∂P
      = ∫ s, c * (Φ (X s, U s) * P[W | (inferInstance : MeasurableSpace ℝ).comap r] s) ∂P := by
    refine integral_congr_ae (h1.mono fun s hs => ?_)
    change Φ (X s, U s) * P[c • W | _] s = _
    rw [hs, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h2, integral_const_mul, ← h.2 Φ hΦ hb, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => by ring)

/-- Two functions close in `L¹` have close integrals with a bounded function. -/
theorem abs_integral_test_sub_le (hZ : Measurable fun s => (X s, U s)) {Φ : TArr × TArr → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) {W W' : S → ℝ} (hW : Integrable W P)
    (hW' : Integrable W' P) :
    |∫ s, Φ (X s, U s) * W s ∂P - ∫ s, Φ (X s, U s) * W' s ∂P| ≤ B * ∫ s, |W s - W' s| ∂P := by
  rw [← integral_sub (integrable_arr_mul hZ hΦ hB hW) (integrable_arr_mul hZ hΦ hB hW'),
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((hW.sub hW').abs.const_mul B)
    (Eventually.of_forall fun s => ?_))
  change |Φ (X s, U s) * W s - Φ (X s, U s) * W' s| ≤ B * |W s - W' s|
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

/-- The conditional mean is a contraction in `L¹`. -/
theorem integral_abs_condMean_sub_le {W W' : S → ℝ} (hW : Integrable W P) (hW' : Integrable W' P) :
    ∫ s, |P[W | (inferInstance : MeasurableSpace ℝ).comap r] s
      - P[W' | (inferInstance : MeasurableSpace ℝ).comap r] s| ∂P ≤ ∫ s, |W s - W' s| ∂P := by
  refine le_trans (integral_congr_ae ?_).le (integral_abs_condExp_le (μ := P)
    (m := (inferInstance : MeasurableSpace ℝ).comap r) fun s => W s - W' s)
  filter_upwards [condExp_sub hW hW' ((inferInstance : MeasurableSpace ℝ).comap r)] with s hs
  change _ = |P[W - W' | _] s|
  rw [hs, Pi.sub_apply]

/-- The class is closed in `L¹`. -/
theorem CondOn.of_approx (hZ : Measurable fun s => (X s, U s)) {W : S → ℝ} (hW : Integrable W P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ W' : S → ℝ, CondOn P X U r W' ∧ ∫ s, |W s - W' s| ∂P ≤ ε) :
    CondOn P X U r W := by
  refine ⟨hW, fun Φ hΦ hb => ?_⟩
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ _ => 0, fun _ _ => 0))
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨W', h', hd⟩ := h (ε / (2 * (B + 1))) (by positivity)
  have h1 := abs_integral_test_sub_le hZ hΦ hB hW h'.1
  have h2 := abs_integral_test_sub_le hZ hΦ hB
    (integrable_condExp (μ := P) (f := W') (m := (inferInstance : MeasurableSpace ℝ).comap r))
    (integrable_condExp (μ := P) (f := W) (m := (inferInstance : MeasurableSpace ℝ).comap r))
  have h3 := integral_abs_condMean_sub_le (r := r) h'.1 hW
  have h4 : ∫ s, |W' s - W s| ∂P = ∫ s, |W s - W' s| ∂P := by simp only [abs_sub_comm]
  have h5 : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left hd hB0
  have h7 := mul_le_mul_of_nonneg_left (h3.trans (h4.le.trans hd)) hB0
  rw [h'.2 Φ hΦ ⟨B, hB⟩] at h1
  rw [Real.dist_eq]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith

end PairClass

end KacSpinGlass.Limit
