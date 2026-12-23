-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.HomogeneousApprox
public import KacSpinGlass.Limit.TwoTempAlgebraFun
public import KacSpinGlass.Limit.TwoTempAlgebraZero
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Two temperatures: homogeneous relations between the overlaps pass to the other type

Let `f u`, `u ≥ 0`, be a family of even homogeneous functions of degree one. If the relation
`f (1/r) (x, y) = w (x - y) x'` holds for the labels of type `a`, then it holds for the labels of
the other type. Here `r > 0` is the overlap of the two references, and `x, y, x'` are the overlaps
of the label with them. The coefficients depend on `r`; they are approximated by step functions.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## Admissible observables -/

theorem TwoTemp.isRefObs_abs (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) (p q : ℝ) :
    IsRefObs β Q P X U a fun v => |p * v.2.1 + q * v.2.2.1| where
  meas := by fun_prop
  bound := by
    refine ⟨|p| + |q|, fun v hv => ?_⟩
    rw [abs_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hv.1
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hv.2.1
  ident := h.identity_abs hβ hQ a p q

theorem TwoTemp.isRefObs_prod (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) :
    IsRefObs β Q P X U a fun v => (v.2.1 - v.2.2.1) * v.2.2.2 where
  meas := by fun_prop
  bound := by
    refine ⟨2, fun v hv => ?_⟩
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hv.2.2).trans ((abs_sub _ _).trans ?_)
    linarith [hv.1, hv.2.1]
  ident := h.identity_prod hβ hQ a

/-- Combinations of absolute values of linear forms. -/
theorem TwoTemp.isRefObs_comb (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) {n : ℕ} (w p q : Fin n → ℝ) :
    IsRefObs β Q P X U a fun v => ∑ i, w i * |p i * v.2.1 + q i * v.2.2.1| :=
  IsRefObs.sum h hQ _ fun i _ =>
    (h.isRefObs_abs hβ hQ a (p i) (q i)).smul (w := fun _ => w i) measurable_const
      ⟨|w i|, fun _ => le_rfl⟩

/-- A step function of `1 / r` with admissible coefficients. -/
theorem TwoTemp.isRefObs_step (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    {a : Bool} (η : ℝ) (N : ℕ) {A : ℕ → ℝ × ℝ × ℝ × ℝ → ℝ}
    (hA : ∀ i, IsRefObs β Q P X U a (A i)) :
    IsRefObs β Q P X U a fun v =>
      ∑ i ∈ Finset.range N, (if ⌊v.1⁻¹ / η⌋₊ = i then 1 else 0) * A i v := by
  refine IsRefObs.sum h hQ _ fun i _ => (hA i).smul
    (w := fun r => if ⌊r⁻¹ / η⌋₊ = i then 1 else 0) ?_ ⟨1, fun r => ?_⟩
  · have h1 : Measurable fun r : ℝ => ⌊r⁻¹ / η⌋₊ :=
      Nat.measurable_floor.comp (measurable_inv.div_const η)
    exact Measurable.ite (h1 (measurableSet_singleton i)) measurable_const measurable_const
  · split_ifs <;> simp

/-! ## Uniform approximation -/

/-- The function `f (1/r) (x, y)` is a uniform limit of admissible observables for `1/r < K`. -/
theorem TwoTemp.exists_approx (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (a : Bool) {f : ℝ → ℝ × ℝ → ℝ} (hf : IsHomFamily f) (K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G, IsRefObs β Q P X U a G ∧ ∀ v ∈ obsCube, 0 < v.1 → v.1⁻¹ < K →
      |f v.1⁻¹ (v.2.1, v.2.2.1) - G v| ≤ δ := by
  obtain ⟨L, hL0, hL⟩ := hf.lip
  set η : ℝ := δ / (4 * (L + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hLη : L * η * 2 ≤ δ / 2 := by
    rw [hη, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hex : ∀ i : ℕ, ∃ A, IsRefObs β Q P X U a A ∧
      ∀ v ∈ obsCube, |f (i * η) (v.2.1, v.2.2.1) - A v| ≤ δ / 2 := fun i => by
    have hi : 0 ≤ (i : ℝ) * η := by positivity
    obtain ⟨n, w, p, q, hn⟩ := exists_abs_linear_approx (hf.cont _ hi) (hf.even _)
      (fun c hc v => hf.hom _ c hc v) (show 0 < δ / 4 by positivity)
    refine ⟨_, h.isRefObs_comb hβ hQ a w p q, fun v hv => (hn _ _).trans ?_⟩
    have h1 : |v.2.1| + |v.2.2.1| ≤ 2 := by linarith [hv.1, hv.2.1]
    calc δ / 4 * (|v.2.1| + |v.2.2.1|) ≤ δ / 4 * 2 := by gcongr
      _ = δ / 2 := by ring
  choose A hA hfA using hex
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / η)
  refine ⟨_, h.isRefObs_step hQ η N hA, fun v hv h0 hK => ?_⟩
  have hu : 0 < v.1⁻¹ := inv_pos.2 h0
  set i := ⌊v.1⁻¹ / η⌋₊ with hi
  have hiN : i ∈ Finset.range N := by
    rw [Finset.mem_range, hi, Nat.floor_lt (by positivity)]
    exact lt_trans (div_lt_div_of_pos_right hK hη0) hN
  have hsum : ∑ i' ∈ Finset.range N, (if i = i' then (1 : ℝ) else 0) * A i' v = A i v := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hiN, ite_true]
  rw [hsum]
  have h1 : (i : ℝ) * η ≤ v.1⁻¹ := (le_div_iff₀ hη0).1 (Nat.floor_le (by positivity))
  have h2 : v.1⁻¹ < (i + 1) * η := (div_lt_iff₀ hη0).1 (Nat.lt_floor_add_one _)
  have h3 : |v.1⁻¹ - i * η| ≤ η := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h4 := hL v.1⁻¹ (i * η) v.2.1 v.2.2.1 hu.le (by positivity)
  have h5 : L * |v.1⁻¹ - i * η| * (|v.2.1| + |v.2.2.1|) ≤ L * η * 2 := by
    have h6 : |v.2.1| + |v.2.2.1| ≤ 2 := by linarith [hv.1, hv.2.1]
    gcongr
  have h7 := abs_sub_le (f v.1⁻¹ (v.2.1, v.2.2.1)) (f (i * η) (v.2.1, v.2.2.1)) (A i v)
  linarith [hfA i v hv]

/-! ## The relation -/

/-- **A homogeneous relation passes from the labels of type `a` to those of the other type.** -/
theorem TwoTemp.hom_vanish (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hsupp : ∀ a, (μ a).support = Icc 0 (Q a)) (hμQ : ∀ a, ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) (a : Bool)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsHomFamily f) (w : ℝ)
    (hv : ∀ r x y, 0 < r → r ≤ Q a → RefPair (Q a) r x y → f r⁻¹ (x, y) = w * ((x - y) * x)) :
    ∀ᵐ s ∂P, 0 < X s (a, 0) (a, 1) →
      f (X s (a, 0) (a, 1))⁻¹ (X s (a, 0) (!a, 0), X s (a, 1) (!a, 0))
        = w * ((X s (a, 0) (!a, 0) - X s (a, 1) (!a, 0)) * U s (a, 0) (!a, 0)) := by
  have := hμ (!a)
  obtain ⟨C, hC0, hC⟩ := hf.bound
  let H : ℝ × ℝ × ℝ × ℝ → ℝ := fun v =>
    f v.1⁻¹ (v.2.1, v.2.2.1) - w * ((v.2.1 - v.2.2.1) * v.2.2.2)
  have hH : Measurable H := by
    refine Measurable.sub (hf.meas.comp (g := fun p : ℝ × ℝ × ℝ => f p.1 p.2)
      (f := fun v : ℝ × ℝ × ℝ × ℝ => (v.1⁻¹, v.2.1, v.2.2.1)) (by fun_prop)) (by fun_prop)
  -- the observables of the labels of type `a` vanish
  have hva : ∀ᵐ s ∂P, 0 < X s (a, 0) (a, 1) →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), H (refVec Q a (X s, U s) l) = 0 := by
    filter_upwards [h.refPair a (hμQ a)] with s hs hr l hl
    obtain ⟨h1, h2⟩ := (hs hr).2 l hl
    simp only [H, refVec]
    rw [h2, hv _ _ _ hr (hs hr).1 h1, sub_self]
  have hK : ∀ K : ℕ, ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ {r : ℝ | 0 < r ∧ r⁻¹ < K} →
      H (refVec Q a (X s, U s) (!a, 0)) = 0 := fun K => by
    have hD : MeasurableSet {r : ℝ | 0 < r ∧ r⁻¹ < K} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_inv measurable_const)
    refine h.obs_vanish hβ hQ (C := C + |w|)
      ((hμQ (!a)).mono fun t ht => ⟨ht.1, ht.2.trans (hQ _).2.le⟩)
      (fun ε hε => mass_near_zero (hQ _).1 (hsupp _) (hμQ _) hε) hD hH (by positivity)
      (fun v hv hvD => ?_) (fun δ hδ => ?_) (hva.mono fun s hs hr => hs hr.1)
    · refine (abs_sub _ _).trans ?_
      rw [add_mul]
      refine add_le_add (hC _ _ _ (inv_pos.2 hvD.1).le) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv.2.2).trans (abs_sub _ _)
    · obtain ⟨G, hG, hfG⟩ := h.exists_approx hβ hQ a hf K hδ
      refine ⟨_, IsRefObs.add h hQ hG ((h.isRefObs_prod hβ hQ a).smul (w := fun _ => -w)
        measurable_const ⟨|(-w)|, fun _ => le_rfl⟩), fun v hv hvD => ?_⟩
      refine le_of_eq_of_le ?_ (hfG v hv hvD.1 hvD.2)
      congr 1
      simp only [H]
      ring
  filter_upwards [ae_all_iff.2 hK] with s hs hr
  obtain ⟨K, hK⟩ := exists_nat_gt (X s (a, 0) (a, 1))⁻¹
  have h1 := hs K ⟨hr, hK⟩
  have h2 : ∀ i : ℕ, ((a, i) : TLabel) ≠ (!a, 0) := fun i => by simp
  simpa only [H, refVec, diagQ, ite_eq_right (h2 _), sub_eq_zero] using h1

end KacSpinGlass.Limit
