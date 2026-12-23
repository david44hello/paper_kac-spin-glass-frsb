-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CascadeUnique
public import KacSpinGlass.Limit.TwoTempLabelsNew
public import Mathlib.Analysis.PSeries

/-!
# Almost surely there are infinitely many new labels

Given the overlaps of the labels `< n`, the label `n` is new with probability at least
`ρ [p, q) / n`, by the law of a new overlap and the counting inequality. The harmonic series
diverges, so almost surely infinitely many labels are new.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {T : S → Arr} {ρ : Measure ℝ}
  {p q t : ℝ} {i₀ n m : ℕ} {F : Arr → ℝ}

/-- `F` depends only on the overlaps of the labels `< n`. -/
def OnLabels (n : ℕ) (F : Arr → ℝ) : Prop :=
  ∀ R R' : Arr, (∀ i < n, ∀ j < n, R i j = R' i j) → F R = F R'

/-- The array with a given block of the labels `< n`, and zeros elsewhere. -/
noncomputable def extArr (n : ℕ) (x : Fin n → Fin n → ℝ) : Arr :=
  fun i j => if h : i < n ∧ j < n then x ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem measurable_extArr (n : ℕ) : Measurable (extArr n) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  unfold extArr
  split_ifs with h
  · fun_prop
  · exact measurable_const

theorem OnLabels.extArr_block (hF : OnLabels n F) (R : Arr) : F (extArr n (block n R)) = F R :=
  hF _ _ fun i hi j hj => by simp [extArr, block, hi, hj]

/-! ## Measurability and integrability -/

theorem measurable_geInd (t : ℝ) : Measurable (geInd t) :=
  measurable_one.indicator measurableSet_Ici

theorem measurableSet_isNewLabel (p q : ℝ) (i₀ r : ℕ) :
    MeasurableSet {R : Arr | IsNewLabel p q i₀ r R} := by
  have h : {R : Arr | IsNewLabel p q i₀ r R}
      = {R | p ≤ R i₀ r} ∩ ⋂ j, ⋂ _ : j < r, {R | R j r < q} := by
    ext R
    simp [IsNewLabel]
  rw [h]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) measurable_const)

theorem measurable_newInd (p q : ℝ) (i₀ r : ℕ) : Measurable (newInd p q i₀ r) :=
  measurable_one.indicator (measurableSet_isNewLabel p q i₀ r)

theorem onLabels_newInd {r : ℕ} (hr : r < n) (hi : i₀ < n) : OnLabels n (newInd p q i₀ r) := by
  intro R R' h
  have hiff : IsNewLabel p q i₀ r R ↔ IsNewLabel p q i₀ r R' := by
    unfold IsNewLabel
    rw [h _ hi _ hr]
    exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [h _ (hj.trans hr) _ hr]
  by_cases hR : IsNewLabel p q i₀ r R
  · rw [newInd_of hR, newInd_of (hiff.1 hR)]
  · rw [newInd_of_not hR, newInd_of_not fun h' => hR (hiff.2 h')]

theorem integrable_absArr [IsProbabilityMeasure P] (hT : Measurable T) (hF : Measurable F)
    (hb : ∃ B, ∀ R, |F R| ≤ B) : Integrable (fun s => F (absArr (T s))) P := by
  obtain ⟨B, hB⟩ := hb
  exact Integrable.of_bound (hF.comp (measurable_absArr.comp hT)).aestronglyMeasurable B
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hB _)

theorem abs_mul_le_of_unit {F G : Arr → ℝ} {B : ℝ} (hF : ∀ R, |F R| ≤ B) (hG0 : ∀ R, 0 ≤ G R)
    (hG1 : ∀ R, G R ≤ 1) (R : Arr) : |F R * G R| ≤ B := by
  rw [abs_mul, abs_of_nonneg (hG0 R)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hG1 R)).trans (hF R)

/-! ## The law of the new overlap -/

theorem integral_geInd (ρ : Measure ℝ) (t : ℝ) : ∫ x, geInd t x ∂ρ = ρ.real (Ici t) :=
  integral_indicator_one measurableSet_Ici

/-- The row rule for the events `{S i n ≥ t}`. -/
theorem row_geInd (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ) (hF : Measurable F)
    (hb : ∃ B, ∀ R, |F R| ≤ B) (hon : OnLabels n F) {i : ℕ} (hi : i < n) (t : ℝ) :
    n * ∫ s, F (absArr (T s)) * geInd t (absArr (T s) i n) ∂P
      = ∫ s, F (absArr (T s)) * (ρ.real (Ici t)
          + ∑ j ∈ (Finset.range n).erase i, geInd t (absArr (T s) i j)) ∂P := by
  have key := row_of_gg hT h (by omega : 1 ≤ n) hi (hF.comp (measurable_extArr n))
    (hb.imp fun B hB x => hB _) (measurable_geInd t)
    ⟨1, fun x => by rw [abs_of_nonneg (geInd_nonneg _ _)]; exact geInd_le_one _ _⟩
  simp only [Function.comp_apply, hon.extArr_block, integral_geInd] at key
  exact key

theorem isUltraArr_ae (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ) :
    ∀ᵐ s ∂P, IsUltraArr (absArr (T s)) := by
  have hrow := isRowArray_abs zero_le_one hT h
  filter_upwards [hrow.ultra] with s hs
  exact ⟨hrow.symm s, hrow.diag s, hs⟩

theorem measurable_rowSum (n i : ℕ) (a t : ℝ) :
    Measurable fun R : Arr => a + ∑ j ∈ (Finset.range n).erase i, geInd t (R i j) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_geInd t).comp (by fun_prop))

theorem abs_rowSum_le (n i : ℕ) (a t : ℝ) (R : Arr) :
    |a + ∑ j ∈ (Finset.range n).erase i, geInd t (R i j)|
      ≤ |a| + ((Finset.range n).erase i).card := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => geInd_nonneg _ _)]
  refine (Finset.sum_le_sum fun j _ => geInd_le_one t (R i j)).trans ?_
  simp

theorem integrable_rowSum [IsProbabilityMeasure P] (hT : Measurable T) (hF : Measurable F)
    (hb : ∃ B, ∀ R, |F R| ≤ B) (n i : ℕ) (a t : ℝ) :
    Integrable (fun s => F (absArr (T s)) *
      (a + ∑ j ∈ (Finset.range n).erase i, geInd t (absArr (T s) i j))) P := by
  obtain ⟨B, hB⟩ := hb
  refine integrable_absArr (F := fun R => F R *
    (a + ∑ j ∈ (Finset.range n).erase i, geInd t (R i j))) hT (hF.mul (measurable_rowSum n i a t))
    ⟨B * (|a| + ((Finset.range n).erase i).card), fun R => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB R) (abs_rowSum_le n i a t R) (abs_nonneg _) ((abs_nonneg _).trans (hB R))

/-- The lower bound for the indicator that `n` is new, integrated. -/
theorem integral_new_lower [IsProbabilityMeasure P] (hT : IsExchArray 1 P T)
    (h : HasCascadeLaw P T ρ) (hF : Measurable F) (hb : ∃ B, ∀ R, |F R| ≤ B) (h0 : ∀ R, 0 ≤ F R)
    (hpq : p ≤ q) (hq : q ≤ 1) (n : ℕ) :
    ∫ s, F (absArr (T s)) * geInd p (absArr (T s) i₀ n) ∂P
      - ∑ r ∈ Finset.range n, ∫ s, F (absArr (T s)) * newInd p q i₀ r (absArr (T s))
          * geInd q (absArr (T s) r n) ∂P
      ≤ ∫ s, F (absArr (T s)) * newInd p q i₀ n (absArr (T s)) ∂P := by
  obtain ⟨B, hB⟩ := hb
  have hg : ∀ (t : ℝ) (i : ℕ), Measurable fun R : Arr => geInd t (R i n) := fun t i =>
    (measurable_geInd t).comp (by fun_prop)
  have hN := measurable_newInd p q i₀
  have i1 : Integrable (fun s => F (absArr (T s)) * geInd p (absArr (T s) i₀ n)) P :=
    integrable_absArr (F := fun R => F R * geInd p (R i₀ n)) hT.meas (hF.mul (hg p i₀))
      ⟨B, abs_mul_le_of_unit hB (fun _ => geInd_nonneg _ _) fun _ => geInd_le_one _ _⟩
  have i2 : ∀ r ∈ Finset.range n, Integrable (fun s => F (absArr (T s)) *
      newInd p q i₀ r (absArr (T s)) * geInd q (absArr (T s) r n)) P := fun r _ =>
    integrable_absArr (F := fun R => F R * newInd p q i₀ r R * geInd q (R r n)) hT.meas
      ((hF.mul (hN r)).mul (hg q r))
      ⟨B, abs_mul_le_of_unit (abs_mul_le_of_unit hB (newInd_nonneg p q i₀ r)
        (newInd_le_one p q i₀ r)) (fun _ => geInd_nonneg _ _) fun _ => geInd_le_one _ _⟩
  have i3 : Integrable (fun s => F (absArr (T s)) * newInd p q i₀ n (absArr (T s))) P :=
    integrable_absArr (F := fun R => F R * newInd p q i₀ n R) hT.meas (hF.mul (hN n))
      ⟨B, abs_mul_le_of_unit hB (newInd_nonneg p q i₀ n) (newInd_le_one p q i₀ n)⟩
  rw [← integral_finsetSum _ i2, ← integral_sub i1 (integrable_finsetSum _ i2)]
  refine integral_mono_ae (i1.sub (integrable_finsetSum _ i2)) i3 ?_
  filter_upwards [isUltraArr_ae hT h] with s hs
  have := mul_le_mul_of_nonneg_left (hs.le_newInd (i₀ := i₀) hpq hq n) (h0 (absArr (T s)))
  simpa only [mul_sub, Finset.mul_sum, mul_assoc] using this

/-- The counting inequality, integrated. -/
theorem integral_count [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] (hT : IsExchArray 1 P T)
    (h : HasCascadeLaw P T ρ) (hF : Measurable F) (hb : ∃ B, ∀ R, |F R| ≤ B) (h0 : ∀ R, 0 ≤ F R)
    (hpq : p ≤ q) (hq : q ≤ 1) (hi : i₀ < n) :
    (ρ.real (Ici p) - ρ.real (Ici q)) * ∫ s, F (absArr (T s)) ∂P
      ≤ ∫ s, F (absArr (T s)) * (ρ.real (Ici p)
          + ∑ j ∈ (Finset.range n).erase i₀, geInd p (absArr (T s) i₀ j)) ∂P
        - ∑ r ∈ Finset.range n, ∫ s, F (absArr (T s)) * newInd p q i₀ r (absArr (T s)) *
            (ρ.real (Ici q) + ∑ j ∈ (Finset.range n).erase r, geInd q (absArr (T s) r j)) ∂P := by
  have i1 := integrable_rowSum (P := P) hT.meas hF hb n i₀ (ρ.real (Ici p)) p
  have i2 : ∀ r ∈ Finset.range n, Integrable (fun s => F (absArr (T s)) *
      newInd p q i₀ r (absArr (T s)) * (ρ.real (Ici q)
        + ∑ j ∈ (Finset.range n).erase r, geInd q (absArr (T s) r j))) P := fun r _ =>
    integrable_rowSum (F := fun R => F R * newInd p q i₀ r R) hT.meas
      (hF.mul (measurable_newInd p q i₀ r))
      (hb.imp fun B hB => abs_mul_le_of_unit hB (newInd_nonneg p q i₀ r)
        (newInd_le_one p q i₀ r)) n r _ q
  rw [← integral_finsetSum _ i2, ← integral_sub i1 (integrable_finsetSum _ i2),
    ← integral_const_mul]
  refine integral_mono_ae ((integrable_absArr hT.meas hF hb).const_mul _)
    (i1.sub (integrable_finsetSum _ i2)) ?_
  filter_upwards [isUltraArr_ae hT h] with s hs
  have hb1 : ρ.real (Ici q) ≤ 1 := measureReal_le_one
  have := mul_le_mul_of_nonneg_left (hs.count hpq hq hi (a := ρ.real (Ici p)) hb1)
    (h0 (absArr (T s)))
  rw [mul_comm]
  simpa only [mul_sub, Finset.mul_sum, mul_assoc] using this

/-- **The conditional estimate.** Given the labels `< n`, the label `n` is new with probability at
least `ρ [p, q) / n`. -/
theorem integral_new_ge [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] (hT : IsExchArray 1 P T)
    (h : HasCascadeLaw P T ρ) (hF : Measurable F) (hb : ∃ B, ∀ R, |F R| ≤ B) (h0 : ∀ R, 0 ≤ F R)
    (hon : OnLabels n F) (hpq : p ≤ q) (hq : q ≤ 1) (hi : i₀ < n) :
    (ρ.real (Ici p) - ρ.real (Ici q)) * ∫ s, F (absArr (T s)) ∂P
      ≤ n * ∫ s, F (absArr (T s)) * newInd p q i₀ n (absArr (T s)) ∂P := by
  refine (integral_count hT h hF hb h0 hpq hq hi).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (integral_new_lower (i₀ := i₀) hT h hF hb h0 hpq hq n)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_sub, row_geInd hT h hF hb hon hi p, Finset.mul_sum] at h1
  refine (sub_le_sub_left (Finset.sum_le_sum fun r hr => ?_) _).trans h1
  have hr' := Finset.mem_range.1 hr
  refine (row_geInd (F := fun R => F R * newInd p q i₀ r R) hT h
    (hF.mul (measurable_newInd p q i₀ r))
    (hb.imp fun B hB => abs_mul_le_of_unit hB (newInd_nonneg p q i₀ r) (newInd_le_one p q i₀ r))
    (fun R R' hRR' => ?_) hr' q).le
  simp only [hon R R' hRR', onLabels_newInd hr' hi R R' hRR']

/-! ## Infinitely many new labels -/

/-- The indicator that no label in `[m, m + k)` is new. -/
noncomputable def noNew (p q : ℝ) (i₀ m k : ℕ) (R : Arr) : ℝ :=
  ∏ l ∈ Finset.range k, (1 - newInd p q i₀ (m + l) R)

theorem noNew_succ (p q : ℝ) (i₀ m k : ℕ) (R : Arr) :
    noNew p q i₀ m (k + 1) R
      = noNew p q i₀ m k R - noNew p q i₀ m k R * newInd p q i₀ (m + k) R := by
  rw [noNew, Finset.prod_range_succ, ← noNew]
  ring

theorem noNew_nonneg (p q : ℝ) (i₀ m k : ℕ) (R : Arr) : 0 ≤ noNew p q i₀ m k R :=
  Finset.prod_nonneg fun _ _ => sub_nonneg.2 (newInd_le_one _ _ _ _ _)

theorem noNew_le_one (p q : ℝ) (i₀ m k : ℕ) (R : Arr) : noNew p q i₀ m k R ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => sub_nonneg.2 (newInd_le_one _ _ _ _ _))
    fun _ _ => sub_le_self _ (newInd_nonneg _ _ _ _ _)

theorem abs_noNew_le (p q : ℝ) (i₀ m k : ℕ) (R : Arr) : |noNew p q i₀ m k R| ≤ 1 := by
  rw [abs_of_nonneg (noNew_nonneg _ _ _ _ _ _)]
  exact noNew_le_one _ _ _ _ _ _

theorem measurable_noNew (p q : ℝ) (i₀ m k : ℕ) : Measurable (noNew p q i₀ m k) := by
  unfold noNew
  exact Finset.measurable_fun_prod _ fun l _ =>
    measurable_const.sub (measurable_newInd p q i₀ (m + l))

theorem onLabels_noNew (hm : i₀ < m) (k : ℕ) : OnLabels (m + k) (noNew p q i₀ m k) := by
  intro R R' h
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [onLabels_newInd (n := m + k) (by have := Finset.mem_range.1 hl; omega) (by omega) R R' h]

/-- The probability that no label in `[m, m + k)` is new decreases at least by the factor
`1 - κ / (m + k)` in each step. -/
theorem integral_noNew_succ [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ) (hpq : p ≤ q) (hq : q ≤ 1) (hm : i₀ < m)
    (k : ℕ) :
    (ρ.real (Ici p) - ρ.real (Ici q)) * ∫ s, noNew p q i₀ m k (absArr (T s)) ∂P
      ≤ ((m + k : ℕ) : ℝ) * (∫ s, noNew p q i₀ m k (absArr (T s)) ∂P
          - ∫ s, noNew p q i₀ m (k + 1) (absArr (T s)) ∂P) := by
  have hF := measurable_noNew p q i₀ m k
  have hb := abs_noNew_le p q i₀ m k
  have key := integral_new_ge hT h hF ⟨1, hb⟩ (noNew_nonneg p q i₀ m k) (onLabels_noNew hm k)
    hpq hq (by omega : i₀ < m + k)
  have i1 := integrable_absArr (P := P) hT.meas hF ⟨1, hb⟩
  have i2 := integrable_absArr (P := P) (F := fun R => noNew p q i₀ m k R *
    newInd p q i₀ (m + k) R) hT.meas (hF.mul (measurable_newInd p q i₀ (m + k)))
    ⟨1, abs_mul_le_of_unit hb (newInd_nonneg _ _ _ _) (newInd_le_one _ _ _ _)⟩
  simp only [noNew_succ]
  rw [integral_sub i1 i2, sub_sub_cancel]
  exact key

/-- A sequence of numbers in `[0, 1]` above `a` with `κ x k ≤ (m + k) (x k - x (k + 1))`, `κ > 0`:
then `a ≤ 0`, since the harmonic series diverges. -/
theorem le_zero_of_harmonic {x : ℕ → ℝ} {a κ : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ha : ∀ k, a ≤ x k)
    (hx : ∀ k, κ * x k ≤ ((m + k : ℕ) : ℝ) * (x k - x (k + 1))) : a ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hstep : ∀ k : ℕ, κ * a * (1 / ((k + m : ℕ) : ℝ)) ≤ x k - x (k + 1) := by
    intro k
    have hmk : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + m)
    rw [mul_one_div, div_le_iff₀ hmk, mul_comm (x k - _), add_comm k m]
    exact (mul_le_mul_of_nonneg_left (ha k) hκ.le).trans (hx k)
  have hsum : Summable fun k : ℕ => κ * a * (1 / ((k + m : ℕ) : ℝ)) := by
    refine summable_of_sum_range_le (c := x 0 - a) (fun k => by positivity) fun N => ?_
    refine (Finset.sum_le_sum fun k _ => hstep k).trans ?_
    rw [Finset.sum_range_sub']
    linarith [ha N]
  rw [summable_mul_left_iff (by positivity), summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) m]
    at hsum
  exact Real.not_summable_one_div_natCast hsum

theorem noNew_eq_one (R : Arr) (h : ∀ l, ¬IsNewLabel p q i₀ (m + l) R) (k : ℕ) :
    noNew p q i₀ m k R = 1 :=
  Finset.prod_eq_one fun l _ => by rw [newInd_of_not (h l), sub_zero]

theorem measurableSet_noNew (hT : Measurable T) (p q : ℝ) (i₀ m : ℕ) :
    MeasurableSet {s | ∀ l, ¬IsNewLabel p q i₀ (m + l) (absArr (T s))} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l =>
    ((measurable_absArr.comp hT) (measurableSet_isNewLabel p q i₀ (m + l))).compl

/-- Almost surely some label `≥ m` is new. -/
theorem exists_newLabel_ge [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ) (hpq : p ≤ q) (hq : q ≤ 1)
    (hκ : 0 < ρ.real (Ici p) - ρ.real (Ici q)) (hm : i₀ < m) :
    ∀ᵐ s ∂P, ∃ l, IsNewLabel p q i₀ (m + l) (absArr (T s)) := by
  set A := {s | ∀ l, ¬IsNewLabel p q i₀ (m + l) (absArr (T s))} with hA
  have hAm : MeasurableSet A := measurableSet_noNew hT.meas p q i₀ m
  have hle : ∀ k, P.real A ≤ ∫ s, noNew p q i₀ m k (absArr (T s)) ∂P := by
    intro k
    rw [← integral_indicator_one hAm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hAm)
      (integrable_absArr hT.meas (measurable_noNew p q i₀ m k) ⟨1, abs_noNew_le p q i₀ m k⟩) ?_
    intro s
    by_cases hs : s ∈ A
    · simp only [indicator_of_mem hs, Pi.one_apply, noNew_eq_one _ hs, le_refl]
    · simp only [indicator_of_notMem hs]
      exact noNew_nonneg _ _ _ _ _ _
  have h0 : P.real A = 0 := le_antisymm (le_zero_of_harmonic hκ (by omega) hle
    (integral_noNew_succ hT h hpq hq hm)) measureReal_nonneg
  rw [measureReal_eq_zero_iff] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
  simpa [hA] using hs

/-- Almost surely infinitely many labels after `i₀` are new. -/
theorem infinite_newLabel [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    (hT : IsExchArray 1 P T) (h : HasCascadeLaw P T ρ) (hpq : p ≤ q) (hq : q ≤ 1)
    (hκ : 0 < ρ.real (Ici p) - ρ.real (Ici q)) (i₀ : ℕ) :
    ∀ᵐ s ∂P, {i | i₀ < i ∧ IsNewLabel p q i₀ i (absArr (T s))}.Infinite := by
  have hall : ∀ᵐ s ∂P, ∀ m : ℕ, ∃ l, IsNewLabel p q i₀ (i₀ + 1 + m + l) (absArr (T s)) :=
    ae_all_iff.2 fun m => exists_newLabel_ge hT h hpq hq hκ (by omega)
  filter_upwards [hall] with s hs
  refine infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨l, hl⟩ := hs N
  have := hN ⟨by omega, hl⟩
  omega

/-- The mass of `[p, q)`. -/
theorem real_Ici_sub [IsProbabilityMeasure ρ] (hpq : p ≤ q) :
    ρ.real (Ici p) - ρ.real (Ici q) = ρ.real (Ico p q) := by
  rw [← measureReal_sdiff (Ici_subset_Ici.2 hpq) measurableSet_Ici, Ici_sdiff_Ici]

end KacSpinGlass.Limit
