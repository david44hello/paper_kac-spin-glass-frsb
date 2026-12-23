-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Real.StarOrdered

/-!
# Two families of bounded variables with almost equal correlations

`w` is a weight with mass `m = ∫ w`. For each `a` there are variables `N a (b, i)`, `b < p`,
`i < k`, with values in `[-1,1]`. If all weighted correlations within a family are at most `u m`,
all those between the families at least `v m`, and if the weighted mean of every product with one
factor from each block `b` is close to `c a`, then `c false` and `c true` are close: the block means
of the two families are close in mean square (`integral_sq_blockMean_le`, `abs_sub_le_of_blocks`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory Finset

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {w : S → ℝ}

section Weight

variable (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∀ s, w s ≤ 1)

include hw hw0 hw1

theorem integrable_weight_mul {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B) :
    Integrable (fun s => w s * f s) P := by
  refine Integrable.of_bound (hw.mul hf).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 s)).trans (hB s)

theorem integrable_weight : Integrable w P := by
  simpa using integrable_weight_mul (P := P) hw hw0 hw1 (f := fun _ => 1) measurable_const
    (B := 1) (by simp)

theorem integral_weight_mul_le {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B) :
    ∫ s, w s * f s ∂P ≤ B * ∫ s, w s ∂P := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_weight_mul hw hw0 hw1 hf hB)
    ((integrable_weight hw hw0 hw1).const_mul B) fun s => ?_
  change w s * f s ≤ B * w s
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB s)) (hw0 s)

/-- The mean of a block of variables. -/
noncomputable def blockMean {k : ℕ} (x : Fin k → S → ℝ) (s : S) : ℝ := (k : ℝ)⁻¹ * ∑ i, x i s

omit [MeasurableSpace S] hw hw0 hw1 in
theorem abs_blockMean_le {k : ℕ} {x : Fin k → S → ℝ} (hx : ∀ i s, |x i s| ≤ 1) (s : S) :
    |blockMean x s| ≤ 1 := by
  rw [blockMean, abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [inv_mul_le_iff₀ hk', mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hx i s).trans ?_)
    simp

omit hw hw0 hw1 in
theorem measurable_blockMean {k : ℕ} {x : Fin k → S → ℝ} (hx : ∀ i, Measurable (x i)) :
    Measurable (blockMean x) :=
  (Finset.measurable_fun_sum _ fun i _ => hx i).const_mul _

/-- The block means of two families are close in mean square. -/
theorem integral_sq_blockMean_le {k : ℕ} (hk : 0 < k) {x y : Fin k → S → ℝ}
    (hxm : ∀ i, Measurable (x i)) (hym : ∀ i, Measurable (y i)) (hx : ∀ i s, |x i s| ≤ 1)
    (hy : ∀ i s, |y i s| ≤ 1) {u v : ℝ} (hu : 0 ≤ u)
    (hxx : ∀ i j, i ≠ j → ∫ s, w s * (x i s * x j s) ∂P ≤ u * ∫ s, w s ∂P)
    (hyy : ∀ i j, i ≠ j → ∫ s, w s * (y i s * y j s) ∂P ≤ u * ∫ s, w s ∂P)
    (hxy : ∀ i j, v * ∫ s, w s ∂P ≤ ∫ s, w s * (x i s * y j s) ∂P) :
    ∫ s, w s * (blockMean x s - blockMean y s) ^ 2 ∂P ≤
      (2 / k + 2 * (u - v)) * ∫ s, w s ∂P := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : 0 ≤ ∫ s, w s ∂P := integral_nonneg hw0
  have hb : ∀ {p q : S → ℝ}, (∀ s, |p s| ≤ 1) → (∀ s, |q s| ≤ 1) → ∀ s, |p s * q s| ≤ 1 :=
    fun hp hq s => by
      rw [abs_mul]
      exact mul_le_one₀ (hp s) (abs_nonneg _) (hq s)
  have hI : ∀ {p q : S → ℝ}, Measurable p → Measurable q → (∀ s, |p s| ≤ 1) → (∀ s, |q s| ≤ 1) →
      Integrable (fun s => w s * (p s * q s)) P := fun hp hq h1 h2 =>
    integrable_weight_mul hw hw0 hw1 (hp.mul hq) (hb h1 h2)
  have hdiag : ∀ {z : Fin k → S → ℝ}, (∀ i, Measurable (z i)) → (∀ i s, |z i s| ≤ 1) →
      (∀ i j, i ≠ j → ∫ s, w s * (z i s * z j s) ∂P ≤ u * ∫ s, w s ∂P) → ∀ i j,
      ∫ s, w s * (z i s * z j s) ∂P ≤ (if i = j then ∫ s, w s ∂P else 0) + u * ∫ s, w s ∂P := by
    intro z hz1 hz2 hz3 i j
    split_ifs with hij
    · have h1 := integral_weight_mul_le (P := P) hw hw0 hw1 ((hz1 i).mul (hz1 j))
        (hb (hz2 i) (hz2 j))
      rw [one_mul] at h1
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg hu hm))
    · rw [zero_add]
      exact hz3 i j hij
  have hpt : ∀ s, w s * (blockMean x s - blockMean y s) ^ 2 = ((k : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j,
      (w s * (x i s * x j s) - w s * (x i s * y j s) - w s * (x j s * y i s)
        + w s * (y i s * y j s)) := by
    intro s
    have h1 : blockMean x s - blockMean y s = (k : ℝ)⁻¹ * ∑ i, (x i s - y i s) := by
      rw [blockMean, blockMean, ← mul_sub, sum_sub_distrib]
    rw [h1, mul_pow, sq (∑ i, (x i s - y i s)), sum_mul_sum, mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hpt]
  have hI4 : ∀ i j, Integrable (fun s => w s * (x i s * x j s) - w s * (x i s * y j s)
      - w s * (x j s * y i s) + w s * (y i s * y j s)) P := fun i j =>
    (((hI (hxm i) (hxm j) (hx i) (hx j)).sub (hI (hxm i) (hym j) (hx i) (hy j))).sub
      (hI (hxm j) (hym i) (hx j) (hy i))).add (hI (hym i) (hym j) (hy i) (hy j))
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI4 i j]
  simp_rw [integral_finsetSum _ fun j _ => hI4 _ j]
  have hterm : ∀ i j, ∫ s, (w s * (x i s * x j s) - w s * (x i s * y j s)
      - w s * (x j s * y i s) + w s * (y i s * y j s)) ∂P ≤
      (if i = j then 2 * ∫ s, w s ∂P else 0) + 2 * (u - v) * ∫ s, w s ∂P := by
    intro i j
    have i1 := hI (hxm i) (hxm j) (hx i) (hx j)
    have i2 := hI (hxm i) (hym j) (hx i) (hy j)
    have i3 := hI (hxm j) (hym i) (hx j) (hy i)
    have i12 : Integrable (fun s => w s * (x i s * x j s) - w s * (x i s * y j s)) P := i1.sub i2
    have i123 : Integrable (fun s => w s * (x i s * x j s) - w s * (x i s * y j s)
      - w s * (x j s * y i s)) P := i12.sub i3
    rw [integral_add i123 (hI (hym i) (hym j) (hy i) (hy j)), integral_sub i12 i3,
      integral_sub i1 i2]
    have h1 := hdiag hxm hx hxx i j
    have h2 := hdiag hym hy hyy i j
    have h3 := hxy i j
    have h4 := hxy j i
    split_ifs at h1 h2 ⊢ <;> linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j)
    (by positivity)).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The weighted mean of `|f|` from the weighted mean square. -/
theorem integral_abs_le_of_sq {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B)
    {l : ℝ} (hl : 0 < l) (h : ∫ s, w s * f s ^ 2 ∂P ≤ l ^ 2 * ∫ s, w s ∂P) :
    ∫ s, w s * |f s| ∂P ≤ l * ∫ s, w s ∂P := by
  have hi := integrable_weight (P := P) hw hw0 hw1
  have hi2 : Integrable (fun s => w s * f s ^ 2) P :=
    integrable_weight_mul hw hw0 hw1 (hf.pow_const 2) (B := B ^ 2) fun s => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB s) 2
  have hpt : ∀ s, w s * |f s| ≤ l / 2 * w s + (2 * l)⁻¹ * (w s * f s ^ 2) := by
    intro s
    have h1 : |f s| ≤ l / 2 + (2 * l)⁻¹ * f s ^ 2 := by
      have h2 : 0 ≤ (2 * l)⁻¹ * (|f s| - l) ^ 2 := by positivity
      have h3 : (2 * l)⁻¹ * (|f s| - l) ^ 2 = l / 2 + (2 * l)⁻¹ * f s ^ 2 - |f s| := by
        rw [← sq_abs (f s)]
        field_simp
        ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (hw0 s)]
  calc ∫ s, w s * |f s| ∂P
      ≤ ∫ s, (l / 2 * w s + (2 * l)⁻¹ * (w s * f s ^ 2)) ∂P :=
        integral_mono (integrable_weight_mul hw hw0 hw1 (continuous_abs.measurable.comp hf)
          (B := B) fun s => by
          rw [abs_abs]; exact hB s) ((hi.const_mul _).add (hi2.const_mul _)) hpt
    _ = l / 2 * ∫ s, w s ∂P + (2 * l)⁻¹ * ∫ s, w s * f s ^ 2 ∂P := by
        rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ l / 2 * ∫ s, w s ∂P + (2 * l)⁻¹ * (l ^ 2 * ∫ s, w s ∂P) := by
        gcongr
    _ = l * ∫ s, w s ∂P := by
        field_simp
        ring

end Weight

/-- Products of numbers in `[-1,1]`. -/
theorem abs_prod_sub_prod_le_sum {p : ℕ} {x y : Fin p → ℝ} (hx : ∀ b, |x b| ≤ 1)
    (hy : ∀ b, |y b| ≤ 1) : |∏ b, x b - ∏ b, y b| ≤ ∑ b, |x b - y b| := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h1 := ih (fun b => hx b.succ) (fun b => hy b.succ)
    have h2 : |∏ b : Fin p, x b.succ| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => hx b.succ
    have h3 : x 0 * ∏ b : Fin p, x b.succ - y 0 * ∏ b : Fin p, y b.succ =
        (x 0 - y 0) * ∏ b : Fin p, x b.succ +
          y 0 * (∏ b : Fin p, x b.succ - ∏ b : Fin p, y b.succ) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hy 0)).trans h1

/-- The two constants are close. -/
theorem abs_sub_le_of_blocks (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∀ s, w s ≤ 1)
    {p k : ℕ} (hk : 0 < k) {N : Bool → Fin p × Fin k → S → ℝ} (hNm : ∀ a i, Measurable (N a i))
    (hN : ∀ a i s, |N a i s| ≤ 1) {u v l θ : ℝ} {c : Bool → ℝ} (hu : 0 ≤ u) (hl : 0 < l)
    (hsmall : 2 / k + 2 * (u - v) ≤ l ^ 2)
    (hin : ∀ a i j, i ≠ j → ∫ s, w s * (N a i s * N a j s) ∂P ≤ u * ∫ s, w s ∂P)
    (hcross : ∀ i j, v * ∫ s, w s ∂P ≤ ∫ s, w s * (N false i s * N true j s) ∂P)
    (hprod : ∀ a (τ : Fin p → Fin k),
      |∫ s, w s * (∏ b, N a (b, τ b) s - c a) ∂P| ≤ θ * ∫ s, w s ∂P) :
    |c false - c true| * ∫ s, w s ∂P ≤ (2 * θ + p * l) * ∫ s, w s ∂P := by
  have hm : 0 ≤ ∫ s, w s ∂P := integral_nonneg hw0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let B : Bool → Fin p → S → ℝ := fun a b => blockMean fun i => N a (b, i)
  have hBm : ∀ a b, Measurable (B a b) := fun a b => measurable_blockMean fun i => hNm a (b, i)
  have hB : ∀ a b s, |B a b s| ≤ 1 := fun a b => abs_blockMean_le fun i s => hN a (b, i) s
  have hprodB : ∀ {q : ℕ} {x : Fin q → ℝ}, (∀ b, |x b| ≤ 1) → |∏ b, x b| ≤ 1 := fun hx => by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => hx b
  have hwi := integrable_weight (P := P) hw hw0 hw1
  have hPi : ∀ a, Integrable (fun s => w s * ∏ b, B a b s) P := fun a =>
    integrable_weight_mul hw hw0 hw1 (Finset.measurable_fun_prod _ fun b _ => hBm a b)
      fun s => hprodB fun b => hB a b s
  -- the product of the block means
  have hmean : ∀ a, |∫ s, w s * ∏ b, B a b s ∂P - c a * ∫ s, w s ∂P| ≤ θ * ∫ s, w s ∂P := by
    intro a
    have hNi : ∀ τ : Fin p → Fin k, Integrable (fun s => w s * (∏ b, N a (b, τ b) s - c a)) P := by
      intro τ
      have h1 : Integrable (fun s => w s * ∏ b, N a (b, τ b) s) P :=
        integrable_weight_mul hw hw0 hw1 (Finset.measurable_fun_prod _ fun b _ => hNm a _)
          fun s => hprodB fun b => hN a _ s
      refine (h1.sub (hwi.const_mul (c a))).congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]
      ring
    have hcard : (∑ _τ : Fin p → Fin k, (1 : ℝ)) = (k : ℝ) ^ p := by simp
    have h1 : ∀ s, w s * ∏ b, B a b s - c a * w s =
        ((k : ℝ) ^ p)⁻¹ * ∑ τ : Fin p → Fin k, w s * (∏ b, N a (b, τ b) s - c a) := by
      intro s
      have h2 : ∏ b, B a b s = ((k : ℝ) ^ p)⁻¹ * ∑ τ : Fin p → Fin k, ∏ b, N a (b, τ b) s := by
        simp only [B, blockMean, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [h2, ← mul_sum, sum_sub_distrib]
      have h3 : ∑ _τ : Fin p → Fin k, c a = (k : ℝ) ^ p * c a := by
        rw [← hcard, sum_mul]
        simp
      rw [h3]
      field_simp
    have h2 : ∫ s, w s * ∏ b, B a b s ∂P - c a * ∫ s, w s ∂P =
        ((k : ℝ) ^ p)⁻¹ * ∑ τ : Fin p → Fin k, ∫ s, w s * (∏ b, N a (b, τ b) s - c a) ∂P := by
      rw [← integral_const_mul, ← integral_sub (hPi a) (hwi.const_mul _)]
      simp_rw [h1]
      rw [integral_const_mul, integral_finsetSum _ fun τ _ => hNi τ]
    rw [h2, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun τ _ => hprod a τ).trans (le_of_eq ?_))
    rw [← hcard, sum_mul]
    simp
  -- the block means of the two families
  have hdiff : ∀ b, ∫ s, w s * |B false b s - B true b s| ∂P ≤ l * ∫ s, w s ∂P := by
    intro b
    refine integral_abs_le_of_sq hw hw0 hw1 ((hBm false b).sub (hBm true b)) (B := 2)
      (fun s => (abs_sub _ _).trans (by linarith [hB false b s, hB true b s])) hl ?_
    refine (integral_sq_blockMean_le (P := P) hw hw0 hw1 hk (fun i => hNm false (b, i))
      (fun i => hNm true (b, i)) (fun i => hN false (b, i)) (fun i => hN true (b, i)) hu
      (fun i j hij => hin false _ _ (by simpa using hij))
      (fun i j hij => hin true _ _ (by simpa using hij)) fun i j => hcross _ _).trans ?_
    exact mul_le_mul_of_nonneg_right hsmall hm
  have hBd : ∀ b s, |B false b s - B true b s| ≤ 2 := fun b s =>
    (abs_sub _ _).trans (by linarith [hB false b s, hB true b s])
  have habs : ∀ b, Measurable fun s => |B false b s - B true b s| := fun b =>
    continuous_abs.measurable.comp ((hBm false b).sub (hBm true b))
  have hId : ∀ b, Integrable (fun s => w s * |B false b s - B true b s|) P := fun b =>
    integrable_weight_mul hw hw0 hw1 (habs b) (B := 2) fun s => by
      rw [abs_abs]
      exact hBd b s
  have hdist : |∫ s, w s * ∏ b, B false b s ∂P - ∫ s, w s * ∏ b, B true b s ∂P| ≤
      p * l * ∫ s, w s ∂P := by
    rw [← integral_sub (hPi false) (hPi true)]
    calc |∫ s, (w s * ∏ b, B false b s - w s * ∏ b, B true b s) ∂P|
        ≤ ∫ s, |w s * ∏ b, B false b s - w s * ∏ b, B true b s| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ s, ∑ b, w s * |B false b s - B true b s| ∂P := by
          refine integral_mono ((hPi false).sub (hPi true)).abs
              (integrable_finsetSum _ fun b _ => hId b)
            fun s => ?_
          change |w s * ∏ b, B false b s - w s * ∏ b, B true b s| ≤ _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 s), ← mul_sum]
          exact mul_le_mul_of_nonneg_left (abs_prod_sub_prod_le_sum (fun b => hB false b s)
            fun b => hB true b s) (hw0 s)
      _ = ∑ b, ∫ s, w s * |B false b s - B true b s| ∂P := integral_finsetSum _ fun b _ => hId b
      _ ≤ ∑ _b : Fin p, l * ∫ s, w s ∂P := sum_le_sum fun b _ => hdiff b
      _ = p * l * ∫ s, w s ∂P := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h1 := hmean false
  have h2 := hmean true
  have h3 : |c false - c true| * ∫ s, w s ∂P = |c false * ∫ s, w s ∂P - c true * ∫ s, w s ∂P| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hm]
  rw [h3]
  rw [abs_le] at h1 h2 hdist ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hdist.1, hdist.2]

end KacSpinGlass.Limit
