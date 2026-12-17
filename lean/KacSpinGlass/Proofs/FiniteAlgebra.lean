-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite algebra, elementary real analysis and second-moment bounds

* The projection onto constants is dominated by a positive semidefinite circulant kernel whose
  rows sum to one.
* Schur's test for a symmetric nonnegative matrix with a positive fixed vector.
* Exchanging two sites changes the circulant bond variances by a controlled amount.
* Two elementary bounds on differences of square roots.
* The tail bound for the squares of a nonincreasing nonnegative sequence of total mass at most one.
* The second moment of a sum of `l` terms is at most `l²` times the largest second moment.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory

/-! ## The projection onto constants -/

/-- Rows of a coupling profile sum to one. -/
theorem FiniteAlgebra_row_sum {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hsum : ∑ x, J x = 1) (x : Λ) : ∑ y, J (x - y) = 1 := by
  rw [← hsum]
  simpa using (Equiv.subLeft x).sum_comp J

/-- Columns of a coupling profile sum to one. -/
theorem FiniteAlgebra_col_sum {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hsum : ∑ x, J x = 1) (y : Λ) : ∑ x, J (x - y) = 1 := by
  rw [← hsum]
  simpa using (Equiv.subRight y).sum_comp J

/-- Expansion of the quadratic form at `v - c`. -/
theorem FiniteAlgebra_expand {Λ : Type} [Fintype Λ] (K : Λ → Λ → ℝ) (v : Λ → ℝ) (c : ℝ) :
    ∑ x, ∑ y, K x y * (v x - c) * (v y - c) =
      ∑ x, ∑ y, K x y * v x * v y - c * ∑ x, ∑ y, K x y * v x
        - c * ∑ x, ∑ y, K x y * v y + c ^ 2 * ∑ x, ∑ y, K x y := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem prop_2_2_projection_proof {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J) (v : Λ → ℝ) :
    (∑ x, v x) ^ 2 / Fintype.card Λ ≤ ∑ x, ∑ y, J (x - y) * v x * v y := by
  obtain ⟨-, -, hsum⟩ := hJ
  have : Nonempty Λ := ⟨0⟩
  have hN : (0 : ℝ) < Fintype.card Λ := Nat.cast_pos.mpr Fintype.card_pos
  have hrowv : ∑ x, ∑ y, J (x - y) * v x = ∑ x, v x := by
    simp_rw [← Finset.sum_mul, FiniteAlgebra_row_sum J hsum, one_mul]
  have hcolv : ∑ x, ∑ y, J (x - y) * v y = ∑ x, v x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, FiniteAlgebra_col_sum J hsum, one_mul]
  have htot : ∑ x, ∑ y, J (x - y) = (Fintype.card Λ : ℝ) := by
    simp [FiniteAlgebra_row_sum J hsum]
  have hq := hpsd (fun x => v x - (∑ x, v x) / Fintype.card Λ)
  rw [FiniteAlgebra_expand (fun x y => J (x - y)), hrowv, hcolv, htot] at hq
  have hc : (∑ x, v x) / Fintype.card Λ * Fintype.card Λ = ∑ x, v x :=
    div_mul_cancel₀ _ hN.ne'
  have hsq : ((∑ x, v x) / Fintype.card Λ) ^ 2 * Fintype.card Λ
      = (∑ x, v x) / Fintype.card Λ * ∑ x, v x := by
    rw [sq, mul_assoc, hc]
  have hgoal : (∑ x, v x) ^ 2 / Fintype.card Λ = (∑ x, v x) / Fintype.card Λ * ∑ x, v x := by
    ring
  rw [hgoal]
  linarith

/-! ## Schur's test -/

/-- The weighted arithmetic-geometric mean inequality used in Schur's test. -/
theorem FiniteAlgebra_amgm (p q hp hq : ℝ) (hp0 : 0 < hp) (hq0 : 0 < hq) :
    p * q ≤ (hq * (p ^ 2 / hp) + hp * (q ^ 2 / hq)) / 2 := by
  have key : (hq * (p ^ 2 / hp) + hp * (q ^ 2 / hq)) / 2 - p * q
      = (p * hq - q * hp) ^ 2 / (2 * hp * hq) := by
    field_simp
    ring
  have : 0 ≤ (p * hq - q * hp) ^ 2 / (2 * hp * hq) := by positivity
  linarith

theorem prop_2_4_schur_proof {ι : Type} [Fintype ι] (W : ι → ι → ℝ)
    (hsymm : ∀ b c, W b c = W c b)
    (hnn : ∀ b c, 0 ≤ W b c) (h : ι → ℝ) (hpos : ∀ b, 0 < h b)
    (hfix : ∀ b, ∑ c, W b c * h c = h b) (u : ι → ℝ) :
    ∑ b, ∑ c, W b c * u b * u c ≤ ∑ b, u b ^ 2 := by
  have hpt : ∀ b c, W b c * u b * u c ≤
      (W b c * h c * (u b ^ 2 / h b) + W c b * h b * (u c ^ 2 / h c)) / 2 := by
    intro b c
    rw [← hsymm b c]
    calc W b c * u b * u c = W b c * (u b * u c) := by ring
      _ ≤ W b c * ((h c * (u b ^ 2 / h b) + h b * (u c ^ 2 / h c)) / 2) :=
          mul_le_mul_of_nonneg_left
            (FiniteAlgebra_amgm (u b) (u c) (h b) (h c) (hpos b) (hpos c)) (hnn b c)
      _ = (W b c * h c * (u b ^ 2 / h b) + W b c * h b * (u c ^ 2 / h c)) / 2 := by ring
  have hA : ∀ b, ∑ c, W b c * h c * (u b ^ 2 / h b) = u b ^ 2 := by
    intro b
    rw [← Finset.sum_mul, hfix b]
    field_simp [(hpos b).ne']
  have hB : ∑ b, ∑ c, W c b * h b * (u c ^ 2 / h c) = ∑ c, u c ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => hA c
  calc ∑ b, ∑ c, W b c * u b * u c
      ≤ ∑ b, ∑ c, (W b c * h c * (u b ^ 2 / h b) + W c b * h b * (u c ^ 2 / h c)) / 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hpt b c
    _ = (∑ b, ∑ c, W b c * h c * (u b ^ 2 / h b)
          + ∑ b, ∑ c, W c b * h b * (u c ^ 2 / h c)) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ = (∑ b, u b ^ 2 + ∑ c, u c ^ 2) / 2 := by
        rw [hB, Finset.sum_congr rfl fun b _ => hA b]
    _ = ∑ b, u b ^ 2 := by ring

/-! ## Exchanging two sites -/

/-- Composing with a transposition changes a function at the two exchanged points only. -/
theorem FiniteAlgebra_swap_sum {Λ : Type} [Fintype Λ] [DecidableEq Λ] (F : Λ → ℝ) (x y : Λ) :
    ∑ i, |F (Equiv.swap x y i) - F i| = 2 * |F x - F y| := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [Fintype.sum_eq_add x y hxy]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, abs_sub_comm (F y)]
      ring
    · rintro i ⟨hx, hy⟩
      rw [Equiv.swap_apply_of_ne_of_ne hx hy, sub_self, abs_zero]

theorem lemma_3_3_swap_proof {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (heven : ∀ z, J (-z) = J z) (x y : Λ) :
    ∑ i, ∑ j, |J (Equiv.swap x y i - Equiv.swap x y j) / 2 - J (i - j) / 2| ≤
      2 * ∑ z, |J z - J (z + x - y)| := by
  have hS : ∑ j, |J (x - j) - J (y - j)| = ∑ z, |J z - J (z + x - y)| := by
    rw [← (Equiv.subLeft y).sum_comp (fun z => |J z - J (z + x - y)|)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.subLeft_apply]
    have hj : y - j + x - y = x - j := by abel
    rw [hj, abs_sub_comm]
  have hfirst : ∑ i, ∑ j, |J (Equiv.swap x y i - Equiv.swap x y j) - J (i - Equiv.swap x y j)|
      = 2 * ∑ j, |J (x - j) - J (y - j)| := by
    rw [Finset.sum_comm]
    have hrow : ∀ j, ∑ i, |J (Equiv.swap x y i - Equiv.swap x y j) - J (i - Equiv.swap x y j)|
        = 2 * |J (x - Equiv.swap x y j) - J (y - Equiv.swap x y j)| :=
      fun j => FiniteAlgebra_swap_sum (fun i => J (i - Equiv.swap x y j)) x y
    rw [Finset.sum_congr rfl fun j _ => hrow j, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.swap x y) (fun j => |J (x - j) - J (y - j)|)
  have hsecond : ∑ i, ∑ j, |J (i - Equiv.swap x y j) - J (i - j)|
      = 2 * ∑ j, |J (x - j) - J (y - j)| := by
    have hcol : ∀ i, ∑ j, |J (i - Equiv.swap x y j) - J (i - j)|
        = 2 * |J (x - i) - J (y - i)| := by
      intro i
      have hi := FiniteAlgebra_swap_sum (fun j => J (i - j)) x y
      rw [hi, ← heven (i - x), ← heven (i - y), neg_sub, neg_sub]
    rw [Finset.sum_congr rfl fun i _ => hcol i, Finset.mul_sum]
  have hpt : ∀ i j, |J (Equiv.swap x y i - Equiv.swap x y j) / 2 - J (i - j) / 2| ≤
      (|J (Equiv.swap x y i - Equiv.swap x y j) - J (i - Equiv.swap x y j)|
        + |J (i - Equiv.swap x y j) - J (i - j)|) / 2 := by
    intro i j
    rw [← sub_div, abs_div, abs_two]
    gcongr
    exact abs_sub_le _ _ _
  calc ∑ i, ∑ j, |J (Equiv.swap x y i - Equiv.swap x y j) / 2 - J (i - j) / 2|
      ≤ ∑ i, ∑ j, (|J (Equiv.swap x y i - Equiv.swap x y j) - J (i - Equiv.swap x y j)|
          + |J (i - Equiv.swap x y j) - J (i - j)|) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (∑ i, ∑ j, |J (Equiv.swap x y i - Equiv.swap x y j) - J (i - Equiv.swap x y j)|
          + ∑ i, ∑ j, |J (i - Equiv.swap x y j) - J (i - j)|) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ = 2 * ∑ z, |J z - J (z + x - y)| := by
        rw [hfirst, hsecond, hS]
        ring

/-! ## Square-root bounds -/

theorem lemma_3_1_sqrt_bounds_proof :
    (∀ a b : ℝ, 0 < a → 0 ≤ b → (Real.sqrt b - Real.sqrt a) ^ 2 ≤ (b - a) ^ 2 / a) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (Real.sqrt b - Real.sqrt a) ^ 2 ≤ |b - a|) := by
  constructor
  · intro a b ha hb
    have hsa := Real.sq_sqrt ha.le
    have hsb := Real.sq_sqrt hb
    have h0b := Real.sqrt_nonneg b
    have h0a := Real.sqrt_nonneg a
    have key : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
      linear_combination hsa - hsb
    rw [le_div_iff₀ ha, key, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg h0b h0a]
  · intro a b ha hb
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have h0b := Real.sqrt_nonneg b
    have h0a := Real.sqrt_nonneg a
    have key : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
      linear_combination hsa - hsb
    rw [key, abs_mul, abs_of_nonneg (add_nonneg h0b h0a), ← sq_abs, sq]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith

/-! ## Tail bound for a nonincreasing summable sequence -/

theorem sec_6_2_gram_tail_proof (lam : ℕ → ℝ) (hnn : ∀ j, 0 ≤ lam j) (hanti : Antitone lam)
    (hsum : Summable lam) (h1 : ∑' j, lam j ≤ 1) (k : ℕ) :
    ∑' j, lam (j + k) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  have hfin : ∑ j ∈ Finset.range (k + 1), lam j ≤ ∑' j, lam j :=
    hsum.sum_le_tsum _ (fun j _ => hnn j)
  have hlow : ∑ _j ∈ Finset.range (k + 1), lam k ≤ ∑ j ∈ Finset.range (k + 1), lam j :=
    Finset.sum_le_sum fun j hj => hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hk : ((k : ℝ) + 1) * lam k ≤ 1 := by
    have hconst : ∑ _j ∈ Finset.range (k + 1), lam k = ((k : ℝ) + 1) * lam k := by
      simp [Finset.sum_const, Finset.card_range]
    linarith
  have hlamk : lam k ≤ 1 / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hshift : Summable (fun j => lam (j + k)) := (summable_nat_add_iff k).mpr hsum
  have htail : ∑' j, lam (j + k) ≤ 1 := by
    have hsplit := hsum.sum_add_tsum_nat_add k
    have hpre : 0 ≤ ∑ j ∈ Finset.range k, lam j := Finset.sum_nonneg fun j _ => hnn j
    linarith
  have hbound : ∀ j, lam (j + k) ^ 2 ≤ lam k * lam (j + k) := by
    intro j
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hanti (Nat.le_add_left k j)) (hnn _)
  have hsq : Summable (fun j => lam (j + k) ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hbound (hshift.mul_left (lam k))
  calc ∑' j, lam (j + k) ^ 2 ≤ ∑' j, lam k * lam (j + k) :=
        hsq.tsum_le_tsum hbound (hshift.mul_left _)
    _ = lam k * ∑' j, lam (j + k) := tsum_mul_left
    _ ≤ lam k * 1 := mul_le_mul_of_nonneg_left htail (hnn k)
    _ ≤ 1 / ((k : ℝ) + 1) := by rw [mul_one]; exact hlamk

/-! ## Second moment of a sum -/

theorem prop_3_2_telescope_proof {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : ℕ) (X : Fin l → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (ε : ℝ)
    (hε : ∀ i, ∫ w, X i w ^ 2 ∂μ ≤ ε) :
    ∫ w, (∑ i, X i w) ^ 2 ∂μ ≤ (l : ℝ) ^ 2 * ε := by
  have hint : ∀ i, Integrable (fun w => X i w ^ 2) μ := fun i => (hX i).integrable_sq
  have hpt : ∀ w, (∑ i, X i w) ^ 2 ≤ (l : ℝ) * ∑ i, X i w ^ 2 := by
    intro w
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => X i w)
  calc ∫ w, (∑ i, X i w) ^ 2 ∂μ ≤ ∫ w, (l : ℝ) * ∑ i, X i w ^ 2 ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun w => sq_nonneg _
        · exact (integrable_finsetSum _ fun i _ => hint i).const_mul _
        · exact Filter.Eventually.of_forall hpt
    _ = (l : ℝ) * ∑ i, ∫ w, X i w ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    _ ≤ (l : ℝ) * ∑ _i : Fin l, ε := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun i _ => hε i
    _ = (l : ℝ) ^ 2 * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end KacSpinGlass
