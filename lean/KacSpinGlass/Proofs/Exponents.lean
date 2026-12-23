-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exponent bookkeeping for the Kac rate

Elementary inequalities among real powers `R^e`:

* the rate exponent `a(d) = 7d/(7d+10)` satisfies `a(d) ≥ 7/17` for `d ≥ 1`, hence
  `c = 1/100 < a(d)/12`;
* with `s = R^{-5a/6}` and `u = R^{-2a/3}`, the five error terms
  `R^{-a}/s`, `s/u`, `u^{1/4}`, `R^{-1} u^{-1/4}`, `s` are each at most `R^{-a/6}`;
* for `0 < c < a(d)/12`, `(R^{1+c}/R)² R^{-a(d)/6} = R^{2c - a(d)/6} → 0`;
* the block scale `ℓ = ⌈R^{10/(10+7d)}⌉` satisfies `2 ≤ ℓ ≤ R/4`, `ℓ^{-7d/10} ≤ R^{-a(d)}`
  and `ℓ/R ≤ 2 R^{-a(d)}` for all large `R`.
-/

@[expose] public section

namespace KacSpinGlass

open Filter Topology

/-- `a(d) = 7d/(7d+10) ≥ 7/17` for every `d ≥ 1`. -/
theorem theorem_1_1_rate_exponent_ge_proof {d : ℕ} (hd : 1 ≤ d) :
    (7 / 17 : ℝ) ≤ rateExponent d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold rateExponent
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- `0 < 1/100 < a(d)/12` for every `d ≥ 1`. -/
theorem thm_1_2_c_hundredth_proof {d : ℕ} (hd : 1 ≤ d) :
    (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) < rateExponent d / 12 := by
  have h := theorem_1_1_rate_exponent_ge_proof hd
  constructor
  · norm_num
  · linarith

/-- With `s = R^{-5a/6}` and `u = R^{-2a/3}`, the five error terms sum to at most
`5 R^{-a/6}`. -/
theorem theorem_1_1_b_exponents_proof {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R) :
    R ^ (-a) / R ^ (-(5 * a / 6)) + R ^ (-(5 * a / 6)) / R ^ (-(2 * a / 3)) +
        (R ^ (-(2 * a / 3))) ^ (1 / 4 : ℝ) + R⁻¹ * (R ^ (-(2 * a / 3))) ^ (-(1 / 4 : ℝ)) +
        R ^ (-(5 * a / 6)) ≤
      5 * R ^ (-(a / 6)) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hterm1 : R ^ (-a) / R ^ (-(5 * a / 6)) = R ^ (-(a / 6)) := by
    rw [← Real.rpow_sub hR0]; congr 1; ring
  have hterm2 : R ^ (-(5 * a / 6)) / R ^ (-(2 * a / 3)) = R ^ (-(a / 6)) := by
    rw [← Real.rpow_sub hR0]; congr 1; ring
  have hterm3 : (R ^ (-(2 * a / 3))) ^ (1 / 4 : ℝ) = R ^ (-(a / 6)) := by
    rw [← Real.rpow_mul hR0.le]; congr 1; ring
  have hterm4 : R⁻¹ * (R ^ (-(2 * a / 3))) ^ (-(1 / 4 : ℝ)) = R ^ (-1 + a / 6) := by
    rw [← Real.rpow_mul hR0.le, ← Real.rpow_neg_one, ← Real.rpow_add hR0]; congr 1; ring
  have hterm4' : R ^ (-1 + a / 6) ≤ R ^ (-(a / 6)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hterm5 : R ^ (-(5 * a / 6)) ≤ R ^ (-(a / 6)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  rw [hterm1, hterm2, hterm3, hterm4]
  linarith

/-- For `c < a(d)/12`, `(R^{1+c}/R)² R^{-a(d)/6} → 0` as `R → ∞`. -/
theorem prop_3_2_exponent_proof {d : ℕ} {c : ℝ}
    (hca : c < rateExponent d / 12) :
    Tendsto (fun R : ℝ => (R ^ (1 + c) / R) ^ 2 * R ^ (-(rateExponent d / 6))) atTop
      (𝓝 0) := by
  have hpos : 0 < rateExponent d / 6 - 2 * c := by linarith
  refine (tendsto_rpow_neg_atTop hpos).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.rpow_add hR, Real.rpow_one, mul_div_cancel_left₀ _ hR.ne', sq,
    ← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  ring

/-- The block-scale estimates for `ℓ = ⌈R^θ⌉` with `θ + a = 1`, `θ b = a`, once `R ≥ 2` and
`R^a ≥ 8`. -/
theorem Exponents_scale_aux {θ a b R : ℝ} (hθ : 0 < θ) (hθa : θ + a = 1) (hθb : θ * b = a)
    (hb : 0 ≤ b) (hR2 : 2 ≤ R) (hR8 : 8 ≤ R ^ a) :
    2 ≤ ⌈R ^ θ⌉₊ ∧ (⌈R ^ θ⌉₊ : ℝ) ≤ R / 4 ∧ (⌈R ^ θ⌉₊ : ℝ) ^ (-b) ≤ R ^ (-a) ∧
      (⌈R ^ θ⌉₊ : ℝ) / R ≤ 2 * R ^ (-a) := by
  have hR0 : 0 < R := by linarith
  have hx1 : 1 < R ^ θ := Real.one_lt_rpow (by linarith) hθ
  have hx0 : 0 < R ^ θ := by linarith
  have hℓx : R ^ θ ≤ (⌈R ^ θ⌉₊ : ℝ) := Nat.le_ceil _
  have hℓlt : (⌈R ^ θ⌉₊ : ℝ) < R ^ θ + 1 := Nat.ceil_lt_add_one hx0.le
  have hℓ2 : (⌈R ^ θ⌉₊ : ℝ) ≤ 2 * R ^ θ := by linarith
  have hxR : R ^ θ * R ^ a = R := by rw [← Real.rpow_add hR0, hθa, Real.rpow_one]
  have hRa : R ^ (-a) = R ^ θ / R := by
    rw [show -a = θ - 1 by linarith, Real.rpow_sub hR0, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 1 < ⌈R ^ θ⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx1)
    omega
  · have h8 : R ^ θ * 8 ≤ R ^ θ * R ^ a := mul_le_mul_of_nonneg_left hR8 hx0.le
    linarith
  · calc (⌈R ^ θ⌉₊ : ℝ) ^ (-b) ≤ (R ^ θ) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos hx0 hℓx (by linarith)
      _ = R ^ (-a) := by
          rw [← Real.rpow_mul hR0.le, ← hθb]
          congr 1
          ring
  · rw [hRa]
    calc (⌈R ^ θ⌉₊ : ℝ) / R ≤ (2 * R ^ θ) / R := div_le_div_of_nonneg_right hℓ2 hR0.le
      _ = 2 * (R ^ θ / R) := by ring

/-- The block scale `ℓ = ⌈R^{10/(10+7d)}⌉` satisfies `2 ≤ ℓ ≤ R/4`, `ℓ^{-7d/10} ≤ R^{-a(d)}`
and `ℓ/R ≤ 2 R^{-a(d)}` for all large `R`. -/
theorem theorem_1_1_a_scale_proof {d : ℕ} (hd : 1 ≤ d) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      2 ≤ ⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) ≤ R / 4 ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) ^ (-(7 * d / 10 : ℝ)) ≤ R ^ (-rateExponent d) ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) / R ≤ 2 * R ^ (-rateExponent d) := by
  have ha : 0 < rateExponent d :=
    lt_of_lt_of_le (by norm_num) (theorem_1_1_rate_exponent_ge_proof hd)
  have hden1 : (10 + 7 * d : ℝ) ≠ 0 := by positivity
  have hden2 : (7 * d + 10 : ℝ) ≠ 0 := by positivity
  have hθpos : (0 : ℝ) < 10 / (10 + 7 * d : ℝ) := by positivity
  have hθa : 10 / (10 + 7 * d : ℝ) + rateExponent d = 1 := by
    unfold rateExponent
    field_simp
    ring
  have hθb : 10 / (10 + 7 * d : ℝ) * (7 * d / 10) = rateExponent d := by
    unfold rateExponent
    field_simp
    ring
  refine ⟨max 2 ((8 : ℝ) ^ (1 / rateExponent d)), le_trans (by norm_num) (le_max_left _ _),
    fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hR8 : (8 : ℝ) ^ (1 / rateExponent d) ≤ R := le_trans (le_max_right _ _) hR
  have h8 : (8 : ℝ) ≤ R ^ rateExponent d := by
    calc (8 : ℝ) = ((8 : ℝ) ^ (1 / rateExponent d)) ^ rateExponent d := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel ha.ne', Real.rpow_one]
      _ ≤ R ^ rateExponent d := Real.rpow_le_rpow (by positivity) hR8 ha.le
  exact Exponents_scale_aux hθpos hθa hθb (by positivity) hR2 h8

end KacSpinGlass
