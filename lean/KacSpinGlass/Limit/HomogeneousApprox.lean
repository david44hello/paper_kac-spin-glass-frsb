-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Approximation of even homogeneous functions on the plane by absolute values of linear forms

A continuous even function `f` that is positively homogeneous of degree one is determined by
`t ↦ f (1, t)`. After subtraction of a multiple of `|y|` this function is `o(|t|)` at infinity, and
it is interpolated by a piecewise linear function that is constant outside a large interval. Such a
function is a combination of `1` and of the functions `|t - tᵢ|`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open Finset

/-! ## Piecewise linear interpolation -/

/-- The function that is `0` before `a`, `1` after `a + h` and linear in between. -/
noncomputable def ramp (h a t : ℝ) : ℝ := (|t - a| - |t - (a + h)|) / (2 * h) + 1 / 2

theorem ramp_eq_zero {h a t : ℝ} (hh : 0 < h) (ht : t ≤ a) : ramp h a t = 0 := by
  rw [ramp, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  field_simp
  ring

theorem ramp_eq_one {h a t : ℝ} (hh : 0 < h) (ht : a + h ≤ t) : ramp h a t = 1 := by
  rw [ramp, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  field_simp
  ring

theorem ramp_mem {h a t : ℝ} (hh : 0 < h) (h1 : a ≤ t) (h2 : t ≤ a + h) :
    0 ≤ ramp h a t ∧ ramp h a t ≤ 1 := by
  have h3 : ramp h a t = (t - a) / h := by
    rw [ramp, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    field_simp
    ring
  rw [h3]
  exact ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith)⟩

/-- The interpolation of `g` at the points `a, a + h, …, a + n h`, constant outside. -/
noncomputable def interp (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  g a + ∑ i ∈ range n, (g (a + (i + 1 : ℕ) * h) - g (a + i * h)) * ramp h (a + i * h) t

theorem interp_succ (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) (t : ℝ) :
    interp g h a (n + 1) t =
      interp g h a n t + (g (a + (n + 1 : ℕ) * h) - g (a + n * h)) * ramp h (a + n * h) t := by
  rw [interp, sum_range_succ, ← add_assoc]
  rfl

theorem interp_of_le (g : ℝ → ℝ) {h a t : ℝ} (hh : 0 < h) (n : ℕ) (ht : t ≤ a) :
    interp g h a n t = g a := by
  rw [interp, sum_eq_zero, add_zero]
  intro i _
  rw [ramp_eq_zero hh (ht.trans (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])), mul_zero]

theorem interp_of_ge (g : ℝ → ℝ) {h a t : ℝ} (hh : 0 < h) (n : ℕ) (ht : a + n * h ≤ t) :
    interp g h a n t = g (a + n * h) := by
  induction n with
  | zero => simp [interp]
  | succ n ih =>
    have h1 : a + (n + 1 : ℕ) * h = a + n * h + h := by push_cast; ring
    rw [interp_succ, ih (by linarith), ramp_eq_one hh (by linarith)]
    ring

theorem abs_interp_sub_le (g : ℝ → ℝ) {h a ω : ℝ} (hh : 0 < h) (N : ℕ)
    (hω : ∀ s ∈ Set.Icc a (a + N * h), ∀ t ∈ Set.Icc a (a + N * h), |s - t| ≤ h →
      |g s - g t| ≤ ω) (n : ℕ) (hn : n ≤ N) :
    ∀ t ∈ Set.Icc a (a + n * h), |interp g h a n t - g t| ≤ 2 * ω := by
  have hmono : ∀ m : ℕ, m ≤ N → a + m * h ∈ Set.Icc a (a + N * h) := fun m hm =>
    ⟨by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], by
      have : (m : ℝ) ≤ N := by exact_mod_cast hm
      nlinarith⟩
  have h0 : 0 ≤ ω := by
    have := hω a (by simpa using hmono 0 N.zero_le) a (by simpa using hmono 0 N.zero_le)
      (by simpa using hh.le)
    simpa using this
  induction n with
  | zero =>
    intro t ht
    have : t = a := le_antisymm (by simpa using ht.2) ht.1
    simpa [interp, this] using h0
  | succ n ih =>
    intro t ht
    have h1 : a + (n + 1 : ℕ) * h = a + n * h + h := by push_cast; ring
    rw [interp_succ]
    rcases le_total t (a + n * h) with h2 | h2
    · rw [ramp_eq_zero hh h2, mul_zero, add_zero]
      exact ih (by omega) t ⟨ht.1, h2⟩
    · rw [interp_of_ge g hh n h2]
      have h3 := ramp_mem hh h2 (h1 ▸ ht.2)
      have h4 := hmono n (by omega)
      have h5 := hmono (n + 1) hn
      have h6 : t ∈ Set.Icc a (a + N * h) := ⟨ht.1, ht.2.trans h5.2⟩
      have h7 := hω _ h4 t h6 (by rw [abs_le]; constructor <;> linarith [ht.2])
      have h8 := hω _ h5 _ h4 (by rw [h1, abs_le]; constructor <;> linarith)
      calc |g (a + n * h) + (g (a + (n + 1 : ℕ) * h) - g (a + n * h)) * ramp h (a + n * h) t - g t|
          = |(g (a + n * h) - g t) +
              (g (a + (n + 1 : ℕ) * h) - g (a + n * h)) * ramp h (a + n * h) t| := by ring_nf
        _ ≤ |g (a + n * h) - g t| +
              |g (a + (n + 1 : ℕ) * h) - g (a + n * h)| * |ramp h (a + n * h) t| := by
            rw [← abs_mul]
            exact abs_add_le _ _
        _ ≤ ω + ω * 1 := by
            refine add_le_add h7 (mul_le_mul h8 ?_ (abs_nonneg _) h0)
            rw [abs_of_nonneg h3.1]
            exact h3.2
        _ = 2 * ω := by ring

/-- A continuous function on `[-T, T]` has an interpolation with a small error. -/
theorem exists_interp {g : ℝ → ℝ} (hg : Continuous g) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    ∃ (h : ℝ) (n : ℕ), 0 < h ∧ -T + n * h = T ∧
      ∀ t ∈ Set.Icc (-T) T, |interp g h (-T) n t - g t| ≤ ω := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-T) T) hg.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ω / 2) (half_pos hω)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * T / δ)
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 * T / δ).trans hn
  have hN : -T + n * (2 * T / n) = T := by field_simp; ring
  refine ⟨2 * T / n, n, by positivity, hN, ?_⟩
  have hsmall : 2 * T / n < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have h := abs_interp_sub_le g (a := -T) (h := 2 * T / n) (ω := ω / 2) (by positivity) n
    (fun s hs t ht hst => by
      rw [hN] at hs ht
      have := hu s hs t ht (by rw [Real.dist_eq]; exact hst.trans_lt hsmall)
      rw [Real.dist_eq] at this
      exact this.le) n le_rfl
  rw [hN, mul_div_cancel₀ _ two_ne_zero] at h
  exact h

/-! ## Homogeneous functions -/

/-- The linear combinations of the functions `|p x + q y|`. -/
def absSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun (c : ℝ × ℝ) (v : ℝ × ℝ) => |c.1 * v.1 + c.2 * v.2|)

theorem abs_mem_absSpan (p q : ℝ) : (fun v : ℝ × ℝ => |p * v.1 + q * v.2|) ∈ absSpan :=
  Submodule.subset_span ⟨(p, q), rfl⟩

/-- `|x| L(y / x)` for the interpolation `L`, written with absolute values of linear forms. -/
noncomputable def homInterp (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  g a * |1 * v.1 + 0 * v.2| + ∑ i ∈ range n, (g (a + (i + 1 : ℕ) * h) - g (a + i * h)) *
    ((1 / (2 * h)) * |-(a + i * h) * v.1 + 1 * v.2| -
      (1 / (2 * h)) * |-(a + i * h + h) * v.1 + 1 * v.2| + 1 / 2 * |1 * v.1 + 0 * v.2|)

theorem homInterp_mem (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) : homInterp g h a n ∈ absSpan := by
  have h1 : homInterp g h a n = g a • (fun v : ℝ × ℝ => |1 * v.1 + 0 * v.2|) +
      ∑ i ∈ range n, (g (a + (i + 1 : ℕ) * h) - g (a + i * h)) •
        ((1 / (2 * h)) • (fun v : ℝ × ℝ => |-(a + i * h) * v.1 + 1 * v.2|) -
          (1 / (2 * h)) • (fun v : ℝ × ℝ => |-(a + i * h + h) * v.1 + 1 * v.2|) +
          (1 / 2 : ℝ) • fun v : ℝ × ℝ => |1 * v.1 + 0 * v.2|) := by
    funext v
    simp only [homInterp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  rw [h1]
  refine add_mem (Submodule.smul_mem _ _ (abs_mem_absSpan _ _)) (sum_mem fun i _ => ?_)
  exact Submodule.smul_mem _ _ (add_mem (sub_mem (Submodule.smul_mem _ _ (abs_mem_absSpan _ _))
    (Submodule.smul_mem _ _ (abs_mem_absSpan _ _))) (Submodule.smul_mem _ _ (abs_mem_absSpan _ _)))

theorem homInterp_of_ne (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    homInterp g h a n (x, y) = |x| * interp g h a n (y / x) := by
  have h1 : ∀ s : ℝ, |-s * x + y| = |x| * |y / x - s| := fun s => by
    rw [← abs_mul]
    congr 1
    field_simp
    ring
  rw [homInterp, interp, mul_add, mul_sum]
  simp only [one_mul, zero_mul, add_zero, h1, ramp]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

theorem homInterp_zero (g : ℝ → ℝ) (h a : ℝ) (n : ℕ) (y : ℝ) : homInterp g h a n (0, y) = 0 := by
  simp [homInterp]

section Homogeneous

variable {f : ℝ × ℝ → ℝ} (heven : ∀ v, f (-v) = f v)
  (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, f (c • v) = c * f v)

include heven hhom

/-- `f (s a, s b) = |s| f (a, b)`. -/
theorem hom_abs (s a b : ℝ) : f (s * a, s * b) = |s| * f (a, b) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← hhom s hs]
    rfl
  · rw [abs_of_nonpos hs, ← hhom (-s) (by linarith), ← heven]
    congr 1
    ext <;> simp

/-- The approximation with an element of the span. -/
theorem exists_mem_absSpan (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ absSpan, ∀ x y : ℝ, |f (x, y) - G (x, y)| ≤ ε * (|x| + |y|) := by
  have hc : Continuous fun s : ℝ => f (s, 1) := hf.comp (by fun_prop)
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hc 0 (ε / 2) (half_pos hε)
  let b := f (0, 1)
  let g : ℝ → ℝ := fun t => f (1, t) - b * |t|
  have hg : Continuous g := (hf.comp (by fun_prop)).sub (by fun_prop)
  have hT : 0 < 2 / δ := by positivity
  -- the remainder is small at infinity
  have hinf : ∀ t : ℝ, 2 / δ ≤ |t| → |g t| ≤ ε / 2 * |t| := by
    intro t ht
    have ht0 : 0 < |t| := hT.trans_le ht
    have ht1 : t ≠ 0 := abs_pos.1 ht0
    have h1 : f (1, t) = |t| * f (1 / t, 1) := by
      rw [← hom_abs heven hhom t]
      congr 2
      · field_simp
      · ring
    have h2 : dist (1 / t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_one, div_lt_iff₀ ht0]
      rw [div_le_iff₀ hδ] at ht
      linarith
    have h3 := hδf _ h2
    rw [Real.dist_eq] at h3
    have h4 : g t = |t| * (f (1 / t, 1) - f (0, 1)) := by
      simp only [g, b, h1]
      ring
    rw [h4, abs_mul, abs_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h3.le ht0.le
  obtain ⟨h, n, hh, hn, happ⟩ := exists_interp hg hT (half_pos hε)
  refine ⟨b • (fun v : ℝ × ℝ => |0 * v.1 + 1 * v.2|) + homInterp g h (-(2 / δ)) n,
    add_mem (Submodule.smul_mem _ _ (abs_mem_absSpan _ _)) (homInterp_mem _ _ _ _), fun x y => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add]
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : f (0, y) = b * |y| := by
      have := hom_abs heven hhom y 0 1
      rw [mul_zero, mul_one] at this
      rw [this, mul_comm]
    rw [homInterp_zero, h1]
    simp only [add_zero, sub_self, abs_zero, zero_add]
    positivity
  · have h1 : f (x, y) = |x| * f (1, y / x) := by
      rw [← hom_abs heven hhom x]
      congr 2
      · ring
      · field_simp
    have h2 : |y| = |x| * |y / x| := by
      rw [← abs_mul, mul_div_cancel₀ _ hx]
    have hx0 : 0 < |x| := abs_pos.2 hx
    rw [homInterp_of_ne _ _ _ _ hx]
    have h3 : f (x, y) - (b * |y| + |x| * interp g h (-(2 / δ)) n (y / x)) =
        |x| * (g (y / x) - interp g h (-(2 / δ)) n (y / x)) := by
      simp only [g]
      rw [h1, h2]
      ring
    rw [h3, abs_mul, abs_abs, h2, ← mul_one_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    generalize y / x = t
    have hεt : 0 ≤ ε * |t| := by positivity
    rcases le_total |t| (2 / δ) with h4 | h4
    · have h5 := happ t (abs_le.1 h4)
      rw [abs_sub_comm] at h5
      nlinarith
    · have h5 := hinf t h4
      have h6 : |interp g h (-(2 / δ)) n t| ≤ ε / 2 * |t| := by
        rcases le_abs'.1 h4 with h7 | h7
        · rw [interp_of_le g hh n h7]
          have := hinf (-(2 / δ)) (by rw [abs_neg, abs_of_pos hT])
          rw [abs_neg, abs_of_pos hT] at this
          exact this.trans (mul_le_mul_of_nonneg_left h4 (half_pos hε).le)
        · rw [interp_of_ge g hh n (by rw [hn]; exact h7), hn]
          have := hinf (2 / δ) (by rw [abs_of_pos hT])
          rw [abs_of_pos hT] at this
          exact this.trans (mul_le_mul_of_nonneg_left h4 (half_pos hε).le)
      have h7 := abs_sub (g t) (interp g h (-(2 / δ)) n t)
      nlinarith

end Homogeneous

/-- Every continuous even function on the plane that is positively homogeneous of degree one is
approximated by finite linear combinations of the functions `|p x + q y|`. -/
theorem exists_abs_linear_approx {f : ℝ × ℝ → ℝ} (hf : Continuous f) (heven : ∀ v, f (-v) = f v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, f (c • v) = c * f v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (w p q : Fin n → ℝ), ∀ x y : ℝ,
      |f (x, y) - ∑ i, (w i * |p i * x + q i * y|)| ≤ ε * (|x| + |y|) := by
  obtain ⟨G, hG, h⟩ := exists_mem_absSpan heven hhom hf hε
  obtain ⟨n, w, c, hc⟩ := Submodule.mem_span_set'.1 hG
  choose d hd using fun i => (c i).2
  refine ⟨n, w, fun i => (d i).1, fun i => (d i).2, fun x y => ?_⟩
  have h1 : G (x, y) = ∑ i, (w i * |(d i).1 * x + (d i).2 * y|) := by
    rw [← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hd]
  rw [← h1]
  exact h x y

end KacSpinGlass.Limit
