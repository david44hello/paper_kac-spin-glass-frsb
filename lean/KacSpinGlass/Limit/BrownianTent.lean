-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Group

/-!
# Dyadic tents and the covariance of the Brownian bridge

`tent x = min x (1 - x)` on `[0, 1]` and `0` outside; `bridgeCov u v = min u v - u v` on the unit
square and `0` outside. The covariance is self-similar,

`bridgeCov u v = tent u * tent v + (bridgeCov (2u) (2v) + bridgeCov (2u - 1) (2v - 1)) / 2`,

and by iteration it is the sum over all dyadic tents (`tendsto_bridgeCov`). This replaces Parseval's
identity for the Haar functions in the construction of Brownian motion.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open Filter Topology Finset

/-- The tent on `[0, 1]` with top `1 / 2`, zero outside. -/
noncomputable def tent (x : ℝ) : ℝ := max 0 (min x (1 - x))

/-- The covariance `min u v - u v` of the Brownian bridge, zero outside the unit square. -/
noncomputable def bridgeCov (u v : ℝ) : ℝ := max 0 (min u v) * max 0 (1 - max u v)

/-! ## The tent -/

lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma tent_of_nonpos {x : ℝ} (hx : x ≤ 0) : tent x = 0 :=
  max_eq_left ((min_le_left _ _).trans hx)

lemma tent_of_one_le {x : ℝ} (hx : 1 ≤ x) : tent x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

lemma tent_of_le_half {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 2) : tent x = x := by
  rw [tent, min_eq_left (by linarith), max_eq_right h0]

lemma tent_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) (h1 : x ≤ 1) : tent x = 1 - x := by
  rw [tent, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma tent_le_half (x : ℝ) : tent x ≤ 1 / 2 := by
  refine max_le (by norm_num) ?_
  rcases le_total x (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-! ## The covariance -/

lemma bridgeCov_comm (u v : ℝ) : bridgeCov u v = bridgeCov v u := by
  rw [bridgeCov, bridgeCov, min_comm, max_comm u v]

lemma bridgeCov_nonneg (u v : ℝ) : 0 ≤ bridgeCov u v :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

lemma bridgeCov_of_le {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    bridgeCov u v = u * (1 - v) := by
  rw [bridgeCov, min_eq_left huv, max_eq_right huv, max_eq_right h0, max_eq_right (by linarith)]

lemma bridgeCov_of_nonpos {u v : ℝ} (hu : u ≤ 0) : bridgeCov u v = 0 := by
  rw [bridgeCov, max_eq_left ((min_le_left _ _).trans hu), zero_mul]

lemma bridgeCov_of_one_le {u v : ℝ} (hv : 1 ≤ v) : bridgeCov u v = 0 := by
  rw [bridgeCov, max_eq_left (b := 1 - max u v) (by linarith [le_max_right u v]), mul_zero]

lemma bridgeCov_le_tent (u v : ℝ) : bridgeCov u v ≤ tent u := by
  rcases le_total u 0 with h0 | h0
  · rw [bridgeCov_of_nonpos h0]; exact tent_nonneg u
  rcases le_total 1 u with h1 | h1
  · rw [bridgeCov_comm, bridgeCov_of_one_le h1]; exact tent_nonneg u
  refine le_trans ?_ (le_max_right _ _)
  have ha : max 0 (min u v) ≤ u := max_le h0 (min_le_left _ _)
  have hb : max 0 (1 - max u v) ≤ 1 - u := max_le (by linarith) (by linarith [le_max_left u v])
  have ha' : 0 ≤ max 0 (min u v) := le_max_left _ _
  have hb' : 0 ≤ max 0 (1 - max u v) := le_max_left _ _
  refine le_min ?_ ?_
  · exact (mul_le_of_le_one_right ha' (by linarith)).trans ha
  · exact (mul_le_of_le_one_left hb' (by linarith)).trans hb

/-- Self-similarity in the ordered case. -/
lemma bridgeCov_step_of_le {u v : ℝ} (huv : u ≤ v) :
    bridgeCov u v = tent u * tent v
      + (bridgeCov (2 * u) (2 * v) + bridgeCov (2 * u - 1) (2 * v - 1)) / 2 := by
  rcases le_total u 0 with h0 | h0
  · rw [bridgeCov_of_nonpos h0, tent_of_nonpos h0, bridgeCov_of_nonpos (by linarith),
      bridgeCov_of_nonpos (by linarith)]
    ring
  rcases le_total 1 v with h1 | h1
  · rw [bridgeCov_of_one_le h1, tent_of_one_le h1, bridgeCov_of_one_le (by linarith),
      bridgeCov_of_one_le (by linarith)]
    ring
  rw [bridgeCov_of_le h0 huv h1]
  rcases le_total v (1 / 2) with hv | hv
  · rw [tent_of_le_half h0 (huv.trans hv), tent_of_le_half (h0.trans huv) hv,
      bridgeCov_of_le (by linarith) (by linarith) (by linarith),
      bridgeCov_of_nonpos (u := 2 * u - 1) (by linarith)]
    ring
  rw [tent_of_half_le hv h1, bridgeCov_of_one_le (u := 2 * u) (by linarith)]
  rcases le_total u (1 / 2) with hu | hu
  · rw [tent_of_le_half h0 hu, bridgeCov_of_nonpos (by linarith)]
    ring
  · rw [tent_of_half_le hu (huv.trans h1),
      bridgeCov_of_le (by linarith) (by linarith) (by linarith)]
    ring

/-- The covariance of the bridge is self-similar. -/
lemma bridgeCov_step (u v : ℝ) :
    bridgeCov u v = tent u * tent v
      + (bridgeCov (2 * u) (2 * v) + bridgeCov (2 * u - 1) (2 * v - 1)) / 2 := by
  rcases le_total u v with h | h
  · exact bridgeCov_step_of_le h
  · rw [bridgeCov_comm u v, bridgeCov_comm (2 * u), bridgeCov_comm (2 * u - 1), mul_comm (tent u)]
    exact bridgeCov_step_of_le h

/-! ## Sums over one dyadic level -/

/-- The sum of `G (2 ^ n u - k) (2 ^ n v - k)` over `k < 2 ^ n`. -/
noncomputable def levelSum (G : ℝ → ℝ → ℝ) (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ n), G (2 ^ n * u - k) (2 ^ n * v - k)

lemma levelSum_zero (G : ℝ → ℝ → ℝ) (u v : ℝ) : levelSum G 0 u v = G u v := by
  simp [levelSum]

lemma levelSum_succ (G : ℝ → ℝ → ℝ) (n : ℕ) (u v : ℝ) :
    levelSum G (n + 1) u v
      = levelSum G n (2 * u) (2 * v) + levelSum G n (2 * u - 1) (2 * v - 1) := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [levelSum, h2, sum_range_add]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    congr 1 <;> ring
  · refine sum_congr rfl fun k _ => ?_
    congr 1 <;> push_cast <;> ring

/-- The sum of the tents of one level. -/
noncomputable def tentSum (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range (2 ^ n), tent (2 ^ n * u - k)

lemma tentSum_eq (n : ℕ) (u : ℝ) : tentSum n u = levelSum (fun x _ => tent x) n u u := rfl

lemma tentSum_succ (n : ℕ) (u : ℝ) :
    tentSum (n + 1) u = tentSum n (2 * u) + tentSum n (2 * u - 1) := by
  simp only [tentSum_eq, levelSum_succ]

lemma tentSum_of_nonpos (n : ℕ) {u : ℝ} (hu : u ≤ 0) : tentSum n u = 0 := by
  refine sum_eq_zero fun k _ => tent_of_nonpos ?_
  have h1 : (2 : ℝ) ^ n * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma tentSum_of_one_le (n : ℕ) {u : ℝ} (hu : 1 ≤ u) : tentSum n u = 0 := by
  refine sum_eq_zero fun k hk => tent_of_one_le ?_
  have h1 : (2 : ℝ) ^ n * 1 ≤ 2 ^ n * u := mul_le_mul_of_nonneg_left hu (by positivity)
  have h2 : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast mem_range.1 hk
  linarith

/-- At every point at most one tent of a level is not zero, so the sum is at most `1 / 2`. -/
lemma tentSum_le_half (n : ℕ) (u : ℝ) : tentSum n u ≤ 1 / 2 := by
  induction n generalizing u with
  | zero => simpa [tentSum] using tent_le_half u
  | succ n ih =>
    rw [tentSum_succ]
    rcases le_total u (1 / 2) with h | h
    · rw [tentSum_of_nonpos n (u := 2 * u - 1) (by linarith), add_zero]
      exact ih _
    · rw [tentSum_of_one_le n (u := 2 * u) (by linarith), zero_add]
      exact ih _

/-! ## The covariance is the sum over all tents -/

/-- The covariance after `N` steps of the recursion. -/
lemma bridgeCov_eq_sum (N : ℕ) (u v : ℝ) :
    bridgeCov u v
      = ∑ n ∈ range N, (1 / 2) ^ n * levelSum (fun x y => tent x * tent y) n u v
        + (1 / 2) ^ N * levelSum bridgeCov N u v := by
  induction N generalizing u v with
  | zero => simp [levelSum_zero]
  | succ N ih =>
    rw [sum_range_succ', levelSum_succ, levelSum_zero]
    simp only [levelSum_succ, pow_succ, mul_add, sum_add_distrib]
    rw [bridgeCov_step, ih (2 * u), ih (2 * u - 1)]
    have h (w z : ℝ) : ∑ n ∈ range N, (1 / 2 : ℝ) ^ n * (1 / 2)
          * levelSum (fun x y => tent x * tent y) n w z
        = (∑ n ∈ range N, (1 / 2 : ℝ) ^ n * levelSum (fun x y => tent x * tent y) n w z) / 2 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun n _ => by ring
    rw [h, h]
    ring

lemma levelSum_bridgeCov_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ levelSum bridgeCov n u v :=
  sum_nonneg fun _ _ => bridgeCov_nonneg _ _

lemma levelSum_bridgeCov_le (n : ℕ) (u v : ℝ) : levelSum bridgeCov n u v ≤ 1 / 2 :=
  (sum_le_sum fun _ _ => bridgeCov_le_tent _ _).trans (tentSum_le_half n u)

/-- The remainder of the recursion tends to zero. -/
lemma tendsto_remainder (u v : ℝ) :
    Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * levelSum bridgeCov N u v) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 2)
    rwa [zero_mul] at h0
  refine squeeze_zero (fun N => ?_) (fun N => ?_) h
  · exact mul_nonneg (by positivity) (levelSum_bridgeCov_nonneg N u v)
  · exact mul_le_mul_of_nonneg_left (levelSum_bridgeCov_le N u v) (by positivity)

/-- **The covariance of the bridge is the sum over the dyadic tents.** -/
theorem tendsto_bridgeCov (u v : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N,
      (1 / 2 : ℝ) ^ n * levelSum (fun x y => tent x * tent y) n u v) atTop
      (𝓝 (bridgeCov u v)) := by
  have h := (tendsto_const_nhds (x := bridgeCov u v)).sub (tendsto_remainder u v)
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [bridgeCov_eq_sum N u v]
  ring

end KacSpinGlass.Limit
