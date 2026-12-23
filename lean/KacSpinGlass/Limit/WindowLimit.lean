-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.Assembly
public import KacSpinGlass.Limit.Defs

/-!
# From the macroblock to several windows

If the overlap arrays of the macroblocks converge to an array law, then the joint law of the arrays
of several windows converges to the repetition of one array. The windows have to lie in a common
cube only for all large `n`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open KacSpinGlass.Limit

theorem tendsto_windows {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ} (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (H34 : ident_SyncHyp d K β c L R) {law : Measure Arr}
    (hid : ∀ A₁ : ℝ, 0 < A₁ → ∀ (m : ℕ) (T : (Fin m → Fin m → ℝ) → ℝ), Continuous T →
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
        T (overlapMatrix (cube 0 ⌊A₁ * R n ^ (1 + c)⌋₊) σ)) atTop (𝓝 (∫ U, T (block m U) ∂law)))
    {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (m : ℕ) (T : (Fin p → Fin m → Fin m → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) atTop
      (𝓝 (∫ U, T (fun _ => block m U) ∂law)) := by
  have hA₁ : 0 < max A₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ∀ n, Torus d (L n), ∀ᶠ n in atTop, ∀ j,
      cube (x n j) (s n j) ⊆ cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊ := by
    classical
    refine ⟨fun n => if h : ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ then h.choose else 0, ?_⟩
    filter_upwards [hdiam] with n hn
    rw [dite_eq_left hn]
    exact hn.choose_spec
  have hU := hid _ hA₁ m (fun M => T fun _ => M) (hT.comp (continuous_pi fun _ => continuous_id))
  have hsub : ∀ j, ∀ᶠ n in atTop,
      cube (x n j - x₀ n) (s n j) ⊆ cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ := by
    intro j
    filter_upwards [hR.eventually_ge_atTop 0, hx₀] with n hn hxn
    refine (ident_cube_subset_shift (hxn j)).trans (ident_cube_mono 0 (Nat.floor_mono ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn _)
  have hshift : (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) =
      fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
        T fun j => overlapMatrix (cube (x n j - x₀ n) (s n j)) σ :=
    funext fun n => ident_shift_windows kacMoment_translate _ β (Fin m) (x n) (s n) (x₀ n) T
  rw [hshift]
  refine ident_tendsto_of_close hU fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := ident_unif_quadratic T hT (half_pos hε)
  have hQ : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
      ∑ j, ∑ a, ∑ b, (overlap (cube (x n j - x₀ n) (s n j)) (σ a) (σ b) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0) := by
    simp only [ident_kacMoment_sum]
    refine ident_tendsto_sum_zero fun j => ident_tendsto_sum_zero fun a => ident_tendsto_sum_zero
      fun b => ?_
    exact ident_pair_sync hd hc hR H34 hA₁ (Fin m) a b (fun n => x n j - x₀ n) (fun n => s n j)
      (hs j) (hsub j)
  have hQ' := (by simpa using hQ.const_mul C :
    Tendsto (fun n => C * kacMoment (kacProfile K (R n) (L n)) β (Fin m) fun σ =>
      ∑ j, ∑ a, ∑ b, (overlap (cube (x n j - x₀ n) (s n j)) (σ a) (σ b) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0))
  filter_upwards [hQ'.eventually (eventually_le_nhds (half_pos hε))] with n hn
  have h := ident_kac_compare (kacProfile K (R n) (L n)) β (Fin m) T hC0 hC (fun _ => 1)
    (fun _ => by simp)
    (fun σ => fun j => overlapMatrix (cube (x n j - x₀ n) (s n j)) σ)
    (fun σ => fun _ => overlapMatrix (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) σ)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    _ (fun σ => ident_dist_sq_le3 _ _)
  simp only [one_mul] at h
  simp only [overlapMatrix] at h hn ⊢
  linarith

end KacSpinGlass
