-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.WindowLimit

/-!
# From one large window to a family of windows, with a further bounded observable

`tendsto_windows` for observables which also contain the spins at given sites. The windows and the
sites are moved together to a common cube at `0`; there the overlaps in the windows are compared
with the overlaps in the large cube, while the product of the spins is a factor of modulus one.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit

/-- A product of spins has modulus one. -/
theorem windowSpins_abs_prod {S : Type} {m n : ℕ} (A : Fin m → Finset (Fin n)) (y : Fin m → S)
    (σ : Fin n → S → Bool) : |∏ r, ∏ a ∈ A r, spin (σ a (y r))| = 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun a _ => ?_
  unfold spin
  split_ifs <;> simp

/-- The windows and the sites may be translated together. -/
theorem windowSpins_shift {d L : ℕ} [NeZero L] (J : Torus d L → ℝ) (β : ℝ) {p m n : ℕ}
    (x : Fin p → Torus d L) (s : Fin p → ℕ) (y : Fin m → Torus d L) (x₀ : Torus d L)
    (A : Fin m → Finset (Fin n)) (T : (Fin p → Fin n → Fin n → ℝ) → ℝ) :
    kacMoment J β (Fin n) (fun σ => T (fun j => overlapMatrix (cube (x j) (s j)) σ) *
        ∏ r, ∏ a ∈ A r, spin (σ a (y r))) =
      kacMoment J β (Fin n) (fun σ => T (fun j => overlapMatrix (cube (x j - x₀) (s j)) σ) *
        ∏ r, ∏ a ∈ A r, spin (σ a (y r - x₀))) := by
  rw [← kacMoment_translate J β (Fin n) (fun σ =>
    T (fun j => overlapMatrix (cube (x j - x₀) (s j)) σ) *
      ∏ r, ∏ a ∈ A r, spin (σ a (y r - x₀))) x₀]
  congr 1
  funext σ
  have h1 : (fun j => overlapMatrix (cube (x j) (s j)) σ) =
      fun j => overlapMatrix (cube (x j - x₀) (s j)) fun a z => σ a (z + x₀) := by
    funext j a b
    exact (ident_overlap_shift (x j) x₀ (s j) (σ a) (σ b)).symm
  simp only [h1, sub_add_cancel]

/-- One centre of the common cube for every index. -/
theorem windowSpins_centre {d : ℕ} {L : ℕ → ℕ} {p m : ℕ} {x : ∀ N, Fin p → Torus d (L N)}
    {s : ℕ → Fin p → ℕ} {y : ∀ N, Fin m → Torus d (L N)} {W : ℕ → ℕ}
    (h : ∀ᶠ N in atTop, ∃ x₀ : Torus d (L N),
      (∀ j, cube (x N j) (s N j) ⊆ cube x₀ (W N)) ∧ ∀ r, y N r ∈ cube x₀ (W N)) :
    ∃ x₀ : ∀ N, Torus d (L N), ∀ᶠ N in atTop,
      (∀ j, cube (x N j) (s N j) ⊆ cube (x₀ N) (W N)) ∧ ∀ r, y N r ∈ cube (x₀ N) (W N) := by
  classical
  refine ⟨fun N => if h : ∃ x₀ : Torus d (L N),
    (∀ j, cube (x N j) (s N j) ⊆ cube x₀ (W N)) ∧ ∀ r, y N r ∈ cube x₀ (W N)
      then h.choose else 0, ?_⟩
  filter_upwards [h] with N hN
  rw [dite_eq_left hN]
  exact hN.choose_spec

/-- The common cube, moved to `0`, lies in the cube at `0` with the constant `max A₀ 1`. -/
theorem windowSpins_floor_le {R e : ℝ} (A₀ : ℝ) (hR : 0 ≤ R) :
    ⌊A₀ * R ^ e⌋₊ ≤ ⌊max A₀ 1 * R ^ e⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR _))

/-- The overlaps in the windows and in the large cube agree in the limit, in mean square. -/
theorem windowSpins_sync {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ} (hc : 0 < c)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (H34 : ident_SyncHyp d K β c L R) {A₁ : ℝ} (hA₁ : 0 < A₁) {p : ℕ}
    (x : ∀ N, Fin p → Torus d (L N)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun N => s N j) atTop atTop)
    (hsub : ∀ j, ∀ᶠ N in atTop, cube (x N j) (s N j) ⊆ cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) (n : ℕ) :
    Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
      ∑ j, ∑ a, ∑ b, (overlap (cube (x N j) (s N j)) (σ a) (σ b) -
        overlap (cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0) := by
  simp only [ident_kacMoment_sum]
  refine ident_tendsto_sum_zero fun j => ident_tendsto_sum_zero fun a => ident_tendsto_sum_zero
    fun b => ?_
  exact ident_pair_sync hd hc hR H34 hA₁ (Fin n) a b (fun N => x N j) (fun N => s N j)
    (hs j) (hsub j)

/-- With a factor of modulus at most one, the windows may be replaced by the large cube. -/
theorem windowSpins_compare {d L : ℕ} [NeZero L] (J : Torus d L → ℝ) (β : ℝ) {p n : ℕ}
    (x : Fin p → Torus d L) (s : Fin p → ℕ) (W : ℕ) (P : (Fin n → Torus d L → Bool) → ℝ)
    (hP : ∀ σ, |P σ| ≤ 1) (T : (Fin p → Fin n → Fin n → ℝ) → ℝ) {ε C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ M M' : Fin p → Fin n → Fin n → ℝ, ‖M‖ ≤ 1 → ‖M'‖ ≤ 1 →
      |T M - T M'| ≤ ε + C * dist M M' ^ 2) :
    |kacMoment J β (Fin n) (fun σ => T (fun j => overlapMatrix (cube (x j) (s j)) σ) * P σ) -
      kacMoment J β (Fin n) (fun σ => T (fun _ => overlapMatrix (cube 0 W) σ) * P σ)| ≤
      ε + C * kacMoment J β (Fin n) fun σ => ∑ j, ∑ a, ∑ b,
        (overlap (cube (x j) (s j)) (σ a) (σ b) - overlap (cube 0 W) (σ a) (σ b)) ^ 2 := by
  have h := ident_kac_compare J β (Fin n) T hC0 hC P hP
    (fun σ => fun j => overlapMatrix (cube (x j) (s j)) σ)
    (fun σ => fun _ => overlapMatrix (cube 0 W) σ)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    _ (fun σ => ident_dist_sq_le3 _ _)
  simp only [mul_comm (P _)] at h
  exact h

/-- `tendsto_windows_spins` for windows and sites which lie already in the large cube at `0`. -/
theorem windowSpins_tendsto_of_subset {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ}
    (hc : 0 < c) {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (H34 : ident_SyncHyp d K β c L R) {A₁ : ℝ} (hA₁ : 0 < A₁) {p : ℕ}
    (x : ∀ N, Fin p → Torus d (L N)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun N => s N j) atTop atTop)
    (hsub : ∀ j, ∀ᶠ N in atTop, cube (x N j) (s N j) ⊆ cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) {n : ℕ}
    (P : ∀ N, (Fin n → Torus d (L N) → Bool) → ℝ) (hP : ∀ N σ, |P N σ| ≤ 1)
    (T : (Fin p → Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) {ℓ : ℝ}
    (hU : Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
      T (fun _ => overlapMatrix (cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) σ) * P N σ) atTop (𝓝 ℓ)) :
    Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
      T (fun j => overlapMatrix (cube (x N j) (s N j)) σ) * P N σ) atTop (𝓝 ℓ) := by
  refine ident_tendsto_of_close hU fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := ident_unif_quadratic T hT (half_pos hε)
  have hQ := (windowSpins_sync hd hc hR H34 hA₁ x s hs hsub n).const_mul C
  rw [mul_zero] at hQ
  filter_upwards [hQ.eventually (eventually_le_nhds (half_pos hε))] with N hN
  have h := windowSpins_compare (kacProfile K (R N) (L N)) β (x N) (s N)
    ⌊A₁ * R N ^ (1 + c)⌋₊ (P N) (hP N) T hC0 hC
  linarith

/-- If the joint moments of the overlaps in the large cubes at `0` and of the spins at `m` distinct
sites of them converge, for every sequence of sites, then the joint moments for `p` windows and `m`
distinct sites in a common large cube converge to the same limits. -/
theorem tendsto_windows_spins {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ} (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (H34 : ident_SyncHyp d K β c L R) {m : ℕ}
    {lim : ∀ n : ℕ, (Fin m → Finset (Fin n)) → ((Fin n → Fin n → ℝ) → ℝ) → ℝ}
    (hid : ∀ A₁ : ℝ, 0 < A₁ → ∀ y : ∀ N, Fin m → Torus d (L N),
      (∀ᶠ N in atTop, Function.Injective (y N)) →
      (∀ᶠ N in atTop, ∀ r, y N r ∈ cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) →
      ∀ (n : ℕ) (A : Fin m → Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
        Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
          T (overlapMatrix (cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) σ) *
            ∏ r, ∏ a ∈ A r, spin (σ a (y N r))) atTop (𝓝 (lim n A T)))
    {p : ℕ} (x : ∀ N, Fin p → Torus d (L N)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun N => s N j) atTop atTop) (y : ∀ N, Fin m → Torus d (L N))
    (hy : ∀ᶠ N in atTop, Function.Injective (y N)) (A₀ : ℝ)
    (hdiam : ∀ᶠ N in atTop, ∃ x₀ : Torus d (L N),
      (∀ j, cube (x N j) (s N j) ⊆ cube x₀ ⌊A₀ * R N ^ (1 + c)⌋₊) ∧
      ∀ r, y N r ∈ cube x₀ ⌊A₀ * R N ^ (1 + c)⌋₊)
    (n : ℕ) (A : Fin m → Finset (Fin n)) (T : (Fin p → Fin n → Fin n → ℝ) → ℝ)
    (hT : Continuous T) :
    Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
        T (fun j => overlapMatrix (cube (x N j) (s N j)) σ) *
          ∏ r, ∏ a ∈ A r, spin (σ a (y N r))) atTop
      (𝓝 (lim n A fun M => T fun _ => M)) := by
  have hA₁ : 0 < max A₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨x₀, hx₀⟩ := windowSpins_centre hdiam
  have hy' : ∀ᶠ N in atTop, Function.Injective fun r => y N r - x₀ N :=
    hy.mono fun N hN => (sub_left_injective (b := x₀ N)).comp hN
  have hmem : ∀ᶠ N in atTop, ∀ r, y N r - x₀ N ∈ cube 0 ⌊max A₀ 1 * R N ^ (1 + c)⌋₊ := by
    filter_upwards [hR.eventually_ge_atTop 0, hx₀] with N hN hxN r
    exact ident_cube_mono 0 (windowSpins_floor_le A₀ hN) (ident_mem_cube_shift (hxN.2 r))
  have hsub : ∀ j, ∀ᶠ N in atTop,
      cube (x N j - x₀ N) (s N j) ⊆ cube 0 ⌊max A₀ 1 * R N ^ (1 + c)⌋₊ := fun j => by
    filter_upwards [hR.eventually_ge_atTop 0, hx₀] with N hN hxN
    exact (ident_cube_subset_shift (hxN.1 j)).trans
      (ident_cube_mono 0 (windowSpins_floor_le A₀ hN))
  simp only [fun N => windowSpins_shift (kacProfile K (R N) (L N)) β (x N) (s N) (y N) (x₀ N) A T]
  exact windowSpins_tendsto_of_subset hd hc hR H34 hA₁ (fun N j => x N j - x₀ N) s hs hsub
    (fun N σ => ∏ r, ∏ a ∈ A r, spin (σ a (y N r - x₀ N)))
    (fun N σ => (windowSpins_abs_prod A _ σ).le) T hT
    (hid _ hA₁ (fun N r => y N r - x₀ N) hy' hmem n A (fun M => T fun _ => M)
      (hT.comp (continuous_pi fun _ => continuous_id)))

end KacSpinGlass
