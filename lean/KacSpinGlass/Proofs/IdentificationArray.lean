-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.IdentificationInputs
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Limiting overlap arrays and quenched spin laws of the windows

Theorem 1.2(a) and Theorem 1.3(a) from the identification step, the finite-volume inputs, the
synchronization of local monomials and translation invariance.

* Translating all windows (and sites) by `-x₀` moves them into the macroblock
  `D_0 = {0, …, W-1}^d`, `W = ⌊A₁ R^{1+c}⌋` with `A₁ = max A₀ 1`, without changing the
  disorder-averaged statistics.
* The identification step applies to the macroblocks, whose finite-volume inputs are verified.
* Each window overlap is close to the macroblock overlap in mean square (synchronization of the
  single-site monomial `σ^a_x σ^b_x`, after relabelling the replicas), and a continuous test is
  uniformly continuous on the compact set of overlap arrays with entries in `[-1, 1]`; hence the
  window moments and the macroblock moments have the same limit.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Hypotheses in the form used by the assembly -/

/-- Synchronization of single-site monomials on two windows in a common cube, for fixed model
data and a fixed sequence of systems. -/
abbrev ident_SyncHyp (d : ℕ) (K : (Fin d → ℝ) → ℝ) (β c : ℝ) (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (R : ℕ → ℝ) : Prop :=
  ∀ (A₀ : ℝ) {k : ℕ} (f : (Fin k → Bool) → ℝ) (_ : ∀ v, |f v| ≤ 1)
    (x x' : ∀ n, Torus d (L n)) (s s' : ℕ → ℕ) (_ : Tendsto s atTop atTop)
    (_ : Tendsto s' atTop atTop)
    (_ : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊),
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
      (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0)

/-! ## Elementary analysis -/

theorem ident_tendsto_of_close {V U : ℕ → ℝ} {ℓ : ℝ} (hU : Tendsto U atTop (𝓝 ℓ))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, |V n - U n| ≤ ε) : Tendsto V atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds] at hU ⊢
  intro ε hε
  filter_upwards [hU (ε / 2) (half_pos hε), h (ε / 4) (by positivity)] with n h1 h2
  rw [Real.dist_eq] at h1 ⊢
  calc |V n - ℓ| ≤ |V n - U n| + |U n - ℓ| := abs_sub_le _ _ _
    _ < ε := by linarith

theorem ident_tendsto_sum_zero {κ : Type} [Fintype κ] {F : κ → ℕ → ℝ}
    (h : ∀ i, Tendsto (F i) atTop (𝓝 0)) : Tendsto (fun n => ∑ i, F i n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun i _ => h i

/-- A continuous function is uniformly continuous on the closed unit ball, in the quadratic
form `|T M - T M'| ≤ ε + C dist(M, M')²`. -/
theorem ident_unif_quadratic {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (T : E → ℝ)
    (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M M' : E, ‖M‖ ≤ 1 → ‖M'‖ ≤ 1 → |T M - T M'| ≤ ε + C * dist M M' ^ 2 := by
  have hcpt : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨δ, hδ, hδT⟩ := Metric.uniformContinuousOn_iff.mp
    (hcpt.uniformContinuousOn_of_continuous hT.continuousOn) ε hε
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hT.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨2 * B / δ ^ 2, by positivity, fun M M' hM hM' => ?_⟩
  have hMb : M ∈ Metric.closedBall (0 : E) 1 := by simpa using hM
  have hM'b : M' ∈ Metric.closedBall (0 : E) 1 := by simpa using hM'
  have hq : 0 ≤ 2 * B / δ ^ 2 * dist M M' ^ 2 := by positivity
  by_cases hd : dist M M' < δ
  · have h := hδT M hMb M' hM'b hd
    rw [Real.dist_eq] at h
    linarith
  · push Not at hd
    have h1 : |T M - T M'| ≤ 2 * B := by
      have e1 := hB M hMb
      have e2 := hB M' hM'b
      rw [Real.norm_eq_abs] at e1 e2
      calc |T M - T M'| ≤ |T M| + |T M'| := abs_sub _ _
        _ ≤ 2 * B := by linarith
    have h2 : 2 * B ≤ 2 * B / δ ^ 2 * dist M M' ^ 2 := by
      have hδ2 : δ ^ 2 ≤ dist M M' ^ 2 := pow_le_pow_left₀ hδ.le hd 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hδ2 (by linarith)
    linarith

theorem ident_dist_sq_le_pi {κ : Type} [Fintype κ] {Y : κ → Type} [∀ i, PseudoMetricSpace (Y i)]
    (M M' : ∀ i, Y i) (S : κ → ℝ) (hS : ∀ i, dist (M i) (M' i) ^ 2 ≤ S i) :
    dist M M' ^ 2 ≤ ∑ i, S i := by
  have hS0 : ∀ i, 0 ≤ S i := fun i => (sq_nonneg _).trans (hS i)
  have hle : dist M M' ≤ Real.sqrt (∑ i, S i) := by
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact (hS i).trans (Finset.single_le_sum (fun j _ => hS0 j) (Finset.mem_univ i))
  calc dist M M' ^ 2 ≤ Real.sqrt (∑ i, S i) ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
    _ = ∑ i, S i := Real.sq_sqrt (Finset.sum_nonneg fun i _ => hS0 i)

theorem ident_dist_sq_le2 {α γ : Type} [Fintype α] [Fintype γ] (M M' : α → γ → ℝ) :
    dist M M' ^ 2 ≤ ∑ a, ∑ b, (M a b - M' a b) ^ 2 :=
  ident_dist_sq_le_pi M M' _ fun a => ident_dist_sq_le_pi _ _ _ fun b => by
    rw [Real.dist_eq, sq_abs]

theorem ident_dist_sq_le3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (M M' : α → β → γ → ℝ) :
    dist M M' ^ 2 ≤ ∑ j, ∑ a, ∑ b, (M j a b - M' j a b) ^ 2 :=
  ident_dist_sq_le_pi M M' _ fun _ => ident_dist_sq_le2 _ _

theorem ident_norm_le2 {α γ : Type} [Fintype α] [Fintype γ] (M : α → γ → ℝ)
    (h : ∀ a b, |M a b| ≤ 1) : ‖M‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => by
      simpa [Real.norm_eq_abs] using h a b

theorem ident_norm_le3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (M : α → β → γ → ℝ)
    (h : ∀ j a b, |M j a b| ≤ 1) : ‖M‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ident_norm_le2 _ (h j)

/-! ## Comparison of two tests of overlap arrays -/

/-- If `|T M - T M'| ≤ ε + C dist(M, M')²` on the unit ball and `|P| ≤ 1`, the moments of
`P · T(M)` and `P · T(M')` differ by at most `ε + C E⟨Q⟩` for any `Q ≥ dist(M, M')²`. -/
theorem ident_kac_compare {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E] (T : E → ℝ)
    {ε C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m m' : E, ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → |T m - T m'| ≤ ε + C * dist m m' ^ 2)
    (P : (ι → Λ → Bool) → ℝ) (hP : ∀ σ, |P σ| ≤ 1) (M M' : (ι → Λ → Bool) → E)
    (hM : ∀ σ, ‖M σ‖ ≤ 1) (hM' : ∀ σ, ‖M' σ‖ ≤ 1) (Q : (ι → Λ → Bool) → ℝ)
    (hQ : ∀ σ, dist (M σ) (M' σ) ^ 2 ≤ Q σ) :
    |kacMoment J β ι (fun σ => P σ * T (M σ)) - kacMoment J β ι (fun σ => P σ * T (M' σ))| ≤
      ε + C * kacMoment J β ι Q := by
  rw [← ident_kacMoment_sub]
  refine (ident_abs_kacMoment_le J β ι _).trans ?_
  have hpt : ∀ σ, |P σ * T (M σ) - P σ * T (M' σ)| ≤ ε + C * Q σ := by
    intro σ
    rw [← mul_sub, abs_mul]
    have h1 := hC (M σ) (M' σ) (hM σ) (hM' σ)
    have h2 : C * dist (M σ) (M' σ) ^ 2 ≤ C * Q σ := mul_le_mul_of_nonneg_left (hQ σ) hC0
    calc |P σ| * |T (M σ) - T (M' σ)| ≤ 1 * |T (M σ) - T (M' σ)| :=
          mul_le_mul_of_nonneg_right (hP σ) (abs_nonneg _)
      _ ≤ ε + C * Q σ := by linarith
  calc kacMoment J β ι (fun σ => |P σ * T (M σ) - P σ * T (M' σ)|)
      ≤ kacMoment J β ι (fun σ => ε + C * Q σ) := ident_kacMoment_mono J β ι hpt
    _ = kacMoment J β ι (fun _ => ε) + kacMoment J β ι (fun σ => C * Q σ) :=
        ident_kacMoment_add J β ι _ _
    _ = ε + C * kacMoment J β ι Q := by
        rw [ident_kacMoment_const, ident_kacMoment_const_mul]

/-! ## Spin patterns and finite-volume inputs under modification -/

theorem ident_abs_spinPattern_le {S ι : Type} {m : ℕ} (A : Fin m → S) (e : ι → Fin m → Bool)
    (σ : ι → S → Bool) : |spinPattern A e σ| ≤ 1 := by
  unfold spinPattern
  split_ifs <;> simp

theorem ident_spinPattern_shift {d L : ℕ} {ι : Type} {m : ℕ} (A : Fin m → Torus d L)
    (e : ι → Fin m → Bool) (v : Torus d L) (σ : ι → Torus d L → Bool) :
    spinPattern (fun r => A r - v) e (fun i z => σ i (z + v)) = spinPattern A e σ := by
  have h : ∀ r, A r - v + v = A r := fun r => sub_add_cancel _ _
  unfold spinPattern
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 fun a r => by
      have h3 := h1 a r
      beta_reduce at h3
      rwa [h r] at h3).elim
  · exact (h1 fun a r => by
      beta_reduce
      rw [h r]
      exact h2 a r).elim
  · rfl

/-- The finite-volume inputs depend on the windows only eventually. -/
theorem ident_LocalInputs_congr {β q2 : ℝ} {Cons : Set Construction} {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D D' : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D)
    (hD : ∀ᶠ k in atTop, D' k = D k) : LocalInputs β q2 Cons J D' where
  profile := h.profile
  range := h.range
  window := h.window.congr' (hD.mono fun k hk => by simp only [hk])
  energy := h.energy.congr' (hD.mono fun k hk => by simp only [hk])
  cavity := fun ε hε => ((h.cavity ε hε).and hD).mono fun k hk => by
    rw [hk.2]
    exact hk.1
  deviation := fun κ hκ δ hδ => by
    obtain ⟨η₀, hη₀, hη⟩ := h.deviation κ hκ δ hδ
    exact ⟨η₀, hη₀, fun η hη' => (hη η hη').congr' (hD.mono fun k hk => by simp only [hk])⟩

/-! ## Synchronization of window overlaps with the macroblock overlap -/

/-- Synchronization when the two windows lie in a common cube only for all large `n`: the
windows are replaced by empty ones for small `n`. -/
theorem ident_sync_eventually {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ}
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} (H34 : ident_SyncHyp d K β c L R) (A₀ : ℝ)
    {k : ℕ} (f : (Fin k → Bool) → ℝ) (hf : ∀ v, |f v| ≤ 1) (x x' : ∀ n, Torus d (L n))
    (s s' : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hs' : Tendsto s' atTop atTop)
    (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n),
      cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
      (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdiam
  have hcut : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Tendsto (fun n => if N ≤ n then u n else 0) atTop atTop := fun u hu =>
    hu.congr' ((eventually_ge_atTop N).mono fun n hn => (ite_eq_left hn).symm)
  have key := H34 A₀ f hf x x' (fun n => if N ≤ n then s n else 0)
    (fun n => if N ≤ n then s' n else 0) (hcut s hs) (hcut s' hs') (fun n => by
      by_cases hn : N ≤ n
      · simp only [ite_eq_left hn]
        exact hN n hn
      · simp only [ite_eq_right hn, ident_cube_zero hd]
        exact ⟨0, Finset.empty_subset _, Finset.empty_subset _⟩)
  refine key.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  simp only [ite_eq_left hn]

/-- For replicas `a, b` of any finite family, the window overlap and the macroblock overlap
agree in mean square in the limit. -/
theorem ident_pair_sync {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c : ℝ} (hc : 0 < c)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (H34 : ident_SyncHyp d K β c L R) {A₁ : ℝ} (hA₁ : 0 < A₁)
    (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι) (y : ∀ n, Torus d (L n)) (t : ℕ → ℕ)
    (ht : Tendsto t atTop atTop)
    (hy : ∀ᶠ n in atTop, cube (y n) (t n) ⊆ cube 0 ⌊A₁ * R n ^ (1 + c)⌋₊) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
      (overlap (cube (y n) (t n)) (σ a) (σ b) -
        overlap (cube 0 ⌊A₁ * R n ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0) := by
  have key := ident_sync_eventually hd H34 A₁
    (f := fun v => spin (v (Fintype.equivFin ι a)) * spin (v (Fintype.equivFin ι b)))
    (fun v => (ident_abs_spin_mul _ _).le) y (fun _ => 0) t (fun n => ⌊A₁ * R n ^ (1 + c)⌋₊) ht
    (ident_floor_tendsto hc hA₁ hR) (hy.mono fun n hn => ⟨0, hn, subset_refl _⟩)
  refine key.congr' (Eventually.of_forall fun n => ?_)
  beta_reduce
  rw [ident_kacMoment_reindex _ β ι (Fintype.equivFin ι)]
  rfl

/-! ## Translation of the windows -/

theorem ident_shift_windows (HT : ident_TranslationHyp) {d L : ℕ} [NeZero L] (J : Torus d L → ℝ)
    (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] {p : ℕ} (x : Fin p → Torus d L)
    (s : Fin p → ℕ) (x₀ : Torus d L) (T : (Fin p → ι → ι → ℝ) → ℝ) :
    kacMoment J β ι (fun σ => T fun j => overlapMatrix (cube (x j) (s j)) σ) =
      kacMoment J β ι (fun σ => T fun j => overlapMatrix (cube (x j - x₀) (s j)) σ) := by
  calc kacMoment J β ι (fun σ => T fun j => overlapMatrix (cube (x j) (s j)) σ)
      = kacMoment J β ι (fun σ =>
          (fun τ : ι → Torus d L → Bool => T fun j => overlapMatrix (cube (x j - x₀) (s j)) τ)
            (fun a z => σ a (z + x₀))) := by
        congr 1
        funext σ
        beta_reduce
        congr 1
        funext j a b
        exact (ident_overlap_shift (x j) x₀ (s j) (σ a) (σ b)).symm
    _ = _ := HT J β ι (fun τ => T fun j => overlapMatrix (cube (x j - x₀) (s j)) τ) x₀

theorem ident_shift_spins (HT : ident_TranslationHyp) {d L : ℕ} [NeZero L] (J : Torus d L → ℝ)
    (β : ℝ) {m a b : ℕ} (A : Fin m → Torus d L) (e : Fin a → Fin m → Bool) (x : Torus d L)
    (s : ℕ) (x₀ : Torus d L) (T : (Fin b → Fin b → ℝ) → ℝ) :
    kacMoment J β (Fin a ⊕ Fin b) (fun σ => spinPattern A e (fun i => σ (Sum.inl i)) *
        T (overlapMatrix (cube x s) fun j => σ (Sum.inr j))) =
      kacMoment J β (Fin a ⊕ Fin b) (fun σ =>
        spinPattern (fun r => A r - x₀) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (x - x₀) s) fun j => σ (Sum.inr j))) := by
  calc kacMoment J β (Fin a ⊕ Fin b) (fun σ => spinPattern A e (fun i => σ (Sum.inl i)) *
        T (overlapMatrix (cube x s) fun j => σ (Sum.inr j)))
      = kacMoment J β (Fin a ⊕ Fin b) (fun σ =>
          (fun τ : Fin a ⊕ Fin b → Torus d L → Bool =>
            spinPattern (fun r => A r - x₀) e (fun i => τ (Sum.inl i)) *
              T (overlapMatrix (cube (x - x₀) s) fun j => τ (Sum.inr j)))
            (fun i z => σ i (z + x₀))) := by
        congr 1
        funext σ
        beta_reduce
        congr 1
        · exact (ident_spinPattern_shift A e x₀ (fun i => σ (Sum.inl i))).symm
        · congr 1
          funext j k
          exact (ident_overlap_shift x x₀ s _ _).symm
    _ = _ := HT J β (Fin a ⊕ Fin b) (fun τ =>
          spinPattern (fun r => A r - x₀) e (fun i => τ (Sum.inl i)) *
            T (overlapMatrix (cube (x - x₀) s) fun j => τ (Sum.inr j))) x₀

/-! ## Theorem 1.2(a) -/

theorem ident_thm_1_2_a_of {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c q2 : ℝ}
    {Cons : Set Construction} (hc : 0 < c) (HT : ident_TranslationHyp)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hin : ∀ A₀ : ℝ, 0 < A₀ → LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊))
    (H34 : ident_SyncHyp d K β c L R) (hid : ArrayIdentification β q2 Cons)
    {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (ι : Type) [Fintype ι] [DecidableEq ι] (T : (Fin p → ι → ι → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) atTop
      (𝓝 (skArrayLimit β ι fun Q => T fun _ => Q)) := by
  choose x₀ hx₀ using hdiam
  have hA₁ : 0 < max A₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hU : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
      T fun _ => overlapMatrix (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) σ) atTop
      (𝓝 (skArrayLimit β ι fun Q => T fun _ => Q)) :=
    hid (fun n => Torus d (L n)) (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (hin _ hA₁) ι (fun Q => T fun _ => Q)
      (hT.comp (continuous_pi fun _ => continuous_id))
  have hsub : ∀ j, ∀ᶠ n in atTop,
      cube (x n j - x₀ n) (s n j) ⊆ cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ := by
    intro j
    filter_upwards [hR.eventually_ge_atTop 0] with n hn
    refine (ident_cube_subset_shift (hx₀ n j)).trans (ident_cube_mono 0 (Nat.floor_mono ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn _)
  have hshift : (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) =
      fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
        T fun j => overlapMatrix (cube (x n j - x₀ n) (s n j)) σ :=
    funext fun n => ident_shift_windows HT _ β ι (x n) (s n) (x₀ n) T
  rw [hshift]
  refine ident_tendsto_of_close hU fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := ident_unif_quadratic T hT (half_pos hε)
  have hQ : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
      ∑ j, ∑ a, ∑ b, (overlap (cube (x n j - x₀ n) (s n j)) (σ a) (σ b) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0) := by
    simp only [ident_kacMoment_sum]
    refine ident_tendsto_sum_zero fun j => ident_tendsto_sum_zero fun a => ident_tendsto_sum_zero
      fun b => ?_
    exact ident_pair_sync hd hc hR H34 hA₁ ι a b (fun n => x n j - x₀ n) (fun n => s n j) (hs j)
      (hsub j)
  have hQ' := (by simpa using hQ.const_mul C :
    Tendsto (fun n => C * kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
      ∑ j, ∑ a, ∑ b, (overlap (cube (x n j - x₀ n) (s n j)) (σ a) (σ b) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ a) (σ b)) ^ 2) atTop (𝓝 0))
  filter_upwards [hQ'.eventually (eventually_le_nhds (half_pos hε))] with n hn
  have h := ident_kac_compare (kacProfile K (R n) (L n)) β ι T hC0 hC (fun _ => 1)
    (fun _ => by simp)
    (fun σ => fun j => overlapMatrix (cube (x n j - x₀ n) (s n j)) σ)
    (fun σ => fun _ => overlapMatrix (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) σ)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    (fun σ => ident_norm_le3 _ fun _ _ _ => ident_abs_overlap_le _ _ _)
    _ (fun σ => ident_dist_sq_le3 _ _)
  simp only [one_mul] at h
  simp only [overlapMatrix] at h hn ⊢
  linarith

/-! ## Theorem 1.3(a) -/

theorem ident_thm_1_3_a_of {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {β c q2 : ℝ}
    {Cons : Set Construction} (hc : 0 < c) (HT : ident_TranslationHyp)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hin : ∀ A₀ : ℝ, 0 < A₀ → LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊))
    (H34 : ident_SyncHyp d K β c L R) (law : SpinLaw) (hid : SpinIdentification β q2 Cons law)
    {m : ℕ} (A : ∀ n, Fin m → Torus d (L n)) (hA : ∀ n, Function.Injective (A n))
    (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      ∀ r, A n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (a b : ℕ) (e : Fin a → Fin m → Bool) (T : (Fin b → Fin b → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
        spinPattern (A n) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (x n) (s n)) fun j => σ (Sum.inr j))) atTop
      (𝓝 (law m a b e T)) := by
  choose x₀ hx₀ using hdiam
  have hA₁ : 0 < max A₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmono : ∀ᶠ n in atTop, ⌊A₀ * R n ^ (1 + c)⌋₊ ≤ ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ := by
    filter_upwards [hR.eventually_ge_atTop 0] with n hn
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmono
  have hin' := ident_LocalInputs_congr (hin _ hA₁)
    (D' := fun n => if N ≤ n then cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ else Finset.univ)
    ((eventually_ge_atTop N).mono fun n hn => ite_eq_left hn)
  have hmem : ∀ n r, A n r - x₀ n ∈
      (if N ≤ n then cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ else Finset.univ) := by
    intro n r
    by_cases hn : N ≤ n
    · rw [ite_eq_left hn]
      exact ident_cube_mono 0 (hN n hn) (ident_mem_cube_shift ((hx₀ n).2 r))
    · rw [ite_eq_right hn]
      exact Finset.mem_univ _
  have hU0 := hid (fun n => Torus d (L n)) (fun n => kacProfile K (R n) (L n)) _ hin' m
    (fun n r => A n r - x₀ n) (fun n r r' h => hA n (sub_left_injective h)) hmem a b e T hT
  have hU : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
      spinPattern (fun r => A n r - x₀ n) e (fun i => σ (Sum.inl i)) *
        T (overlapMatrix (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) fun j => σ (Sum.inr j))) atTop
      (𝓝 (law m a b e T)) :=
    hU0.congr' ((eventually_ge_atTop N).mono fun n hn => by simp only [ite_eq_left hn])
  have hsub : ∀ᶠ n in atTop,
      cube (x n - x₀ n) (s n) ⊆ cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊ := by
    filter_upwards [hmono] with n hn
    exact (ident_cube_subset_shift (hx₀ n).1).trans (ident_cube_mono 0 hn)
  have hshift : (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
        spinPattern (A n) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (x n) (s n)) fun j => σ (Sum.inr j))) =
      fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
        spinPattern (fun r => A n r - x₀ n) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (x n - x₀ n) (s n)) fun j => σ (Sum.inr j)) :=
    funext fun n => ident_shift_spins HT _ β (A n) e (x n) (s n) (x₀ n) T
  rw [hshift]
  refine ident_tendsto_of_close hU fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := ident_unif_quadratic T hT (half_pos hε)
  have hQ : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
      ∑ j, ∑ k, (overlap (cube (x n - x₀ n) (s n)) (σ (Sum.inr j)) (σ (Sum.inr k)) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ (Sum.inr j)) (σ (Sum.inr k))) ^ 2)
      atTop (𝓝 0) := by
    simp only [ident_kacMoment_sum]
    refine ident_tendsto_sum_zero fun j => ident_tendsto_sum_zero fun k => ?_
    exact ident_pair_sync hd hc hR H34 hA₁ (Fin a ⊕ Fin b) (Sum.inr j) (Sum.inr k)
      (fun n => x n - x₀ n) s hs hsub
  have hQ' := (by simpa using hQ.const_mul C :
    Tendsto (fun n => C * kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
      ∑ j, ∑ k, (overlap (cube (x n - x₀ n) (s n)) (σ (Sum.inr j)) (σ (Sum.inr k)) -
        overlap (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) (σ (Sum.inr j)) (σ (Sum.inr k))) ^ 2)
      atTop (𝓝 0))
  filter_upwards [hQ'.eventually (eventually_le_nhds (half_pos hε))] with n hn
  have h := ident_kac_compare (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) T hC0 hC
    (fun σ => spinPattern (fun r => A n r - x₀ n) e (fun i => σ (Sum.inl i)))
    (fun σ => ident_abs_spinPattern_le _ _ _)
    (fun σ => overlapMatrix (cube (x n - x₀ n) (s n)) fun j => σ (Sum.inr j))
    (fun σ => overlapMatrix (cube 0 ⌊max A₀ 1 * R n ^ (1 + c)⌋₊) fun j => σ (Sum.inr j))
    (fun σ => ident_norm_le2 _ fun _ _ => ident_abs_overlap_le _ _ _)
    (fun σ => ident_norm_le2 _ fun _ _ => ident_abs_overlap_le _ _ _)
    _ (fun σ => ident_dist_sq_le2 _ _)
  simp only [overlapMatrix] at h hn ⊢
  linarith

/-! ## The rows -/

/-- **Theorem 1.2(a)** (limiting local overlap arrays), assuming translation invariance, window
synchronization, synchronization of local monomials, macroblock deviation suppression and the
energy identity in the form of the corresponding statements. -/
theorem thm_1_2_a_proof (HT : ident_TranslationHyp) (HW : ident_WindowSyncStatement)
    (H34 : ident_MonomialSyncStatement) (H41 : ident_DeviationStatement) (H42 : ident_EnergyStatement)
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (hSK : SKArrayConvergence β) (hid : ArrayIdentification β q2 Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (ι : Type) [Fintype ι] [DecidableEq ι] (T : (Fin p → ι → ι → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
        T fun j => overlapMatrix (cube (x n j) (s n j)) σ) atTop
      (𝓝 (skArrayLimit β ι fun Q => T fun _ => Q)) :=
  ident_thm_1_2_a_of hd hc HT L R hR
    (fun A₀ hA₀ => sec_4_3_inputs_proof HW H41 H42 hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev
      L R hR hLR A₀ hA₀)
    (H34 hd hK hβ hc hca Cβ hAL L R hR hLR) hid x s hs A₀ hdiam ι T hT

/-- **Theorem 1.3(a)** (limiting quenched local spin laws), assuming translation invariance,
window synchronization, synchronization of local monomials, macroblock deviation suppression and
the energy identity in the form of the corresponding statements. -/
theorem thm_1_3_a_proof (HT : ident_TranslationHyp) (HW : ident_WindowSyncStatement)
    (H34 : ident_MonomialSyncStatement) (H41 : ident_DeviationStatement) (H42 : ident_EnergyStatement)
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (law : SpinLaw) (hid : SpinIdentification β q2 Cons law)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    {m : ℕ} (A : ∀ n, Fin m → Torus d (L n)) (hA : ∀ n, Function.Injective (A n))
    (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      ∀ r, A n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (a b : ℕ) (e : Fin a → Fin m → Bool) (T : (Fin b → Fin b → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
        spinPattern (A n) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (x n) (s n)) fun j => σ (Sum.inr j))) atTop
      (𝓝 (law m a b e T)) :=
  ident_thm_1_3_a_of hd hc HT L R hR
    (fun A₀ hA₀ => sec_4_3_inputs_proof HW H41 H42 hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev
      L R hR hLR A₀ hA₀)
    (H34 hd hK hβ hc hca Cβ hAL L R hR hLR) law hid A hA x s hs A₀ hdiam a b e T hT

end KacSpinGlass
