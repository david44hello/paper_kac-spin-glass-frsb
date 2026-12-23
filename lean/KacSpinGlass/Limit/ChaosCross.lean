-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondCut
public import KacSpinGlass.Limit.ChaosCrossField

/-!
# From the covariance of the fields to the overlap in the window

If the interaction-weighted overlap of two replicas with different temperatures tends to `0`, then
so does their overlap in the window: the spins of the two replicas at a site of the window are odd
functions of asymptotically independent symmetric fields.

* `chaosCross_overlap_sq`: the square of the window overlap is, up to `|D|⁻¹`, the average over the
  sites `w` of the window of the product of the two spins at `w` and of the overlap without `w`.
* `ChaosInputs.eventually_field`: the overlap weighted with the interaction is small in mean square
  at every site of the window, if it is so at one site.
* `ChaosInputs.cross_overlap`: the result, with `chaosCross_site` for each site `w`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-- The finite-volume inputs for two temperatures with common disorder. -/
structure ChaosInputs (β q2 : Bool → ℝ) (Cons : Bool → Set Construction) {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (x : ∀ k, Λ k) : Prop where
  inputs : ∀ a, LocalInputs (β a) (q2 a) (Cons a) J D
  vary : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w ∈ D k, ∀ w' ∈ D k,
    ∑ y, |J k (w - y) - J k (w' - y)| ≤ ε
  site : ∀ᶠ k in atTop, x k ∈ D k

/-! ## The overlap in the window -/

section Window

variable {Λ : Type} [DecidableEq Λ] (D : Finset Λ) (w : Λ)

/-- The overlap of two replicas in the window without the term of the site `w`. -/
noncomputable def chaosCrossRest (σ : Fin 2 → Λ → Bool) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ y ∈ D.erase w, spin (σ 0 y) * spin (σ 1 y)

theorem chaosCross_rest_free : SiteFree w (chaosCrossRest D w) := by
  intro σ τ h
  unfold chaosCrossRest
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h 0 y (Finset.ne_of_mem_erase hy), h 1 y (Finset.ne_of_mem_erase hy)]

theorem chaosCross_rest_abs_le (σ : Fin 2 → Λ → Bool) : |chaosCrossRest D w σ| ≤ 1 := by
  have h₁ : |∑ y ∈ D.erase w, spin (σ 0 y) * spin (σ 1 y)| ≤ D.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [ident_abs_spin_mul, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    exact Finset.card_le_card (Finset.erase_subset _ _)
  rw [chaosCrossRest, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl
    (Nat.cast_nonneg _))

variable {D w}

theorem chaosCross_rest_mul (hw : w ∈ D) (σ : Fin 2 → Λ → Bool) :
    chaosCrossRest D w σ * (spin (σ 0 w) * spin (σ 1 w)) =
      overlap D (σ 0) (σ 1) * (spin (σ 0 w) * spin (σ 1 w)) - (D.card : ℝ)⁻¹ := by
  have h₁ := Finset.add_sum_erase D (fun y => spin (σ 0 y) * spin (σ 1 y)) hw
  have h₂ : (spin (σ 0 w) * spin (σ 1 w)) * (spin (σ 0 w) * spin (σ 1 w)) = 1 := by
    rw [mul_mul_mul_comm, spin_mul_self, spin_mul_self, one_mul]
  rw [chaosCrossRest, overlap, ← h₁]
  linear_combination (-(D.card : ℝ)⁻¹) * h₂

variable (D)

theorem chaosCross_overlap_sq (σ : Fin 2 → Λ → Bool) :
    overlap D (σ 0) (σ 1) ^ 2 = (D.card : ℝ)⁻¹ *
      ∑ w ∈ D, chaosCrossRest D w σ * (spin (σ 0 w) * spin (σ 1 w)) + (D.card : ℝ)⁻¹ := by
  have h : (D.card : ℝ)⁻¹ * (D.card * (D.card : ℝ)⁻¹) = (D.card : ℝ)⁻¹ := by
    rcases eq_or_ne (D.card : ℝ) 0 with h₀ | h₀
    · simp [h₀]
    · field_simp
  rw [Finset.sum_congr rfl fun w hw => chaosCross_rest_mul hw σ, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_sub, h, sq]
  conv_lhs => rw [overlap]
  rw [overlap]
  ring

/-- The mean square of the window overlap, if the products of two spins have small means. -/
theorem chaosCross_moment_overlap [Fintype Λ] (W : Λ → Λ → ℝ) (b : Fin 2 → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ w ∈ D, |typedMoment W b fun σ =>
      chaosCrossRest D w σ * (spin (σ 0 w) * spin (σ 1 w))| ≤ ε) :
    typedMoment W b (fun σ => overlap D (σ 0) (σ 1) ^ 2) ≤ ε + (D.card : ℝ)⁻¹ := by
  simp_rw [chaosCross_overlap_sq D]
  rw [chaosCross_moment_add, chaosCross_moment_const, chaosCross_moment_const_mul,
    chaosCross_moment_sum]
  have h₁ := Finset.sum_le_sum fun w hw => (le_abs_self _).trans (h w hw)
  rw [Finset.sum_const, nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D.card : ℝ)⁻¹)
  have h₃ : (D.card : ℝ)⁻¹ * (D.card * ε) ≤ ε := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hε (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))
  linarith

end Window

/-! ## The overlap weighted with the interaction at different sites -/

section Field

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] {J : Λ → ℝ}

theorem chaosCross_field_sub (hJ : ∀ z, 0 ≤ J z) {δ : ℝ} (h0 : J 0 ≤ δ) {w x : Λ}
    (hv : ∑ y, |J (w - y) - J (x - y)| ≤ δ) (σ τ : Λ → Bool) :
    |bondOverlap (fun y y' => J (y - y')) w σ τ - jOverlap J σ τ x| ≤ 2 * δ := by
  have h₁ : |∑ y, (J (w - y) - J (x - y)) * (spin (σ y) * spin (τ y))| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) hv)
    simp only [abs_mul _ (spin _ * spin _), ident_abs_spin_mul, mul_one]
  have h₂ : |J 0 * (spin (σ w) * spin (τ w))| ≤ δ := by
    rwa [abs_mul, ident_abs_spin_mul, mul_one, abs_of_nonneg (hJ 0)]
  have h₃ : bondOverlap (fun y y' => J (y - y')) w σ τ - jOverlap J σ τ x =
      (∑ y, (J (w - y) - J (x - y)) * (spin (σ y) * spin (τ y))) -
        J 0 * (spin (σ w) * spin (τ w)) := by
    rw [bondOverlap_eq, jOverlap, sub_self]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h₃]
  exact (abs_sub _ _).trans (by linarith)

theorem chaosCross_field_sq (hJ : ∀ z, 0 ≤ J z) {δ : ℝ} (h0 : J 0 ≤ δ) {w x : Λ}
    (hv : ∑ y, |J (w - y) - J (x - y)| ≤ δ) (β₁ β₂ : ℝ) :
    chaosCrossSq (fun y y' => J (y - y')) β₁ β₂ w ≤
      2 * kacCrossMoment J β₁ β₂ (fun σ τ => jOverlap J σ τ x ^ 2) + 8 * δ ^ 2 := by
  rw [chaosCross_kacCrossMoment, ← chaosCross_moment_const_mul]
  refine chaosCross_moment_le_add_const _ _ fun σ => ?_
  have h₁ := chaosCross_field_sub hJ h0 hv (σ 0) (σ 1)
  set p := bondOverlap (fun y y' => J (y - y')) w (σ 0) (σ 1)
  set q := jOverlap J (σ 0) (σ 1) x
  have h₂ : (p - q) ^ 2 ≤ (2 * δ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  nlinarith [sq_nonneg (p - 2 * q)]

end Field

/-! ## The limit -/

section Limit

variable {β q2 : Bool → ℝ} {Cons : Bool → Set Construction} {Λ : ℕ → Type}
  [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}

theorem ChaosInputs.eventually_field (h : ChaosInputs β q2 Cons J D x)
    (hX : Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ =>
      jOverlap (J k) σ τ (x k) ^ 2) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ w ∈ D k,
      chaosCrossSq (fun y y' => J k (y - y')) (β false) (β true) w ≤ η := by
  set δ := min 1 (η / 16)
  have hδ : 0 < δ := by positivity
  have hδη : 8 * δ ^ 2 ≤ η / 2 := by
    have h₁ : δ ≤ 1 := min_le_left _ _
    have h₂ : δ ≤ η / 16 := min_le_right _ _
    nlinarith
  filter_upwards [(h.inputs false).profile, (h.inputs false).range δ hδ, h.vary δ hδ, h.site,
    hX.eventually_le_const (show 0 < η / 4 by positivity)] with k hp hr hv hs hk w hw
  refine (chaosCross_field_sq hp.1.1 (hr 0) (hv w hw _ hs) _ _).trans ?_
  linarith

theorem ChaosInputs.cross_overlap (h : ChaosInputs β q2 Cons J D x)
    (hX : Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ =>
      jOverlap (J k) σ τ (x k) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => kacCrossMoment (J k) (β false) (β true) fun σ τ => overlap (D k) σ τ ^ 2)
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun k => ?_, fun ε hε => ?_⟩
  · rw [chaosCross_kacCrossMoment]
    exact hc.trans_le (chaosCross_moment_nonneg _ _ fun _ => sq_nonneg _)
  obtain ⟨η, hη, H⟩ := chaosCross_site (max |β false| |β true|) (show 0 < ε / 3 by positivity)
  filter_upwards [(h.inputs false).profile, h.eventually_field hX hη,
    ((h.inputs false).window.inv_tendsto_atTop).eventually_le_const
      (show 0 < ε / 3 by positivity)] with k hp hf hc
  rw [chaosCross_kacCrossMoment]
  refine (chaosCross_moment_overlap (D k) _ _ (show 0 ≤ ε / 3 by positivity) fun w hw =>
    H _ _ (le_max_left _ _) (le_max_right _ _) (Λ k) _ (bondCut_isBondMatrix_profile hp.1) w _
      (chaosCross_rest_abs_le (D k) w) (chaosCross_rest_free (D k) w) (hf w hw)).trans_lt ?_
  simp only [Pi.inv_apply] at hc
  linarith

end Limit

end KacSpinGlass.Limit
