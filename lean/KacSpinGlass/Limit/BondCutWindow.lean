-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Proofs.IdentificationInputs

/-!
# One system after the removal of a site

* Window averages of functions bounded by `B` change by at most `2 B / |D|` if one site is removed;
  so do the overlaps (`B = 1`) and the averages of a spin monomial.
* The matrix `cutSite W U` is again a bond matrix, and its row sum at `z ≠ U` is that of `W` minus
  the entry `W z U`.
* The observables of the inputs `cavity` and `deviation` for the smaller window are free at the
  removed site and bounded by the observables for the full window, up to small errors.
-/

@[expose] public section

namespace KacSpinGlass.Limit

variable {Λ : Type} [DecidableEq Λ]

/-! ## Window averages -/

omit [DecidableEq Λ] in
theorem bondCut_abs_avg_le (D : Finset Λ) {u : Λ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ y, |u y| ≤ B) :
    |((D.card : ℝ))⁻¹ * ∑ y ∈ D, u y| ≤ B := by
  rcases Nat.eq_zero_or_pos D.card with h | h
  · simpa [h] using hB
  have hD : (0 : ℝ) < D.card := by exact_mod_cast h
  rw [abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD]
  calc |∑ y ∈ D, u y| ≤ ∑ y ∈ D, |u y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ D, B := Finset.sum_le_sum fun y _ => hu y
    _ = D.card * B := by simp

omit [DecidableEq Λ] in
theorem bondCut_card_mul_avg (D : Finset Λ) (u : Λ → ℝ) :
    (D.card : ℝ) * (((D.card : ℝ))⁻¹ * ∑ y ∈ D, u y) = ∑ y ∈ D, u y := by
  rcases Nat.eq_zero_or_pos D.card with h | h
  · simp [Finset.card_eq_zero.1 h]
  · have hD : (D.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mul_inv_cancel_left₀ hD]

theorem bondCut_card_erase {D : Finset Λ} {x : Λ} (hx : x ∈ D) :
    ((D.erase x).card : ℝ) + 1 = D.card := by
  exact_mod_cast Finset.card_erase_add_one hx

/-- Removing one site changes a window average by at most `2 B / |D|`. -/
theorem bondCut_avg_erase {D : Finset Λ} {x : Λ} (hx : x ∈ D) {u : Λ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ y, |u y| ≤ B) :
    |(((D.erase x).card : ℝ))⁻¹ * ∑ y ∈ D.erase x, u y - ((D.card : ℝ))⁻¹ * ∑ y ∈ D, u y| ≤
      2 * B / D.card := by
  have hD : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  have hc := bondCut_card_erase hx
  have hs := bondCut_card_mul_avg (D.erase x) u
  have ha := bondCut_abs_avg_le (D.erase x) hB hu
  rw [← Finset.sum_erase_add D u hx]
  set m : ℝ := (((D.erase x).card : ℕ) : ℝ)
  set s : ℝ := ∑ y ∈ D.erase x, u y
  have key : m⁻¹ * s - ((D.card : ℝ))⁻¹ * (s + u x) = (m⁻¹ * s - u x) / D.card := by
    rw [eq_div_iff hD.ne', sub_mul, mul_right_comm ((D.card : ℝ))⁻¹, inv_mul_cancel₀ hD.ne', ← hc]
    linear_combination hs
  rw [key, abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ?_ hD.le
  linarith [abs_sub (m⁻¹ * s) (u x), hu x]

theorem bondCut_overlap_erase {D : Finset Λ} {x : Λ} (hx : x ∈ D) (σ τ : Λ → Bool) :
    |overlap (D.erase x) σ τ - overlap D σ τ| ≤ 2 / D.card := by
  have h := bondCut_avg_erase hx (u := fun y => spin (σ y) * spin (τ y)) zero_le_one
    fun y => (ident_abs_spin_mul _ _).le
  rwa [mul_one] at h

theorem bondCut_monomialAvg_erase {D : Finset Λ} {x : Λ} (hx : x ∈ D) (κ : Construction) {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ e, |κ.P0 e| ≤ B) (σ : Fin κ.ℓ → Λ → Bool) :
    |monomialAvg (D.erase x) κ σ - monomialAvg D κ σ| ≤ 2 * B / D.card :=
  bondCut_avg_erase hx (u := fun y => κ.P0 fun a => σ a y) hB fun _ => hP _

/-- A monomial of finitely many signs is bounded. -/
theorem bondCut_exists_bound (κ : Construction) : ∃ B : ℝ, 0 ≤ B ∧ ∀ e, |κ.P0 e| ≤ B :=
  ⟨∑ e, |κ.P0 e|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun e =>
    Finset.single_le_sum (f := fun e => |κ.P0 e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)⟩

/-! ## The matrix without a site -/

theorem bondCut_cutSite_le (W : Λ → Λ → ℝ) (U x y : Λ) {ε : ℝ} (hε : 0 ≤ ε) (h : W x y ≤ ε) :
    cutSite W U x y ≤ ε := by
  unfold cutSite
  split_ifs
  exacts [hε, h]

theorem bondCut_cutSite_row (W : Λ → Λ → ℝ) {U z : Λ} (hz : z ≠ U) (y : Λ) :
    cutSite W U z y = if y = U then 0 else W z y := by
  simp [cutSite, hz]

variable [Fintype Λ]

theorem bondCut_isBondMatrix {W : Λ → Λ → ℝ} (h : IsBondMatrix W) (U : Λ) :
    IsBondMatrix (cutSite W U) where
  nonneg x y := by
    unfold cutSite
    split_ifs
    exacts [le_rfl, h.nonneg x y]
  symm x y := by
    unfold cutSite
    rw [h.symm x y]
    simp only [or_comm]
  row_le x := (Finset.sum_le_sum fun y _ =>
    bondCut_cutSite_le W U x y (h.nonneg x y) le_rfl).trans (h.row_le x)

/-- A weighted sum over the row `z ≠ U` loses the term at `U`. -/
theorem bondCut_row_sum (W : Λ → Λ → ℝ) {U z : Λ} (hz : z ≠ U) (u : Λ → ℝ) :
    ∑ y, cutSite W U z y * u y = ∑ y, W z y * u y - W z U * u U := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ U),
    ← Finset.sum_erase_add _ (fun y => W z y * u y) (Finset.mem_univ U), add_sub_cancel_right,
    bondCut_cutSite_row W hz, ite_eq_left rfl, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [bondCut_cutSite_row W hz, ite_eq_right (Finset.ne_of_mem_erase hy)]

theorem bondCut_row_total (W : Λ → Λ → ℝ) {U z : Λ} (hz : z ≠ U) :
    ∑ y, cutSite W U z y = ∑ y, W z y - W z U := by
  simpa using bondCut_row_sum W hz fun _ => 1

/-! ## Observables that are free at the removed site -/

omit [Fintype Λ] in
theorem bondCut_overlap_congr {D : Finset Λ} {U : Λ} {σ σ' τ τ' : Λ → Bool}
    (hσ : ∀ y, y ≠ U → σ y = σ' y) (hτ : ∀ y, y ≠ U → τ y = τ' y) :
    overlap (D.erase U) σ τ = overlap (D.erase U) σ' τ' := by
  unfold overlap
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hσ y (Finset.ne_of_mem_erase hy), hτ y (Finset.ne_of_mem_erase hy)]

omit [Fintype Λ] in
theorem bondCut_monomialAvg_congr {D : Finset Λ} {U : Λ} (κ : Construction)
    {σ τ : Fin κ.ℓ → Λ → Bool} (h : ∀ a y, y ≠ U → σ a y = τ a y) :
    monomialAvg (D.erase U) κ σ = monomialAvg (D.erase U) κ τ := by
  unfold monomialAvg
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [h _ y (Finset.ne_of_mem_erase hy)]

omit [Fintype Λ] in
theorem bondCut_siteFree_deviation (D : Finset Λ) (U : Λ) (κ : Construction) (η δ : ℝ) :
    SiteFree U (deviation (D.erase U) κ η δ) := by
  intro σ τ h
  unfold deviation
  simp only [bondCut_monomialAvg_congr κ h, fun a b => bondCut_overlap_congr (D := D) (h a) (h b)]

/-- The observable of the input `cavity`. -/
noncomputable def bondCutGap (W : Λ → Λ → ℝ) (D : Finset Λ) (z : Λ) (σ : Fin 2 → Λ → Bool) : ℝ :=
  ∑ y, W z y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)

theorem bondCut_siteFree_gap (W : Λ → Λ → ℝ) (D : Finset Λ) {U z : Λ} (hz : z ≠ U) :
    SiteFree U fun σ => bondCutGap (cutSite W U) (D.erase U) z σ ^ 2 := by
  intro σ τ h
  unfold bondCutGap
  simp only
  rw [bondCut_overlap_congr (D := D) (h 0) (h 1)]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bondCut_cutSite_row W hz]
  split_ifs with hy
  · simp
  · rw [h 0 y hy, h 1 y hy]

/-! ## Comparison with the full window -/

theorem bondCut_gap_sub_le {W : Λ → Λ → ℝ} (hW : IsBondMatrix W) {D : Finset Λ} {U z : Λ}
    (hU : U ∈ D) (hz : z ≠ U) (σ : Fin 2 → Λ → Bool) :
    |bondCutGap (cutSite W U) (D.erase U) z σ - bondCutGap W D z σ| ≤ W z U + 2 / D.card := by
  have ho := bondCut_overlap_erase hU (σ 0) (σ 1)
  have hs : |W z U * (spin (σ 0 U) * spin (σ 1 U))| = W z U := by
    rw [abs_mul, ident_abs_spin_mul, mul_one, abs_of_nonneg (hW.nonneg z U)]
  unfold bondCutGap
  rw [bondCut_row_sum W hz fun y => spin (σ 0 y) * spin (σ 1 y)]
  rw [abs_le] at ho ⊢
  have h₁ := abs_le.1 hs.le
  constructor <;> linarith [h₁.1, h₁.2, ho.1, ho.2]

theorem bondCut_gap_sq_le {W : Λ → Λ → ℝ} (hW : IsBondMatrix W) {D : Finset Λ} {U z : Λ}
    (hU : U ∈ D) (hz : z ≠ U) {r : ℝ} (hr : W z U + 2 / D.card ≤ r) (σ : Fin 2 → Λ → Bool) :
    bondCutGap (cutSite W U) (D.erase U) z σ ^ 2 ≤ 2 * bondCutGap W D z σ ^ 2 + 2 * r ^ 2 := by
  have h := (bondCut_gap_sub_le hW hU hz σ).trans hr
  set a := bondCutGap (cutSite W U) (D.erase U) z σ
  set b := bondCutGap W D z σ
  have h₂ : (a - b) ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  nlinarith [sq_nonneg (a - 2 * b)]

omit [Fintype Λ] [DecidableEq Λ] in
theorem bondCut_deviation_nonneg (D : Finset Λ) (κ : Construction) (η δ : ℝ)
    (σ : Fin κ.ℓ → Λ → Bool) : 0 ≤ deviation D κ η δ σ := by
  unfold deviation
  split_ifs
  exacts [zero_le_one, le_rfl]

omit [Fintype Λ] in
/-- The deviation event for the smaller window lies in the one for the full window with `2 η` and
`δ / 2`. -/
theorem bondCut_deviation_le {D : Finset Λ} {U : Λ} (hU : U ∈ D) (κ : Construction) {B η δ : ℝ}
    (hB : 0 ≤ B) (hP : ∀ e, |κ.P0 e| ≤ B) (hη : 2 / (D.card : ℝ) ≤ η)
    (hδ : 2 * B / (D.card : ℝ) ≤ δ / 2) (σ : Fin κ.ℓ → Λ → Bool) :
    deviation (D.erase U) κ η δ σ ≤ deviation D κ (2 * η) (δ / 2) σ := by
  by_cases h : (∀ a b : Fin κ.ℓ, a < b → |overlap (D.erase U) (σ a) (σ b) - κ.M a b| < η) ∧
      δ < |monomialAvg (D.erase U) κ σ - κ.c|
  · have h' : (∀ a b : Fin κ.ℓ, a < b → |overlap D (σ a) (σ b) - κ.M a b| < 2 * η) ∧
        δ / 2 < |monomialAvg D κ σ - κ.c| := by
      refine ⟨fun a b hab => ?_, ?_⟩
      · have h₁ := h.1 a b hab
        have h₂ := bondCut_overlap_erase hU (σ a) (σ b)
        have h₃ := abs_sub_le (overlap D (σ a) (σ b)) (overlap (D.erase U) (σ a) (σ b)) (κ.M a b)
        rw [abs_sub_comm (overlap D (σ a) (σ b)) (overlap (D.erase U) (σ a) (σ b))] at h₃
        linarith
      · have h₂ := bondCut_monomialAvg_erase hU κ hB hP σ
        have h₃ := abs_sub_le (monomialAvg (D.erase U) κ σ) (monomialAvg D κ σ) κ.c
        linarith [h.2]
    unfold deviation
    rw [ite_eq_left h, ite_eq_left h']
  · refine le_trans (le_of_eq ?_) (bondCut_deviation_nonneg D κ _ _ σ)
    unfold deviation
    rw [ite_eq_right h]

end KacSpinGlass.Limit
