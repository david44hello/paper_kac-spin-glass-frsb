-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.BondCutMoment
public import KacSpinGlass.Limit.BondCutWindow

/-!
# The finite-volume inputs are stable under the removal of a site

* `LocalInputs.bondInputs`: the Kac systems with the inputs `LocalInputs` have the inputs
  `BondInputs` for the matrices `J (x - y)`.
* `BondInputs.comp`: the inputs pass to subsequences.
* `BondInputs.cut`: the inputs pass to the systems without the bonds at one site of each window, for
  the windows without this site. The observables of the smaller system do not depend on the spin at
  the removed site, so `bondMoment_cut_le` bounds their averages by those of the full system.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

theorem bondCut_sum_profile {Λ : Type} [AddCommGroup Λ] [Fintype Λ] {J : Λ → ℝ}
    (h : IsCouplingProfile J) (x : Λ) : ∑ y, J (x - y) = 1 := by
  rw [← h.2.2]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl

theorem bondCut_isBondMatrix_profile {Λ : Type} [AddCommGroup Λ] [Fintype Λ] {J : Λ → ℝ}
    (h : IsCouplingProfile J) : IsBondMatrix fun x y => J (x - y) where
  nonneg _ _ := h.1 _
  symm x y := by rw [← h.2.1 (x - y), neg_sub]
  row_le x := (bondCut_sum_profile h x).le

theorem LocalInputs.bondInputs {β q2 : ℝ} {Cons : Set Construction} {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {J : ∀ k, Λ k → ℝ}
    {D : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D) :
    BondInputs β Cons (fun k x y => J k (x - y)) D where
  bonds := h.profile.mono fun _ hk => bondCut_isBondMatrix_profile hk.1
  full ε hε := h.profile.mono fun k hk x _ => by
    rw [bondCut_sum_profile hk.1 x]
    linarith
  range ε hε := (h.range ε hε).mono fun _ hk _ _ => hk _
  window := h.window
  cavity := h.cavity
  deviation := h.deviation

variable {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
  [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}

theorem BondInputs.comp (h : BondInputs β Cons W D) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    BondInputs β Cons (fun k => W (ψ k)) (fun k => D (ψ k)) where
  bonds := hψ.eventually h.bonds
  full ε hε := hψ.eventually (h.full ε hε)
  range ε hε := hψ.eventually (h.range ε hε)
  window := h.window.comp hψ
  cavity ε hε := hψ.eventually (h.cavity ε hε)
  deviation κ hκ δ hδ := by
    obtain ⟨η₀, hη₀, H⟩ := h.deviation κ hκ δ hδ
    exact ⟨η₀, hη₀, fun η hη => (H η hη).comp hψ⟩

/-! ## The fields of the inputs after the removal of a site -/

theorem BondInputs.eventually_div_card_le (h : BondInputs β Cons W D) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, c / ((D k).card : ℝ) ≤ ε :=
  (h.window.const_div_atTop c).eventually_le_const hε

theorem bondCut_full (h : BondInputs β Cons W D) (x : ∀ k, Λ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z ∈ (D k).erase (x k), 1 - ε ≤ ∑ y, cutSite (W k) (x k) z y := by
  filter_upwards [h.full (ε / 2) (half_pos hε), h.range (ε / 2) (half_pos hε)] with k h₁ h₂ z hz
  rw [bondCut_row_total (W k) (Finset.ne_of_mem_erase hz)]
  linarith [h₁ z (Finset.mem_of_mem_erase hz), h₂ z (x k)]

theorem bondCut_window (h : BondInputs β Cons W D) {x : ∀ k, Λ k}
    (hx : ∀ᶠ k in atTop, x k ∈ D k) :
    Tendsto (fun k => (((D k).erase (x k)).card : ℝ)) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (-1 : ℝ) h.window).congr' ?_
  filter_upwards [hx] with k hk
  rw [← bondCut_card_erase hk]
  ring

/-- The `cavity` observable of one system after the removal of a site. -/
theorem bondCut_cavity_le {S : Type} [Fintype S] [DecidableEq S] {V : S → S → ℝ}
    (hV : IsBondMatrix V) (β : ℝ) {E : Finset S} {U z : S} (hU : U ∈ E) (hz : z ≠ U) {r : ℝ}
    (hr : V z U + 2 / E.card ≤ r) :
    bondMoment (cutSite V U) β (Fin 2)
        (fun σ => bondCutGap (cutSite V U) (E.erase U) z σ ^ 2) ≤
      Real.exp (β ^ 2) *
        (2 * bondMoment V β (Fin 2) (fun σ => bondCutGap V E z σ ^ 2) + 2 * r ^ 2) := by
  refine (bondMoment_cut_le hV β U (fun _ => sq_nonneg _) (bondCut_siteFree_gap V E hz)).trans ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (bondCut_moment_mono V β (Fin 2) (bondCut_gap_sq_le hV hU hz hr)).trans (le_of_eq ?_)
  rw [bondCut_moment_add V β (Fin 2) (fun σ => 2 * bondCutGap V E z σ ^ 2) fun _ => 2 * r ^ 2,
    bondCut_moment_const_mul, bondCut_moment_const]

/-- For every `ε` there is a small `r` with `C (2 r + 2 r²) ≤ ε`. -/
theorem bondCut_exists_radius {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ C * (2 * r + 2 * r ^ 2) ≤ ε := by
  refine ⟨min 1 (ε / (4 * C)), lt_min one_pos (by positivity), ?_⟩
  set r := min 1 (ε / (4 * C))
  have h₀ : 0 < r := lt_min one_pos (by positivity)
  have h₁ : r ^ 2 ≤ r := by nlinarith [min_le_left 1 (ε / (4 * C))]
  have h₂ : r * (4 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith

theorem bondCut_cavity (h : BondInputs β Cons W D) {x : ∀ k, Λ k}
    (hx : ∀ᶠ k in atTop, x k ∈ D k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z ∈ (D k).erase (x k),
      bondMoment (cutSite (W k) (x k)) β (Fin 2)
        (fun σ => bondCutGap (cutSite (W k) (x k)) ((D k).erase (x k)) z σ ^ 2) ≤ ε := by
  obtain ⟨r, hr, hrε⟩ := bondCut_exists_radius (Real.exp_pos (β ^ 2)) hε
  filter_upwards [hx, h.bonds, h.range (r / 2) (half_pos hr),
    h.eventually_div_card_le 2 (half_pos hr), h.cavity r hr] with k hU hW h₁ h₂ h₃ z hz
  have hs : W k z (x k) + 2 / ((D k).card : ℝ) ≤ r := by linarith [h₁ z (x k)]
  refine (bondCut_cavity_le hW β hU (Finset.ne_of_mem_erase hz) hs).trans (le_trans ?_ hrε)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h₄ : bondMoment (W k) β (Fin 2) (fun σ => bondCutGap (W k) (D k) z σ ^ 2) ≤ r :=
    h₃ z (Finset.mem_of_mem_erase hz)
  linarith

/-- The deviation event of one system after the removal of a site. -/
theorem bondCut_deviation_moment_le {S : Type} [Fintype S] [DecidableEq S] {V : S → S → ℝ}
    (hV : IsBondMatrix V) (β : ℝ) {E : Finset S} {U : S} (hU : U ∈ E) (κ : Construction)
    {B η δ : ℝ} (hB : 0 ≤ B) (hP : ∀ e, |κ.P0 e| ≤ B) (hη : 2 / (E.card : ℝ) ≤ η)
    (hδ : 2 * B / (E.card : ℝ) ≤ δ / 2) :
    bondMoment (cutSite V U) β (Fin κ.ℓ) (deviation (E.erase U) κ η δ) ≤
      Real.exp (Fintype.card (Fin κ.ℓ) * β ^ 2 / 2) *
        bondMoment V β (Fin κ.ℓ) (deviation E κ (2 * η) (δ / 2)) :=
  (bondMoment_cut_le hV β U (bondCut_deviation_nonneg _ κ η δ)
    (bondCut_siteFree_deviation E U κ η δ)).trans
    (mul_le_mul_of_nonneg_left
      (bondCut_moment_mono V β _ (bondCut_deviation_le hU κ hB hP hη hδ)) (Real.exp_pos _).le)

theorem bondCut_deviation_tendsto (h : BondInputs β Cons W D) {x : ∀ k, Λ k}
    (hx : ∀ᶠ k in atTop, x k ∈ D k) (κ : Construction) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (H : Tendsto (fun k => bondMoment (W k) β (Fin κ.ℓ) (deviation (D k) κ (2 * η) (δ / 2)))
      atTop (𝓝 0)) :
    Tendsto (fun k => bondMoment (cutSite (W k) (x k)) β (Fin κ.ℓ)
      (deviation ((D k).erase (x k)) κ η δ)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hP⟩ := bondCut_exists_bound κ
  have H' := H.const_mul (Real.exp (Fintype.card (Fin κ.ℓ) * β ^ 2 / 2))
  rw [mul_zero] at H'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
    (Eventually.of_forall fun _ => bondCut_moment_nonneg _ β _
      (bondCut_deviation_nonneg _ κ η δ)) ?_
  filter_upwards [hx, h.bonds, h.eventually_div_card_le 2 hη,
    h.eventually_div_card_le (2 * B) (half_pos hδ)] with k hU hW h₁ h₂
  exact bondCut_deviation_moment_le hW β hU κ hB hP h₁ h₂

/-- Removing one site of each window keeps the inputs, for the windows without this site. -/
theorem BondInputs.cut (h : BondInputs β Cons W D) {x : ∀ k, Λ k} (hx : ∀ᶠ k in atTop, x k ∈ D k) :
    BondInputs β Cons (fun k => cutSite (W k) (x k)) (fun k => (D k).erase (x k)) where
  bonds := h.bonds.mono fun k hk => bondCut_isBondMatrix hk (x k)
  full _ hε := bondCut_full h x hε
  range ε hε := (h.range ε hε).mono fun k hk y z =>
    bondCut_cutSite_le (W k) (x k) y z hε.le (hk y z)
  window := bondCut_window h hx
  cavity _ hε := bondCut_cavity h hx hε
  deviation κ hκ δ hδ := by
    obtain ⟨η₀, hη₀, H⟩ := h.deviation κ hκ (δ / 2) (half_pos hδ)
    refine ⟨η₀ / 2, half_pos hη₀, fun η hη => ?_⟩
    exact bondCut_deviation_tendsto h hx κ hη.1 hδ
      (H (2 * η) ⟨by linarith [hη.1], by linarith [hη.2]⟩)

end KacSpinGlass.Limit
