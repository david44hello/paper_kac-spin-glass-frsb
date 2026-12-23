-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavityBoundary

/-!
# Cavity covariance synchronization on large cubes
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open Filter Topology

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

private theorem average_gap {J : Λ → ℝ} {β A : ℝ} {x : Λ} {D : Finset Λ} (hn : D.Nonempty)
    (hg : ∀ y ∈ D, gap J β x y ≤ A) :
    (kacPairMean J β fun σ τ => (smoothOverlap J σ τ x -
      (D.card : ℝ)⁻¹ * ∑ y ∈ D, smoothOverlap J σ τ y) ^ 2) ≤ A := by
  let F := fun y (σ τ : Λ → Bool) => smoothOverlap J σ τ x - smoothOverlap J σ τ y
  have hD : (0 : ℝ) < D.card := Nat.cast_pos.mpr hn.card_pos
  have hs (σ τ : Λ → Bool) :
      (smoothOverlap J σ τ x - (D.card : ℝ)⁻¹ * ∑ y ∈ D, smoothOverlap J σ τ y) ^ 2 ≤
        (D.card : ℝ)⁻¹ * ∑ y ∈ D, (F y σ τ) ^ 2 := by
    have he : smoothOverlap J σ τ x - (D.card : ℝ)⁻¹ * ∑ y ∈ D, smoothOverlap J σ τ y =
        (D.card : ℝ)⁻¹ * ∑ y ∈ D, F y σ τ := by
      simp only [F, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_sub, inv_mul_cancel_left₀ hD.ne']
    rw [he, mul_pow]
    refine (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := D)
      (f := fun y => F y σ τ)) (sq_nonneg (D.card : ℝ)⁻¹)).trans_eq ?_
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hD.ne']
  refine (avg_mono J β hs).trans ?_
  rw [avg_scale, avg_sum _ _ _ (fun y σ τ => (F y σ τ) ^ 2)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) (inv_nonneg.mpr hD.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hD.ne']

private theorem to_overlap {J : Λ → ℝ} {β A E : ℝ} {x : Λ} {D : Finset Λ} (hn : D.Nonempty)
    (hg : ∀ y ∈ D, gap J β x y ≤ A)
    (he : ∀ σ τ, |(D.card : ℝ)⁻¹ * (∑ y ∈ D, smoothOverlap J σ τ y) - overlap D σ τ| ≤ E) :
    (kacMoment J β (Fin 2) fun σ =>
      (smoothOverlap J (σ 0) (σ 1) x - overlap D (σ 0) (σ 1)) ^ 2) ≤ 2 * A + 2 * E ^ 2 := by
  rw [moment_pair J β (fun σ τ => (smoothOverlap J σ τ x - overlap D σ τ) ^ 2)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (average_gap hn hg)
    (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  rw [← avg_scale, ← avg_const J β (2 * E ^ 2), ← avg_add]
  refine avg_mono _ _ fun σ τ => ?_
  have hs := pow_le_pow_left₀ (abs_nonneg _) (he σ τ) 2
  rw [sq_abs] at hs
  nlinarith only [hs, sq_nonneg (smoothOverlap J σ τ x -
    2 * ((D.card : ℝ)⁻¹ * ∑ y ∈ D, smoothOverlap J σ τ y) + overlap D σ τ)]

variable {d L W : ℕ} [NeZero L] {K : (Fin d → ℝ) → ℝ} {rK β R A : ℝ}

/-- Relative width of the cube lost after removing an outer strip. -/
noncomputable def strip (W r : ℕ) (d : ℕ) : ℝ :=
  1 - (((W - 2*r : ℕ) : ℝ) / W) ^ d

theorem cavity_bound (hK : Admissible d K rK) (hR : 0 < R) (hZ : 0 < latticeMass K R)
    (hW : 0 < W) (hw : W ≤ L) (o x : Torus d L) (hx : x ∈ cube o W)
    (hs : Steps (kacProfile K R L) β A) (ha : 0 ≤ A) :
    (kacMoment (kacProfile K R L) β (Fin 2) fun σ =>
      (smoothOverlap (kacProfile K R L) (σ 0) (σ 1) x - overlap (cube o W) (σ 0) (σ 1)) ^ 2) ≤
      2 * (4 * (d : ℝ) ^ 2 * (W : ℝ) ^ 2 * A) + 2 * (2 * strip W ⌈R*rK⌉₊ d) ^ 2 := by
  have hc := card_cube o hw
  have hn := Finset.card_pos.mp (hc.symm ▸ pow_pos hW d : 0 < (cube o W).card)
  refine to_overlap hn (fun _ hy => cube_gap hs ha hx hy) ?_
  intro σ τ
  rw [overlap, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((cube o W).card : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (boundary_sum hK hR hZ o hw σ τ) (by positivity)).trans_eq ?_
  rw [hc, Nat.cast_pow, strip, div_pow]
  field_simp

end KacSpinGlass.Spatial
