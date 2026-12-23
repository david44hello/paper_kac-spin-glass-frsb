-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferUpper
public import KacSpinGlass.Proofs.Translation

/-!
# Expected number of bad blocks by torus translation
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Spatial

variable {d L W : ℕ} [NeZero L] {B T : Type} [Fintype B] [DecidableEq B]
    [Fintype T] (e : Layout (Torus d L) B T (W ^ d))

omit [NeZero L] in
private theorem cube_shift (o : Torus d L) (W : ℕ) (f : Torus d L → ℝ) :
    ∑ x ∈ cube o W, f x = ∑ x ∈ cube (0 : Torus d L) W, f (x+o) := by
  have he : cube o W = (cube 0 W).image (fun x => x+o) := by
    rw [cube, cube, Finset.image_image]
    simp only [zero_add, add_comm o]
    rfl
  rw [he]
  exact Finset.sum_image (Equiv.addRight o).injective.injOn

omit [Fintype B] [Fintype T] [DecidableEq B] [NeZero L] in
private theorem event_eq (he : Regular e W) (hl : W ≤ L) (b : B)
    (κ : Construction) (η δ : ℝ) :
    ∃ o : Torus d L, ∀ s : Tuple (Torus d L) κ.ℓ,
      deviation Finset.univ κ η δ (restrictTuple e s b) =
        deviation (cube (0 : Torus d L) W) κ η δ (fun i x => s i (x+o)) := by
  obtain ⟨o, ho⟩ := he b
  refine ⟨o, fun s => ?_⟩
  have he' (f : Torus d L → ℝ) := (ho f).trans (cube_shift o W f)
  have hpair (i j : Fin κ.ℓ) :
      overlap Finset.univ (restrictTuple e s b i) (restrictTuple e s b j) =
        overlap (cube (0 : Torus d L) W) (fun x => s i (x+o)) (fun x => s j (x+o)) := by
    simp only [overlap, restrictTuple, Finset.card_univ, Fintype.card_fin, card_cube _ hl,
      he' (fun x => spin (s i x) * spin (s j x))]
  have hmon : monomialAvg Finset.univ κ (restrictTuple e s b) =
      monomialAvg (cube (0 : Torus d L) W) κ (fun i x => s i (x+o)) := by
    simp only [monomialAvg, restrictTuple, Finset.card_univ, Fintype.card_fin, card_cube _ hl,
      he' (fun x => κ.P0 fun i => s i x)]
  simp only [deviation, hpair, hmon]

noncomputable def loss (J : Torus d L → ℝ) (β : ℝ) (κ : Construction) (η δ : ℝ) (W : ℕ) :=
  kacMoment J β (Fin κ.ℓ) (deviation (cube 0 W) κ η δ)

theorem loss_nn (J : Torus d L → ℝ) (β : ℝ) (κ : Construction) (η δ : ℝ) (W : ℕ) :
    0 ≤ loss J β κ η δ W := by
  rw [loss, kacMoment, mass_avg]
  refine Finset.sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) ?_
  unfold deviation; split <;> norm_num

omit [Fintype T] [DecidableEq B] in
theorem count (he : Regular e W) (hl : W ≤ L) (J : Torus d L → ℝ) (β : ℝ)
    (κ : Construction) (η δ c : ℝ) :
    expectation (kacCoeff J β) (potential e (fun s =>
      c * ((W ^ d : ℕ) : ℝ) * deviation Finset.univ κ η δ s)) =
        c * (Fintype.card B * (W : ℝ) ^ d) * loss J β κ η δ W := by
  let a := kacCoeff J β
  have h (b) :
      (∑ s, mass a s * deviation Finset.univ κ η δ (restrictTuple e s b)) =
        loss J β κ η δ W := by
    obtain ⟨o, ho⟩ := event_eq e he hl b κ η δ
    unfold loss
    rw [← kacMoment_translate J β (Fin κ.ℓ) _ o, kacMoment, mass_avg]
    simp only [ho, a]
  unfold a at h
  unfold expectation potential
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (mass _ _) (c * _), ← Finset.mul_sum, h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]
  ring

end KacSpinGlass.Transfer
