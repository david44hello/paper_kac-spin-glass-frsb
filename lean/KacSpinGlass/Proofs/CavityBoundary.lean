-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavityPath

/-!
# Boundary estimate on translated cubes of the periodic torus

The original cube and each shift in the support of the profile contain
a common interior cube. This argument also works across the periodic seam.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {d L W : ℕ} [NeZero L]

omit [NeZero L] in
theorem card_cube (o : Torus d L) (hw : W ≤ L) : (cube o W).card = W ^ d := by
  have hi : Function.Injective (fun v : Fin d → Fin W => o + fun i => ((v i).val : ZMod L)) := by
    intro v w he
    have h := add_left_cancel he
    funext i
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt ((v i).isLt.trans_le hw),
      ZMod.val_natCast_of_lt ((w i).isLt.trans_le hw)] using
      congrArg (fun z : Torus d L => (z i).val) h
  rw [cube, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun]
  simp

omit [NeZero L] in
private theorem interior (o : Torus d L) {r : ℕ} {z : Fin d → ℤ} (hz : z ∈ latticeBox d r)
    {x : Torus d L} (hx : x ∈ cube (o + fun _ => (r : ZMod L)) (W - 2*r)) :
    x + reduceMod d L z ∈ cube o W := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  have h (i : Fin d) := abs_le.mp (Oscillation_mem_latticeBox_iff.mp hz i)
  let w := fun i => (r : ℤ) + (v i).val + z i
  have hw (i) : 0 ≤ w i ∧ w i < W := by
    have := h i
    have := (v i).isLt
    unfold w
    omega
  refine Finset.mem_image.mpr ⟨fun i => ⟨(w i).toNat, by have := hw i; omega⟩,
    Finset.mem_univ _, ?_⟩
  funext i
  have he : (((w i).toNat : ℕ) : ZMod L) = ((w i : ℤ) : ZMod L) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hw i).1]
  simp only [Pi.add_apply]
  rw [he]
  simp [w, reduceMod, add_assoc]

omit [NeZero L] in
private theorem discard {D T : Finset (Torus d L)} (ht : T ⊆ D)
    (q : Torus d L → ℝ) (hq : ∀ x, |q x| ≤ 1) :
    |(∑ x ∈ D, q x) - ∑ x ∈ T, q x| ≤ (D.card : ℝ) - T.card := by
  rw [← Finset.sum_sdiff_eq_sub ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := D \ T) fun x _ => hq x).trans_eq ?_
  simp [Finset.card_sdiff_of_subset ht, Nat.cast_sub (Finset.card_le_card ht)]

omit [NeZero L] in
private theorem shift_bound (o : Torus d L) (hw : W ≤ L) {r : ℕ}
    {z : Fin d → ℤ} (hz : z ∈ latticeBox d r) (q : Torus d L → ℝ) (hq : ∀ x, |q x| ≤ 1) :
    |(∑ x ∈ cube o W, q (x - reduceMod d L z)) - ∑ x ∈ cube o W, q x| ≤
      2 * ((W : ℝ) ^ d - ((W - 2*r : ℕ) : ℝ) ^ d) := by
  let D := cube o W
  let E := D.image (fun x => x - reduceMod d L z)
  let T := cube (o + fun _ => (r : ZMod L)) (W - 2*r)
  have ht : T ⊆ D := by
    intro x hx
    have hx0 : reduceMod d L 0 = 0 := by ext; simp [reduceMod]
    simpa [D, hx0] using interior o (zero_mem_latticeBox d r) (W := W) hx
  have he : T ⊆ E := by
    intro x hx
    exact Finset.mem_image.mpr ⟨_, interior o hz (W := W) hx, add_sub_cancel_right x _⟩
  have hi : Function.Injective (fun x : Torus d L => x - reduceMod d L z) :=
    (Equiv.subRight _).injective
  have hD : D.card = W ^ d := card_cube _ hw
  have hE : E.card = W ^ d := (Finset.card_image_of_injective _ hi).trans hD
  have hT : T.card = (W - 2*r) ^ d := card_cube _ ((Nat.sub_le W _).trans hw)
  have h₁ := discard ht q hq
  have h₂ := discard he q hq
  rw [hD, hT] at h₁
  rw [hE, hT] at h₂
  push_cast at h₁ h₂
  have heq : ∑ x ∈ E, q x = ∑ x ∈ D, q (x - reduceMod d L z) :=
    Finset.sum_image hi.injOn
  rw [heq] at h₂
  refine (abs_sub_le (∑ x ∈ D, q (x - reduceMod d L z)) (∑ x ∈ T, q x)
    (∑ x ∈ D, q x)).trans ?_
  rw [abs_sub_comm (∑ x ∈ T, q x)]
  linarith only [h₁, h₂]

variable {K : (Fin d → ℝ) → ℝ} {rK R : ℝ}

theorem boundary_sum (hK : Admissible d K rK) (hR : 0 < R)
    (hZ : 0 < latticeMass K R) (o : Torus d L) (hw : W ≤ L) (σ τ : Torus d L → Bool) :
    |(∑ x ∈ cube o W, smoothOverlap (kacProfile K R L) σ τ x) -
      ∑ x ∈ cube o W, spin (σ x) * spin (τ x)| ≤
      2 * ((W : ℝ) ^ d - ((W - 2*⌈R*rK⌉₊ : ℕ) : ℝ) ^ d) := by
  let J := kacProfile K R L
  let q := fun x => spin (σ x) * spin (τ x)
  have hq (x) : |q x| ≤ 1 := by
    unfold q spin
    split_ifs <;> norm_num
  have hj := (sec_1_1_kacProfile_coupling_proof hK hR hZ L).2.2
  have he (x) : smoothOverlap J σ τ x = ∑ z, J z * q (x-z) := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    simp [q]
  change |(∑ x ∈ cube o W, smoothOverlap J σ τ x) - ∑ x ∈ cube o W, q x| ≤ _
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  let C := fun z => (∑ x ∈ cube o W, q (x-z)) - ∑ x ∈ cube o W, q x
  have hex : ∑ z, J z * C z =
      (∑ z, J z * (∑ x ∈ cube o W, q (x-z))) - ∑ x ∈ cube o W, q x := by
    simp only [C, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hj, one_mul, J]
  rw [← hex, TorusPositivity_sum_mul hK hR L C]
  have hm := TorusPositivity_sum_mul hK hR L (fun _ => 1)
  simp only [mul_one, hj] at hm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let B := 2 * ((W : ℝ) ^ d - ((W - 2*⌈R*rK⌉₊ : ℕ) : ℝ) ^ d)
  calc
    _ ≤ ∑ z ∈ latticeBox d ⌈R*rK⌉₊, latticeProfile K R z * B := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hn : 0 ≤ latticeProfile K R z := div_nonneg (hK.nonneg _) hZ.le
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (shift_bound o hw hz q hq) hn
    _ = _ := by rw [← Finset.sum_mul, ← hm, one_mul]

end KacSpinGlass.Spatial
