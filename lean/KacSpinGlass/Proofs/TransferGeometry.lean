-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferTiling

/-!
# Comparison from below by a block-constant field
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Spatial

variable {d L W : ℕ} [NeZero L] {B T : Type} [Fintype B] [DecidableEq B]
    [Fintype T] (e : Layout (Torus d L) B T (W ^ d))

noncomputable def field (J q : Torus d L → ℝ) (x : Torus d L) := ∑ y, J (x-y) * q y

noncomputable def form (J q : Torus d L → ℝ) := ∑ x, q x * field J q x

noncomputable def average (q : Torus d L → ℝ) (b : B) :=
  ((W ^ d : ℕ) : ℝ)⁻¹ * ∑ i, q (loc e b i)

noncomputable def blocks (q : Torus d L → ℝ) :=
  ∑ b, ((W ^ d : ℕ) : ℝ)⁻¹ * (∑ i, q (loc e b i)) ^ 2

variable {J : Torus d L → ℝ}

private theorem form_eq (J q : Torus d L → ℝ) :
    form J q = ∑ x, ∑ y, J (x-y) * q x * q y := by
  simp only [form, field, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem form_ge (hj : IsCouplingProfile J) (hp : IsPosSemidefKernel J)
    (q u : Torus d L → ℝ) :
    2 * (∑ x, u x * field J q x) - ∑ x, u x ^ 2 ≤ form J q := by
  have h1 : ∑ x, ∑ y, J (x-y) * q x * u y = ∑ x, u x * field J q x := by
    rw [Finset.sum_comm]
    simp only [field, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hj.2.1 (x-y), neg_sub]
    ring
  have h2 : ∑ x, ∑ y, J (x-y) * u x * q y = ∑ x, u x * field J q x := by
    simp only [field, Finset.mul_sum, mul_comm, mul_left_comm]
  have h := hp (fun x => q x - u x)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2] at h
  rw [form_eq]
  linarith only [h, Block.contraction J hj u]

omit [DecidableEq B] [Fintype T] [Fintype B] [NeZero L] in
theorem avg_bound (q : Torus d L → ℝ) (hq : ∀ x, |q x| ≤ 1) (b : B) (hw : 0 < W) :
    |average e q b| ≤ 1 := by
  have hV : (0 : ℝ) < ((W ^ d : ℕ) : ℝ) := by positivity
  unfold average
  rw [abs_mul, abs_of_pos (inv_pos.mpr hV), inv_mul_le_iff₀ hV]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hq (loc e b i))).trans_eq (by simp))

omit [DecidableEq B] [Fintype T] [NeZero L] in
theorem blocks_eq (q : Torus d L → ℝ) :
    blocks e q = ∑ b, ∑ i, q (loc e b i) * average e q b := by
  simp only [blocks, average, ← Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] in
private theorem form_blocks (hj : IsCouplingProfile J) (hp : IsPosSemidefKernel J)
    (q : Torus d L → ℝ) (hq : ∀ x, |q x| ≤ 1) (hw : 0 < W) {A : ℝ}
    (ha : ∀ b, |(∑ i, field J q (loc e b i)) - ∑ i, q (loc e b i)| ≤ A) :
    blocks e q - 2 * Fintype.card B * A ≤ form J q := by
  let u := fun x => Sum.elim (fun p => average e q p.1) (fun _ => 0) (e.symm x)
  have hu (b i) : u (loc e b i) = average e q b := by simp [u, loc]
  have hz (t) : u (e (.inr t)) = 0 := by simp [u]
  have h2 : ∑ x, u x ^ 2 = blocks e q := by
    rw [sites e, blocks]
    simp only [hu, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hV : (0 : ℝ) < ((W ^ d : ℕ) : ℝ) := by positivity
    unfold average
    field_simp
  have h1 : blocks e q - Fintype.card B * A ≤ ∑ x, u x * field J q x := by
    rw [sites e, blocks_eq, show (Fintype.card B : ℝ) * A = ∑ _b : B, A by simp]
    simp only [hu, hz, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have he : |average e q b * ((∑ i, field J q (loc e b i)) - ∑ i, q (loc e b i))| ≤ A := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (avg_bound e q hq b hw)).trans (ha b)
    linarith only [abs_le.mp he]
  linarith only [h1, h2, form_ge hj hp q u]

omit [DecidableEq B] in
theorem block_lower {K : (Fin d → ℝ) → ℝ} {rK R : ℝ}
    (hK : Admissible d K rK) (hR : 0 < R) (hZ : 0 < latticeMass K R)
    (hp : IsPosSemidefKernel (kacProfile K R L)) (hw : 0 < W) (hl : W ≤ L)
    (he : Regular e W) (σ τ : Torus d L → Bool) :
    let q := fun x => spin (σ x) * spin (τ x)
    blocks e q - 4 * Fintype.card B * (W : ℝ) ^ d * strip W ⌈R*rK⌉₊ d ≤
      form (kacProfile K R L) q := by
  intro q
  have hj := sec_1_1_kacProfile_coupling_proof hK hR hZ L
  have hq (x) : |q x| ≤ 1 := by unfold q spin; split_ifs <;> norm_num
  refine le_trans (le_of_eq ?_) (form_blocks e hj hp q hq hw
    (A := 2 * ((W : ℝ) ^ d - ((W - 2*⌈R*rK⌉₊ : ℕ) : ℝ) ^ d)) ?_)
  · unfold strip
    rw [div_pow]
    field_simp
    ring
  · intro b
    obtain ⟨o, ho⟩ := he b
    rw [ho (field _ q), ho q]
    exact boundary_sum hK hR hZ o hl σ τ

omit [DecidableEq B] [Fintype T] in
theorem cov_change (hj : IsCouplingProfile J) (hw : 0 < W) (β : ℝ)
    (σ τ : Torus d L → Bool) :
    let q := fun x => spin (σ x) * spin (τ x)
    (hamCov (kacCoeff J β) σ τ - hamCov (block e β) σ τ) / 2 =
      β ^ 2 / 4 * (form J q - blocks e q + Fintype.card B) := by
  intro q
  rw [upperComparison_kacCov J hj.1, cov_block e β (pow_pos hw d), form_eq]
  unfold blocks q
  ring

end KacSpinGlass.Transfer
