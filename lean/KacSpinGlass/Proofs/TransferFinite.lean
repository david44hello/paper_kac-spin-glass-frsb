-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferEvent

/-!
# A finite-volume deviation estimate

The tolerance u bounds the relative uncovered volume, the inverse block
volume, the boundary strip, the pressure gap and the root mean square
cavity error. The constant in the conclusion is independent of the torus.
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Spatial

variable {d L W : ℕ} [NeZero L] {B T : Type} [Fintype B] [DecidableEq B]
    [Fintype T] (e : Layout (Torus d L) B T (W ^ d))
variable [DecidableEq T]

noncomputable def budget (k β C P : ℝ) :=
  k * (1 + |Real.log 2 - P|) + |C| + 2 * k ^ 2 * β ^ 2

private theorem collect_errors {N b r V k β p P C c u z A : ℝ}
    (hn : 0 < N) (hb : 0 ≤ b) (hr : 0 ≤ r) (hk : 0 ≤ k) (hc : 0 < c)
    (hz : 0 ≤ z) (_hu : 0 < u) (hu' : u ≤ 1/2) (he : N = b * V + r)
    (hres : r ≤ N*u) (hcount : b ≤ N*u) (hpress : N*(P-u) ≤ p) (hsk : A ≤ V*P)
    (h : k*p + c*(b*V)*z ≤ r*k*Real.log 2 + b*(k*A + C) +
      k^2 * (β^2*(N*u) + β^2*(N*u))) :
    c / 2 * z ≤ budget k β C P * u := by
  have h1 : k * (N * (P - u)) ≤ k * p := mul_le_mul_of_nonneg_left hpress hk
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsk hk) hb
  have h3' : b*C ≤ N*u*|C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self C) hb).trans
      (mul_le_mul_of_nonneg_right hcount (abs_nonneg _))
  have h4 : r * (Real.log 2 - P) ≤ N*u*|Real.log 2 - P| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans
      (mul_le_mul_of_nonneg_right hres (abs_nonneg _))
  have hz' : N/2 ≤ b*V := by linarith [mul_le_mul_of_nonneg_left hu' hn.le]
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hc.le) hz
  apply le_of_mul_le_mul_left _ hn
  unfold budget
  linarith only [h, h1, h2, h3', mul_le_mul_of_nonneg_left h4 hk, h5,
    congrArg (fun t => k * t * P) he]

omit [DecidableEq B] [DecidableEq T] in
private theorem lower_cost {K : (Fin d → ℝ) → ℝ} {rK R β u : ℝ}
    (hK : Admissible d K rK) (hR : 0 < R) (hZ : 0 < latticeMass K R)
    (hp : IsPosSemidefKernel (kacProfile K R L)) (hw : 0 < W) (hl : W ≤ L)
    (he : Regular e W) (hu : 0 < u) (hs : strip W ⌈R*rK⌉₊ d ≤ u) (σ τ : Torus d L → Bool) :
    -(hamCov (kacCoeff (kacProfile K R L) β) σ τ - hamCov (block e β) σ τ) / 2 ≤
      β ^ 2 * (Fintype.card (Torus d L) * u) := by
  have hj := sec_1_1_kacProfile_coupling_proof hK hR hZ L
  rw [neg_div, cov_change e hj hw]
  have h := block_lower e hK hR hZ hp hw hl he σ τ
  have ht := size e
  rw [Nat.cast_pow] at ht
  have hB : Fintype.card B * (W : ℝ) ^ d ≤ Fintype.card (Torus d L) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq ht.symm
  have hz := (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ Fintype.card B * (W : ℝ) ^ d)).trans (mul_le_mul_of_nonneg_right hB hu.le)
  dsimp only at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg β),
    mul_le_mul_of_nonneg_left hz (sq_nonneg β),
    mul_nonneg (sq_nonneg β) (Nat.cast_nonneg (Fintype.card B) : (0 : ℝ) ≤ _)]

theorem finite {K : (Fin d → ℝ) → ℝ} {rK R β u : ℝ} (hK : Admissible d K rK)
    (hR : 0 < R) (hw : 0 < W) (hl : W ≤ L) (he : Regular e W)
    (hu : 0 < u) (hu' : u ≤ 1/2)
    (hres : (Fintype.card T : ℝ) ≤ Fintype.card (Torus d L) * u)
    (hcount : (Fintype.card B : ℝ) ≤ Fintype.card (Torus d L) * u)
    (hs : strip W ⌈R*rK⌉₊ d ≤ u) (hcav : Close (kacProfile K R L) W β u)
    (hpress : skLimit β - kacPressure (kacProfile K R L) β ≤ u)
    (κ : Construction) (η δ C c : ℝ) (hc : 0 < c)
    (hsk : skMoment (W ^ d) β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤
      C * Real.exp (-(c * ((W ^ d : ℕ) : ℝ)))) :
    c/2 * loss (kacProfile K R L) β κ η δ W ≤ budget κ.ℓ β C (skLimit β) * u := by
  let N : ℝ := Fintype.card (Torus d L)
  let J := kacProfile K R L
  let a := kacCoeff J β
  let F := fun (s : Tuple (Fin (W ^ d)) κ.ℓ) => c * ((W ^ d : ℕ) : ℝ) * deviation Finset.univ κ η δ
      s
  have hn : 0 < N := by unfold N; positivity
  have ht := size e
  rw [Nat.cast_pow] at ht
  obtain ⟨hZ, hp, _⟩ := lemma_2_1_psd_of_poisson lemma_2_1_poisson_summation_proof hK hR L
  have hZ0 := (pow_pos hR d).trans_le hZ
  have hj := sec_1_1_kacProfile_coupling_proof hK hR hZ0 L
  have hV := pow_pos hw d
  have hsk' := (SK.limit β).2 (W ^ d) hV
  rw [skPressure, inv_mul_le_iff₀ (Nat.cast_pos.mpr hV), Nat.cast_pow] at hsk'
  have hra : N * (skLimit β - u) ≤ freeEnergy a := by
    rw [sub_le_comm] at hpress
    exact (le_inv_mul_iff₀ hn).mp hpress
  have hB : Fintype.card B * (W : ℝ) ^ d ≤ Fintype.card (Torus d L) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq ht.symm
  have h₁ := transfer a (block e β) (potential e F)
    (lower_cost e hK hR hZ0 hp hw hl he hu hs)
    (E := β ^ 2 * (N * u)) (fun i j =>
      (hi_cost e hj hw hl he hu hcav i j).trans (by
        change _ ≤ β ^ 2 * (Fintype.card (Torus d L) * u)
        have ha := mul_le_mul_of_nonneg_right hB hu.le
        linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg β),
          mul_le_mul_of_nonneg_left hres (sq_nonneg β),
          mul_le_mul_of_nonneg_left hcount (sq_nonneg β),
          mul_nonneg (sq_nonneg β) (mul_nonneg hn.le hu.le)]))
  unfold F a at h₁
  rw [energy_split, count e he hl J β κ η δ c] at h₁
  refine collect_errors (β := β) hn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hc (loss_nn J β κ η δ W) hu hu' ht hres hcount hra hsk' ?_
  exact h₁.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sk_tilt β κ η δ C c (W^d) hsk) (Nat.cast_nonneg _))) le_rfl)

end KacSpinGlass.Transfer
