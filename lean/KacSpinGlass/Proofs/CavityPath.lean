-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavityEnergy

/-!
# Mean-square control throughout a cube by a path estimate
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

noncomputable def gap (J : Λ → ℝ) (β : ℝ) (x y : Λ) :=
  kacPairMean J β fun σ τ => (smoothOverlap J σ τ x - smoothOverlap J σ τ y) ^ 2

theorem gap_path (J : Λ → ℝ) (β : ℝ) (p : ℕ → Λ) (n : ℕ) (A : ℝ)
    (h : ∀ i < n, gap J β (p (i+1)) (p i) ≤ A) :
    gap J β (p n) (p 0) ≤ (n : ℝ) ^ 2 * A := by
  let F := fun (i : ℕ) (σ τ : Λ → Bool) =>
    smoothOverlap J σ τ (p (i+1)) - smoothOverlap J σ τ (p i)
  have hs (σ τ : Λ → Bool) :
      (smoothOverlap J σ τ (p n) - smoothOverlap J σ τ (p 0)) ^ 2 ≤
        (n : ℝ) * (∑ i ∈ Finset.range n, F i σ τ ^ 2) := by
    have ht := Finset.sum_range_sub (fun i => smoothOverlap J σ τ (p i)) n
    have hb := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => F i σ τ)
    rw [Finset.card_range] at hb
    exact (congrArg (fun v : ℝ => v ^ 2) ht).symm.trans_le hb
  refine (avg_mono J β hs).trans ?_
  rw [avg_scale, avg_sum _ _ _ (fun i σ τ => F i σ τ ^ 2)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range n)
    fun i hi => h i (Finset.mem_range.mp hi)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem gap_triangle (J : Λ → ℝ) (β : ℝ) (x y z : Λ) :
    gap J β x y ≤ 2 * gap J β x z + 2 * gap J β y z := by
  unfold gap
  rw [← avg_scale, ← avg_scale, ← avg_add]
  refine avg_mono _ _ fun σ τ => ?_
  nlinarith only [sq_nonneg (smoothOverlap J σ τ x + smoothOverlap J σ τ y -
    2 * smoothOverlap J σ τ z)]

variable {d L : ℕ} [NeZero L] {J : Torus d L → ℝ} {β A : ℝ}

/-- A uniform step bound on every axis. -/
def Steps (J : Torus d L → ℝ) (β A : ℝ) : Prop :=
  ∀ (j : Fin d) (x : Torus d L), gap J β (x + torusStep j) x ≤ A

theorem steps_of_energy {B : Torus d L → ℝ} {R : ℝ} (hR : 0 < R)
    (hJ : IsCouplingProfile J) (hb : IsSpatialRoot J B) (hE : originEnergy J B R β ≤ A) :
    Steps J β (A / R ^ 2) := fun j x =>
  (inc_rate hJ hb hR j x).trans (div_le_div_of_nonneg_right hE (sq_nonneg _))

theorem axis_path (hs : Steps J β A) (x : Torus d L) (j : Fin d) (n : ℕ) :
    gap J β (x + n • torusStep j) x ≤ (n : ℝ) ^ 2 * A := by
  let p : ℕ → Torus d L := fun k => x + k • torusStep j
  have hh : ∀ i < n, gap J β (p (i+1)) (p i) ≤ A := by
    intro i _
    simpa only [p, add_nsmul, one_nsmul, add_assoc] using hs j (p i)
  simpa only [p, zero_smul, add_zero] using gap_path J β p n A hh

private theorem cube_path (hs : Steps J β A) (ha : 0 ≤ A) {x y : Torus d L} {W : ℕ}
    (hy : y ∈ cube x W) :
    gap J β y x ≤ (d : ℝ) ^ 2 * ((W : ℝ) ^ 2 * A) := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  let shift := fun i : ℕ =>
    if h : i < d then (v ⟨i,h⟩).val • (torusStep ⟨i,h⟩ : Torus d L) else 0
  let p := fun n => x + ∑ i ∈ Finset.range n, shift i
  have h0 : p 0 = x := by simp [p]
  have hd : p d = x + fun i => ((v i).val : ZMod L) := by
    unfold p
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j.val (Finset.mem_range.mpr j.isLt)]
    · simp [shift, j.isLt, torusStep]
    · intro i hi hij
      have h := Finset.mem_range.mp hi
      have hne : j ≠ ⟨i,h⟩ := fun he => hij (congrArg Fin.val he.symm)
      simp [shift, h, torusStep, hne]
  rw [← hd, ← h0]
  refine gap_path J β p d _ fun i hi => ?_
  have he : p (i+1) = p i + (v ⟨i,hi⟩).val • torusStep ⟨i,hi⟩ := by
    simp [p, Finset.sum_range_succ, shift, hi, add_assoc]
  rw [he]
  exact (axis_path hs _ _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (v ⟨i,hi⟩).isLt.le) 2) ha)

theorem cube_gap (hs : Steps J β A) (ha : 0 ≤ A) {o x y : Torus d L} {W : ℕ}
    (hx : x ∈ cube o W) (hy : y ∈ cube o W) :
    gap J β x y ≤ 4 * (d : ℝ) ^ 2 * (W : ℝ) ^ 2 * A := by
  linarith only [gap_triangle J β x y o, cube_path hs ha hx, cube_path hs ha hy]

end KacSpinGlass.Spatial
