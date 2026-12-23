-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SpatialLattice

/-!
# Periodizing the symmetric variation and its cost
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {d L : ℕ} {K : (Fin d → ℝ) → ℝ} {rK R δ M : ℝ}

private noncomputable def foldBox (S : Finset (Fin d → ℤ)) (x : Torus d L)
    (f : (Fin d → ℤ) → ℝ) :=
  ∑ y ∈ S, if reduceMod d L y = x then f y else 0

private theorem fold_sum [NeZero L] (S : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    ∑ x : Torus d L, foldBox S x f = ∑ y ∈ S, f y := by
  unfold foldBox
  rw [Finset.sum_comm]
  simp

private theorem fold_abs (S : Finset (Fin d → ℤ)) (x : Torus d L) (f : (Fin d → ℤ) → ℝ) :
    |foldBox S x f| ≤ foldBox S x (fun y => |f y|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

private theorem fold_cost (S : Finset (Fin d → ℤ)) (x : Torus d L)
    (f g : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) :
    (Real.sqrt (foldBox S x f) - Real.sqrt (foldBox S x g)) ^ 2 ≤
      foldBox S x (fun y => (Real.sqrt (f y) - Real.sqrt (g y)) ^ 2) := by
  let T := S.filter fun y => reduceMod d L y = x
  have he (h : (Fin d → ℤ) → ℝ) : foldBox S x h = ∑' y : T, h y := by
    rw [tsum_fintype, Finset.sum_coe_sort]
    exact (Finset.sum_filter (fun y => reduceMod d L y = x) h).symm
  rw [he, he, he]
  exact Analysis_fibre_ineq _ _ (fun y => hf y) (fun y => hg y)
    (hasSum_fintype _).summable (hasSum_fintype _).summable

private theorem fold_shift (hK : Admissible d K rK) (hR : 0 < R)
    {k : ℕ} (hkR : (k : ℝ) ≤ R) (j : Fin d) (x : Torus d L) :
    let S := latticeBox d ⌊(rK + 1) * R⌋₊
    let f := latticeProfile K R
    let J := kacProfile K R L
    let e := step j k
    J (x + reduceMod d L e) = foldBox S x (fun y => f (y+e)) ∧
    J (x - reduceMod d L e) = foldBox S x (fun y => f (y-e)) := by
  refine ⟨Oscillation_kac_shift hK hR hkR x (step_mem j k), ?_⟩
  simpa only [Analysis_reduceMod_neg, sub_eq_add_neg, foldBox] using
    Oscillation_kac_shift hK hR hkR x (neg_step_mem j k)

private theorem fold_mix (hK : Admissible d K rK) (hR : 0 < R)
    {k : ℕ} (hkR : (k : ℝ) ≤ R) (j : Fin d) (x : Torus d L) :
    mix (kacProfile K R L) (reduceMod d L (step j k)) x =
      foldBox (latticeBox d ⌊(rK + 1) * R⌋₊) x (mix (latticeProfile K R) (step j k)) := by
  unfold mix blend
  rw [(fold_shift hK hR hkR j x).1, (fold_shift hK hR hkR j x).2,
    Oscillation_kac_eq_sum hK hR x]
  simp only [foldBox, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

private theorem fold_dir (hK : Admissible d K rK) (hR : 1 ≤ R) (j : Fin d) (x : Torus d L) :
    dir (kacProfile K R L) R (torusStep j) x =
      foldBox (latticeBox d ⌊(rK + 1) * R⌋₊) x (dir (latticeProfile K R) R (step j 1)) := by
  have hR0 := zero_lt_one.trans_le hR
  have h := fold_shift hK hR0 (k := 1) (by simpa) j x
  have he : reduceMod d L (step j 1) = torusStep j := by
    funext i
    simp [reduceMod, step, torusStep]
  dsimp only at h
  rw [he] at h
  unfold dir
  rw [h.1, h.2, Oscillation_kac_eq_sum hK hR0 x]
  simp only [foldBox, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

private theorem fold_rem (hK : Admissible d K rK) (hR : 1 ≤ R)
    {k : ℕ} (hkR : (k : ℝ) ≤ R) (j : Fin d) (t : ℝ) (x : Torus d L) :
    rem (kacProfile K R L) R t (reduceMod d L (step j k)) (torusStep j) x =
      foldBox (latticeBox d ⌊(rK + 1) * R⌋₊) x
        (rem (latticeProfile K R) R t (step j k) (step j 1)) := by
  have hR0 := zero_lt_one.trans_le hR
  unfold rem
  rw [fold_mix hK hR0 hkR j x, fold_dir hK hR j x, Oscillation_kac_eq_sum hK hR0 x]
  simp only [foldBox, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

theorem torus_bound (hK : Admissible d K rK) (j : Fin d)
    (hline : ∀ x : Fin d → ℝ, Line (fun t : ℝ => K (x + t • axis j)) M)
    (hR : 1 ≤ R) (hZ : R ^ d ≤ latticeMass K R) {k : ℕ} (hk : 1 ≤ k) (hkR : (k : ℝ) ≤ R)
    (hs : Mesh δ (k / R)) (L : ℕ) [NeZero L] :
    let J := kacProfile K R L
    let e := reduceMod d L (step j k)
    (∑ x, |rem J R (k / R) e (torusStep j) x|) + (∑ x, cost J e x) ≤
      (2 * rK + 3) ^ d * (M + 10 * M ^ 2 + 1) * (δ * (k / R) ^ 2) := by
  intro J e
  have hR0 := zero_lt_one.trans_le hR
  have hf (y) : 0 ≤ latticeProfile K R y :=
    div_nonneg (hK.nonneg _) ((pow_pos hR0 d).trans_le hZ).le
  refine le_trans (add_le_add ?_ ?_) (lattice_bound hK j hline hR hZ hk hkR hs)
  · rw [← fold_sum (L := L)]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold J e
    rw [fold_rem hK hR hkR j _ x]
    exact fold_abs _ _ _
  · rw [← fold_sum (L := L)]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold cost J e
    rw [fold_mix hK hR0 hkR j x, Oscillation_kac_eq_sum hK hR0 x]
    exact fold_cost _ _ (mix (latticeProfile K R) (step j k)) _
      (fun _ => blend_pos (hf _) (hf _) (hf _)) hf

end KacSpinGlass.Spatial
