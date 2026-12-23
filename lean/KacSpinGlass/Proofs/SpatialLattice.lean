-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SpatialShift

/-!
# Summing the displacement cost on the lattice

The clipped first differences contribute a flux. It vanishes outside the
support box, so its discrete divergence sums to zero.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {Λ : Type} [AddCommGroup Λ]

noncomputable def flux (f : Λ → ℝ) (D : ℝ) (e y : Λ) : ℝ :=
  clip D (f (y+e) - f y) * (f (y+e+e) + f y - 2 * f (y+e))

private theorem flux_cancel (S : Finset Λ) (D : ℝ) (e : Λ) (f : Λ → ℝ) (hD : 0 ≤ D)
    (hS : ∀ y ∉ S, f y = 0 ∧ f (y+e) = 0 ∧ f (y-e) = 0) :
    ∑ y ∈ S, (flux f D e y - flux f D e (y-e)) = 0 := by
  have hclip : clip D 0 = 0 := by rw [clip, min_eq_left hD, max_eq_right (neg_nonpos.mpr hD)]
  have hf (y) (hy : y ∉ S) : flux f D e y = 0 := by
    simp only [flux, (hS y hy).1, (hS y hy).2.1, sub_self, hclip, zero_mul]
  have hg (y) (hy : y ∉ S) : flux f D e (y-e) = 0 := by
    simp only [flux, sub_add_cancel, (hS y hy).1, (hS y hy).2.2, sub_self, hclip, zero_mul]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (tsum_eq_sum hf).symm.trans (((Equiv.subRight e).tsum_eq (flux f D e)).symm.trans
    (tsum_eq_sum hg))

private theorem cost_div (f : Λ → ℝ) (e y : Λ) {Z : ℝ} (hZ : 0 < Z) :
    cost (fun x => f x / Z) e y = cost f e y / Z := by
  have he : mix (fun x => f x / Z) e y = mix f e y / Z := by
    unfold mix blend; ring
  unfold cost
  rw [he, Real.sqrt_div' _ hZ.le, Real.sqrt_div' _ hZ.le, ← sub_div, div_pow, Real.sq_sqrt hZ.le]

private theorem sum_bounds (S : Finset Λ) (f : Λ → ℝ) (e u : Λ) {M δ t R Z : ℝ}
    (hM : 1 ≤ M) (hs : Mesh δ t) (hZ : 0 < Z)
    (hS : ∀ y ∉ S, f y = 0 ∧ f (y+e) = 0 ∧ f (y-e) = 0)
    (hc : ∀ y, δ * t ^ 2 * cost f e y ≤ (10 * M ^ 2 + 1) * (δ * t ^ 2) ^ 2 +
      (flux f (3 * M * δ ^ 2 * t) e y - flux f (3 * M * δ ^ 2 * t) e (y-e)))
    (hr : ∀ y, |rem f R t e u y| ≤ M * (δ * t ^ 2)) :
    (∑ y ∈ S, |rem (fun x => f x / Z) R t e u y|) +
      (∑ y ∈ S, cost (fun x => f x / Z) e y) ≤
      (S.card : ℝ) / Z * (M + 10 * M ^ 2 + 1) * (δ * t ^ 2) := by
  have hδ := hs.pos
  have ht := hs.step
  have hD : 0 ≤ 3 * M * δ ^ 2 * t := by positivity
  have hcost := Finset.sum_le_sum (s := S) (fun y _ => hc y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, flux_cancel S _ e f hD hS,
    add_zero, Finset.sum_const, nsmul_eq_mul] at hcost
  have hc' : ∑ y ∈ S, cost f e y ≤ (S.card : ℝ) * (10 * M ^ 2 + 1) * (δ * t ^ 2) := by
    apply le_of_mul_le_mul_left _ (show 0 < δ * t ^ 2 by positivity)
    exact hcost.trans_eq (by ring)
  have hr' := Finset.sum_le_sum (s := S) (fun y _ => hr y)
  rw [Finset.sum_const, nsmul_eq_mul] at hr'
  have he (y : Λ) : |rem (fun x => f x / Z) R t e u y| = |rem f R t e u y| / Z := by
    rw [← abs_of_pos hZ, ← abs_div, abs_of_pos hZ]
    congr 1
    unfold rem dir mix blend
    ring
  simp only [he, cost_div f _ _ hZ, ← Finset.sum_div, ← add_div]
  exact (div_le_div_of_nonneg_right (add_le_add hr' hc') hZ.le).trans_eq (by ring)

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK R δ M : ℝ}

/-- Coordinate shifts on the integer lattice. -/
def step (j : Fin d) (k : ℕ) : Fin d → ℤ := fun i => if i = j then k else 0

theorem step_mem (j : Fin d) (k : ℕ) : step j k ∈ latticeBox d k := by
  rw [Oscillation_mem_latticeBox_iff]
  intro i
  simp only [step]
  split <;> simp

theorem neg_step_mem (j : Fin d) (k : ℕ) : -step j k ∈ latticeBox d k := by
  rw [Oscillation_mem_latticeBox_iff]
  simpa only [Pi.neg_apply, abs_neg] using Oscillation_mem_latticeBox_iff.mp (step_mem j k)

noncomputable def axis (j : Fin d) : Fin d → ℝ := fun i => if i = j then 1 else 0

theorem axis_norm (j : Fin d) : ‖axis j‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [axis]
  split <;> simp

noncomputable def grid (R : ℝ) (y : Fin d → ℤ) : Fin d → ℝ := fun i => y i / R

private theorem grid_add (j : Fin d) (k : ℕ) (y : Fin d → ℤ) :
    grid R (y + step j k) = grid R y + ((k : ℝ) / R) • axis j := by
  funext i
  simp only [grid, step, axis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  split <;> simp [add_div]

private theorem grid_sub (j : Fin d) (k : ℕ) (y : Fin d → ℤ) :
    grid R (y - step j k) = grid R y + (-((k : ℝ) / R)) • axis j := by
  funext i
  simp only [grid, step, axis, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
  split <;> simp [sub_eq_add_neg, add_div, neg_div]

private theorem raw_support (hK : Admissible d K rK) (hR : 0 < R) (hZ : 0 < latticeMass K R)
    (j : Fin d) {k : ℕ} (hkR : (k : ℝ) ≤ R) (y : Fin d → ℤ)
    (hy : y ∉ latticeBox d ⌊(rK + 1) * R⌋₊) :
    K (grid R y) = 0 ∧ K (grid R (y + step j k)) = 0 ∧ K (grid R (y - step j k)) = 0 := by
  have hv (x : Fin d → ℤ) (hx : latticeProfile K R x = 0) : K (grid R x) = 0 :=
    (div_eq_zero_iff.mp hx).resolve_right hZ.ne'
  rw [sub_eq_add_neg]
  exact ⟨hv _ (Oscillation_vanish0 hK hR hy),
    hv _ (Oscillation_vanish hK hR hkR hy (step_mem j k)),
    hv _ (Oscillation_vanish hK hR hkR hy (neg_step_mem j k))⟩

theorem lattice_bound (hK : Admissible d K rK) (j : Fin d)
    (hline : ∀ x : Fin d → ℝ, Line (fun t : ℝ => K (x + t • axis j)) M)
    (hR : 1 ≤ R) (hZ : R ^ d ≤ latticeMass K R) {k : ℕ} (hk : 1 ≤ k) (hkR : (k : ℝ) ≤ R)
    (hs : Mesh δ (k / R)) :
    let S := latticeBox d ⌊(rK + 1) * R⌋₊
    let f := latticeProfile K R
    (∑ y ∈ S, |rem f R (k / R) (step j k) (step j 1) y|) +
      (∑ y ∈ S, cost f (step j k) y) ≤
      (2 * rK + 3) ^ d * (M + 10 * M ^ 2 + 1) * (δ * (k / R) ^ 2) := by
  intro S f
  have hR0 := zero_lt_one.trans_le hR
  have hZ0 := (pow_pos hR0 d).trans_le hZ
  have hr := Oscillation_rK_nonneg hK hZ0
  have hM := (hline 0).one
  have hw : R⁻¹ ≤ (k : ℝ) / R := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hR0.le
  refine (sum_bounds S (fun y => K (grid R y)) (step j k) (step j 1) (R := R)
    hM hs hZ0 (raw_support hK hR0 hZ0 j hkR) ?_ ?_).trans ?_
  case refine_3 =>
    have hcard : (S.card : ℝ) / latticeMass K R ≤ (2 * rK + 3) ^ d := by
      have hN := Nat.floor_le (show 0 ≤ (rK + 1) * R by positivity)
      rw [div_le_iff₀ hZ0]
      unfold S
      rw [Oscillation_card_latticeBox]
      push_cast
      exact (pow_le_pow_left₀ (by positivity)
        (show 2 * (⌊(rK + 1) * R⌋₊ : ℝ) + 1 ≤ (2 * rK + 3) * R by linarith) d).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hZ (by positivity))
    have hδ := hs.pos
    gcongr
  · intro y
    have h := hell_point (hline (grid R y)) hs
    simpa only [cost, mix, flux, second, sub_add_cancel, grid_add, grid_sub, zero_smul,
      add_zero, zero_add, zero_sub, sub_self, add_smul, ← add_assoc] using h
  · intro y
    have h := remainder_point (hline (grid R y)) hs hR0 hw
    simpa only [rem, dir, mix, second, grid_add, grid_sub, zero_add, zero_sub, zero_smul,
      add_zero, Nat.cast_one, one_div] using h

end KacSpinGlass.Spatial
