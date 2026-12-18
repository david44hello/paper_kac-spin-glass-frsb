-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SpatialHellinger
public import KacSpinGlass.Defs.Spatial

/-!
# A positive perturbation by symmetric shifts

Averaging the profile and its two translates with weights 1/2, 1/4, 1/4
preserves positivity of the circulant form. This provides a finite
difference alternative to the heat variation.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

variable {Λ : Type} [AddCommGroup Λ]

noncomputable def mix (f : Λ → ℝ) (e x : Λ) := blend (f x) (f (x+e)) (f (x-e))

noncomputable def dir (f : Λ → ℝ) (R : ℝ) (e x : Λ) :=
  R ^ 2 * (f (x+e) + f (x-e) - 2 * f x)

noncomputable def rem (f : Λ → ℝ) (R t : ℝ) (e u x : Λ) :=
  mix f e x - f x - t ^ 2 / 4 * dir f R u x

noncomputable def cost (f : Λ → ℝ) (e x : Λ) :=
  (Real.sqrt (mix f e x) - Real.sqrt (f x)) ^ 2

variable [Fintype Λ]

theorem mix_coupling {J : Λ → ℝ} (hJ : IsCouplingProfile J) (e : Λ) :
    IsCouplingProfile (mix J e) := by
  refine ⟨fun x => blend_pos (hJ.1 _) (hJ.1 _) (hJ.1 _), fun x => ?_, ?_⟩
  · unfold mix blend
    rw [show -x+e = -(x-e) by abel, show -x-e = -(x+e) by abel,
      hJ.2.1, hJ.2.1, hJ.2.1]
    ring
  · unfold mix blend
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ x, J (x+e) = ∑ x, J x from Equiv.sum_comp (Equiv.addRight e) J,
      show ∑ x, J (x-e) = ∑ x, J x from Equiv.sum_comp (Equiv.subRight e) J, hJ.2.2]
    norm_num

theorem mix_psd {J : Λ → ℝ} (hJ : IsPosSemidefKernel J) (e : Λ) :
    IsPosSemidefKernel (mix J e) := by
  intro v
  have hs (a b : Λ) :
      ∑ x, ∑ y, J (x-y) * v (x+a) * v (y+b) =
      ∑ x, ∑ y, J (x-y+(b-a)) * v x * v y := by
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x =>
      Fintype.sum_equiv (Equiv.addRight b) _ _ fun y => ?_
    simp only [Equiv.coe_addRight, show x+a-(y+b)+(b-a) = x-y by abel]
  have hx := hs 0 e
  have hy := hs e 0
  have hz := hs e e
  simp only [add_zero, zero_sub, sub_zero, sub_self, ← sub_eq_add_neg] at hx hy hz
  have h := hJ (fun x => v x + v (x+e))
  simp only [mul_add, add_mul, Finset.sum_add_distrib] at h
  rw [hx, hy, hz] at h
  rw [← mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)]
  refine h.trans (le_of_eq ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold mix blend; ring

/-- Choose a displacement whose scaled square is comparable to the time
of the heat variation. -/
theorem mesh_exists {a R : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ R ∧
      Mesh (R ^ (-(a/6))) (k / R) ∧
      R ^ (-a) ≤ 4 * R ^ (-(a/6)) * (k / R) ^ 2 := by
  have hR0 := zero_lt_one.trans_le hR
  let r := R ^ (-(5 * a / 12))
  let δ := R ^ (-(a/6))
  have hp : 0 < r := by unfold r; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hr : r ≤ δ ^ 2 := by
    unfold δ r
    rw [← Real.rpow_mul_natCast hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num; linarith)
  have hs : r ^ 2 = δ ^ 5 := by
    unfold δ r
    rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_mul_natCast hR0.le]
    norm_num; congr 1; ring
  have h1 : 1 ≤ R * r := by
    unfold r
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    exact Real.one_le_rpow hR (by linarith)
  let k := ⌊R * r⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa)
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (k : ℝ) / R ≤ r := (div_le_iff₀ hR0).mpr
    (by rw [mul_comm r]; exact Nat.floor_le (by positivity))
  have hy : r ≤ 2 * (k / R) := by
    rw [← mul_div_assoc, le_div_iff₀ hR0]
    have h' : R * r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hpos : (0 : ℝ) < k / R := by positivity
  refine ⟨k, hk, ?_, ⟨hd, hd1, hpos, hx.trans hr, ?_⟩, ?_⟩
  · rw [← div_le_one hR0]
    exact hx.trans (hr.trans (by nlinarith))
  · exact (pow_le_pow_left₀ hpos.le hx 2).trans_eq hs
  · have he : R ^ (-a) = δ * r ^ 2 := by
      unfold r δ
      rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_add hR0]
      norm_num; congr 1; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy 2) hd.le).trans_eq (by
      change δ * (2 * (k / R)) ^ 2 = 4 * δ * (k / R) ^ 2
      ring)

end KacSpinGlass.Spatial
