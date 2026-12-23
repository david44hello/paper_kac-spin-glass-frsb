-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferFinite
public import KacSpinGlass.Proofs.SwapLimit

/-!
# The fraction covered by the regular blocks tends to one
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Filter Topology Spatial

variable {L W : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {c : ℝ}

omit [∀ n, NeZero (L n)] in
theorem width_limit (hR : Tendsto R atTop atTop)
    (hWR : Tendsto (fun n => (W n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => (W n : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0), hR.eventually (eventually_ge_atTop x),
    hWR.eventually (eventually_ge_atTop 1)] with n h0 hx h1
  exact hx.trans ((one_le_div h0).mp h1)

omit [∀ n, NeZero (L n)] in
theorem width_ratio (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1+c)) atTop atTop)
    {B : ℝ} (hb : ∀ᶠ n in atTop, (W n : ℝ) ≤ B * R n ^ (1+c)) :
    Tendsto (fun n => (W n : ℝ) / L n) atTop (𝓝 0) := by
  have h := hLR.inv_tendsto_atTop.const_mul B
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hb] with n hn
  simp only [Pi.inv_apply, inv_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)

theorem cover (hW : Tendsto (fun n => (W n : ℝ)) atTop atTop)
    (hr : Tendsto (fun n => (W n : ℝ) / L n) atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun n => 1 - (((L n / W n : ℕ) : ℝ) * W n / L n) ^ d) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ((L n / W n : ℕ) : ℝ) * W n / L n) atTop (𝓝 1) := by
    have h' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hr
    rw [sub_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
    · filter_upwards [hW.eventually (eventually_gt_atTop 0)] with n hn
      have hp : (0 : ℝ) < L n := Nat.cast_pos.mpr (NeZero.pos _)
      have hle : (L n : ℝ) ≤ ((L n / W n : ℕ) : ℝ) * W n + W n := by
        exact_mod_cast (show L n ≤ L n / W n * W n + W n by
          have h₁ := Nat.mod_lt (L n) (Nat.cast_pos.mp hn)
          have h₂ := Nat.mod_add_div (L n) (W n)
          rw [Nat.mul_comm] at h₂
          omega)
      rw [sub_le_iff_le_add, ← add_div, one_le_div hp]
      exact hle
    · exact Eventually.of_forall fun n => (div_le_one
        (Nat.cast_pos.mpr (NeZero.pos (L n)) : (0 : ℝ) < L n)).mpr
        (by exact_mod_cast Nat.div_mul_le_self (L n) (W n))
  simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.pow d)

theorem cover_errors {d : ℕ} (hd : 1 ≤ d) (hW : Tendsto (fun n => (W n : ℝ)) atTop atTop)
    (hr : Tendsto (fun n => (W n : ℝ) / L n) atTop (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, ∀ r : ℕ, ∀ _e : Layout (Torus d (L n)) (Fin d → Fin (L n / W n))
        (Fin r) (W n ^ d),
      (Fintype.card (Fin r) : ℝ) ≤ Fintype.card (Torus d (L n)) * u ∧
      (Fintype.card (Fin d → Fin (L n / W n)) : ℝ) ≤ Fintype.card (Torus d (L n)) * u := by
  filter_upwards [(cover hW hr d).eventually (gt_mem_nhds hu),
    hW.eventually (eventually_ge_atTop (1/u))] with n hcov hlarge r e
  have hsize := size e
  have hL : (0 : ℝ) < L n := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : 0 < (L n : ℝ) ^ d := pow_pos hL d
  have hV : (1 : ℝ) ≤ (W n : ℝ)^d * u := by
    apply (div_le_iff₀ hu).mp
    exact hlarge.trans (by exact_mod_cast (Nat.le_self_pow (by omega : d ≠ 0) (W n)))
  simp only [Torus, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at hsize ⊢
  constructor
  · rw [div_pow, mul_pow] at hcov
    rw [show (r : ℝ) = (L n : ℝ) ^ d - ((L n / W n : ℕ) : ℝ) ^ d * (W n : ℝ) ^ d by
      linarith only [hsize]]
    have h := (sub_lt_comm.mp hcov)
    rw [lt_div_iff₀ hN] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left hV
      (show 0 ≤ ((L n / W n : ℕ) : ℝ) ^ d by positivity)
    linarith only [h, congrArg (fun t => t*u) hsize, mul_nonneg (Nat.cast_nonneg r) hu.le]

end KacSpinGlass.Transfer
