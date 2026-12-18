-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavitySync

/-!
# Vanishing maximal coupling from the oscillation estimate

Compare any entry with its average over one coordinate cycle. The
telescoping error is bounded by the total unit-scale oscillation.
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open Filter Topology

private theorem cycle {d L : ℕ} [NeZero L] (j : Fin d) (x : Torus d L) :
    Set.InjOn (fun n : ℕ => x + n • (torusStep j : Torus d L)) (Finset.range L) := by
  intro m hm n hn he
  have h := congrArg (fun z : Torus d L => (z j).val) (add_left_cancel he)
  simpa [torusStep, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)] using h

private theorem max_entry {d L : ℕ} [NeZero L] (hd : 1 ≤ d) {J : Torus d L → ℝ}
    (hj : IsCouplingProfile J) (x : Torus d L) :
    J x ≤ 1 / (L : ℝ) + omegaTorus J 1 := by
  let j : Fin d := ⟨0, hd⟩
  let p := fun n : ℕ => x + n • (torusStep j : Torus d L)
  have hsum (n : ℕ) (hn : n ≤ L) (f : Torus d L → ℝ) (hf : ∀ y, 0 ≤ f y) :
      ∑ i ∈ Finset.range n, f (p i) ≤ ∑ y, f y := by
    have hi : Set.InjOn p (Finset.range n) :=
      (cycle j x).mono (Finset.range_mono hn)
    rw [← Finset.sum_image hi]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => hf _
  have hstep (i : ℕ) : |J (p (i+1)) - J (p i)| ≤ oscTorus J 1 (p i) := by
    have he : p (i+1) = p i + reduceMod d L (step j 1) := by
      have he' : reduceMod d L (step j 1) = torusStep j := by
        funext a; simp [reduceMod, step, torusStep]
      simp only [p, he', add_nsmul, one_nsmul, add_assoc]
    rw [he]
    exact Finset.le_sup' (fun z => |J (p i + reduceMod d L z) - J (p i)|) (step_mem j 1)
  have ho (y : Torus d L) : 0 ≤ oscTorus J 1 y :=
    (abs_nonneg _).trans (Finset.le_sup' (fun z => |J (y + reduceMod d L z) - J y|)
      (step_mem j 1))
  have hu (n : ℕ) (hn : n ∈ Finset.range L) : J x - omegaTorus J 1 ≤ J (p n) := by
    have h := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hstep i).trans
      (hsum n (Finset.mem_range.mp hn).le _ ho))
    rw [Finset.sum_range_sub (fun i => J (p i)), show p 0 = x by simp [p]] at h
    unfold omegaTorus
    linarith only [abs_le.mp h]
  have h := (Finset.sum_le_sum hu).trans ((hsum L le_rfl J hj.1).trans_eq hj.2.2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] at h
  rw [← sub_le_iff_le_add]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : (0 : ℝ) < L)).mpr h

theorem range_decay {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hl : ∀ᶠ n in atTop, R n ≤ L n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, kacProfile K (R n) (L n) x ≤ ε := by
  obtain ⟨P, hp⟩ := hK.exists_lipschitz
  let B := 2 * (2 * rK + 3) ^ d * P
  have h := (hR.inv_tendsto_atTop).const_mul (1+B)
  rw [mul_zero] at h
  intro ε hε
  filter_upwards [hR.eventually (eventually_ge_atTop 1), hl, h.eventually (gt_mem_nhds hε)]
    with n hn hL ht x
  have h₀ := zero_lt_one.trans_le hn
  have hz := TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK h₀
  have hj := sec_1_1_kacProfile_coupling_proof hK h₀ ((pow_pos h₀ _).trans_le hz) (L n)
  have hZ := (half_le_self (pow_pos h₀ d).le).trans hz
  obtain ⟨h₁, h₂⟩ := lemma_2_5_proof hK P hp hn hZ 1 (by simpa) (L n)
  refine (max_entry hd hj x).trans ((add_le_add
    (one_div_le_one_div_of_le h₀ hL) (h₁.trans h₂)).trans ?_)
  refine le_trans (le_of_eq ?_) ht.le
  simp only [B, Nat.cast_one, Pi.inv_apply]
  ring

end KacSpinGlass.Spatial
