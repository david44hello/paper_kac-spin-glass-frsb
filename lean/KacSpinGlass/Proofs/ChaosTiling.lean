-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.ChaosAverages

/-!
# Cubic windows and the tiling bound

For `s ≤ L` the cube `x₀ + {0, …, s-1}^d` of the torus `(ℤ/Lℤ)^d` is an injective image of
`{0, …, s-1}^d`, so it has `s^d` sites. Cubes are translates of the cube at the origin.

The tiling bound: for `1 ≤ t ≤ s ≤ L` and `|q| ≤ 1`, with `p = ⌊s/t⌋` and the `p^d` disjoint tiles
`t j + {0, …, t-1}^d`, `j ∈ {0, …, p-1}^d`, inside the cube of side `s`,
`(avg_{cube s} q)² ≤ 2 p^{-d} ∑_j (avg_{tile j} q)² + 8 (d t / s)²`.
The leftover strip of the big cube has relative volume at most `d t / s`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

variable {d L : ℕ}

theorem chaos_natCast_inj {a b : ℕ} (ha : a < L) (hb : b < L) (h : (a : ZMod L) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem chaos_cube_injective (x₀ : Torus d L) {s : ℕ} (hs : s ≤ L) :
    Function.Injective fun y : Fin d → Fin s => x₀ + fun i => ((y i : ℕ) : ZMod L) := by
  intro y y' h
  have h' := add_left_cancel h
  funext i
  exact Fin.ext (chaos_natCast_inj ((y i).2.trans_le hs) ((y' i).2.trans_le hs) (congrFun h' i))

theorem chaos_card_cube (x₀ : Torus d L) {s : ℕ} (hs : s ≤ L) : (cube x₀ s).card = s ^ d := by
  unfold cube
  rw [Finset.card_image_of_injective _ (chaos_cube_injective x₀ hs)]
  simp

theorem chaos_sum_cube (x₀ : Torus d L) {s : ℕ} (hs : s ≤ L) (F : Torus d L → ℝ) :
    ∑ x ∈ cube x₀ s, F x = ∑ y : Fin d → Fin s, F (x₀ + fun i => ((y i : ℕ) : ZMod L)) := by
  unfold cube
  rw [Finset.sum_image fun y _ y' _ h => chaos_cube_injective x₀ hs h]

theorem chaos_avg_cube (x₀ : Torus d L) {s : ℕ} (hs : s ≤ L) (q : Torus d L → ℝ) :
    chaos_avg (cube x₀ s) q =
      ((s : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Fin s, q (x₀ + fun i => ((y i : ℕ) : ZMod L)) := by
  unfold chaos_avg
  rw [chaos_card_cube x₀ hs, chaos_sum_cube x₀ hs]
  push_cast
  rfl

theorem chaos_cube_translate (v : Torus d L) (s : ℕ) : cube v s = (cube 0 s).image (· + v) := by
  unfold cube
  rw [Finset.image_image]
  congr 1
  funext y
  simp [add_comm]

theorem chaos_overlap_translate (v : Torus d L) (s : ℕ) (σ τ : Torus d L → Bool) :
    overlap (cube v s) σ τ = overlap (cube 0 s) (fun x => σ (x + v)) (fun x => τ (x + v)) := by
  unfold overlap
  rw [chaos_cube_translate v s, Finset.card_image_of_injective _ (add_left_injective v),
    Finset.sum_image fun x _ y _ h => add_left_injective v h]

theorem chaos_cube_subset {t W : ℕ} (h : t ≤ W) : cube (0 : Torus d L) t ⊆ cube 0 W := by
  intro x hx
  simp only [cube, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact ⟨fun i => Fin.castLE h (y i), rfl⟩

/-- Comparison of two ratios: `|A/N - B/N'| ≤ 2 (N - N')/N`. -/
theorem chaos_ratio_close {A B N N' : ℝ} (hN' : 0 < N') (hNN : N' ≤ N) (hAB : |A - B| ≤ N - N')
    (hB : |B| ≤ N') : |A / N - B / N'| ≤ 2 * ((N - N') / N) := by
  have hN : 0 < N := hN'.trans_le hNN
  have heq : A / N - B / N' = (A - B) / N + B * (N' - N) / (N * N') := by
    field_simp
    ring
  have h1 : |(A - B) / N| ≤ (N - N') / N := by
    rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right hAB hN.le
  have h2 : |B * (N' - N) / (N * N')| ≤ (N - N') / N := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hN hN'), abs_of_nonpos (by linarith : N' - N ≤ 0),
      div_le_div_iff₀ (mul_pos hN hN') hN]
    have := mul_le_mul_of_nonneg_right hB (mul_nonneg (sub_nonneg.2 hNN) hN.le)
    nlinarith
  rw [heq]
  calc _ ≤ |(A - B) / N| + |B * (N' - N) / (N * N')| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Bernoulli's inequality in the form `(s^d - m^d)/s^d ≤ d (s - m)/s` for `0 ≤ m`, `0 < s`. -/
theorem chaos_one_sub_pow_le {m s : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (d : ℕ) :
    (s ^ d - m ^ d) / s ^ d ≤ d * ((s - m) / s) := by
  have hms : 0 ≤ m / s := div_nonneg hm hs.le
  have hb := one_add_mul_le_pow (a := m / s - 1) (by linarith) d
  rw [show 1 + (m / s - 1) = m / s by ring, div_pow] at hb
  rw [sub_div, div_self (pow_pos hs d).ne']
  have h : (s - m) / s = -(m / s - 1) := by
    field_simp
    ring
  rw [h, mul_neg]
  linarith

/-- Sums over a sub-box: `|∑_{[0,s)^d} Q - ∑_{[0,m)^d} Q| ≤ s^d - m^d` for `|Q| ≤ 1`, `m ≤ s`. -/
theorem chaos_box_sum_close {m s : ℕ} (hms : m ≤ s) (Q : (Fin d → ℕ) → ℝ) (hQ : ∀ y, |Q y| ≤ 1) :
    |∑ y : Fin d → Fin s, Q (fun i => y i) - ∑ y : Fin d → Fin m, Q (fun i => y i)| ≤
      (s : ℝ) ^ d - (m : ℝ) ^ d := by
  classical
  let emb : (Fin d → Fin m) → (Fin d → Fin s) := fun y i => Fin.castLE hms (y i)
  have hinj : Function.Injective emb := by
    intro y y' h
    funext i
    exact Fin.ext (by simpa [emb] using congrArg Fin.val (congrFun h i))
  have hB : ∑ y : Fin d → Fin m, Q (fun i => y i) =
      ∑ y ∈ Finset.univ.image emb, Q (fun i => y i) := by
    rw [Finset.sum_image fun y _ y' _ h => hinj h]
    rfl
  rw [hB, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image emb)), add_sub_cancel_right]
  have hcard : ((Finset.univ \ Finset.univ.image emb).card : ℝ) = (s : ℝ) ^ d - (m : ℝ) ^ d := by
    rw [Finset.card_univ_sdiff, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Nat.cast_sub (Nat.pow_le_pow_left hms d)]
    push_cast
    ring
  rw [← hcard]
  calc _ ≤ ∑ y ∈ Finset.univ \ Finset.univ.image emb, |Q (fun i => y i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ Finset.univ \ Finset.univ.image emb, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => hQ _
    _ = _ := by simp

theorem chaos_box_sum_abs_le {m : ℕ} (Q : (Fin d → ℕ) → ℝ) (hQ : ∀ y, |Q y| ≤ 1) :
    |∑ y : Fin d → Fin m, Q (fun i => y i)| ≤ (m : ℝ) ^ d := by
  calc _ ≤ ∑ y : Fin d → Fin m, |Q (fun i => y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin d → Fin m, (1 : ℝ) := Finset.sum_le_sum fun y _ => hQ _
    _ = _ := by simp

/-- Reindexing the tiles: `∑_j ∑_u Q(t j + u) = ∑_{y ∈ [0, p t)^d} Q(y)`. -/
theorem chaos_block_sum (p t : ℕ) (Q : (Fin d → ℕ) → ℝ) :
    ∑ j : Fin d → Fin p, ∑ u : Fin d → Fin t, Q (fun i => t * j i + u i) =
      ∑ y : Fin d → Fin (p * t), Q (fun i => y i) := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin d → Fin p) × (Fin d → Fin t) ≃ (Fin d → Fin (p * t)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  congr 1
  funext i
  simp [e, Equiv.arrowProdEquivProdArrow, add_comm]

/-- **The tiling bound.** For `1 ≤ t ≤ s ≤ L`, `|q| ≤ 1` and `p = ⌊s/t⌋`, the square of the average
of `q` over the cube of side `s` at the origin is at most twice the average over the `p^d` tiles
`t j + {0, …, t-1}^d` of the squared tile averages, plus `8 (d t / s)²`. -/
theorem chaos_tile_sq_le {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) (hsL : s ≤ L) (q : Torus d L → ℝ)
    (hq : ∀ x, |q x| ≤ 1) :
    chaos_avg (cube 0 s) q ^ 2 ≤
      2 * ((((s / t : ℕ) : ℝ) ^ d)⁻¹ * ∑ j : Fin d → Fin (s / t),
        chaos_avg (cube (fun i => ((t * (j i : ℕ) : ℕ) : ZMod L)) t) q ^ 2) +
      8 * ((d : ℝ) * t / s) ^ 2 := by
  generalize hp : s / t = p
  have hp1 : 1 ≤ p := hp ▸ Nat.div_pos hts (by omega)
  have hpt : p * t ≤ s := hp ▸ Nat.div_mul_le_self s t
  have hrem : s ≤ p * t + t := by
    have h1 := Nat.div_add_mod s t
    have h2 := Nat.mod_lt s (show 0 < t by omega)
    rw [hp] at h1
    nlinarith
  have htL : t ≤ L := hts.trans hsL
  set Q : (Fin d → ℕ) → ℝ := fun y => q fun i => ((y i : ℕ) : ZMod L) with hQ
  have hQ1 : ∀ y, |Q y| ≤ 1 := fun y => hq _
  set A := ∑ y : Fin d → Fin s, Q (fun i => y i) with hAdef
  set B := ∑ y : Fin d → Fin (p * t), Q (fun i => y i) with hBdef
  set a : (Fin d → Fin p) → ℝ := fun j =>
    chaos_avg (cube (fun i => ((t * (j i : ℕ) : ℕ) : ZMod L)) t) q with hadef
  have hX : chaos_avg (cube 0 s) q = A / (s : ℝ) ^ d := by
    rw [chaos_avg_cube 0 hsL, div_eq_inv_mul]
    simp [hAdef, hQ]
  have ha : ∀ j, a j = ((t : ℝ) ^ d)⁻¹ * ∑ u : Fin d → Fin t, Q (fun i => t * j i + u i) := by
    intro j
    simp only [hadef]
    rw [chaos_avg_cube _ htL]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hQ]
    congr 1
    funext i
    push_cast
    rfl
  have hY : (((p : ℕ) : ℝ) ^ d)⁻¹ * ∑ j, a j = B / ((p * t : ℕ) : ℝ) ^ d := by
    simp only [ha, ← Finset.mul_sum, chaos_block_sum, ← hBdef]
    push_cast
    rw [mul_pow, div_eq_inv_mul, mul_inv]
    ring
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (ht.trans hts)
  have hN' : (0 : ℝ) < ((p * t : ℕ) : ℝ) ^ d := pow_pos (by exact_mod_cast Nat.mul_pos hp1 ht) d
  have hNN : ((p * t : ℕ) : ℝ) ^ d ≤ (s : ℝ) ^ d :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpt) d
  have hclose := chaos_ratio_close hN' hNN (chaos_box_sum_close hpt Q hQ1)
      (chaos_box_sum_abs_le Q hQ1)
  have hbern := chaos_one_sub_pow_le hs0 (Nat.cast_nonneg (p * t)) d
  have hstrip : (s : ℝ) - ((p * t : ℕ) : ℝ) ≤ t := by
    have : (s : ℝ) ≤ ((p * t : ℕ) : ℝ) + t := by exact_mod_cast hrem
    linarith
  have hfrac : ((s : ℝ) - ((p * t : ℕ) : ℝ)) / s ≤ t / s :=
    div_le_div_of_nonneg_right hstrip hs0.le
  have hdiff : |A / (s : ℝ) ^ d - B / ((p * t : ℕ) : ℝ) ^ d| ≤ 2 * ((d : ℝ) * t / s) := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc _ ≤ 2 * (((s : ℝ) ^ d - ((p * t : ℕ) : ℝ) ^ d) / (s : ℝ) ^ d) := hclose
      _ ≤ 2 * ((d : ℝ) * (((s : ℝ) - ((p * t : ℕ) : ℝ)) / s)) := by linarith
      _ ≤ 2 * ((d : ℝ) * (t / s)) := by gcongr
      _ = 2 * ((d : ℝ) * t / s) := by ring
  have hjensen : ((((p : ℕ) : ℝ) ^ d)⁻¹ * ∑ j, a j) ^ 2 ≤
      (((p : ℕ) : ℝ) ^ d)⁻¹ * ∑ j, a j ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → Fin p))) (f := a)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcs
    have hpd : (0 : ℝ) < ((p : ℕ) : ℝ) ^ d := pow_pos (by exact_mod_cast hp1) d
    rw [mul_pow, inv_pow]
    calc ((((p : ℕ) : ℝ) ^ d) ^ 2)⁻¹ * (∑ j, a j) ^ 2
        ≤ ((((p : ℕ) : ℝ) ^ d) ^ 2)⁻¹ * (((p ^ d : ℕ) : ℝ) * ∑ j, a j ^ 2) := by gcongr
      _ = (((p : ℕ) : ℝ) ^ d)⁻¹ * ∑ j, a j ^ 2 := by
        push_cast
        field_simp
  rw [hX]
  set X := A / (s : ℝ) ^ d
  set Y := B / ((p * t : ℕ) : ℝ) ^ d
  have hsq : X ^ 2 ≤ 2 * Y ^ 2 + 2 * (X - Y) ^ 2 := by nlinarith [sq_nonneg (X - 2 * Y)]
  have hXY : (X - Y) ^ 2 ≤ (2 * ((d : ℝ) * t / s)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [hY] at hjensen
  have h4 : (2 * ((d : ℝ) * t / s)) ^ 2 = 4 * ((d : ℝ) * t / s) ^ 2 := by ring
  show X ^ 2 ≤ 2 * ((((p : ℕ) : ℝ) ^ d)⁻¹ * ∑ j, a j ^ 2) + 8 * ((d : ℝ) * t / s) ^ 2
  linarith

end KacSpinGlass
