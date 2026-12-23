-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Oscillation of the periodized Kac profile

For a profile `K` supported in the sup-norm ball of radius `rK` and Lipschitz for the sup norm,
the total oscillation `ω_ρ(J_{R,L}) = ∑_x Osc_ρ J_{R,L}(x)` of the periodized lattice profile
on the torus is at most the total oscillation `ω_ρ(J_R) = ∑_y Osc_ρ J_R(y)` of the lattice
profile on `ℤ^d`, and the latter is at most `2 (2 rK + 3)^d Lip ρ / R`.

The proof works with the finite box `{|y|_∞ ≤ ⌊(rK + 1) R⌋}`: every function that appears
(the lattice profile, its shifts by `|z|_∞ ≤ ρ`, and its oscillation) vanishes outside it, so
all the sums over `ℤ^d` are finite sums over this box.
-/

@[expose] public section

namespace KacSpinGlass

open scoped ContDiff

section Oscillation

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK R : ℝ}

/-! ### The integer box -/

/-- Membership in the integer box, coordinatewise in absolute value. -/
theorem Oscillation_mem_latticeBox_iff {ρ : ℕ} {y : Fin d → ℤ} :
    y ∈ latticeBox d ρ ↔ ∀ i, |y i| ≤ (ρ : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset, abs_le]

/-- The integer box of radius `ρ` has `(2ρ + 1)^d` points. -/
theorem Oscillation_card_latticeBox (ρ : ℕ) : (latticeBox d ρ).card = (2 * ρ + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset, Int.card_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-! ### Periodization and reduction modulo `L` -/

/-- The periodization as a sum over all of `ℤ^d` with an indicator of the fibre. -/
theorem Oscillation_periodize_eq {L : ℕ} (f : (Fin d → ℤ) → ℝ) (x : Torus d L) :
    periodize L f x = ∑' y, if reduceMod d L y = x then f y else 0 := by
  have h := tsum_subtype {y : Fin d → ℤ | reduceMod d L y = x} f
  refine h.trans (tsum_congr fun y => ?_)
  simp [Set.indicator_apply]

/-- Reduction modulo `L` is additive. -/
theorem Oscillation_reduceMod_add {L : ℕ} (y z : Fin d → ℤ) :
    reduceMod d L (y + z) = reduceMod d L y + reduceMod d L z := by
  funext i
  simp [reduceMod]

/-! ### Positivity of the mass and of the support radius -/

theorem Oscillation_mass_pos (hR : 1 ≤ R) (hZ : R ^ d / 2 ≤ latticeMass K R) :
    0 < latticeMass K R := by
  have : 0 < R ^ d := pow_pos (by linarith) d
  linarith

/-- A positive lattice mass forces `K ≠ 0`, hence a nonnegative support radius. -/
theorem Oscillation_rK_nonneg (hK : Admissible d K rK) (hZpos : 0 < latticeMass K R) :
    0 ≤ rK := by
  by_contra hneg
  push Not at hneg
  have hzero : ∀ x, K x = 0 := fun x => by
    by_contra hx
    have := hK.support x hx
    linarith [norm_nonneg x]
  have : latticeMass K R = 0 := by simp [latticeMass, hzero]
  linarith

/-! ### Support of the lattice profile -/

/-- Where the lattice profile is nonzero, every coordinate is at most `rK R` in size. -/
theorem Oscillation_coord_le (hK : Admissible d K rK) (hR0 : 0 < R) {y : Fin d → ℤ}
    (hy : latticeProfile K R y ≠ 0) (i : Fin d) : |(y i : ℝ)| ≤ rK * R := by
  have hKy : K (fun i => (y i : ℝ) / R) ≠ 0 := by
    intro h
    apply hy
    simp [latticeProfile, h]
  have h1 := (norm_le_pi_norm (fun i => (y i : ℝ) / R) i).trans (hK.support _ hKy)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at h1
  exact h1

/-- Outside the box of radius `⌊(rK + 1) R⌋`, every shift of the lattice profile by a vector
of sup norm at most `ρ ≤ R` vanishes. -/
theorem Oscillation_vanish (hK : Admissible d K rK) (hR0 : 0 < R) {ρ : ℕ}
    (hρR : (ρ : ℝ) ≤ R) {y : Fin d → ℤ} (hy : y ∉ latticeBox d ⌊(rK + 1) * R⌋₊)
    {z : Fin d → ℤ} (hz : z ∈ latticeBox d ρ) : latticeProfile K R (y + z) = 0 := by
  by_contra hne
  rw [Oscillation_mem_latticeBox_iff] at hy hz
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have h1 := Oscillation_coord_le hK hR0 hne i
  rw [Pi.add_apply, Int.cast_add] at h1
  have hzi : |(z i : ℝ)| ≤ ρ := by exact_mod_cast hz i
  have hyi : ((⌊(rK + 1) * R⌋₊ : ℕ) : ℝ) + 1 ≤ |(y i : ℝ)| := by
    have : ((⌊(rK + 1) * R⌋₊ : ℕ) : ℤ) + 1 ≤ |y i| := Int.add_one_le_iff.mpr hi
    exact_mod_cast this
  have hfl := Nat.lt_floor_add_one ((rK + 1) * R)
  have h1' := abs_le.mp h1
  have hzi' := abs_le.mp hzi
  have hle : |(y i : ℝ)| ≤ rK * R + ρ := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Outside the box of radius `⌊(rK + 1) R⌋` the lattice profile vanishes. -/
theorem Oscillation_vanish0 (hK : Admissible d K rK) (hR0 : 0 < R) {y : Fin d → ℤ}
    (hy : y ∉ latticeBox d ⌊(rK + 1) * R⌋₊) : latticeProfile K R y = 0 := by
  simpa using Oscillation_vanish hK hR0 (ρ := 0) (by simpa using hR0.le) hy
    (zero_mem_latticeBox d 0)

/-! ### The oscillation on `ℤ^d` -/

theorem Oscillation_le_oscZ (f : (Fin d → ℤ) → ℝ) {ρ : ℕ} (y : Fin d → ℤ) {z : Fin d → ℤ}
    (hz : z ∈ latticeBox d ρ) : |f (y + z) - f y| ≤ oscZ f ρ y :=
  Finset.le_sup' (fun z => |f (y + z) - f y|) hz

theorem Oscillation_oscZ_nonneg (f : (Fin d → ℤ) → ℝ) (ρ : ℕ) (y : Fin d → ℤ) :
    0 ≤ oscZ f ρ y :=
  (abs_nonneg _).trans (Oscillation_le_oscZ f y (zero_mem_latticeBox d ρ))

/-- The oscillation of the lattice profile vanishes outside the box of radius
`⌊(rK + 1) R⌋`. -/
theorem Oscillation_osc_vanish (hK : Admissible d K rK) (hR0 : 0 < R) {ρ : ℕ}
    (hρR : (ρ : ℝ) ≤ R) {y : Fin d → ℤ} (hy : y ∉ latticeBox d ⌊(rK + 1) * R⌋₊) :
    oscZ (latticeProfile K R) ρ y = 0 := by
  apply le_antisymm _ (Oscillation_oscZ_nonneg _ ρ y)
  apply Finset.sup'_le
  intro z hz
  rw [Oscillation_vanish hK hR0 hρR hy hz, Oscillation_vanish0 hK hR0 hy]
  simp

/-- The Lipschitz bound on one oscillation: `Osc_ρ J_R(y) ≤ Lip ρ / (R Z_R)`. -/
theorem Oscillation_osc_le {Lip : NNReal} (hLip : LipschitzWith Lip K) (hR0 : 0 < R)
    (hZpos : 0 < latticeMass K R) (ρ : ℕ) (y : Fin d → ℤ) :
    oscZ (latticeProfile K R) ρ y ≤ Lip * ρ / R / latticeMass K R := by
  apply Finset.sup'_le
  intro z hz
  rw [Oscillation_mem_latticeBox_iff] at hz
  have hdist : dist (fun i => ((y + z) i : ℝ) / R) (fun i => (y i : ℝ) / R) ≤ ρ / R := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hzi : |(z i : ℝ)| ≤ ρ := by exact_mod_cast hz i
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add]
    rw [add_div, add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_right hzi hR0.le
  have hKd := hLip.dist_le_mul (fun i => ((y + z) i : ℝ) / R) (fun i => (y i : ℝ) / R)
  rw [Real.dist_eq] at hKd
  simp only [latticeProfile]
  rw [← sub_div, abs_div, abs_of_pos hZpos]
  apply div_le_div_of_nonneg_right _ hZpos.le
  calc _ ≤ _ := hKd
    _ ≤ (Lip : ℝ) * (ρ / R) := by gcongr
    _ = _ := by ring

/-! ### The periodized profile as a finite sum -/

theorem Oscillation_kac_eq_sum (hK : Admissible d K rK) (hR0 : 0 < R) {L : ℕ}
    (w : Torus d L) :
    kacProfile K R L w = ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊,
      if reduceMod d L y = w then latticeProfile K R y else 0 := by
  rw [kacProfile, Oscillation_periodize_eq]
  exact tsum_eq_sum fun y hy => by simp [Oscillation_vanish0 hK hR0 hy]

/-- Shifting the torus point by the reduction of `z` shifts the summed lattice points by
`z`: the fibre of `x + z̄` is the fibre of `x` translated by `z`. -/
theorem Oscillation_kac_shift (hK : Admissible d K rK) (hR0 : 0 < R) {ρ : ℕ}
    (hρR : (ρ : ℝ) ≤ R) {L : ℕ} (x : Torus d L) {z : Fin d → ℤ}
    (hz : z ∈ latticeBox d ρ) :
    kacProfile K R L (x + reduceMod d L z) = ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊,
      if reduceMod d L y = x then latticeProfile K R (y + z) else 0 := by
  rw [kacProfile, Oscillation_periodize_eq, ← (Equiv.addRight z).tsum_eq,
    tsum_eq_sum (s := latticeBox d ⌊(rK + 1) * R⌋₊)]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, Oscillation_reduceMod_add, add_left_inj]
  · intro y hy
    simp [Equiv.coe_addRight, Oscillation_vanish hK hR0 hρR hy hz]

/-! ### The two inequalities -/

/-- `Osc_ρ J_{R,L}(x) ≤ ∑_{y ↦ x} Osc_ρ J_R(y)`. -/
theorem Oscillation_oscTorus_le (hK : Admissible d K rK) (hR0 : 0 < R) {ρ : ℕ}
    (hρR : (ρ : ℝ) ≤ R) {L : ℕ} (x : Torus d L) :
    oscTorus (kacProfile K R L) ρ x ≤ ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊,
      if reduceMod d L y = x then oscZ (latticeProfile K R) ρ y else 0 := by
  apply Finset.sup'_le
  intro z hz
  rw [Oscillation_kac_shift hK hR0 hρR x hz, Oscillation_kac_eq_sum hK hR0 x,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  split_ifs
  · exact Oscillation_le_oscZ _ y hz
  · simp

theorem Oscillation_omegaTorus_le (hK : Admissible d K rK) (hR0 : 0 < R) {ρ : ℕ}
    (hρR : (ρ : ℝ) ≤ R) {L : ℕ} [NeZero L] :
    omegaTorus (kacProfile K R L) ρ ≤
      ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊, oscZ (latticeProfile K R) ρ y := by
  unfold omegaTorus
  refine (Finset.sum_le_sum fun x _ => Oscillation_oscTorus_le hK hR0 hρR x).trans
    (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem Oscillation_sum_osc_le (hK : Admissible d K rK) {Lip : NNReal}
    (hLip : LipschitzWith Lip K) (hR : 1 ≤ R) (hZ : R ^ d / 2 ≤ latticeMass K R)
    (ρ : ℕ) :
    ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊, oscZ (latticeProfile K R) ρ y ≤
      2 * (2 * rK + 3) ^ d * Lip * ρ / R := by
  have hR0 : 0 < R := by linarith
  have hZpos := Oscillation_mass_pos hR hZ
  have hrK := Oscillation_rK_nonneg hK hZpos
  have hc : 0 ≤ (Lip : ℝ) * ρ / R / latticeMass K R :=
    div_nonneg (div_nonneg (mul_nonneg Lip.coe_nonneg (Nat.cast_nonneg ρ)) hR0.le) hZpos.le
  have hN : ((⌊(rK + 1) * R⌋₊ : ℕ) : ℝ) ≤ (rK + 1) * R :=
    Nat.floor_le (mul_nonneg (by linarith) hR0.le)
  have hcard : ((latticeBox d ⌊(rK + 1) * R⌋₊).card : ℝ) ≤ ((2 * rK + 3) * R) ^ d := by
    rw [Oscillation_card_latticeBox]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hRZ : R ^ d / latticeMass K R ≤ 2 := by
    rw [div_le_iff₀ hZpos]
    linarith
  have hfac : 0 ≤ (2 * rK + 3) ^ d * (Lip : ℝ) * ρ / R :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) d) Lip.coe_nonneg)
      (Nat.cast_nonneg ρ)) hR0.le
  calc ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊, oscZ (latticeProfile K R) ρ y
      ≤ ((latticeBox d ⌊(rK + 1) * R⌋₊).card : ℝ) *
          ((Lip : ℝ) * ρ / R / latticeMass K R) := by
        have := Finset.sum_le_card_nsmul (latticeBox d ⌊(rK + 1) * R⌋₊) _ _
          (fun y _ => Oscillation_osc_le hLip hR0 hZpos ρ y)
        simpa [nsmul_eq_mul] using this
    _ ≤ ((2 * rK + 3) * R) ^ d * ((Lip : ℝ) * ρ / R / latticeMass K R) :=
        mul_le_mul_of_nonneg_right hcard hc
    _ = ((2 * rK + 3) ^ d * Lip * ρ / R) * (R ^ d / latticeMass K R) := by
        rw [mul_pow]
        ring
    _ ≤ ((2 * rK + 3) ^ d * Lip * ρ / R) * 2 := mul_le_mul_of_nonneg_left hRZ hfac
    _ = 2 * (2 * rK + 3) ^ d * Lip * ρ / R := by ring

end Oscillation

/-- Oscillation of the Kac profile: for `K` supported in `{|x|_∞ ≤ rK}` with Lipschitz
constant `Lip` for `|·|_∞`, `R ≥ 1` with `Z_R ≥ R^d/2`, `1 ≤ ρ ≤ R` and `L ≥ 1`,
`ω_ρ(J_{R,L}) ≤ ω_ρ(J_R) ≤ 2(2rK+3)^d Lip ρ / R`. -/
theorem lemma_2_5_proof {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
    (Lip : NNReal) (hLip : LipschitzWith Lip K) {R : ℝ} (hR : 1 ≤ R)
    (hZ : R ^ d / 2 ≤ latticeMass K R) (ρ : ℕ) (hρR : (ρ : ℝ) ≤ R) (L : ℕ)
    [NeZero L] :
    omegaTorus (kacProfile K R L) ρ ≤ omegaZ (latticeProfile K R) ρ ∧
      omegaZ (latticeProfile K R) ρ ≤ 2 * (2 * rK + 3) ^ d * Lip * ρ / R := by
  have hR0 : 0 < R := by linarith
  have hosc : omegaZ (latticeProfile K R) ρ =
      ∑ y ∈ latticeBox d ⌊(rK + 1) * R⌋₊, oscZ (latticeProfile K R) ρ y :=
    tsum_eq_sum fun y hy => Oscillation_osc_vanish hK hR0 hρR hy
  rw [hosc]
  exact ⟨Oscillation_omegaTorus_le hK hR0 hρR, Oscillation_sum_osc_le hK hLip hR hZ ρ⟩

end KacSpinGlass
