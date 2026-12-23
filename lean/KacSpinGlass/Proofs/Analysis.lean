-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Elementary analysis for the Kac profile

* Glaeser's inequality: a nonnegative `C²` function with `|f''| ≤ M` has `f'(x)² ≤ 2 M f(x)`.
* Periodization contracts the squared Hellinger-type distance `∑ (√f - √h)²`.
* The periodized lattice profile of an admissible kernel is a coupling profile on the torus.
-/

@[expose] public section

open scoped ContDiff

namespace KacSpinGlass

/-! ## Glaeser's inequality -/

/-- A function whose derivative is bounded by `M` in absolute value changes by at most
`M (b - a)` on `[a, b]`, in both directions. -/
theorem Analysis_lip_bounds (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M : ℝ)
    (hM : ∀ x, |deriv g x| ≤ M) {a b : ℝ} (hab : a ≤ b) :
    -(M * (b - a)) ≤ g b - g a ∧ g b - g a ≤ M * (b - a) := by
  constructor
  · have h := mul_sub_le_image_sub_of_le_deriv hg (C := -M)
      (fun x => by have := hM x; rw [abs_le] at this; linarith) hab
    linarith
  · exact image_sub_le_mul_sub_of_deriv_le hg (fun x => (le_abs_self _).trans (hM x)) hab

theorem lemma_3_1_glaeser_proof (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hnn : ∀ x, 0 ≤ f x) (M : ℝ)
    (hM : 0 < M) (hf2 : ∀ x, |deriv (deriv f) x| ≤ M) (x : ℝ) :
    deriv f x ^ 2 ≤ 2 * M * f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv f) := by
    have h11 : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
    exact (contDiff_succ_iff_deriv.mp h11).2.2.differentiable one_ne_zero
  set p := deriv f x with hp
  set G : ℝ → ℝ := fun y => f y - f x - p * (y - x) - M / 2 * (y - x) ^ 2 with hG
  have hGd : ∀ y, HasDerivAt G (deriv f y - p - M * (y - x)) y := by
    intro y
    have hfy := (hd y).hasDerivAt
    have hlin : HasDerivAt (fun y => y - x) 1 y := (hasDerivAt_id y).sub_const x
    have hquad := hlin.pow 2
    have hall := ((hfy.sub_const (f x)).sub (hlin.const_mul p)).sub (hquad.const_mul (M / 2))
    convert hall using 1
    simp
    ring
  have hGdiff : Differentiable ℝ G := fun y => (hGd y).differentiableAt
  have hGderiv : ∀ y, deriv G y = deriv f y - p - M * (y - x) := fun y => (hGd y).deriv
  have hG0 : G x = 0 := by simp [hG]
  have key : ∀ y, G y ≤ 0 := by
    intro y
    rcases le_total x y with hxy | hxy
    · have h := (convex_Ici x).image_sub_le_mul_sub_of_deriv_le hGdiff.continuous.continuousOn
        hGdiff.differentiableOn (C := 0) (fun t ht => by
          rw [interior_Ici] at ht
          rw [hGderiv]
          have := (Analysis_lip_bounds (deriv f) hd' M hf2 (le_of_lt ht)).2
          linarith) x Set.self_mem_Ici y hxy hxy
      linarith
    · have h := (convex_Iic x).mul_sub_le_image_sub_of_le_deriv hGdiff.continuous.continuousOn
        hGdiff.differentiableOn (C := 0) (fun t ht => by
          rw [interior_Iic] at ht
          rw [hGderiv]
          have := (Analysis_lip_bounds (deriv f) hd' M hf2 (le_of_lt ht)).2
          linarith) y hxy x Set.self_mem_Iic hxy
      linarith
  have h := key (x - p / M)
  have hf0 := hnn (x - p / M)
  have e : G (x - p / M) = f (x - p / M) - f x + p ^ 2 / (2 * M) := by
    simp only [hG]
    field_simp
    ring
  rw [e] at h
  have h5 : p ^ 2 / (2 * M) ≤ f x := by linarith
  rw [div_le_iff₀ (by positivity)] at h5
  linarith

/-! ## Periodization -/

/-- Summing over the torus the sums over the fibres of the reduction gives the total sum. -/
theorem Analysis_sum_fibres {d L : ℕ} [NeZero L] (f : (Fin d → ℤ) → ℝ) (hf : Summable f) :
    ∑ x : Torus d L, ∑' y : {y : Fin d → ℤ // reduceMod d L y = x}, f y = ∑' y, f y := by
  have h1 : HasSum (fun x : Torus d L => ∑' y : {y : Fin d → ℤ // reduceMod d L y = x}, f y)
      (∑' y, f y) := hf.hasSum.tsum_fiberwise (reduceMod d L)
  exact (h1.unique (hasSum_fintype _)).symm

/-- `(√a - √b)² = a + b - 2 √a √b` for `a, b ≥ 0`. -/
theorem Analysis_sq_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  ring

/-- For nonnegative summable families, `(√(∑ f) - √(∑ h))² ≤ ∑ (√f - √h)²`
(reverse triangle inequality in `ℓ²`, via Cauchy–Schwarz). -/
theorem Analysis_fibre_ineq {ι : Type*} (f h : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (hfs : Summable f) (hhs : Summable h) :
    (Real.sqrt (∑' i, f i) - Real.sqrt (∑' i, h i)) ^ 2 ≤
      ∑' i, (Real.sqrt (f i) - Real.sqrt (h i)) ^ 2 := by
  have hA : 0 ≤ ∑' i, f i := tsum_nonneg hf
  have hB : 0 ≤ ∑' i, h i := tsum_nonneg hh
  have ef : ∀ i, Real.sqrt (f i) ^ (2 : ℝ) = f i := fun i => by
    rw [Real.rpow_two, Real.sq_sqrt (hf i)]
  have eh : ∀ i, Real.sqrt (h i) ^ (2 : ℝ) = h i := fun i => by
    rw [Real.rpow_two, Real.sq_sqrt (hh i)]
  have hf2 : Summable fun i => Real.sqrt (f i) ^ (2 : ℝ) := by simpa only [ef] using hfs
  have hh2 : Summable fun i => Real.sqrt (h i) ^ (2 : ℝ) := by simpa only [eh] using hhs
  obtain ⟨hsum, hCS⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun i => Real.sqrt_nonneg (f i))
    (fun i => Real.sqrt_nonneg (h i)) hf2 hh2
  simp only [ef, eh] at hCS
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have expand : ∀ i, (Real.sqrt (f i) - Real.sqrt (h i)) ^ 2 =
      (f i + h i) - 2 * (Real.sqrt (f i) * Real.sqrt (h i)) := fun i =>
    Analysis_sq_sqrt_sub (hf i) (hh i)
  rw [tsum_congr expand, (hfs.add hhs).tsum_sub (hsum.mul_left 2), hfs.tsum_add hhs,
    tsum_mul_left, Analysis_sq_sqrt_sub hA hB]
  linarith

theorem lemma_3_1_periodize_proof {d L : ℕ} [NeZero L] (f h : (Fin d → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hh : ∀ y, 0 ≤ h y) (hfs : Summable f) (hhs : Summable h) :
    ∑ x, (Real.sqrt (periodize L f x) - Real.sqrt (periodize L h x)) ^ 2 ≤
      ∑' y, (Real.sqrt (f y) - Real.sqrt (h y)) ^ 2 := by
  have hg : Summable fun y => (Real.sqrt (f y) - Real.sqrt (h y)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun y => sq_nonneg _) (fun y => ?_) (hfs.add hhs)
    rw [Analysis_sq_sqrt_sub (hf y) (hh y)]
    have := mul_nonneg (Real.sqrt_nonneg (f y)) (Real.sqrt_nonneg (h y))
    linarith
  rw [← Analysis_sum_fibres (L := L) _ hg]
  refine Finset.sum_le_sum fun x _ => ?_
  exact Analysis_fibre_ineq (fun y : {y // reduceMod d L y = x} => f y)
    (fun y => h y) (fun y => hf y) (fun y => hh y) (hfs.subtype _) (hhs.subtype _)

/-! ## The periodized Kac profile is a coupling profile -/

theorem Analysis_reduceMod_neg {d L : ℕ} (y : Fin d → ℤ) :
    reduceMod d L (-y) = -reduceMod d L y := by
  funext i
  simp [reduceMod]

/-- The lattice values `K(y/R)` of a compactly supported `K` have finite support. -/
theorem Analysis_kernel_summable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) :
    Summable fun y : Fin d → ℤ => K (fun i => (y i : ℝ) / R) := by
  apply summable_of_ne_finset_zero (s := latticeBox d ⌈rK * R⌉₊)
  intro y hy
  by_contra hne
  apply hy
  have hn := hK.support _ hne
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : ‖(fun i => (y i : ℝ) / R) i‖ ≤ rK := (norm_le_pi_norm _ i).trans hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR] at h1
  have h2 : |(y i : ℝ)| ≤ (⌈rK * R⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
  rw [abs_le] at h2
  constructor
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

theorem sec_1_1_kacProfile_coupling_proof {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (hZ : 0 < latticeMass K R) (L : ℕ)
    [NeZero L] : IsCouplingProfile (kacProfile K R L) := by
  have hs : Summable (latticeProfile K R) := (Analysis_kernel_summable hK hR).div_const _
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · exact tsum_nonneg fun y => div_nonneg (hK.nonneg _) hZ.le
  · let e : {y : Fin d → ℤ // reduceMod d L y = x} ≃ {y : Fin d → ℤ // reduceMod d L y = -x} :=
      { toFun := fun y => ⟨-y.1, by rw [Analysis_reduceMod_neg, y.2]⟩
        invFun := fun y => ⟨-y.1, by rw [Analysis_reduceMod_neg, y.2, neg_neg]⟩
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    show ∑' y : {y : Fin d → ℤ // reduceMod d L y = -x}, latticeProfile K R y =
      ∑' y : {y : Fin d → ℤ // reduceMod d L y = x}, latticeProfile K R y
    rw [← e.tsum_eq]
    refine tsum_congr fun y => ?_
    simp only [e, Equiv.coe_fn_mk, latticeProfile]
    congr 1
    rw [← hK.even]
    congr 1
    funext i
    simp [neg_div]
  · show ∑ x : Torus d L, ∑' y : {y : Fin d → ℤ // reduceMod d L y = x}, latticeProfile K R y = 1
    rw [Analysis_sum_fibres _ hs]
    unfold latticeProfile
    rw [tsum_div_const]
    exact div_self hZ.ne'

end KacSpinGlass
