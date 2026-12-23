-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Positivity of the periodized Kac kernel

For an admissible profile `K` and `R > 0` we show, assuming the Poisson summation formula:

* the lattice mass satisfies `Z_R ≥ R^d`;
* the circulant matrix `[J_{R,L}(x-y)]` on the torus `(ℤ/Lℤ)^d` is positive semidefinite;
* its quadratic form is bounded by `∑ v_x²` (eigenvalues at most `1`).

The argument: Poisson summation applied to the rescaled profile `x ↦ K(x/R)` (whose cosine
transform is `R^d K̂(R ξ)`, hence nonnegative) shows `∑_{y ∈ ℤ^d} K(y/R) cos(θ·y) ≥ 0` for
every real frequency `θ`. Every additive character of the torus, pulled back to `ℤ^d`, is of
the form `y ↦ e^{iθ·y}`, so the Fourier coefficients of the periodized profile have nonnegative
real part. Finite Fourier analysis on the torus (orthogonality of characters) then writes the
quadratic form as a nonnegative combination of squared moduli. The upper bound follows from
`J ≥ 0`, `∑ J = 1` and `2ab ≤ a² + b²`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory
open scoped ContDiff ComplexConjugate

/-! ### The rescaled profile -/

/-- Cosine transform of the rescaled profile: `(K(·/R))^(ξ) = R^d K̂(R ξ)`. -/
theorem TorusPositivity_cosTransform_scale {d : ℕ} (K : (Fin d → ℝ) → ℝ) {R : ℝ}
    (hR : 0 < R) (ξ : Fin d → ℝ) :
    cosTransform (fun x => K (fun i => x i / R)) ξ =
      R ^ d * cosTransform K (fun i => R * ξ i) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin d → ℝ))
    (fun u => K u * Real.cos (∑ i, (R * ξ i) * u i)) hR.le
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  unfold cosTransform
  rw [← h]
  congr 1
  funext x
  have hx : (R⁻¹ • x) = fun i => x i / R := by
    funext i
    simp [div_eq_inv_mul]
  simp only [hx]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The rescaled profile is smooth, compactly supported and even. -/
theorem TorusPositivity_scaled_props {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ => K (fun i => x i / R)) ∧
      HasCompactSupport (fun x : Fin d → ℝ => K (fun i => x i / R)) ∧
      ∀ x : Fin d → ℝ, K (fun i => (-x) i / R) = K (fun i => x i / R) := by
  refine ⟨hK.smooth.comp (by fun_prop), ?_, fun x => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (R * rK))
      fun x hx => ?_
    by_contra hne
    apply hx
    have hn := hK.support _ hne
    have hsm : (fun i => x i / R) = R⁻¹ • x := by
      funext i
      simp [div_eq_inv_mul]
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR] at hn
    simpa [mem_closedBall_zero_iff] using hn
  · have hneg : (fun i => (-x) i / R) = -(fun i => x i / R) := by
      funext i
      simp [neg_div]
    rw [hneg, hK.even]

/-- Poisson summation gives `∑_{y ∈ ℤ^d} K(y/R) cos(θ·y) ≥ 0` for every real `θ`. -/
theorem TorusPositivity_lattice_cos_nonneg (hP : PoissonSummation) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
    (θ : Fin d → ℝ) :
    0 ≤ ∑' y : Fin d → ℤ, K (fun i => (y i : ℝ) / R) * Real.cos (∑ i, θ i * y i) := by
  obtain ⟨hsm, hcs, hev⟩ := TorusPositivity_scaled_props hK hR
  obtain ⟨-, heq⟩ := hP d _ hsm hcs hev θ
  refine le_of_le_of_eq ?_ heq.symm
  refine tsum_nonneg fun m => ?_
  rw [TorusPositivity_cosTransform_scale K hR]
  exact mul_nonneg (pow_nonneg hR.le _) (hK.cosTransform_nonneg _)

/-- `Z_R ≥ R^d`: the `m = 0` term of the Poisson sum at frequency `0`. -/
theorem TorusPositivity_mass_ge (hP : PoissonSummation) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) :
    R ^ d ≤ latticeMass K R := by
  obtain ⟨hsm, hcs, hev⟩ := TorusPositivity_scaled_props hK hR
  obtain ⟨hs, heq⟩ := hP d _ hsm hcs hev 0
  have hL : ∑' y : Fin d → ℤ, K (fun i => (y i : ℝ) / R) *
      Real.cos (∑ i, (0 : Fin d → ℝ) i * y i) = latticeMass K R := by
    simp [latticeMass]
  have h0 : cosTransform (fun x => K (fun i => x i / R))
      ((0 : Fin d → ℝ) + fun i => 2 * Real.pi * ((0 : Fin d → ℤ) i : ℝ)) = R ^ d := by
    rw [TorusPositivity_cosTransform_scale K hR]
    simp [cosTransform, hK.integral_eq_one]
  rw [← hL, heq, ← h0]
  refine hs.le_tsum 0 fun m _ => ?_
  rw [TorusPositivity_cosTransform_scale K hR]
  exact mul_nonneg (pow_nonneg hR.le _) (hK.cosTransform_nonneg _)

/-! ### Finite support on the lattice -/

/-- `K(y/R)` vanishes outside the integer box of radius `⌈R rK⌉`. -/
theorem TorusPositivity_support {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (w : Fin d → ℤ)
    (hw : w ∉ latticeBox d ⌈R * rK⌉₊) : K (fun i => (w i : ℝ) / R) = 0 := by
  by_contra hne
  apply hw
  have hn := hK.support _ hne
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : ‖(fun i => (w i : ℝ) / R) i‖ ≤ rK := (norm_le_pi_norm _ i).trans hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR] at hi
  have hc : |(w i : ℝ)| ≤ (⌈R * rK⌉₊ : ℝ) := by
    nlinarith [Nat.le_ceil (R * rK)]
  have hc' : |w i| ≤ (⌈R * rK⌉₊ : ℤ) := by exact_mod_cast hc
  exact abs_le.mp hc'

/-- The lattice mass as a finite sum. -/
theorem TorusPositivity_mass_eq_sum {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) :
    latticeMass K R = ∑ w ∈ latticeBox d ⌈R * rK⌉₊, K (fun i => (w i : ℝ) / R) :=
  tsum_eq_sum fun w hw => TorusPositivity_support hK hR w hw

/-- The periodized profile as a finite sum over the box. -/
theorem TorusPositivity_kac_eq_sum {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (L : ℕ) (x : Torus d L) :
    kacProfile K R L x = ∑ w ∈ latticeBox d ⌈R * rK⌉₊,
      if reduceMod d L w = x then latticeProfile K R w else 0 := by
  have h1 : kacProfile K R L x =
      ∑' y, ({y | reduceMod d L y = x} : Set (Fin d → ℤ)).indicator (latticeProfile K R) y :=
    tsum_subtype {y | reduceMod d L y = x} (latticeProfile K R)
  rw [h1, tsum_eq_sum (s := latticeBox d ⌈R * rK⌉₊)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp [Set.indicator_apply]
  · intro w hw
    simp [Set.indicator_apply, latticeProfile, TorusPositivity_support hK hR w hw]

/-- Unfolding the periodization against a test function on the torus. -/
theorem TorusPositivity_sum_mul {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (L : ℕ) [NeZero L]
    (c : Torus d L → ℝ) :
    ∑ x, kacProfile K R L x * c x =
      ∑ w ∈ latticeBox d ⌈R * rK⌉₊, latticeProfile K R w * c (reduceMod d L w) := by
  simp_rw [TorusPositivity_kac_eq_sum hK hR L, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [ite_mul]

/-! ### Characters of the torus -/

/-- A character turns finite sums into products. -/
theorem TorusPositivity_char_sum {A ι : Type} [AddCommGroup A] (ψ : AddChar A ℂ)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Every character of `(ℤ/Lℤ)^d`, pulled back to `ℤ^d`, has real part `cos(θ·y)` for some
real frequency `θ`. -/
theorem TorusPositivity_char_cos {d L : ℕ} [NeZero L] (ψ : AddChar (Torus d L) ℂ) :
    ∃ θ : Fin d → ℝ, ∀ w : Fin d → ℤ,
      (ψ (reduceMod d L w)).re = Real.cos (∑ i, θ i * w i) := by
  classical
  let φ : (Fin d → ℤ) →+ Torus d L := (Int.castAddHom (ZMod L)).compLeft (Fin d)
  have hφ : ∀ w, φ w = reduceMod d L w := fun w => rfl
  set θ : Fin d → ℝ := fun i => Complex.arg (ψ (reduceMod d L (Pi.single i 1))) with hθ
  refine ⟨θ, fun w => ?_⟩
  have hw : reduceMod d L w = ∑ i, (w i) • reduceMod d L (Pi.single i 1) := by
    rw [← hφ]
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hφ, ← map_zsmul]
    congr 1
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  have hψ1 : ∀ i, ψ (reduceMod d L (Pi.single i 1)) = Complex.exp (↑(θ i) * Complex.I) := by
    intro i
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ψ (reduceMod d L (Pi.single i 1)))]
    rw [AddChar.norm_apply]
    simp [hθ]
  rw [hw, TorusPositivity_char_sum]
  have hprod : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ψ ((w i) • reduceMod d L (Pi.single i 1)) =
        Complex.exp ((w i : ℂ) * (↑(θ i) * Complex.I)) := by
    intro i _
    rw [AddChar.map_zsmul_eq_zpow, hψ1 i, ← Complex.exp_int_mul]
  rw [Finset.prod_congr rfl hprod, ← Complex.exp_sum]
  have hs : ∑ i, (w i : ℂ) * (↑(θ i) * Complex.I) = ↑(∑ i, θ i * (w i : ℝ)) * Complex.I := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hs, Complex.exp_ofReal_mul_I_re]

/-! ### Finite Fourier analysis -/

/-- The quadratic form of a convolution kernel, expanded over the characters. -/
theorem TorusPositivity_fourier {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J v : Λ → ℝ) :
    (Fintype.card Λ : ℂ) * ((∑ x, ∑ y, J (x - y) * v x * v y : ℝ) : ℂ) =
      ∑ ψ : AddChar Λ ℂ, (∑ a, (J a : ℂ) * ψ a) *
        ((∑ x, (v x : ℂ) * ψ (-x)) * (∑ y, (v y : ℂ) * ψ y)) := by
  have hexp : ∀ ψ : AddChar Λ ℂ, (∑ a, (J a : ℂ) * ψ a) *
      ((∑ x, (v x : ℂ) * ψ (-x)) * (∑ y, (v y : ℂ) * ψ y)) =
      ∑ a, ∑ x, ∑ y, ((J a : ℂ) * v x * v y) * ψ (a + -x + y) := by
    intro ψ
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [hexp]
  conv_rhs => rw [Finset.sum_comm]
  have hinner : ∀ a x y, ∑ ψ : AddChar Λ ℂ, ((J a : ℂ) * v x * v y) * ψ (a + -x + y) =
      if a = x - y then (J a : ℂ) * v x * v y * (Fintype.card Λ : ℂ) else 0 := by
    intro a x y
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    have hiff : (a + -x + y = 0) ↔ (a = x - y) := by
      constructor
      · intro h
        rw [← sub_eq_zero]
        rw [← h]
        abel
      · intro h
        rw [h]
        abel
    by_cases h : a = x - y
    · have h' : a + -x + y = 0 := hiff.mpr h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · have h' : ¬(a + -x + y = 0) := fun h' => h (hiff.mp h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
          mul_zero]
  have hswap : ∀ a, ∑ ψ : AddChar Λ ℂ, ∑ x, ∑ y, ((J a : ℂ) * v x * v y) * ψ (a + -x + y) =
      ∑ x, ∑ y, if a = x - y then (J a : ℂ) * v x * v y * (Fintype.card Λ : ℂ) else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact hinner a x y
  simp_rw [hswap]
  conv_rhs => rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- A convolution kernel whose Fourier coefficients have nonnegative real part is positive
semidefinite. -/
theorem TorusPositivity_psd_of_char {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (h : ∀ ψ : AddChar Λ ℂ, 0 ≤ ∑ a, J a * (ψ a).re) : IsPosSemidefKernel J := by
  classical
  intro v
  have hN : (0 : ℝ) < Fintype.card Λ := Nat.cast_pos.mpr Fintype.card_pos
  have hre := congrArg Complex.re (TorusPositivity_fourier J v)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hconj : ∀ ψ : AddChar Λ ℂ,
      (∑ x, (v x : ℂ) * ψ (-x)) = conj (∑ x, (v x : ℂ) * ψ x) := by
    intro ψ
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AddChar.map_neg_eq_conj, map_mul, Complex.conj_ofReal]
  simp only [hconj, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul] at hre
  have hpos : 0 ≤ (Fintype.card Λ : ℝ) * ∑ x, ∑ y, J (x - y) * v x * v y := by
    rw [hre]
    exact Finset.sum_nonneg fun ψ _ => mul_nonneg (h ψ) (Complex.normSq_nonneg _)
  exact (mul_nonneg_iff_of_pos_left hN).mp hpos

/-- A nonnegative kernel of total mass one has quadratic form at most `∑ v_x²`. -/
theorem TorusPositivity_le_sq {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hnn : ∀ x, 0 ≤ J x) (h1 : ∑ x, J x = 1) (v : Λ → ℝ) :
    ∑ x, ∑ y, J (x - y) * v x * v y ≤ ∑ x, v x ^ 2 := by
  have hrow : ∀ x, ∑ y, J (x - y) = 1 := fun x => by
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => rfl
  have hcol : ∀ y, ∑ x, J (x - y) = 1 := fun y => by
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => rfl
  calc ∑ x, ∑ y, J (x - y) * v x * v y
      ≤ ∑ x, ∑ y, (J (x - y) * v x ^ 2 / 2 + J (x - y) * v y ^ 2 / 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        nlinarith [mul_nonneg (hnn (x - y)) (sq_nonneg (v x - v y))]
    _ = ∑ x, v x ^ 2 / 2 * ∑ y, J (x - y) + ∑ y, v y ^ 2 / 2 * ∑ x, J (x - y) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          ring
    _ = ∑ x, v x ^ 2 := by
        simp only [hrow, hcol, mul_one]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

/-! ### The periodized Kac profile -/

/-- The Fourier coefficients of the periodized profile have nonnegative real part. -/
theorem TorusPositivity_char_nonneg (hP : PoissonSummation) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
    (L : ℕ) [NeZero L] (ψ : AddChar (Torus d L) ℂ) :
    0 ≤ ∑ a, kacProfile K R L a * (ψ a).re := by
  obtain ⟨θ, hθ⟩ := TorusPositivity_char_cos ψ
  have hZ : 0 < latticeMass K R :=
    lt_of_lt_of_le (pow_pos hR d) (TorusPositivity_mass_ge hP hK hR)
  rw [TorusPositivity_sum_mul hK hR L (fun x => (ψ x).re)]
  simp only [hθ, latticeProfile]
  have hfin : ∑ w ∈ latticeBox d ⌈R * rK⌉₊,
      K (fun i => (w i : ℝ) / R) / latticeMass K R * Real.cos (∑ i, θ i * (w i : ℝ)) =
      (∑' w : Fin d → ℤ, K (fun i => (w i : ℝ) / R) * Real.cos (∑ i, θ i * (w i : ℝ))) /
        latticeMass K R := by
    rw [tsum_eq_sum (s := latticeBox d ⌈R * rK⌉₊)
      (fun w hw => by simp [TorusPositivity_support hK hR w hw]), Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hfin]
  exact div_nonneg (TorusPositivity_lattice_cos_nonneg hP hK hR θ) hZ.le

/-- The periodized profile is nonnegative with total mass one. -/
theorem TorusPositivity_kac_mass {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (hZ : 0 < latticeMass K R) (L : ℕ)
    [NeZero L] :
    (∀ x, 0 ≤ kacProfile K R L x) ∧ ∑ x, kacProfile K R L x = 1 := by
  refine ⟨fun x => tsum_nonneg fun y => div_nonneg (hK.nonneg _) hZ.le, ?_⟩
  have h := TorusPositivity_sum_mul hK hR L (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [latticeProfile]
  rw [← Finset.sum_div, ← TorusPositivity_mass_eq_sum hK hR]
  exact div_self hZ.ne'

/-- Torus positivity: for an admissible `K` and `R > 0`, `Z_R ≥ R^d`, and for every `L ≥ 1`
the circulant matrix `[J_{R,L}(x-y)]` is positive semidefinite with eigenvalues at most `1`;
given the Poisson summation formula. -/
theorem lemma_2_1_psd_of_poisson (hP : PoissonSummation) {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (L : ℕ) [NeZero L] :
    R ^ d ≤ latticeMass K R ∧ IsPosSemidefKernel (kacProfile K R L) ∧
      ∀ v : Torus d L → ℝ,
        ∑ x, ∑ y, kacProfile K R L (x - y) * v x * v y ≤ ∑ x, v x ^ 2 := by
  have hZ := TorusPositivity_mass_ge hP hK hR
  have hZpos : 0 < latticeMass K R := lt_of_lt_of_le (pow_pos hR d) hZ
  obtain ⟨hnn, h1⟩ := TorusPositivity_kac_mass hK hR hZpos L
  exact ⟨hZ, TorusPositivity_psd_of_char _ fun ψ => TorusPositivity_char_nonneg hP hK hR L ψ,
    fun v => TorusPositivity_le_sq _ hnn h1 v⟩

end KacSpinGlass
