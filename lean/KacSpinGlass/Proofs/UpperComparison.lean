-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Upper comparison of the Kac pressure with the Sherrington–Kirkpatrick pressure

For a positive semidefinite coupling profile `J` on a finite additive group `Λ` with `N` sites,
the Kac pressure is at most the zero-field SK pressure on `N` sites, which in turn is at most
any number `P` satisfying Guerra's bound.

The proof interpolates between the Kac Hamiltonian and the SK Hamiltonian transported to `Λ`
(through a bijection `Λ ≃ Fin N`). Writing `q_x = σ_x τ_x` for the overlap field of two
replicas, the difference of covariance gaps is
`Δ(σ,σ) - Δ(σ,τ) = -(β²/2) (∑_{x,y} J(x-y) q_x q_y - (∑_x q_x)²/N)`,
which is nonpositive because `J - P₀` is positive semidefinite, where `P₀` is the projection
onto constants. Hence the interpolating free energy is antitone on `[0,1]`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory

/-! ## The projection onto constants -/

/-- Row sums of the circulant matrix `[J(x-y)]` equal `∑_z J(z)`. -/
theorem upperComparison_rowSum {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ) (x : Λ) :
    ∑ y, J (x - y) = ∑ z, J z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => by simp)

/-- Column sums of the circulant matrix `[J(x-y)]` equal `∑_z J(z)`. -/
theorem upperComparison_colSum {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ) (y : Λ) :
    ∑ x, J (x - y) = ∑ z, J z :=
  Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => by simp)

/-- Expanding the quadratic form of `[J(x-y)]` at `v - c` for a constant `c`. -/
theorem upperComparison_shift {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ1 : ∑ z, J z = 1) (v : Λ → ℝ) (c : ℝ) :
    ∑ x, ∑ y, J (x - y) * (v x - c) * (v y - c) =
      ∑ x, ∑ y, J (x - y) * v x * v y - 2 * c * ∑ x, v x + c ^ 2 * Fintype.card Λ := by
  have hexp : ∀ x y, J (x - y) * (v x - c) * (v y - c) =
      J (x - y) * v x * v y - c * (v x * J (x - y)) - c * (v y * J (x - y)) +
        c ^ 2 * J (x - y) := fun x y => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x y => v y * J (x - y))]
  simp only [← Finset.mul_sum, upperComparison_rowSum, upperComparison_colSum, hJ1, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- For a positive semidefinite coupling profile, `J - P₀` is positive semidefinite, where
`P₀` is the projection onto constants (entries `N⁻¹`). -/
theorem upperComparison_projection {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J) (v : Λ → ℝ) :
    (∑ x, v x) ^ 2 / Fintype.card Λ ≤ ∑ x, ∑ y, J (x - y) * v x * v y := by
  have hN : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have h := hpsd (fun x => v x - (∑ x, v x) / Fintype.card Λ)
  rw [upperComparison_shift J hJ.2.2] at h
  have hsq : 2 * ((∑ x, v x) / Fintype.card Λ) * ∑ x, v x -
      ((∑ x, v x) / Fintype.card Λ) ^ 2 * Fintype.card Λ =
        (∑ x, v x) ^ 2 / Fintype.card Λ := by
    field_simp
    ring
  linarith

/-! ## Covariances -/

theorem upperComparison_spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

/-- The covariance of the Kac Hamiltonian in terms of the overlap field `q_x = σ_x τ_x`. -/
theorem upperComparison_kacCov {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ0 : ∀ x, 0 ≤ J x) (β : ℝ) (σ τ : Λ → Bool) :
    hamCov (kacCoeff J β) σ τ = β ^ 2 / 2 * ∑ x, ∑ y,
      J (x - y) * (spin (σ x) * spin (τ x)) * (spin (σ y) * spin (τ y)) := by
  unfold hamCov kacCoeff
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs := Real.mul_self_sqrt (show 0 ≤ J (x - y) / 2 by linarith [hJ0 (x - y)])
  linear_combination β ^ 2 * spin (σ x) * spin (τ x) * spin (σ y) * spin (τ y) * hs

/-- The covariance of the SK Hamiltonian in terms of the overlap field `q_i = σ_i τ_i`. -/
theorem upperComparison_skCov (N : ℕ) (β : ℝ) (σ τ : Fin N → Bool) :
    hamCov (skCoeff N β) σ τ = β ^ 2 / N * ∑ p : SKPairs N,
      (spin (σ p.1.1) * spin (τ p.1.1)) * (spin (σ p.1.2) * spin (τ p.1.2)) := by
  unfold hamCov skCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : β / Real.sqrt N * (β / Real.sqrt N) = β ^ 2 / N := by
    rw [← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  linear_combination spin (σ p.1.1) * spin (τ p.1.1) * spin (σ p.1.2) * spin (τ p.1.2) * hs

/-- The sum over unordered pairs `i < j` as a sum over all ordered pairs. -/
theorem upperComparison_pairs_eq_ite (N : ℕ) (f : Fin N → ℝ) :
    ∑ p : SKPairs N, f p.1.1 * f p.1.2 =
      ∑ i, ∑ j, if i < j then f i * f j else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2) (by simp)
    (fun p => f p.1 * f p.2), Finset.sum_filter, Fintype.sum_prod_type]

/-- `∑_{i<j} f_i f_j = ((∑ f)² - ∑ f²)/2`. -/
theorem upperComparison_pairs (N : ℕ) (f : Fin N → ℝ) :
    ∑ p : SKPairs N, f p.1.1 * f p.1.2 = ((∑ i, f i) ^ 2 - ∑ i, f i ^ 2) / 2 := by
  rw [upperComparison_pairs_eq_ite]
  have hsplit : ∀ i j, f i * f j = (if i < j then f i * f j else 0) +
      (if j < i then f j * f i else 0) + (if i = j then f i * f j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h, mul_comm]
  have hsq : (∑ i, f i) ^ 2 = ∑ i, ∑ j, f i * f j := by
    rw [sq, Finset.sum_mul_sum]
  have hsum : ∑ i, ∑ j, f i * f j = ∑ i, ∑ j, ((if i < j then f i * f j else 0) +
      (if j < i then f j * f i else 0) + (if i = j then f i * f j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
  rw [hsq, hsum]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j * f i else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  ring

theorem upperComparison_spin_sq (b : Bool) : spin b ^ 2 = 1 := by
  cases b <;> simp [spin]

/-- The SK covariance as `(β²/N) ((∑ q)² - ∑ q²)/2` for the overlap field `q_i = σ_i τ_i`. -/
theorem upperComparison_skCov_sq (N : ℕ) (β : ℝ) (σ τ : Fin N → Bool) :
    hamCov (skCoeff N β) σ τ = β ^ 2 / N *
      (((∑ i, spin (σ i) * spin (τ i)) ^ 2 - N) / 2) := by
  rw [upperComparison_skCov]
  have hsq : ∑ i, (spin (σ i) * spin (τ i)) ^ 2 = N := by
    simp [mul_pow, upperComparison_spin_sq]
  rw [← hsq]
  congr 1
  exact upperComparison_pairs N (fun i => spin (σ i) * spin (τ i))

/-! ## Transporting the SK Hamiltonian to `Λ` -/

/-- The SK coefficients transported to configurations on `Λ` through a bijection `Λ ≃ Fin N`. -/
noncomputable def upperComparison_skCoeffOn {Λ : Type} {N : ℕ} (e : Λ ≃ Fin N) (β : ℝ) :
    (Λ → Bool) → SKPairs N → ℝ :=
  fun σ p => skCoeff N β (σ ∘ e.symm) p

/-- Transporting the SK coefficients does not change the free energy. -/
theorem upperComparison_transport {Λ : Type} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    (e : Λ ≃ Fin N) (β : ℝ) :
    freeEnergy (upperComparison_skCoeffOn e β) = freeEnergy (skCoeff N β) := by
  unfold freeEnergy
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ (fun _ => rfl)

/-- The covariance gap `Δ(σ,σ) - Δ(σ,τ)` between the Kac and the transported SK Hamiltonians
is nonpositive. -/
theorem upperComparison_gap_nonpos {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J) (β : ℝ)
    (e : Λ ≃ Fin (Fintype.card Λ)) (σ τ : Λ → Bool) :
    (hamCov (kacCoeff J β) σ σ - hamCov (upperComparison_skCoeffOn e β) σ σ) -
      (hamCov (kacCoeff J β) σ τ - hamCov (upperComparison_skCoeffOn e β) σ τ) ≤ 0 := by
  have hN : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hKss : hamCov (kacCoeff J β) σ σ = β ^ 2 / 2 * Fintype.card Λ := by
    rw [upperComparison_kacCov J hJ.1]
    simp only [upperComparison_spin_mul_self, mul_one]
    rw [Finset.sum_congr rfl fun x _ => upperComparison_rowSum J x]
    simp [hJ.2.2]
  have hSss : hamCov (upperComparison_skCoeffOn e β) σ σ =
      β ^ 2 / Fintype.card Λ * (((Fintype.card Λ : ℝ) ^ 2 - Fintype.card Λ) / 2) := by
    change hamCov (skCoeff _ β) _ _ = _
    rw [upperComparison_skCov_sq]
    simp [upperComparison_spin_mul_self]
  have hSst : hamCov (upperComparison_skCoeffOn e β) σ τ =
      β ^ 2 / Fintype.card Λ * (((∑ x, spin (σ x) * spin (τ x)) ^ 2 - Fintype.card Λ) / 2) := by
    change hamCov (skCoeff _ β) _ _ = _
    rw [upperComparison_skCov_sq]
    congr 4
    exact Equiv.sum_comp e.symm (fun x => spin (σ x) * spin (τ x))
  have hP := upperComparison_projection J hJ hpsd (fun x => spin (σ x) * spin (τ x))
  rw [hKss, hSss, hSst, upperComparison_kacCov J hJ.1]
  set S := ∑ x, spin (σ x) * spin (τ x)
  set Q := ∑ x, ∑ y, J (x - y) * (spin (σ x) * spin (τ x)) * (spin (σ y) * spin (τ y))
  have key : β ^ 2 / 2 * (Fintype.card Λ : ℝ) -
        β ^ 2 / Fintype.card Λ * (((Fintype.card Λ : ℝ) ^ 2 - Fintype.card Λ) / 2) -
      (β ^ 2 / 2 * Q - β ^ 2 / Fintype.card Λ * ((S ^ 2 - Fintype.card Λ) / 2)) =
        β ^ 2 / 2 * (S ^ 2 / Fintype.card Λ - Q) := by
    field_simp
    ring
  rw [key]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-! ## The interpolation -/

theorem upperComparison_isProbabilityMeasure (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (stdGaussian ι) := by
  unfold stdGaussian
  infer_instance

/-- At `t = 1` the interpolating free energy is the free energy of the first Hamiltonian. -/
theorem upperComparison_interp_one {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    [Fintype κ] (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) :
    interpFreeEnergy a b 1 = freeEnergy a := by
  have := upperComparison_isProbabilityMeasure κ
  unfold interpFreeEnergy interpHam freeEnergy
  simp only [Real.sqrt_one, sub_self, Real.sqrt_zero, one_mul, zero_mul, add_zero,
    integral_const, probReal_univ, one_smul]

/-- At `t = 0` the interpolating free energy is the free energy of the second Hamiltonian. -/
theorem upperComparison_interp_zero {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    [Fintype κ] (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) :
    interpFreeEnergy a b 0 = freeEnergy b := by
  have := upperComparison_isProbabilityMeasure ι
  unfold interpFreeEnergy interpHam freeEnergy
  simp only [Real.sqrt_zero, sub_zero, Real.sqrt_one, one_mul, zero_mul, zero_add,
    integral_const, probReal_univ, one_smul]

/-- A two-replica Gibbs average of a nonpositive function is nonpositive. -/
theorem upperComparison_gibbsPair_nonpos {S : Type} [Fintype S] [DecidableEq S]
    (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) (hf : ∀ σ τ, f σ τ ≤ 0) :
    gibbsPair H f ≤ 0 := by
  unfold gibbsPair
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  refine Finset.sum_nonpos fun σ _ => Finset.sum_nonpos fun τ _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hf σ τ)

/-- Given Gaussian interpolation, the Kac free energy is at most the free energy of the
transported SK Hamiltonian. -/
theorem upperComparison_freeEnergy_le (hGI : GaussianInterpolation) {Λ : Type}
    [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (hJ : IsCouplingProfile J)
    (hpsd : IsPosSemidefKernel J) (β : ℝ) (e : Λ ≃ Fin (Fintype.card Λ)) :
    freeEnergy (kacCoeff J β) ≤ freeEnergy (upperComparison_skCoeffOn e β) := by
  obtain ⟨hcont, hderiv⟩ := hGI Λ (Λ × Λ) (SKPairs (Fintype.card Λ)) (kacCoeff J β)
    (upperComparison_skCoeffOn e β)
  have hanti : AntitoneOn (interpFreeEnergy (kacCoeff J β) (upperComparison_skCoeffOn e β))
      (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (f' := fun t => (1 / 2) * ∫ g, ∫ g', gibbsPair
        (interpHam (kacCoeff J β) (upperComparison_skCoeffOn e β) t g g')
        (fun σ τ => (hamCov (kacCoeff J β) σ σ - hamCov (upperComparison_skCoeffOn e β) σ σ) -
          (hamCov (kacCoeff J β) σ τ - hamCov (upperComparison_skCoeffOn e β) σ τ))
        ∂(stdGaussian (SKPairs (Fintype.card Λ))) ∂(stdGaussian (Λ × Λ)))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hderiv t ht).hasDerivWithinAt
    · refine mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (integral_nonpos fun g => integral_nonpos fun g' => ?_)
      exact upperComparison_gibbsPair_nonpos _ _ (upperComparison_gap_nonpos J hJ hpsd β e)
  have h := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  rwa [upperComparison_interp_one, upperComparison_interp_zero] at h

/-! ## The upper comparison -/

/-- For a positive semidefinite coupling profile on `N` sites and every `β`,
`p_L(β; J) ≤ p_{N,β} ≤ P`, given Gaussian interpolation and Guerra's bound for `P`. -/
theorem prop_2_2_of_interp (hGI : GaussianInterpolation) {Λ : Type} [AddCommGroup Λ] [Fintype Λ]
    [DecidableEq Λ] (J : Λ → ℝ) (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J)
    (β P : ℝ) (hG : GuerraBound β P) :
    kacPressure J β ≤ skPressure (Fintype.card Λ) β ∧ skPressure (Fintype.card Λ) β ≤ P := by
  refine ⟨?_, hG _ Fintype.card_pos⟩
  unfold kacPressure skPressure
  rw [← upperComparison_transport (Fintype.equivFin Λ) β]
  exact mul_le_mul_of_nonneg_left (upperComparison_freeEnergy_le hGI J hJ hpsd β _)
    (by positivity)

end KacSpinGlass
