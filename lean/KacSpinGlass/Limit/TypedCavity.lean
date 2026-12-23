-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.TypedCavityAux

/-!
# The one-site cavity step for replicas with their own inverse temperatures

All replicas have the same disorder, and the replica `i` has the inverse temperature `b i`.

* `typedMoment_cut_le`: for a nonnegative function of `n` replicas that does not depend on the spins
  at `U`, the moment without the bonds at `U` is at most `exp (n B² / 2)` times the full moment, if
  `|b i| ≤ B`.
* `typed_cavity_approx`: a moment with spins at `U` is, up to an error of order `1/√m`, a moment for
  the system without the bonds at `U`. The spins are replaced by the Gaussian average `typedGauss`
  of the cavity ratio, for the exact covariance `cutCov` of the cavity fields of the displayed
  replicas and of `m` auxiliary replicas for each of them.
* `typedGauss_continuousOn`, `typedGauss_bounded`: continuity and boundedness of this average on the
  covariance matrices with bounded diagonal.

The definitions are in `TypedCavityDefs`, the exact identity for a fixed disorder is in
`TypedCavityReduce`, the auxiliary replicas are in `TypedCavityAux`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Removing the bonds at a site costs at most a constant factor for nonnegative observables that do
not depend on the spins at this site. -/
theorem typedMoment_cut_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ}
    (hW : IsBondMatrix W) {b : ι → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B) (U : Λ)
    {f : (ι → Λ → Bool) → ℝ} (hf₀ : ∀ σ, 0 ≤ f σ) (hf : SiteFree U f) :
    typedMoment (cutSite W U) b f ≤
      Real.exp (Fintype.card ι * B ^ 2 / 2) * typedMoment W b f := by
  set c := Real.exp (B ^ 2 / 2)
  have hc : 0 < c := Real.exp_pos _
  have hM : 0 ≤ typedMoment (cutSite W U) b f :=
    integral_nonneg fun g => typedCav_avg_nonneg _ hf₀
  have hi (a : ι) := (typedCav_mul_Z_le b U hW a hf₀).1.const_mul (1 / c)
  have hr := typedCav_const_integrable (fun i => bondCoeff (cutSite W U) (b i)) f
  have h := integral_mono ((hr.const_mul (1 + (Fintype.card ι : ℝ))).sub
      (integrable_finsetSum Finset.univ fun a _ => hi a))
    ((typedCav_const_integrable (fun i => bondCoeff W (b i)) f).const_mul (c ^ Fintype.card ι))
    fun g => typedCav_ge b U hf hf₀ hc g
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hr.const_mul _) (integrable_finsetSum Finset.univ fun a _ => hi a),
    integral_finsetSum Finset.univ fun a _ => hi a, integral_const_mul, integral_const_mul] at h
  change (1 + (Fintype.card ι : ℝ)) * typedMoment (cutSite W U) b f - _ ≤
    _ * typedMoment W b f at h
  have hs (a : ι) : ∫ g, 1 / c * (typedAvg (typedCavHam W b U g) f * bondZ W (b a) U g)
      ∂stdGaussian (Λ × Λ) ≤ typedMoment (cutSite W U) b f := by
    have hq : b a ^ 2 ≤ B ^ 2 := sq_le_sq.mpr ((hb a).trans (le_abs_self B))
    have h₁ : Real.exp (b a ^ 2 / 2) ≤ c := Real.exp_le_exp.mpr (by linarith)
    rw [integral_const_mul, one_div, inv_mul_le_iff₀ hc]
    exact (typedCav_mul_Z_le b U hW a hf₀).2.trans (mul_le_mul_of_nonneg_right h₁ hM)
  have hs' := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hs a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs'
  have hp : c ^ Fintype.card ι = Real.exp (Fintype.card ι * B ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hp] at h
  linarith

/-- **The typed cavity step**, with the exact covariance of the field and `m` auxiliary replicas for
each displayed one. The constant does not depend on the system. -/
theorem typed_cavity_approx (A : Finset ι) (B : ℝ) :
    ∃ C : ℝ, ∀ b : ι → ℝ, (∀ i, |b i| ≤ B) → ∀ m : ℕ, 1 ≤ m →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ), IsBondMatrix W → ∀ (U : Λ)
        (f : (ι → Λ → Bool) → ℝ), (∀ σ, |f σ| ≤ 1) → SiteFree U f →
      |typedMoment W b (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) -
        typedMoment (cutSite W U) (auxBeta b m) (fun τ =>
          f (fun a => τ (.inl a)) * typedGauss m A (cutCov W U (auxBeta b m) τ))|
        ≤ C / Real.sqrt m :=
  ⟨Fintype.card ι * momBound B (Fintype.card ι) 2, fun b hb _ hm _ _ _ _ hW U _ hf₁ hf =>
    typedCav_aux b U A hW hm hb hf₁ hf⟩

/-- A bound of the variances, written as a square. -/
theorem typedCav_le_sqrt_sq (B : ℝ) : B ≤ Real.sqrt (max B 0) ^ 2 := by
  rw [Real.sq_sqrt (le_max_right B 0)]
  exact le_max_left B 0

theorem typedGauss_continuousOn (m : ℕ) (A : Finset ι) (B : ℝ) :
    ContinuousOn (typedGauss m A) {C | C.PosSemidef ∧ ∀ i, C i i ≤ B} :=
  (typedCav_gauss_continuousOn A (Real.sqrt (max B 0))).mono fun _ hC =>
    ⟨hC.1, fun i => (hC.2 i).trans (typedCav_le_sqrt_sq B)⟩

theorem typedGauss_bounded (A : Finset ι) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (C : Matrix (ι ⊕ ι × Fin m) (ι ⊕ ι × Fin m) ℝ), C.PosSemidef →
      (∀ i, C i i ≤ B) → |typedGauss m A C| ≤ K :=
  ⟨momBound (Real.sqrt (max B 0)) (Fintype.card ι) 1, by unfold momBound; positivity,
    fun _ _ hC hd => typedCav_gauss_abs_le A hC fun i => (hd i).trans (typedCav_le_sqrt_sq B)⟩

end KacSpinGlass.Limit
