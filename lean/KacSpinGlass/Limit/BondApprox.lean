-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Limit.BondTransfer
public import KacSpinGlass.Limit.CavityDefs

/-!
# The one-site cavity step for a general matrix of bonds

* `bondMoment_cut_le`: for a nonnegative function of the replicas that does not depend on the spins
  at `U`, the moment without the bonds at `U` is at most `exp(|ι| β²/2)` times the full moment.
* `bond_cavity_approx`: for systems with the finite-volume inputs `BondInputs`, the joint moments of
  the overlaps of `n` replicas in the window, of a bounded function `f` of these replicas that does
  not depend on the spins at a site `U` of the window, and of the spins at `U` are, up to
  `C/√m + o(1)` and uniformly in `U` and `f`, the moments of `T(R) · f · cavGauss n m A (β² R)` for
  the system without the bonds at `U`, where `R` is the overlap matrix of the `n` displayed and `m`
  auxiliary replicas.

The steps are those for the Kac model: the spins at `U` are taken out of the overlaps (`fixAt`), the
exact identity and the auxiliary replicas give the Gaussian average with the cavity covariance
(`bond_aux`), and this covariance is replaced by `β² R` with the cavity synchronization and the
transfer bound (`bondCov_error`). The diagonal of the cavity covariance is `β²` times the row sum at
`U` without the diagonal bond, so it is close to `β²` by the conditions on the rows and on the
single bonds.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The transfer bound -/

/-- Removing the bonds at a site costs at most a constant factor for nonnegative observables that do
not depend on the spins at this site. -/
theorem bondMoment_cut_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ}
    (hW : IsBondMatrix W) (β : ℝ) (U : Λ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → Λ → Bool) → ℝ} (hf₀ : ∀ σ, 0 ≤ f σ) (hf : SiteFree U f) :
    bondMoment (cutSite W U) β ι f ≤
      Real.exp (Fintype.card ι * β ^ 2 / 2) * bondMoment W β ι f := by
  set c := Real.exp (β ^ 2 / 2)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨hi, hb⟩ := bondCut_mul_Z_le β U hW hf₀
  have hr := gibbs_const_integrable (bondCoeff (cutSite W U) β) f
  have h := integral_mono ((hr.const_mul (1 + (Fintype.card ι : ℝ))).sub
      (hi.const_mul (Fintype.card ι / c)))
    ((gibbs_const_integrable (bondCoeff W β) f).const_mul (c ^ Fintype.card ι))
    fun g => bond_ge β U hf hf₀ hc g
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hr.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  change (1 + (Fintype.card ι : ℝ)) * bondMoment (cutSite W U) β ι f - _ ≤
    _ * bondMoment W β ι f at h
  have hb' := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (Fintype.card ι : ℝ) / c by positivity)
  have he : (Fintype.card ι : ℝ) / c * (c * bondMoment (cutSite W U) β ι f) =
      Fintype.card ι * bondMoment (cutSite W U) β ι f := by
    field_simp
  have hp : c ^ Fintype.card ι = Real.exp (Fintype.card ι * β ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hb'
  rw [hp] at h
  linarith

/-! ## The cavity covariance and the overlaps of the window -/

section Cov

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ} (β : ℝ) (U : Λ) (D : Finset Λ)
  {ι : Type} [Fintype ι]

theorem bondCov_mem (hW : IsBondMatrix W) (τ : ι → Λ → Bool) : bondCov W β U τ ∈ covSet ι β := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← bondCov_gram β U hW]
    exact gramOf_posSemidef _
  · exact mul_le_of_le_one_right (sq_nonneg β) (bondOverlap_self_le U hW (τ i))

variable [DecidableEq ι]

/-- The cavity synchronization for two replicas out of a larger family. For equal replicas it is the
condition on the row sum at `U`. -/
theorem bond_pair_sync (hW : IsBondMatrix W) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1) (hU : U ∈ D)
    (hr : 1 - η ≤ ∑ y, W U y)
    (hc : bondMoment W β (Fin 2) (fun σ =>
      (∑ y, W U y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η)
    (i j : ι) :
    bondMoment W β ι (fun τ => (∑ y, W U y * (spin (τ i y) * spin (τ j y)) -
      overlapMatrix D τ i j) ^ 2) ≤ η := by
  by_cases hij : i = j
  · subst hij
    simp only [spin_mul_self, mul_one, overlapMatrix, overlap_self D hU]
    rw [bondRule_const]
    nlinarith [hW.row_le U]
  · have he : Function.Injective ![i, j] := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]
    exact (bondRule_marginal W β ι he fun σ =>
      (∑ y, W U y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2).trans_le hc

omit [Fintype ι] [DecidableEq ι] in
/-- The cavity overlap against the window overlap with the spins at `U` fixed. -/
theorem bondOverlap_fix_sq (hW : IsBondMatrix W) {η : ℝ} (hη : η ≤ 1)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : W U U ≤ η) (τ : ι → Λ → Bool) (i j : ι) :
    (bondOverlap W U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2 ≤
      2 * (∑ y, W U y * (spin (τ i y) * spin (τ j y)) - overlapMatrix D τ i j) ^ 2 +
        18 * η := by
  rw [bondOverlap_eq]
  set q := ∑ y, W U y * (spin (τ i y) * spin (τ j y))
  have hη₀ : 0 ≤ η := (hW.nonneg U U).trans h0
  have h₁ := (overlap_fix U D τ i j).trans (mul_le_mul_of_nonneg_left hD zero_le_two)
  have h₂ : |W U U * (spin (τ i U) * spin (τ j U))| ≤ η := by
    rw [abs_mul, ident_abs_spin_mul, mul_one, abs_of_nonneg (hW.nonneg U U)]
    exact h0
  set r := overlapMatrix D τ i j
  set r' := overlapMatrix D (fixAt U τ) i j
  set t := W U U * (spin (τ i U) * spin (τ j U))
  have h₃ : |r - r' - t| ≤ 3 * η := by
    refine (abs_sub _ _).trans ?_
    linarith
  have h₄ : (r - r' - t) ^ 2 ≤ 9 * η := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h
    nlinarith
  have h₅ : q - t - r' = (q - r) + (r - r' - t) := by ring
  rw [h₅]
  nlinarith [sq_nonneg ((q - r) - (r - r' - t))]

/-- One entry of the covariance error, before the spins at `U` are put back into the overlaps. -/
theorem bondCov_fix_error (hW : IsBondMatrix W) {η : ℝ} (hη : η ≤ 1) (hU : U ∈ D)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : W U U ≤ η) (hr : 1 - η ≤ ∑ y, W U y)
    (hc : bondMoment W β (Fin 2) (fun σ =>
      (∑ y, W U y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η) (i j : ι) :
    bondMoment (cutSite W U) β ι (fun τ =>
        (bondOverlap W U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2) ≤
      Real.exp (Fintype.card ι * β ^ 2 / 2) * (20 * η) := by
  have hη₀ : 0 ≤ η := (hW.nonneg U U).trans h0
  have hw : SiteFree U fun τ : ι → Λ → Bool =>
      (bondOverlap W U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2 := by
    intro σ σ' h
    simp only [bondOverlap_congr U (h i) (h j), fixAt_eq U h]
  refine (bondMoment_cut_le hW β U (fun σ => sq_nonneg _) hw).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (bondRule_mono W β ι fun τ => bondOverlap_fix_sq U D hW hη hD h0 τ i j).trans ?_
  rw [bondRule_add, bondRule_const_mul, bondRule_const]
  linarith [bond_pair_sync β U D hW hη₀ hη hU hr hc i j]

/-- **The covariance error**: the mean squared distance of the cavity covariance from `β²` times
the overlap matrix, for the system without the bonds at `U`. -/
theorem bondCov_error (hW : IsBondMatrix W) {η : ℝ} (hη : η ≤ 1) (hU : U ∈ D)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : W U U ≤ η) (hr : 1 - η ≤ ∑ y, W U y)
    (hc : bondMoment W β (Fin 2) (fun σ =>
      (∑ y, W U y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η) :
    bondMoment (cutSite W U) β ι (fun τ => ∑ i, ∑ j,
      (bondCov W β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) ≤
        covConst β (Fintype.card ι) * η := by
  set E := Real.exp (Fintype.card ι * β ^ 2 / 2)
  have h₂ (i j : ι) (τ : ι → Λ → Bool) :
      (bondCov W β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2 ≤ 2 * β ^ 4 *
        (bondOverlap W U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2 + 8 * β ^ 4 * η := by
    have h₃ := overlap_fix_sq U D τ i j hD hη
    simp only [bondCov]
    set q := bondOverlap W U (τ i) (τ j)
    set r := overlapMatrix D τ i j
    set r' := overlapMatrix D (fixAt U τ) i j
    have h₄ : (q - r) ^ 2 ≤ 2 * (q - r') ^ 2 + 8 * η := by
      nlinarith [sq_nonneg ((q - r') + (r - r'))]
    calc (β ^ 2 * q - β ^ 2 * r) ^ 2 = β ^ 4 * (q - r) ^ 2 := by ring
      _ ≤ β ^ 4 * (2 * (q - r') ^ 2 + 8 * η) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := by ring
  have h₅ (i j : ι) : bondMoment (cutSite W U) β ι
      (fun τ => (bondCov W β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) ≤
        β ^ 4 * (40 * E + 8) * η := by
    refine (bondRule_mono _ β ι (h₂ i j)).trans ?_
    rw [bondRule_add, bondRule_const_mul, bondRule_const]
    have := mul_le_mul_of_nonneg_left (bondCov_fix_error β U D hW hη hU hD h0 hr hc i j)
      (show 0 ≤ 2 * β ^ 4 by positivity)
    linarith
  simp_rw [bondRule_sum]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, β ^ 4 * (40 * E + 8) * η :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₅ i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, covConst]
        ring

end Cov

/-! ## The cavity step -/

section Main

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ} {β : ℝ} {U : Λ} {D : Finset Λ}
  {n m : ℕ} (A : Finset (Fin n))

/-- The replacement of the cavity covariance by `β² R`, and of the fixed spins at `U`, with a
further factor `f` of absolute value at most `1`. -/
theorem bond_replace (hW : IsBondMatrix W) {T : (Fin n → Fin n → ℝ) → ℝ}
    {f : (Fin n → Λ → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) {δ B ε C : ℝ}
    (hB : ∀ M, ‖M‖ ≤ 1 → |T M| ≤ B)
    (hT : ∀ σ : Fin n → Λ → Bool,
      |T (overlapMatrix D σ) - T (overlapMatrix D (fixAt U σ))| ≤ δ)
    (hG : ∀ M ∈ covSet (Fin n ⊕ Fin m) β, ∀ M' ∈ covSet (Fin n ⊕ Fin m) β,
      |cavGauss n m A (Matrix.of M) - cavGauss n m A (Matrix.of M')| ≤
        ε + C * ∑ i, ∑ j, (M i j - M' i j) ^ 2) :
    |bondMoment (cutSite W U) β (Fin n ⊕ Fin m) (fun τ =>
          T (overlapMatrix D (fixAt U fun a => τ (.inl a))) * f (fun a => τ (.inl a)) *
            cavGauss n m A (Matrix.of (bondCov W β U τ))) -
        bondMoment (cutSite W U) β (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) * f (fun a => τ (.inl a)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j))| ≤
      B * ε + δ * momBound β n 1 + B * C * bondMoment (cutSite W U) β (Fin n ⊕ Fin m) (fun τ =>
        ∑ i, ∑ j, (bondCov W β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) := by
  rw [← bondRule_const (cutSite W U) β (Fin n ⊕ Fin m) (B * ε + δ * momBound β n 1),
    ← bondRule_const_mul, ← bondRule_add]
  refine bondRule_abs_sub_le _ β _ fun τ => ?_
  have hmem := overlap_mem β D τ
  have h₁ := hG _ (bondCov_mem β U hW τ) _ hmem
  have h₂ : |cavGauss n m A (Matrix.of fun i j => β ^ 2 * overlapMatrix D τ i j)| ≤
      momBound β n 1 := cavGauss_abs_le A hmem.1 hmem.2
  have h₃ := hT fun a => τ (.inl a)
  have h₄ := hB _ (overlapMatrix_norm_le D (fixAt U fun a => τ (.inl a)))
  have h₅ := mul_sub_mul_abs_le h₃ h₄ h₁ h₂
  have h₆ := mul_le_mul (hf fun a => τ (.inl a)) h₅ (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h₆
  refine le_of_eq_of_le (congrArg abs ?_) (h₆.trans_eq ?_)
  · change _ - T (overlapMatrix D fun a => τ (.inl a)) * _ * _ = _
    ring_nf
    rfl
  · ring

/-- The first step: the spins at `U` are taken out of the overlaps. -/
theorem bond_fix_step {T : (Fin n → Fin n → ℝ) → ℝ} {f : (Fin n → Λ → Bool) → ℝ}
    (hf : ∀ σ, |f σ| ≤ 1) {δ : ℝ} (hT : ∀ σ : Fin n → Λ → Bool,
      |T (overlapMatrix D σ) - T (overlapMatrix D (fixAt U σ))| ≤ δ) :
    |bondMoment W β (Fin n) (fun σ => T (overlapMatrix D σ) * f σ * ∏ a ∈ A, spin (σ a U)) -
      bondMoment W β (Fin n) (fun σ =>
        T (overlapMatrix D (fixAt U σ)) * f σ * ∏ a ∈ A, spin (σ a U))| ≤ δ := by
  refine bondRule_abs_sub_le_const W β (Fin n) fun σ => ?_
  have hs : |∏ a ∈ A, spin (σ a U)| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun a _ => chaos_abs_spin _
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, hs, mul_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf σ)).trans (hT σ)

/-- The cavity step for one system, with all errors in terms of a small number `η`. -/
theorem bond_cavity_bound (hW : IsBondMatrix W) (hm : 1 ≤ m) {T : (Fin n → Fin n → ℝ) → ℝ}
    {f : (Fin n → Λ → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (hfU : SiteFree U f)
    {B ε₁ C₁ ε₂ C₂ η : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : ∀ M, ‖M‖ ≤ 1 → |T M| ≤ B)
    (hT : ∀ M M', ‖M‖ ≤ 1 → ‖M'‖ ≤ 1 → |T M - T M'| ≤ ε₁ + C₁ * dist M M' ^ 2)
    (hG : ∀ M ∈ covSet (Fin n ⊕ Fin m) β, ∀ M' ∈ covSet (Fin n ⊕ Fin m) β,
      |cavGauss n m A (Matrix.of M) - cavGauss n m A (Matrix.of M')| ≤
        ε₂ + C₂ * ∑ i, ∑ j, (M i j - M' i j) ^ 2)
    (hη : η ≤ 1) (hU : U ∈ D) (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : W U U ≤ η)
    (hr : 1 - η ≤ ∑ y, W U y)
    (hc : bondMoment W β (Fin 2) (fun σ =>
      (∑ y, W U y * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η) :
    |bondMoment W β (Fin n) (fun σ => T (overlapMatrix D σ) * f σ * ∏ a ∈ A, spin (σ a U)) -
        bondMoment (cutSite W U) β (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) * f (fun a => τ (.inl a)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j))| ≤
      auxConst β B n / Real.sqrt m + ((1 + momBound β n 1) * ε₁ + B * ε₂) +
        ((1 + momBound β n 1) * (C₁ * (4 * n ^ 2)) + B * C₂ * covConst β (n + m)) * η := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hδ := test_fix U hC₁ hT D hD hη
  let F := fun σ : Fin n → Λ → Bool => T (overlapMatrix D (fixAt U σ)) * f σ
  have hF : SiteFree U F := fun σ σ' h => by simp only [F, fixAt_eq U h, hfU σ σ' h]
  have hFB (σ) : |F σ| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf σ)).trans
      (hB _ (overlapMatrix_norm_le D (fixAt U σ)))
  have h₁ := bond_fix_step (W := W) (β := β) A hf hδ
  have h₂ := bond_aux β U A hW hm hF hFB
  have h₃ := bond_replace A hW hf hB hδ hG
  have h₄ := bondCov_error (ι := Fin n ⊕ Fin m) β U D hW hη hU hD h0 hr hc
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hB₀ hC₂)
  have h₆ := (abs_sub_le _ _ _).trans
    (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃)))
  refine h₆.trans ?_
  linarith

end Main

/-- **The one-site cavity step.** `f` is a further bounded observable of the `n` displayed replicas
that does not depend on the spins at the site `U`. -/
theorem bond_cavity_approx {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
    [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}
    (h : BondInputs β Cons W D) (n : ℕ) (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ)
    (hT : Continuous T) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ U ∈ D k,
      ∀ f : (Fin n → Λ k → Bool) → ℝ, (∀ σ, |f σ| ≤ 1) → SiteFree U f →
      |bondMoment (W k) β (Fin n)
          (fun σ => T (overlapMatrix (D k) σ) * f σ * ∏ a ∈ A, spin (σ a U)) -
        bondMoment (cutSite (W k) U) β (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) * f (fun a => τ (.inl a)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j))| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).exists_bound_of_continuousOn
    hT.continuousOn
  have hB' : ∀ M : Fin n → Fin n → ℝ, ‖M‖ ≤ 1 → |T M| ≤ B := fun M hM =>
    hB M (mem_closedBall_zero_iff.mpr hM)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB' 0 (by simp))
  have hK : 0 ≤ momBound β n 1 := by unfold momBound; positivity
  refine ⟨auxConst β B n, fun m hm ε hε => ?_⟩
  obtain ⟨C₁, hC₁, hT₁⟩ := ident_unif_quadratic T hT
    (show 0 < ε / (3 * (1 + momBound β n 1)) by positivity)
  obtain ⟨C₂, hC₂, hG⟩ := cavGauss_unif n m A β (show 0 < ε / (3 * (B + 1)) by positivity)
  set V := (1 + momBound β n 1) * (C₁ * (4 * n ^ 2)) + B * C₂ * covConst β (n + m)
  have hV : 0 ≤ V := by unfold V covConst; positivity
  set η := min 1 (ε / (3 * (V + 1)))
  have hη : 0 < η := by positivity
  filter_upwards [h.bonds, h.full η hη, h.range η hη, h.window.eventually_ge_atTop η⁻¹,
    h.cavity η hη] with k hW hr h0 hw hc U hU f hf hfU
  have hcard : ((D k).card : ℝ)⁻¹ ≤ η := inv_le_of_inv_le₀ hη hw
  refine (bond_cavity_bound A hW hm hf hfU hC₁ hC₂ hB' hT₁ hG (min_le_left _ _) hU hcard (h0 U U)
    (hr U hU) (hc U hU)).trans ?_
  have e₁ : (1 + momBound β n 1) * (ε / (3 * (1 + momBound β n 1))) = ε / 3 := by field_simp
  have e₂ : B * (ε / (3 * (B + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e₃ : V * η ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hV).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end KacSpinGlass.Limit
