-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Limit.CavityReduce

/-!
# Removing one site from the Hamiltonian of a general matrix of bonds

* `bondHam_split`: `H(σ) = H⁻(σ) + σ_U z(σ) + c`, where `H⁻` is the Hamiltonian of `cutSite W U`,
  `z = gaussHam (bondField W β U) g` is the cavity field, which does not depend on `σ_U`, and `c`
  does not depend on `σ`.
* `bondField_cov`: the covariance of the cavity field is `β² ∑_{y ≠ U} W U y σ_y τ_y`.
* `bond_eq_cut`: a Gibbs average with the spins at `U` is a ratio of averages for `cutSite W U`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {Λ : Type} [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ) (U : Λ)

/-! ## The splitting of the Hamiltonian -/

theorem bondCoeff_cut (σ : Λ → Bool) (p : Λ × Λ) :
    bondCoeff (cutSite W U) β σ p = if p.1 = U ∨ p.2 = U then 0 else bondCoeff W β σ p := by
  unfold bondCoeff cutSite
  split_ifs <;> simp

/-- Coefficients of the cavity field at `U`: the bonds between `U` and the other sites, without
the spin at `U`. -/
noncomputable def bondField : (Λ → Bool) → Λ × Λ → ℝ := fun σ p =>
  if p.1 = U then (if p.2 = U then 0 else β * Real.sqrt (W U p.2 / 2) * spin (σ p.2))
  else if p.2 = U then β * Real.sqrt (W p.1 U / 2) * spin (σ p.1) else 0

theorem bondCoeff_split (σ : Λ → Bool) (p : Λ × Λ) :
    bondCoeff W β σ p = bondCoeff (cutSite W U) β σ p + spin (σ U) * bondField W β U σ p +
      if p = (U, U) then β * Real.sqrt (W U U / 2) else 0 := by
  rw [bondCoeff_cut]
  obtain ⟨x, y⟩ := p
  have hs := spin_mul_self (σ U)
  by_cases hx : x = U <;> by_cases hy : y = U
  · subst hx hy
    simp [bondCoeff, bondField, mul_assoc, hs]
  · subst hx
    simp [bondCoeff, bondField, hy]
    ring
  · subst hy
    simp [bondCoeff, bondField, hx]
    ring
  · simp [bondField, hx, hy]

theorem bondCut_zero (σ : Λ → Bool) (p : Λ × Λ) (hp : ¬awayFrom U p) :
    bondCoeff (cutSite W U) β σ p = 0 := by
  have h : p.1 = U ∨ p.2 = U := by
    unfold awayFrom at hp
    tauto
  simp [bondCoeff_cut, h]

theorem bondField_zero (σ : Λ → Bool) (p : Λ × Λ) (hp : awayFrom U p) :
    bondField W β U σ p = 0 := by
  simp [bondField, hp.1, hp.2]

/-- Two configurations that agree away from `U` have the same coefficients without `U`. -/
theorem bondCut_congr {σ τ : Λ → Bool} (h : ∀ x, x ≠ U → σ x = τ x) :
    bondCoeff (cutSite W U) β σ = bondCoeff (cutSite W U) β τ := by
  funext p
  by_cases hp : awayFrom U p
  · simp [bondCoeff, h _ hp.1, h _ hp.2]
  · rw [bondCut_zero W β U σ p hp, bondCut_zero W β U τ p hp]

theorem bondField_congr {σ τ : Λ → Bool} (h : ∀ x, x ≠ U → σ x = τ x) :
    bondField W β U σ = bondField W β U τ := by
  funext p
  unfold bondField
  split_ifs with h₁ h₂ h₂
  · rfl
  · rw [h _ h₂]
  · rw [h _ h₁]
  · rfl

variable [Fintype Λ]

/-- **The splitting at the site `U`**: `H(σ) = H⁻(σ) + σ_U z(σ) + c`. -/
theorem bondHam_split (g : Λ × Λ → ℝ) :
    gaussHam (bondCoeff W β) g = fun σ => gaussHam (bondCoeff (cutSite W U) β) g σ +
      spin (σ U) * gaussHam (bondField W β U) g σ + β * Real.sqrt (W U U / 2) * g (U, U) := by
  funext σ
  simp only [gaussHam, bondCoeff_split W β U, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]

/-- The cavity field uses only the disorder of the bonds at `U`. -/
theorem bondField_ham_congr {g g' : Λ × Λ → ℝ} (h : ∀ p, ¬awayFrom U p → g p = g' p) :
    gaussHam (bondField W β U) g = gaussHam (bondField W β U) g' :=
  gaussHam_congr _ (fun p => ¬awayFrom U p)
    (fun σ p hp => bondField_zero W β U σ p (not_not.mp hp)) h

/-! ## The covariance of the cavity field -/

/-- The cavity overlap `∑_{y ≠ U} W U y σ_y τ_y`. -/
noncomputable def bondOverlap (σ τ : Λ → Bool) : ℝ :=
  ∑ y, if y = U then 0 else W U y * (spin (σ y) * spin (τ y))

variable {W}

theorem bondField_mul (hW : IsBondMatrix W) (σ τ : Λ → Bool) (p : Λ × Λ) :
    bondField W β U σ p * bondField W β U τ p =
      (if p.1 = U then β ^ 2 / 2 *
        (if p.2 = U then 0 else W U p.2 * (spin (σ p.2) * spin (τ p.2))) else 0) +
      (if p.2 = U then β ^ 2 / 2 *
        (if p.1 = U then 0 else W U p.1 * (spin (σ p.1) * spin (τ p.1))) else 0) := by
  have h (x : Λ) : Real.sqrt (W U x / 2) * Real.sqrt (W U x / 2) = W U x / 2 :=
    Real.mul_self_sqrt (div_nonneg (hW.nonneg U x) zero_le_two)
  by_cases h₁ : p.1 = U <;> by_cases h₂ : p.2 = U
  · simp [bondField, h₁, h₂]
  · simp only [bondField, h₁, h₂, ite_true, ite_false, add_zero]
    linear_combination (β ^ 2 * spin (σ p.2) * spin (τ p.2)) * h p.2
  · simp only [bondField, h₁, h₂, ite_true, ite_false, zero_add]
    rw [hW.symm p.1 U]
    linear_combination (β ^ 2 * spin (σ p.1) * spin (τ p.1)) * h p.1
  · simp [bondField, h₁, h₂]

/-- **The covariance of the cavity field.** -/
theorem bondField_cov (hW : IsBondMatrix W) (σ τ : Λ → Bool) :
    ∑ p, bondField W β U σ p * bondField W β U τ p = β ^ 2 * bondOverlap W U σ τ := by
  simp_rw [bondField_mul β U hW, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun x y => if x = U then β ^ 2 / 2 *
    (if y = U then 0 else W U y * (spin (σ y) * spin (τ y))) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  unfold bondOverlap
  ring

theorem bondOverlap_eq (σ τ : Λ → Bool) :
    bondOverlap W U σ τ =
      (∑ y, W U y * (spin (σ y) * spin (τ y))) - W U U * (spin (σ U) * spin (τ U)) := by
  have h (y : Λ) : (if y = U then 0 else W U y * (spin (σ y) * spin (τ y))) =
      W U y * (spin (σ y) * spin (τ y)) -
        if y = U then W U U * (spin (σ U) * spin (τ U)) else 0 := by
    split_ifs with hy
    · simp [hy]
    · ring
  simp only [bondOverlap, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem bondOverlap_self (σ : Λ → Bool) : bondOverlap W U σ σ = (∑ y, W U y) - W U U := by
  rw [bondOverlap_eq]
  simp only [spin_mul_self, mul_one]

theorem bondOverlap_self_le (hW : IsBondMatrix W) (σ : Λ → Bool) : bondOverlap W U σ σ ≤ 1 := by
  rw [bondOverlap_self]
  linarith [hW.row_le U, hW.nonneg U U]

/-- The cavity overlap does not depend on the spins at `U`. -/
theorem bondOverlap_congr {σ σ' τ τ' : Λ → Bool} (h : ∀ x, x ≠ U → σ x = σ' x)
    (h' : ∀ x, x ≠ U → τ x = τ' x) : bondOverlap W U σ τ = bondOverlap W U σ' τ' := by
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rfl
  · rw [h y hy, h' y hy]

theorem bondField_var_le (hW : IsBondMatrix W) (σ : Λ → Bool) :
    ∑ p, bondField W β U σ p ^ 2 ≤ β ^ 2 := by
  have h := bondField_cov β U hW σ σ
  simp only [sq (bondField _ _ _ _ _), h]
  exact mul_le_of_le_one_right (sq_nonneg β) (bondOverlap_self_le U hW σ)

/-! ## The exact identity -/

variable (W)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bondCut_flip (g : Λ × Λ → ℝ) (b : Bool) (σ : Λ → Bool) :
    gaussHam (bondCoeff (cutSite W U) β) g (flipAt U b σ) =
      gaussHam (bondCoeff (cutSite W U) β) g σ := by
  unfold gaussHam
  rw [bondCut_congr W β U fun x hx => flipAt_ne U hx b σ]

theorem bondField_flip (g : Λ × Λ → ℝ) (b : Bool) (σ : Λ → Bool) :
    gaussHam (bondField W β U) g (flipAt U b σ) = gaussHam (bondField W β U) g σ := by
  unfold gaussHam
  rw [bondField_congr W β U fun x hx => flipAt_ne U hx b σ]

variable {U}

/-- The average over the free spins at `U`. -/
theorem bondCut_average (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ}
    (hf : SiteFree U f) :
    gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι (fun σ => (f σ * ∏ a ∈ A, spin (σ a U)) *
        ∏ a, Real.exp (spin (σ a U) * gaussHam (bondField W β U) g (σ a))) =
      gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι
        (fun σ => f σ * cavNum A fun a => gaussHam (bondField W β U) g (σ a)) := by
  let φ := fun (a : ι) (σ : Λ → Bool) => (if a ∈ A then spin (σ U) else 1) *
    Real.exp (spin (σ U) * gaussHam (bondField W β U) g σ)
  have h₁ (σ : ι → Λ → Bool) : (f σ * ∏ a ∈ A, spin (σ a U)) *
      ∏ a, Real.exp (spin (σ a U) * gaussHam (bondField W β U) g (σ a)) =
        f σ * ∏ a, φ a (σ a) := by
    simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    ring
  have h₂ (σ : ι → Λ → Bool) (a : ι) : (φ a (σ a) + φ a (flipAt U true (σ a))) / 2 =
      if a ∈ A then Real.sinh (gaussHam (bondField W β U) g (σ a))
        else Real.cosh (gaussHam (bondField W β U) g (σ a)) := by
    simp only [φ, bondField_flip, flipAt_self, Bool.true_xor]
    exact spin_average (a ∈ A) (σ a U) _
  simp_rw [h₁]
  rw [gibbsAvg_flip _ U (bondCut_flip W β U g) f
    (fun b σ => hf _ _ fun a x hx => flipAt_ne U hx (b a) (σ a)) φ]
  simp_rw [h₂]
  rfl

/-- The normalization `⟨cosh z⟩⁻`. -/
noncomputable def bondZ (W : Λ → Λ → ℝ) (β : ℝ) (U : Λ) (g : Λ × Λ → ℝ) : ℝ :=
  gibbsOne (gaussHam (bondCoeff (cutSite W U) β) g) fun σ =>
    Real.cosh (gaussHam (bondField W β U) g σ)

theorem bondZ_ge (g : Λ × Λ → ℝ) : 1 ≤ bondZ W β U g := by
  rw [bondZ, ← gibbsOne_const (gaussHam (bondCoeff (cutSite W U) β) g) 1]
  exact gibbsOne_mono _ fun σ => Real.one_le_cosh _

theorem bondZ_eq (g : Λ × Λ → ℝ) :
    gibbsOne (gaussHam (bondCoeff (cutSite W U) β) g)
      (fun σ => Real.exp (spin (σ U) * gaussHam (bondField W β U) g σ)) = bondZ W β U g := by
  have h := bondCut_average W β (ι := Unit) (U := U) g ∅ (f := fun _ => 1) fun _ _ _ => rfl
  rw [bondZ, gibbsOne_eq, gibbsOne_eq]
  simpa [cavNum] using h

/-- **The exact identity**: a Gibbs average with the spins at `U` is a ratio of averages for the
system without `U`. -/
theorem bond_eq_cut (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ} (hf : SiteFree U f) :
    gibbsAvg (gaussHam (bondCoeff W β) g) ι (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) =
      gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι
        (fun σ => f σ * cavNum A fun a => gaussHam (bondField W β U) g (σ a)) /
      bondZ W β U g ^ Fintype.card ι := by
  rw [bondHam_split W β U g, gibbsAvg_add_const, gibbsAvg_add_ham, bondCut_average W β g A hf,
    bondZ_eq]

end KacSpinGlass.Limit
