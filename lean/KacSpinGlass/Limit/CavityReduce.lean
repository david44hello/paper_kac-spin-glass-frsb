-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityCont
public import KacSpinGlass.Limit.CavityDecouple
public import KacSpinGlass.Proofs.FiniteAlgebra

/-!
# Removing one site from the Kac Hamiltonian

* `ham_split`: `H(σ) = H⁻(σ) + σ_U z(σ) + c`, where `H⁻` is the Hamiltonian without the bonds at
  `U`, `z = gaussHam (fieldCoeff J β U) g` is the cavity field, which does not depend on `σ_U`, and
  `c` does not depend on `σ`.
* `field_cov`: the covariance of the cavity field is
  `β² ∑_{y ≠ U} J(U - y) σ_y τ_y`.
* `kac_eq_red`: a Gibbs average with the spins at `U` is a ratio of reduced Gibbs averages.
* `redMoment_le`: nonnegative functions that do not depend on the spins at `U` have a reduced
  moment of at most `exp(|ι| β²/2)` times the full moment.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

variable {Λ : Type} [AddCommGroup Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (U : Λ)

/-! ## The splitting of the Hamiltonian -/

/-- Coefficients of the cavity field at `U`: the bonds between `U` and the other sites, without
the spin at `U`. -/
noncomputable def fieldCoeff : (Λ → Bool) → Λ × Λ → ℝ := fun σ p =>
  if p.1 = U then (if p.2 = U then 0 else β * Real.sqrt (J (U - p.2) / 2) * spin (σ p.2))
  else if p.2 = U then β * Real.sqrt (J (p.1 - U) / 2) * spin (σ p.1) else 0

theorem kacCoeff_split (σ : Λ → Bool) (p : Λ × Λ) :
    kacCoeff J β σ p = redCoeff J β U σ p + spin (σ U) * fieldCoeff J β U σ p +
      if p = (U, U) then β * Real.sqrt (J 0 / 2) else 0 := by
  obtain ⟨x, y⟩ := p
  have hs := spin_mul_self (σ U)
  by_cases hx : x = U <;> by_cases hy : y = U
  · subst hx hy
    simp [kacCoeff, redCoeff, fieldCoeff, mul_assoc, hs]
  · subst hx
    simp [kacCoeff, redCoeff, fieldCoeff, hy]
    ring
  · subst hy
    simp [kacCoeff, redCoeff, fieldCoeff, hx]
    ring
  · simp [redCoeff, fieldCoeff, hx, hy]

/-- The bonds that do not touch `U`. -/
def awayFrom (p : Λ × Λ) : Prop := p.1 ≠ U ∧ p.2 ≠ U

instance : DecidablePred (awayFrom U) := fun p => by unfold awayFrom; infer_instance

theorem redCoeff_zero (σ : Λ → Bool) (p : Λ × Λ) (hp : ¬awayFrom U p) :
    redCoeff J β U σ p = 0 := by
  have h : p.1 = U ∨ p.2 = U := by
    unfold awayFrom at hp
    tauto
  simp [redCoeff, h]

theorem fieldCoeff_zero (σ : Λ → Bool) (p : Λ × Λ) (hp : awayFrom U p) :
    fieldCoeff J β U σ p = 0 := by
  simp [fieldCoeff, hp.1, hp.2]

/-- Two configurations that agree away from `U` have the same reduced coefficients. -/
theorem redCoeff_congr {σ τ : Λ → Bool} (h : ∀ x, x ≠ U → σ x = τ x) :
    redCoeff J β U σ = redCoeff J β U τ := by
  funext p
  by_cases hp : awayFrom U p
  · simp [redCoeff, kacCoeff, h _ hp.1, h _ hp.2]
  · rw [redCoeff_zero J β U σ p hp, redCoeff_zero J β U τ p hp]

theorem fieldCoeff_congr {σ τ : Λ → Bool} (h : ∀ x, x ≠ U → σ x = τ x) :
    fieldCoeff J β U σ = fieldCoeff J β U τ := by
  funext p
  unfold fieldCoeff
  split_ifs with h₁ h₂ h₂
  · rfl
  · rw [h _ h₂]
  · rw [h _ h₁]
  · rfl

variable [Fintype Λ]

/-- **The splitting at the site `U`**: `H(σ) = H⁻(σ) + σ_U z(σ) + c`. -/
theorem ham_split (g : Λ × Λ → ℝ) :
    gaussHam (kacCoeff J β) g = fun σ => gaussHam (redCoeff J β U) g σ +
      spin (σ U) * gaussHam (fieldCoeff J β U) g σ + β * Real.sqrt (J 0 / 2) * g (U, U) := by
  funext σ
  simp only [gaussHam, kacCoeff_split J β U, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]

/-! ## The covariance of the cavity field -/

/-- The cavity overlap `∑_{y ≠ U} J(U - y) σ_y τ_y`. -/
noncomputable def cavOverlap (σ τ : Λ → Bool) : ℝ :=
  ∑ y, if y = U then 0 else J (U - y) * (spin (σ y) * spin (τ y))

variable {J}

omit [Fintype Λ] in
theorem field_mul (hJ : ∀ x, 0 ≤ J x) (he : ∀ x, J (-x) = J x) (σ τ : Λ → Bool) (p : Λ × Λ) :
    fieldCoeff J β U σ p * fieldCoeff J β U τ p =
      (if p.1 = U then β ^ 2 / 2 *
        (if p.2 = U then 0 else J (U - p.2) * (spin (σ p.2) * spin (τ p.2))) else 0) +
      (if p.2 = U then β ^ 2 / 2 *
        (if p.1 = U then 0 else J (U - p.1) * (spin (σ p.1) * spin (τ p.1))) else 0) := by
  have h (x : Λ) : Real.sqrt (J x / 2) * Real.sqrt (J x / 2) = J x / 2 :=
    Real.mul_self_sqrt (div_nonneg (hJ x) zero_le_two)
  by_cases h₁ : p.1 = U <;> by_cases h₂ : p.2 = U
  · simp [fieldCoeff, h₁, h₂]
  · simp only [fieldCoeff, h₁, h₂, ite_true, ite_false, add_zero]
    linear_combination (β ^ 2 * spin (σ p.2) * spin (τ p.2)) * h (U - p.2)
  · simp only [fieldCoeff, h₁, h₂, ite_true, ite_false, zero_add]
    have := he (p.1 - U)
    rw [neg_sub] at this
    rw [this]
    linear_combination (β ^ 2 * spin (σ p.1) * spin (τ p.1)) * h (p.1 - U)
  · simp [fieldCoeff, h₁, h₂]

/-- **The covariance of the cavity field.** -/
theorem field_cov (hJ : ∀ x, 0 ≤ J x) (he : ∀ x, J (-x) = J x) (σ τ : Λ → Bool) :
    ∑ p, fieldCoeff J β U σ p * fieldCoeff J β U τ p = β ^ 2 * cavOverlap J U σ τ := by
  simp_rw [field_mul β U hJ he, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun x y => if x = U then β ^ 2 / 2 *
    (if y = U then 0 else J (U - y) * (spin (σ y) * spin (τ y))) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  unfold cavOverlap
  ring

theorem cavOverlap_eq (σ τ : Λ → Bool) :
    cavOverlap J U σ τ =
      (∑ y, J (U - y) * (spin (σ y) * spin (τ y))) - J 0 * (spin (σ U) * spin (τ U)) := by
  have h (y : Λ) : (if y = U then 0 else J (U - y) * (spin (σ y) * spin (τ y))) =
      J (U - y) * (spin (σ y) * spin (τ y)) -
        if y = U then J 0 * (spin (σ U) * spin (τ U)) else 0 := by
    split_ifs with hy
    · simp [hy]
    · ring
  simp only [cavOverlap, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem cavOverlap_self (hJ : IsCouplingProfile J) (σ : Λ → Bool) :
    cavOverlap J U σ σ = 1 - J 0 := by
  rw [cavOverlap_eq]
  simp only [spin_mul_self, mul_one, FiniteAlgebra_row_sum J hJ.2.2]

theorem field_var_le (hJ : IsCouplingProfile J) (σ : Λ → Bool) :
    ∑ p, fieldCoeff J β U σ p ^ 2 ≤ β ^ 2 := by
  have h := field_cov β U hJ.1 hJ.2.1 σ σ
  rw [cavOverlap_self U hJ] at h
  simp only [sq (fieldCoeff _ _ _ _ _), h]
  nlinarith [sq_nonneg β, hJ.1 0]

/-! ## The exact identity -/

variable (J)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem red_flip (g : Λ × Λ → ℝ) (b : Bool) (σ : Λ → Bool) :
    gaussHam (redCoeff J β U) g (flipAt U b σ) = gaussHam (redCoeff J β U) g σ := by
  unfold gaussHam
  rw [redCoeff_congr J β U fun x hx => flipAt_ne U hx b σ]

theorem field_flip (g : Λ × Λ → ℝ) (b : Bool) (σ : Λ → Bool) :
    gaussHam (fieldCoeff J β U) g (flipAt U b σ) = gaussHam (fieldCoeff J β U) g σ := by
  unfold gaussHam
  rw [fieldCoeff_congr J β U fun x hx => flipAt_ne U hx b σ]

/-- The function `f` of the replicas does not depend on the spins at `U`. -/
def FreeAt (f : (ι → Λ → Bool) → ℝ) : Prop :=
  ∀ σ σ' : ι → Λ → Bool, (∀ a x, x ≠ U → σ a x = σ' a x) → f σ = f σ'

theorem spin_average (t : Prop) [Decidable t] (b : Bool) (z : ℝ) :
    ((if t then spin b else 1) * Real.exp (spin b * z) +
        (if t then spin (!b) else 1) * Real.exp (spin (!b) * z)) / 2 =
      if t then Real.sinh z else Real.cosh z := by
  rw [Real.sinh_eq, Real.cosh_eq]
  split_ifs <;> cases b <;> simp [spin] <;> ring

variable {U}

/-- The average over the free spins at `U`. -/
theorem red_average (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ} (hf : FreeAt U f) :
    gibbsAvg (gaussHam (redCoeff J β U) g) ι (fun σ => (f σ * ∏ a ∈ A, spin (σ a U)) *
        ∏ a, Real.exp (spin (σ a U) * gaussHam (fieldCoeff J β U) g (σ a))) =
      gibbsAvg (gaussHam (redCoeff J β U) g) ι
        (fun σ => f σ * cavNum A fun a => gaussHam (fieldCoeff J β U) g (σ a)) := by
  let φ := fun (a : ι) (σ : Λ → Bool) => (if a ∈ A then spin (σ U) else 1) *
    Real.exp (spin (σ U) * gaussHam (fieldCoeff J β U) g σ)
  have h₁ (σ : ι → Λ → Bool) : (f σ * ∏ a ∈ A, spin (σ a U)) *
      ∏ a, Real.exp (spin (σ a U) * gaussHam (fieldCoeff J β U) g (σ a)) =
        f σ * ∏ a, φ a (σ a) := by
    simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    ring
  have h₂ (σ : ι → Λ → Bool) (a : ι) : (φ a (σ a) + φ a (flipAt U true (σ a))) / 2 =
      if a ∈ A then Real.sinh (gaussHam (fieldCoeff J β U) g (σ a))
        else Real.cosh (gaussHam (fieldCoeff J β U) g (σ a)) := by
    simp only [φ, field_flip, flipAt_self, Bool.true_xor]
    exact spin_average (a ∈ A) (σ a U) _
  simp_rw [h₁]
  rw [gibbsAvg_flip _ U (red_flip J β U g) f
    (fun b σ => hf _ _ fun a x hx => flipAt_ne U hx (b a) (σ a)) φ]
  simp_rw [h₂]
  rfl

/-- The normalization `⟨cosh z⟩⁻`. -/
noncomputable def cavZ (J : Λ → ℝ) (β : ℝ) (U : Λ) (g : Λ × Λ → ℝ) : ℝ :=
  gibbsOne (gaussHam (redCoeff J β U) g) fun σ => Real.cosh (gaussHam (fieldCoeff J β U) g σ)

theorem cavZ_ge (g : Λ × Λ → ℝ) : 1 ≤ cavZ J β U g := by
  rw [cavZ, ← gibbsOne_const (gaussHam (redCoeff J β U) g) 1]
  exact gibbsOne_mono _ fun σ => Real.one_le_cosh _

theorem cavZ_eq (g : Λ × Λ → ℝ) :
    gibbsOne (gaussHam (redCoeff J β U) g)
      (fun σ => Real.exp (spin (σ U) * gaussHam (fieldCoeff J β U) g σ)) = cavZ J β U g := by
  have h := red_average J β (ι := Unit) (U := U) g ∅ (f := fun _ => 1) fun _ _ _ => rfl
  rw [cavZ, gibbsOne_eq, gibbsOne_eq]
  simpa [cavNum] using h

/-- **The exact identity**: a Gibbs average with the spins at `U` is a ratio of reduced
averages. -/
theorem kac_eq_red (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ} (hf : FreeAt U f) :
    gibbsAvg (gaussHam (kacCoeff J β) g) ι (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) =
      gibbsAvg (gaussHam (redCoeff J β U) g) ι
        (fun σ => f σ * cavNum A fun a => gaussHam (fieldCoeff J β U) g (σ a)) /
      cavZ J β U g ^ Fintype.card ι := by
  rw [ham_split J β U g, gibbsAvg_add_const, gibbsAvg_add_ham, red_average J β g A hf, cavZ_eq]

end KacSpinGlass.Limit
