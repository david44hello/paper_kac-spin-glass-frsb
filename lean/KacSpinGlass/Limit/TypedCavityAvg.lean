-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityGibbs
public import KacSpinGlass.Limit.TypedDefs

/-!
# Averages over replicas with their own Hamiltonians

Finite identities for `typedAvg H f`, where the replica `i` has the Hamiltonian `H i`.

* `typedCav_avg_eq`: `typedAvg` is the sum against the weights `typedCavWt H`, which are nonnegative
  and have sum `1`; so `typedAvg H` is linear, monotone and normalized.
* `typedCav_avg_prod`, `typedCav_avg_sum_mul`, `typedCav_avg_inl`: independence of the replicas.
* `typedCav_avg_add_ham`: adding `V i` to the Hamiltonian `H i` reweights the replica `i`.
* `typedCav_avg_flip`: if no Hamiltonian depends on the spin at `U`, the spins at `U` can be
  averaged first.
* `typedCav_mean_sq`: the mean of a function over `m` replicas with the same Hamiltonian has
  variance at most `1/m` times its second moment.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  (H : ι → (S → Bool) → ℝ)

/-! ## The weights -/

section Weights

/-- The weight of the replicas `σ`. -/
noncomputable def typedCavWt (σ : ι → S → Bool) : ℝ :=
  (∏ i, Real.exp (H i (σ i))) / ∏ i, ∑ τ, Real.exp (H i τ)

theorem typedCav_avg_eq (f : (ι → S → Bool) → ℝ) :
    typedAvg H f = ∑ σ, typedCavWt H σ * f σ := by
  unfold typedAvg typedCavWt
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by rw [div_mul_eq_mul_div]

omit [DecidableEq ι] in
theorem typedCav_den_pos : 0 < ∏ i, ∑ τ, Real.exp (H i τ) :=
  Finset.prod_pos fun i _ => ident_Z_pos (H i)

omit [DecidableEq ι] in
theorem typedCav_wt_nonneg (σ : ι → S → Bool) : 0 ≤ typedCavWt H σ :=
  div_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (typedCav_den_pos H).le

theorem typedCav_wt_sum : ∑ σ, typedCavWt H σ = 1 := by
  unfold typedCavWt
  rw [← Finset.sum_div, ← Fintype.prod_sum fun i τ => Real.exp (H i τ)]
  exact div_self (typedCav_den_pos H).ne'

theorem typedCav_wt_le_one (σ : ι → S → Bool) : typedCavWt H σ ≤ 1 := by
  rw [← typedCav_wt_sum H]
  exact Finset.single_le_sum (fun τ _ => typedCav_wt_nonneg H τ) (Finset.mem_univ σ)

end Weights

/-! ## Linearity and monotonicity -/

section Linear

variable {H}

theorem typedCav_avg_congr {f f' : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ = f' σ) :
    typedAvg H f = typedAvg H f' := by
  rw [funext h]

variable (H)

theorem typedCav_avg_const (c : ℝ) : typedAvg H (fun _ => c) = c := by
  rw [typedCav_avg_eq, ← Finset.sum_mul, typedCav_wt_sum, one_mul]

theorem typedCav_avg_add (f f' : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => f σ + f' σ) = typedAvg H f + typedAvg H f' := by
  simp only [typedCav_avg_eq, mul_add, Finset.sum_add_distrib]

theorem typedCav_avg_sub (f f' : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => f σ - f' σ) = typedAvg H f - typedAvg H f' := by
  simp only [typedCav_avg_eq, mul_sub, Finset.sum_sub_distrib]

theorem typedCav_avg_const_mul (c : ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => c * f σ) = c * typedAvg H f := by
  simp only [typedCav_avg_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem typedCav_avg_sum {κ : Type} (s : Finset κ) (f : κ → (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => ∑ k ∈ s, f k σ) = ∑ k ∈ s, typedAvg H (f k) := by
  simp only [typedCav_avg_eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem typedCav_avg_mono {f f' : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    typedAvg H f ≤ typedAvg H f' := by
  simp only [typedCav_avg_eq]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (typedCav_wt_nonneg H σ)

theorem typedCav_avg_nonneg {f : (ι → S → Bool) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ typedAvg H f := by
  rw [← typedCav_avg_const H 0]
  exact typedCav_avg_mono H h

theorem typedCav_abs_avg_le (f : (ι → S → Bool) → ℝ) :
    |typedAvg H f| ≤ typedAvg H fun σ => |f σ| := by
  simp only [typedCav_avg_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  rw [abs_mul, abs_of_nonneg (typedCav_wt_nonneg H σ)]

end Linear

/-! ## Independence of the replicas -/

section Product

theorem typedCav_avg_prod (φ : ι → (S → Bool) → ℝ) :
    typedAvg H (fun σ => ∏ i, φ i (σ i)) = ∏ i, gibbsOne (H i) (φ i) := by
  unfold typedAvg gibbsOne
  rw [Finset.prod_div_distrib, Fintype.prod_sum fun i τ => Real.exp (H i τ) * φ i τ]
  simp only [Finset.prod_mul_distrib]

theorem typedCav_avg_one (i : ι) (φ : (S → Bool) → ℝ) :
    typedAvg H (fun σ => φ (σ i)) = gibbsOne (H i) φ := by
  have h := typedCav_avg_prod H fun k σ => if k = i then φ σ else 1
  have h₁ (k : ι) : gibbsOne (H k) (fun σ => if k = i then φ σ else 1) =
      if k = i then gibbsOne (H i) φ else 1 := by
    split_ifs with hk
    · rw [hk]
    · exact gibbsOne_const _ 1
  simp only [h₁, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

theorem typedCav_avg_two {i j : ι} (hij : i ≠ j) (φ ψ : (S → Bool) → ℝ) :
    typedAvg H (fun σ => φ (σ i) * ψ (σ j)) = gibbsOne (H i) φ * gibbsOne (H j) ψ := by
  have h := typedCav_avg_prod H fun k σ =>
    (if k = i then φ σ else 1) * if k = j then ψ σ else 1
  have h₁ (k : ι) :
      gibbsOne (H k) (fun σ => (if k = i then φ σ else 1) * if k = j then ψ σ else 1) =
        (if k = i then gibbsOne (H i) φ else 1) * if k = j then gibbsOne (H j) ψ else 1 := by
    by_cases hi : k = i
    · subst hi
      simp [hij]
    · by_cases hj : k = j
      · subst hj
        simp [hi]
      · simp only [hi, hj, ite_false, mul_one]
        exact gibbsOne_const _ 1
  simp only [h₁, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- Two disjoint groups of replicas are independent. -/
theorem typedCav_avg_sum_mul {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (H : κ ⊕ ρ → (S → Bool) → ℝ) (f : (κ → S → Bool) → ℝ) (h : (ρ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f (fun b => σ (.inl b)) * h fun b => σ (.inr b)) =
      typedAvg (fun b => H (.inl b)) f * typedAvg (fun b => H (.inr b)) h := by
  unfold typedAvg
  rw [div_mul_div_comm, Fintype.prod_sum_type (fun i => ∑ τ, Real.exp (H i τ))]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow κ ρ (S → Bool)).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  ring

theorem typedCav_avg_inl {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (H : κ ⊕ ρ → (S → Bool) → ℝ) (f : (κ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun b => σ (.inl b)) = typedAvg (fun b => H (.inl b)) f := by
  have h := typedCav_avg_sum_mul H f fun _ => 1
  simpa only [mul_one, typedCav_avg_const] using h

end Product

/-! ## A sum of two Hamiltonians -/

section Reweight

variable (V : ι → (S → Bool) → ℝ)

/-- Adding `V i` to the Hamiltonian `H i` reweights the replica `i` by `exp (V i)`. -/
theorem typedCav_avg_add_ham (f : (ι → S → Bool) → ℝ) :
    typedAvg (fun i σ => H i σ + V i σ) f =
      typedAvg H (fun σ => f σ * ∏ i, Real.exp (V i (σ i))) /
        ∏ i, gibbsOne (H i) fun σ => Real.exp (V i σ) := by
  unfold typedAvg gibbsOne
  rw [Finset.prod_div_distrib, div_div_div_cancel_right₀ (typedCav_den_pos H).ne']
  simp only [Real.exp_add, Finset.prod_mul_distrib]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- Constants in the Hamiltonians cancel. -/
theorem typedCav_avg_add_const (c : ι → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg (fun i σ => H i σ + c i) f = typedAvg H f := by
  have hc : ∏ i, Real.exp (c i) ≠ 0 := (Finset.prod_pos fun i _ => Real.exp_pos (c i)).ne'
  rw [typedCav_avg_add_ham H fun i _ => c i]
  simp only [gibbsOne_const]
  rw [typedCav_avg_congr (f' := fun σ => (∏ i, Real.exp (c i)) * f σ) fun σ => mul_comm _ _,
    typedCav_avg_const_mul, mul_div_cancel_left₀ _ hc]

end Reweight

/-! ## Averaging the spins at one site -/

section Flip

variable {H} (U : S)

omit [DecidableEq ι] in
/-- The weights do not change if spins at `U` are reversed. -/
theorem typedCav_wt_flip (hH : ∀ i b σ, H i (flipAt U b σ) = H i σ) (b : ι → Bool)
    (σ : ι → S → Bool) : typedCavWt H (fun a => flipAt U (b a) (σ a)) = typedCavWt H σ := by
  simp only [typedCavWt, hH]

omit [Fintype S] in
/-- The sum over all reversals at `U` of a product of one-replica functions. -/
theorem typedCav_sum_flip (φ : ι → (S → Bool) → ℝ) (σ : ι → S → Bool) :
    ∑ b : ι → Bool, ∏ a, φ a (flipAt U (b a) (σ a)) =
      ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a))) := by
  rw [← Fintype.prod_sum fun a (c : Bool) => φ a (flipAt U c (σ a))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, add_comm]
  congr 2
  funext x
  by_cases h : x = U
  · subst h
    simp [flipAt_self]
  · simp [flipAt_ne U h]

/-- If no `H i` and not `f` depend on the spins at `U`, a product of one-replica functions can be
averaged over the two values of each spin at `U` first. -/
theorem typedCav_avg_flip (hH : ∀ i b σ, H i (flipAt U b σ) = H i σ) (f : (ι → S → Bool) → ℝ)
    (hf : ∀ (b : ι → Bool) σ, f (fun a => flipAt U (b a) (σ a)) = f σ)
    (φ : ι → (S → Bool) → ℝ) :
    typedAvg H (fun σ => f σ * ∏ a, φ a (σ a)) =
      typedAvg H (fun σ => f σ * ∏ a, ((φ a (σ a) + φ a (flipAt U true (σ a))) / 2)) := by
  have h₁ (b : ι → Bool) : typedAvg H (fun σ => f σ * ∏ a, φ a (σ a)) =
      typedAvg H fun σ => f σ * ∏ a, φ a (flipAt U (b a) (σ a)) := by
    simp only [typedCav_avg_eq]
    rw [← (flipEquiv U b).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change typedCavWt H (fun a => flipAt U (b a) (σ a)) *
      (f (fun a => flipAt U (b a) (σ a)) * _) = _
    rw [typedCav_wt_flip U hH, hf]
    rfl
  have h₂ : (2 : ℝ) ^ Fintype.card ι * typedAvg H (fun σ => f σ * ∏ a, φ a (σ a)) =
      typedAvg H fun σ => f σ * ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a))) := by
    simp_rw [← typedCav_sum_flip, Finset.mul_sum]
    rw [typedCav_avg_sum]
    simp_rw [← h₁]
    simp
  have h₃ (σ : ι → S → Bool) : f σ * ∏ a, ((φ a (σ a) + φ a (flipAt U true (σ a))) / 2) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        (f σ * ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a)))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  simp_rw [h₃]
  rw [typedCav_avg_const_mul, ← h₂, inv_mul_cancel_left₀ (by positivity)]

end Flip

/-! ## The variance of a mean over replicas -/

section Variance

/-- The squared distance of the empirical mean over the replicas `e j`, which have the same
Hamiltonian `K`, from the Gibbs mean. -/
theorem typedCav_mean_sq {m : ℕ} (hm : 1 ≤ m) {e : Fin m → ι} (he : Function.Injective e)
    {K : (S → Bool) → ℝ} (hK : ∀ j, H (e j) = K) (φ : (S → Bool) → ℝ) :
    typedAvg H (fun σ => ((1 / (m : ℝ)) * ∑ j, φ (σ (e j)) - gibbsOne K φ) ^ 2) ≤
      (1 / (m : ℝ)) * gibbsOne K fun σ => φ σ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ψ := fun σ => φ σ - gibbsOne K φ with hψ
  have hψ0 : gibbsOne K ψ = 0 := by rw [hψ, gibbsOne_sub_const, sub_self]
  have hx (σ : ι → S → Bool) :
      ((1 / (m : ℝ)) * ∑ j, φ (σ (e j)) - gibbsOne K φ) ^ 2 =
        (1 / (m : ℝ)) ^ 2 * ∑ i, ∑ j, ψ (σ (e i)) * ψ (σ (e j)) := by
    have h₁ : (1 / (m : ℝ)) * ∑ j, φ (σ (e j)) - gibbsOne K φ =
        (1 / (m : ℝ)) * ∑ j, ψ (σ (e j)) := by
      simp only [hψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h₁, mul_pow, sq (∑ j, ψ (σ (e j))), Finset.sum_mul_sum]
  have hp (i j : Fin m) : typedAvg H (fun σ => ψ (σ (e i)) * ψ (σ (e j))) =
      if i = j then gibbsOne K (fun σ => ψ σ ^ 2) else 0 := by
    split_ifs with h
    · subst h
      simp only [← sq]
      rw [typedCav_avg_one H (e i) fun σ => ψ σ ^ 2, hK]
    · rw [typedCav_avg_two H fun h' => h (he h'), hK, hK, hψ0, zero_mul]
  simp only [hx, typedCav_avg_const_mul, typedCav_avg_sum, hp, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (m : ℝ)) ^ 2 * (m * gibbsOne K fun σ => ψ σ ^ 2)
      = (1 / (m : ℝ)) * gibbsOne K fun σ => ψ σ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (gibbsOne_var_le K φ) (by positivity)

end Variance

end KacSpinGlass.Limit
