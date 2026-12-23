-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityDefs
public import KacSpinGlass.Proofs.IdentificationInputs

/-!
# Replica averages under a change of the Hamiltonian

Finite identities for `gibbsAvg`, for arbitrary Hamiltonians on `S → Bool`.

* `gibbsOne H φ` is the average of a function of one replica. The average of a product of
  one-replica functions factorizes, and the average of a function of some of the replicas is the
  average over these replicas only.
* `gibbsAvg_add_ham`: adding `V` to the Hamiltonian reweights every replica by `exp V`.
* `gibbsAvg_flip`: if the Hamiltonian does not depend on the spin at `U`, the spins at `U` can be
  averaged first.
* `gibbsAvg_mean_sq`: the mean of a function over `m` replicas has variance at most `1/m` times
  its second moment.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)

/-- The average `⟨φ(σ)⟩` of a function of one replica. -/
noncomputable def gibbsOne (φ : (S → Bool) → ℝ) : ℝ :=
  (∑ σ, Real.exp (H σ) * φ σ) / ∑ σ, Real.exp (H σ)

/-! ## Products and marginals -/

section Product

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem gibbsAvg_prod (φ : ι → (S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => ∏ a, φ a (σ a)) = ∏ a, gibbsOne H (φ a) := by
  unfold gibbsAvg gibbsOne
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem gibbsAvg_congr {f f' : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ = f' σ) :
    gibbsAvg H ι f = gibbsAvg H ι f' := by
  rw [funext h]

/-- Two disjoint groups of replicas are independent. -/
theorem gibbsAvg_sum_mul (κ ρ : Type) [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (f : (κ → S → Bool) → ℝ) (h : (ρ → S → Bool) → ℝ) :
    gibbsAvg H (κ ⊕ ρ) (fun σ => f (fun b => σ (.inl b)) * h fun b => σ (.inr b)) =
      gibbsAvg H κ f * gibbsAvg H ρ h := by
  unfold gibbsAvg
  rw [div_mul_div_comm, ← pow_add, ← Fintype.card_sum]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow κ ρ (S → Bool)).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  ring

theorem gibbsAvg_inl (κ ρ : Type) [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (f : (κ → S → Bool) → ℝ) :
    gibbsAvg H (κ ⊕ ρ) (fun σ => f fun b => σ (.inl b)) = gibbsAvg H κ f := by
  have h := gibbsAvg_sum_mul H κ ρ f fun _ => 1
  simpa only [mul_one, ident_gibbsAvg_const] using h

variable {ι}

/-- A function of the replicas `σ (e b)` averages as a function of `κ`-indexed replicas. -/
theorem gibbsAvg_marginal {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) (f : (κ → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => f fun b => σ (e b)) = gibbsAvg H κ f := by
  classical
  let E : ι ≃ κ ⊕ ((Set.range e)ᶜ : Set ι) :=
    ((Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))).symm
  have hE (b : κ) : E (e b) = .inl b := by
    rw [Equiv.symm_apply_eq]
    simp
  rw [ident_gibbsAvg_reindex H ι E]
  simp only [hE]
  exact gibbsAvg_inl H κ _ f

end Product

/-! ## One replica -/

section One

theorem gibbsOne_eq (φ : (S → Bool) → ℝ) :
    gibbsOne H φ = gibbsAvg H Unit (fun σ => φ (σ ())) := by
  have h := gibbsAvg_prod H Unit (fun _ => φ)
  simpa using h.symm

theorem gibbsOne_const (c : ℝ) : gibbsOne H (fun _ => c) = c := by
  rw [gibbsOne_eq]
  exact ident_gibbsAvg_const H Unit c

theorem gibbsOne_mono {φ ψ : (S → Bool) → ℝ} (h : ∀ σ, φ σ ≤ ψ σ) :
    gibbsOne H φ ≤ gibbsOne H ψ := by
  rw [gibbsOne_eq, gibbsOne_eq]
  exact ident_gibbsAvg_mono H Unit fun σ => h _

theorem gibbsOne_sub_const (φ : (S → Bool) → ℝ) (c : ℝ) :
    gibbsOne H (fun σ => φ σ - c) = gibbsOne H φ - c := by
  have hz := (ident_Z_pos H).ne'
  unfold gibbsOne
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp

theorem gibbsAvg_one {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (φ : (S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => φ (σ j)) = gibbsOne H φ := by
  rw [gibbsOne_eq]
  exact gibbsAvg_marginal H (e := fun _ : Unit => j) (fun _ _ _ => rfl) fun σ => φ (σ ())

theorem gibbsAvg_two {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j)
    (φ ψ : (S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => φ (σ i) * ψ (σ j)) = gibbsOne H φ * gibbsOne H ψ := by
  have he : Function.Injective ![i, j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  have h₁ := gibbsAvg_marginal H he fun σ => φ (σ 0) * ψ (σ 1)
  have h₂ := gibbsAvg_prod H (Fin 2) ![φ, ψ]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  rw [h₁, h₂]

end One

/-! ## The variance of a mean over replicas -/

section Variance

theorem gibbsOne_var_le (φ : (S → Bool) → ℝ) :
    gibbsOne H (fun σ => (φ σ - gibbsOne H φ) ^ 2) ≤ gibbsOne H fun σ => φ σ ^ 2 := by
  have hz := ident_Z_pos H
  set c := gibbsOne H φ with hc
  have hs : ∑ σ, Real.exp (H σ) * φ σ = c * ∑ σ, Real.exp (H σ) := by
    rw [hc, gibbsOne, div_mul_cancel₀ _ hz.ne']
  have he : ∑ σ, Real.exp (H σ) * (φ σ - c) ^ 2 =
      (∑ σ, Real.exp (H σ) * φ σ ^ 2) - c ^ 2 * ∑ σ, Real.exp (H σ) := by
    have h₁ : ∀ σ, Real.exp (H σ) * (φ σ - c) ^ 2 =
        Real.exp (H σ) * φ σ ^ 2 - 2 * c * (Real.exp (H σ) * φ σ) + c ^ 2 * Real.exp (H σ) :=
      fun σ => by ring
    simp only [h₁, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    ring
  unfold gibbsOne
  refine div_le_div_of_nonneg_right ?_ hz.le
  rw [he]
  have : 0 ≤ c ^ 2 * ∑ σ, Real.exp (H σ) := by positivity
  linarith

/-- The squared distance of the empirical mean over the replicas `inr j` from the Gibbs mean. -/
theorem gibbsAvg_mean_sq (κ : Type) [Fintype κ] [DecidableEq κ] {m : ℕ} (hm : 1 ≤ m)
    (φ : (S → Bool) → ℝ) :
    gibbsAvg H (κ ⊕ Fin m)
        (fun σ => ((1 / (m : ℝ)) * ∑ j, φ (σ (.inr j)) - gibbsOne H φ) ^ 2) ≤
      (1 / (m : ℝ)) * gibbsOne H fun σ => φ σ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ψ := fun σ => φ σ - gibbsOne H φ with hψ
  have hψ0 : gibbsOne H ψ = 0 := by rw [hψ, gibbsOne_sub_const, sub_self]
  have hx (σ : κ ⊕ Fin m → S → Bool) :
      ((1 / (m : ℝ)) * ∑ j, φ (σ (.inr j)) - gibbsOne H φ) ^ 2 =
        (1 / (m : ℝ)) ^ 2 * ∑ i, ∑ j, ψ (σ (.inr i)) * ψ (σ (.inr j)) := by
    have h₁ : (1 / (m : ℝ)) * ∑ j, φ (σ (.inr j)) - gibbsOne H φ =
        (1 / (m : ℝ)) * ∑ j, ψ (σ (.inr j)) := by
      simp only [hψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h₁, mul_pow, sq (∑ j, ψ (σ (.inr j))), Finset.sum_mul_sum]
  have hp (i j : Fin m) :
      gibbsAvg H (κ ⊕ Fin m) (fun σ => ψ (σ (.inr i)) * ψ (σ (.inr j))) =
        if i = j then gibbsOne H (fun σ => ψ σ ^ 2) else 0 := by
    split_ifs with h
    · subst h
      simp only [← sq]
      exact gibbsAvg_one H (Sum.inr i) fun σ => ψ σ ^ 2
    · rw [gibbsAvg_two H (fun he => h (Sum.inr_injective he)), hψ0, zero_mul]
  simp only [hx, ident_gibbsAvg_const_mul, ident_gibbsAvg_sum, hp, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (m : ℝ)) ^ 2 * (m * gibbsOne H fun σ => ψ σ ^ 2)
      = (1 / (m : ℝ)) * gibbsOne H fun σ => ψ σ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (gibbsOne_var_le H φ) (by positivity)

end Variance

/-! ## A sum of two Hamiltonians -/

section Reweight

variable (V : (S → Bool) → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Adding `V` to the Hamiltonian reweights every replica by `exp V`. -/
theorem gibbsAvg_add_ham (f : (ι → S → Bool) → ℝ) :
    gibbsAvg (fun σ => H σ + V σ) ι f =
      gibbsAvg H ι (fun σ => f σ * ∏ a, Real.exp (V (σ a))) /
        gibbsOne H (fun σ => Real.exp (V σ)) ^ Fintype.card ι := by
  have hz := (ident_Z_pos H).ne'
  unfold gibbsAvg gibbsOne
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hz)]
  simp only [Real.exp_add, Finset.prod_mul_distrib]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- A constant in the Hamiltonian cancels. -/
theorem gibbsAvg_add_const (c : ℝ) (f : (ι → S → Bool) → ℝ) :
    gibbsAvg (fun σ => H σ + c) ι f = gibbsAvg H ι f := by
  rw [gibbsAvg_add_ham H (fun _ => c), gibbsOne_const]
  have h (σ : ι → S → Bool) : f σ * ∏ _a : ι, Real.exp c =
      Real.exp c ^ Fintype.card ι * f σ := by
    rw [Finset.prod_const, Finset.card_univ, mul_comm]
  simp only [h, ident_gibbsAvg_const_mul]
  field_simp

end Reweight

/-! ## Averaging the spins at one site -/

section Flip

variable (U : S)

/-- The configuration with the spin at `U` reversed if `b` holds. -/
def flipAt (b : Bool) (σ : S → Bool) : S → Bool :=
  Function.update σ U (xor b (σ U))

omit [Fintype S] in
theorem flipAt_self (b : Bool) (σ : S → Bool) : flipAt U b σ U = xor b (σ U) := by
  simp [flipAt]

omit [Fintype S] in
theorem flipAt_ne {x : S} (h : x ≠ U) (b : Bool) (σ : S → Bool) : flipAt U b σ x = σ x := by
  simp [flipAt, h]

omit [Fintype S] in
theorem flipAt_flipAt (b : Bool) (σ : S → Bool) : flipAt U b (flipAt U b σ) = σ := by
  funext x
  by_cases h : x = U
  · subst h
    simp [flipAt_self]
  · simp [flipAt_ne U h]

/-- Reversing the spins at `U` in the replicas with `b a = true`. -/
def flipEquiv {ι : Type} (b : ι → Bool) : (ι → S → Bool) ≃ (ι → S → Bool) where
  toFun σ a := flipAt U (b a) (σ a)
  invFun σ a := flipAt U (b a) (σ a)
  left_inv σ := by funext a; exact flipAt_flipAt U _ _
  right_inv σ := by funext a; exact flipAt_flipAt U _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `H` and `f` do not depend on the spins at `U`, a product of one-replica functions can be
averaged over the two values of each spin at `U` first. -/
theorem gibbsAvg_flip (hH : ∀ b σ, H (flipAt U b σ) = H σ) (f : (ι → S → Bool) → ℝ)
    (hf : ∀ (b : ι → Bool) σ, f (fun a => flipAt U (b a) (σ a)) = f σ)
    (φ : ι → (S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => f σ * ∏ a, φ a (σ a)) =
      gibbsAvg H ι (fun σ => f σ * ∏ a, ((φ a (σ a) + φ a (flipAt U true (σ a))) / 2)) := by
  unfold gibbsAvg
  congr 1
  let W := fun σ : ι → S → Bool => (∏ a, Real.exp (H (σ a))) * f σ
  have hW (b : ι → Bool) σ : W (fun a => flipAt U (b a) (σ a)) = W σ := by
    simp only [W, hH, hf]
  have h₁ (b : ι → Bool) : ∑ σ : ι → S → Bool, W σ * ∏ a, φ a (σ a) =
      ∑ σ, W σ * ∏ a, φ a (flipAt U (b a) (σ a)) := by
    rw [← (flipEquiv U b).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change W (fun a => flipAt U (b a) (σ a)) * _ = _
    rw [hW]
    rfl
  have h₂ (σ : ι → S → Bool) :
      ∑ b : ι → Bool, ∏ a, φ a (flipAt U (b a) (σ a)) =
        ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a))) := by
    rw [← Fintype.prod_sum (fun a (c : Bool) => φ a (flipAt U c (σ a)))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, add_comm]
    congr 2
    funext x
    by_cases h : x = U
    · subst h
      simp [flipAt_self]
    · simp [flipAt_ne U h]
  have h₃ : (2 : ℝ) ^ Fintype.card ι * ∑ σ : ι → S → Bool, W σ * ∏ a, φ a (σ a) =
      ∑ σ, W σ * ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a))) := by
    simp_rw [← h₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h₄ (b : ι → Bool) : ∑ σ : ι → S → Bool, W σ * ∏ a, φ a (flipAt U (b a) (σ a)) =
        ∑ σ : ι → S → Bool, W σ * ∏ a, φ a (σ a) := (h₁ b).symm
    simp_rw [h₄, Finset.sum_const, Finset.card_univ]
    simp [Finset.mul_sum]
  have h₅ : ∑ σ : ι → S → Bool, W σ * ∏ a, ((φ a (σ a) + φ a (flipAt U true (σ a))) / 2) =
      (∑ σ, W σ * ∏ a, (φ a (σ a) + φ a (flipAt U true (σ a)))) / 2 ^ Fintype.card ι := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_assoc]
  have h₆ : ∑ σ : ι → S → Bool, W σ * ∏ a, φ a (σ a) =
      ∑ σ, W σ * ∏ a, ((φ a (σ a) + φ a (flipAt U true (σ a))) / 2) := by
    rw [h₅, ← h₃]
    field_simp
  simpa only [W, mul_assoc] using h₆

end Flip

end KacSpinGlass.Limit
