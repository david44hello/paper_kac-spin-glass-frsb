-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedDefs
public import KacSpinGlass.Proofs.ChaosAverages

/-!
# Rules for the moments of replicas with their own inverse temperatures

* `chaosCross_moment_*`: `typedMoment W b` is linear, monotone and normalized.
* `chaosCross_marginal`: a function of the replicas `σ (e i)`, for an injective `e`, has the moment
  of a function of replicas with the inverse temperatures `b ∘ e`.
* `chaosCross_kacCrossMoment`: the two-temperature average of the Kac model is a typed moment of two
  replicas.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-! ## The weight of a configuration of replicas -/

section Weight

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The Gibbs weight of one configuration. -/
noncomputable def chaosCrossOne (H : (S → Bool) → ℝ) (σ : S → Bool) : ℝ :=
  Real.exp (H σ) / ∑ τ, Real.exp (H τ)

theorem chaosCrossOne_nonneg (H : (S → Bool) → ℝ) (σ : S → Bool) : 0 ≤ chaosCrossOne H σ :=
  div_nonneg (Real.exp_pos _).le (chaos_partition_pos H).le

theorem chaosCrossOne_sum (H : (S → Bool) → ℝ) : ∑ σ, chaosCrossOne H σ = 1 := by
  unfold chaosCrossOne
  rw [← Finset.sum_div, div_self (chaos_partition_pos H).ne']

theorem chaosCross_avg_eq (H : ι → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H f = ∑ σ, (∏ i, chaosCrossOne (H i) (σ i)) * f σ := by
  unfold typedAvg chaosCrossOne
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_div_distrib]
  ring

theorem chaosCross_weights (a : ι → (S → Bool) → κ → ℝ) :
    chaos_IsWeights fun (g : κ → ℝ) (σ : ι → S → Bool) =>
      ∏ i, chaosCrossOne (gaussHam (a i) g) (σ i) := by
  refine ⟨fun g σ => Finset.prod_nonneg fun i _ => chaosCrossOne_nonneg _ _, fun g => ?_,
    fun σ => ?_⟩
  · rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp only [chaosCrossOne_sum, Finset.prod_const_one]
  · refine continuous_finsetProd _ fun i _ => ?_
    unfold chaosCrossOne
    exact Continuous.div (by unfold gaussHam; fun_prop) (by unfold gaussHam; fun_prop)
      fun g => (chaos_partition_pos _).ne'

end Weight

/-! ## Linearity and monotonicity -/

section Rules

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] (W : Λ → Λ → ℝ)
  (b : ι → ℝ)

theorem chaosCross_moment_eq (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b f = chaos_wE (stdGaussian (Λ × Λ))
      (fun g σ => ∏ i, chaosCrossOne (gaussHam (bondCoeff W (b i)) g) (σ i)) f := by
  unfold typedMoment chaos_wE
  simp_rw [chaosCross_avg_eq]

theorem chaosCross_moment_mono {f f' : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    typedMoment W b f ≤ typedMoment W b f' := by
  rw [chaosCross_moment_eq, chaosCross_moment_eq]
  exact chaos_wE_mono _ (chaosCross_weights _) h

theorem chaosCross_moment_const (c : ℝ) : typedMoment W b (fun _ => c) = c := by
  rw [chaosCross_moment_eq]
  exact chaos_wE_const _ (chaosCross_weights _) c

theorem chaosCross_moment_add (f f' : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f σ + f' σ) = typedMoment W b f + typedMoment W b f' := by
  simp only [chaosCross_moment_eq]
  exact chaos_wE_add _ (chaosCross_weights _) f f'

theorem chaosCross_moment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => c * f σ) = c * typedMoment W b f := by
  simp only [chaosCross_moment_eq]
  exact chaos_wE_const_mul _ c f

theorem chaosCross_moment_sum {α : Type} (s : Finset α) (f : α → (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => ∑ j ∈ s, f j σ) = ∑ j ∈ s, typedMoment W b (f j) := by
  simp only [chaosCross_moment_eq]
  exact chaos_wE_sum _ (chaosCross_weights _) s f

theorem chaosCross_moment_nonneg {f : (ι → Λ → Bool) → ℝ} (h : ∀ σ, 0 ≤ f σ) :
    0 ≤ typedMoment W b f := by
  have h₁ := chaosCross_moment_mono W b (f := fun _ => 0) h
  rwa [chaosCross_moment_const] at h₁

theorem chaosCross_moment_abs_le {f q : (ι → Λ → Bool) → ℝ} (h : ∀ σ, |f σ| ≤ q σ) :
    |typedMoment W b f| ≤ typedMoment W b q := by
  have h₁ := chaosCross_moment_mono W b fun σ => (abs_le.mp (h σ)).2
  have h₂ := chaosCross_moment_mono W b (f := fun σ => -1 * q σ) (f' := f)
    fun σ => by linarith [(abs_le.mp (h σ)).1]
  rw [chaosCross_moment_const_mul] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- A pointwise upper bound by another observable and a constant. -/
theorem chaosCross_moment_le_add_const {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, f σ ≤ f' σ + c) : typedMoment W b f ≤ typedMoment W b f' + c := by
  refine (chaosCross_moment_mono W b h).trans_eq ?_
  rw [chaosCross_moment_add, chaosCross_moment_const]

end Rules

/-! ## Marginals -/

section Marginal

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The replicas may be renamed. -/
theorem chaosCross_avg_reindex (E : ι ≃ κ) (H : κ → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg (fun i => H (E i)) f = typedAvg H fun σ => f fun i => σ (E i) := by
  rw [chaosCross_avg_eq, chaosCross_avg_eq]
  refine Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl _)) _ _ fun σ => ?_
  congr 1
  · refine Fintype.prod_equiv E _ _ fun i => ?_
    simp
  · congr 1
    funext i
    simp

/-- The replicas of a second group are integrated out. -/
theorem chaosCross_avg_inl {ρ : Type} [Fintype ρ] [DecidableEq ρ] (H : κ ⊕ ρ → (S → Bool) → ℝ)
    (f : (κ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun k => σ (.inl k)) = typedAvg (fun k => H (.inl k)) f := by
  rw [chaosCross_avg_eq, chaosCross_avg_eq,
    ← (Equiv.sumArrowEquivProdArrow κ ρ (S → Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∑ τ : ρ → S → Bool, ∏ r, chaosCrossOne (H (.inr r)) (τ r) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp only [chaosCrossOne_sum, Finset.prod_const_one]
  simp only [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h, mul_one]

theorem chaosCross_avg_marginal {e : κ → ι} (he : Function.Injective e)
    (H : ι → (S → Bool) → ℝ) (f : (κ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun k => σ (e k)) = typedAvg (fun k => H (e k)) f := by
  classical
  let E : κ ⊕ ((Set.range e)ᶜ : Set ι) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  have hE (k : κ) : E (.inl k) = e k := by simp [E]
  have h₁ := chaosCross_avg_reindex E H fun σ => f fun k => σ (.inl k)
  have h₂ := chaosCross_avg_inl (fun r => H (E r)) f
  simp only [hE] at h₁ h₂
  exact h₁.symm.trans h₂

/-- **Marginals**: a function of the replicas `σ (e k)` has the moment of a function of replicas
with the inverse temperatures `b (e k)`. -/
theorem chaosCross_marginal {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (b : ι → ℝ)
    {e : κ → ι} (he : Function.Injective e) (f : (κ → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f fun k => σ (e k)) = typedMoment W (fun k => b (e k)) f :=
  integral_congr_ae (ae_of_all _ fun g =>
    chaosCross_avg_marginal he (fun i => gaussHam (bondCoeff W (b i)) g) f)

/-- A function of two different replicas. -/
theorem chaosCross_marginal_pair {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ)
    (b : ι → ℝ) {i j : ι} (hij : i ≠ j) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f (σ i) (σ j)) =
      typedMoment W ![b i, b j] fun σ => f (σ 0) (σ 1) := by
  have he : Function.Injective ![i, j] := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [hij, Ne.symm hij]
  have h := chaosCross_marginal W b he fun σ => f (σ 0) (σ 1)
  have hb : (fun k => b (![i, j] k)) = ![b i, b j] := by
    funext k
    fin_cases k <;> rfl
  rw [hb] at h
  exact h

end Marginal

/-! ## Two temperatures of the Kac model -/

/-- The two-temperature average of the Kac model is a typed moment of two replicas. -/
theorem chaosCross_kacCrossMoment {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β₁ β₂ : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacCrossMoment J β₁ β₂ f =
      typedMoment (fun y y' => J (y - y')) ![β₁, β₂] fun σ => f (σ 0) (σ 1) := by
  unfold kacCrossMoment typedMoment typedAvg
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Λ → Bool)).sum_comp]
  rfl

end KacSpinGlass.Limit
