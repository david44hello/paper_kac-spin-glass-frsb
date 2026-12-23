-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitGroup
public import KacSpinGlass.Limit.TypedDefs
public import KacSpinGlass.Proofs.IdentificationArray

/-!
# Finite systems with two types of replicas

* `typedMoment` is linear: it is a finite sum with weights `typedProb` that do not depend on the
  observable.
* `typedMoment_type`: an observable of the replicas of one type has the one-temperature moment
  `kacMoment`.
* `moment_field_close`: the overlaps weighted with the interaction at a site of the window can be
  replaced by the window overlaps in every continuous test function.
-/

@[expose] public section

namespace KacSpinGlass.Limit.TypedBasic

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The average of one system -/

section Avg

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The probability of the configuration `σ` of all replicas. -/
noncomputable def typedProb (H : ι → (S → Bool) → ℝ) (σ : ι → S → Bool) : ℝ :=
  (∏ i, Real.exp (H i (σ i))) / ∏ i, ∑ τ, Real.exp (H i τ)

theorem typedAvg_eq_sum (H : ι → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H f = ∑ σ, typedProb H σ * f σ := by
  unfold typedAvg typedProb
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

omit [DecidableEq ι] in
theorem typedProb_eq_prod (H : ι → (S → Bool) → ℝ) (σ : ι → S → Bool) :
    typedProb H σ = ∏ i, Real.exp (H i (σ i)) / ∑ τ, Real.exp (H i τ) :=
  (Finset.prod_div_distrib _ _).symm

omit [DecidableEq ι] in
theorem typedProb_nonneg (H : ι → (S → Bool) → ℝ) (σ : ι → S → Bool) : 0 ≤ typedProb H σ :=
  div_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun i _ => (ident_Z_pos (H i)).le)

theorem sum_typedProb (H : ι → (S → Bool) → ℝ) : ∑ σ, typedProb H σ = 1 := by
  simp_rw [typedProb_eq_prod]
  rw [← Fintype.prod_sum fun i τ => Real.exp (H i τ) / ∑ τ', Real.exp (H i τ')]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.sum_div, div_self (ident_Z_pos (H i)).ne']

theorem typedProb_le_one (H : ι → (S → Bool) → ℝ) (σ : ι → S → Bool) : typedProb H σ ≤ 1 := by
  rw [← sum_typedProb H]
  exact Finset.single_le_sum (fun τ _ => typedProb_nonneg H τ) (Finset.mem_univ σ)

/-- Replicas with the same Hamiltonian. -/
theorem typedAvg_same (H : (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg (fun _ => H) f = gibbsAvg H ι f := by
  unfold typedAvg gibbsAvg
  rw [Finset.prod_const, Finset.card_univ]

/-- The replicas of the second group integrate to one. -/
theorem typedAvg_inl (H : ι ⊕ κ → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun i => σ (.inl i)) = typedAvg (fun i => H (.inl i)) f := by
  rw [typedAvg_eq_sum, typedAvg_eq_sum,
    ← (Equiv.sumArrowEquivProdArrow ι κ (S → Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h (τ : κ → S → Bool) :
      typedProb H ((Equiv.sumArrowEquivProdArrow ι κ (S → Bool)).symm (σ, τ)) =
        typedProb (fun i => H (.inl i)) σ * typedProb (fun k => H (.inr k)) τ := by
    simp only [typedProb_eq_prod, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  simp only [h]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_typedProb, mul_one]

/-- Relabelling the replicas along a bijection. -/
theorem typedAvg_reindex (H : ι → (S → Bool) → ℝ) (e : ι ≃ κ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H f = typedAvg (fun k => H (e.symm k)) fun τ => f fun a => τ (e a) := by
  rw [typedAvg_eq_sum, typedAvg_eq_sum]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  have h1 : (fun a => (e.arrowCongr (Equiv.refl (S → Bool))) σ (e a)) = σ := by
    funext a
    simp
  rw [h1, typedProb_eq_prod, typedProb_eq_prod]
  congr 1
  exact (Equiv.prod_comp e.symm fun a =>
    Real.exp (H a (σ a)) / ∑ τ, Real.exp (H a τ)).symm

/-- An observable of the replicas `e b` has the average of `κ`-indexed replicas. -/
theorem typedAvg_marginal (H : ι → (S → Bool) → ℝ) {e : κ → ι} (he : Function.Injective e)
    (f : (κ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun b => σ (e b)) = typedAvg (fun b => H (e b)) f := by
  classical
  let E : ι ≃ κ ⊕ ((Set.range e)ᶜ : Set ι) :=
    ((Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))).symm
  have hE (b : κ) : E (e b) = .inl b := by
    rw [Equiv.symm_apply_eq]
    simp
  have hE' (b : κ) : E.symm (.inl b) = e b := by rw [← hE, Equiv.symm_apply_apply]
  rw [typedAvg_reindex H E]
  simp only [hE]
  rw [typedAvg_inl]
  simp only [hE']

end Avg

/-! ## The disorder average -/

section Moment

variable {Λ ι κ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (W : Λ → Λ → ℝ) (b : ι → ℝ)

/-- The disorder average of the probability of a configuration of the replicas. -/
noncomputable def typedWgt (σ : ι → Λ → Bool) : ℝ :=
  ∫ g, typedProb (fun i => gaussHam (bondCoeff W (b i)) g) σ ∂(stdGaussian (Λ × Λ))

theorem integrable_typedProb (σ : ι → Λ → Bool) :
    Integrable (fun g => typedProb (fun i => gaussHam (bondCoeff W (b i)) g) σ)
      (stdGaussian (Λ × Λ)) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun g => ?_)
  · unfold typedProb gaussHam
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (typedProb_nonneg _ σ)]
    exact typedProb_le_one _ σ

theorem typedMoment_eq_sum (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b f = ∑ σ, typedWgt W b σ * f σ := by
  unfold typedMoment typedWgt
  simp_rw [typedAvg_eq_sum]
  rw [integral_finsetSum _ fun σ _ => (integrable_typedProb W b σ).mul_const _]
  exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _

theorem typedMoment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => c * f σ) = c * typedMoment W b f := by
  rw [typedMoment_eq_sum, typedMoment_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem typedMoment_sum {α : Type} (s : Finset α) (f : α → (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => ∑ w ∈ s, f w σ) = ∑ w ∈ s, typedMoment W b (f w) := by
  simp_rw [typedMoment_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- An observable of the replicas `e i`, which all have the inverse temperature `β`. -/
theorem typedMoment_marginal {β : ℝ} {e : κ → ι} (he : Function.Injective e)
    (hb : ∀ i, b (e i) = β) (f : (κ → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f fun i => σ (e i)) = bondMoment W β κ f := by
  unfold typedMoment bondMoment
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [typedAvg_marginal _ he, ← typedAvg_same]
  simp_rw [hb]

end Moment

/-! ## The replicas of one type in the Kac model -/

section Kac

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : Bool → ℝ)

/-- The number of a replica as a label of type `a`. -/
def typeLabel {n : ℕ} (a : Bool) (i : Fin n) : Bool × Fin n := (a, i)

theorem typeLabel_injective {n : ℕ} (a : Bool) : Function.Injective (typeLabel (n := n) a) :=
  fun _ _ h => (Prod.ext_iff.1 h).2

/-- An observable of the replicas of type `a` has the one-temperature moment. -/
theorem typedMoment_type {n : ℕ} (a : Bool) (f : (Fin n → Λ → Bool) → ℝ) :
    typedMoment (fun y y' => J (y - y')) (fun l : Bool × Fin n => β l.1)
        (fun σ => f fun i => σ (a, i)) = kacMoment J (β a) (Fin n) f := by
  rw [← bondMoment_kac]
  exact typedMoment_marginal _ _ (typeLabel_injective a) (fun _ => rfl) f

end Kac

/-! ## The interaction-weighted overlap and the window overlap -/

section Close

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] {J : Λ → ℝ}

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

omit [DecidableEq Λ] in
theorem jOverlap_self (hJ : IsCouplingProfile J) (σ : Λ → Bool) (x : Λ) : jOverlap J σ σ x = 1 := by
  unfold jOverlap
  simp_rw [spin_mul_self, mul_one]
  rw [← hJ.2.2]
  exact (Equiv.subLeft x).sum_comp J

omit [DecidableEq Λ] in
theorem jOverlap_abs_le (hJ : IsCouplingProfile J) (σ τ : Λ → Bool) (x : Λ) :
    |jOverlap J σ τ x| ≤ 1 := by
  rw [← jOverlap_self hJ σ x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, ident_abs_spin_mul, spin_mul_self, abs_of_nonneg (hJ.1 _)]

/-- The sum of the squares of the differences of both overlap arrays of `n` replicas. -/
noncomputable def overlapGap (J : Λ → ℝ) (D : Finset Λ) (x : Λ) {n : ℕ}
    (σ : Fin n → Λ → Bool) : ℝ :=
  ∑ i, ∑ j, (fieldMatrix J x σ i j - overlapMatrix D σ i j) ^ 2

/-- The mean of the difference of both arrays from the mean for two replicas. -/
theorem kacMoment_overlapGap_le (hJ : IsCouplingProfile J) {D : Finset Λ} {x : Λ} (hx : x ∈ D)
    {β ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (h : kacMoment J β (Fin 2) (fun σ => (jOverlap J (σ 0) (σ 1) x -
      overlap D (σ 0) (σ 1)) ^ 2) ≤ ε) :
    kacMoment J β (Fin n) (overlapGap J D x) ≤ n * (n * ε) := by
  unfold overlapGap
  rw [ident_kacMoment_sum]
  have key (i j : Fin n) : kacMoment J β (Fin n) (fun σ =>
      (fieldMatrix J x σ i j - overlapMatrix D σ i j) ^ 2) ≤ ε := by
    by_cases hij : i = j
    · subst hij
      have h1 (σ : Fin n → Λ → Bool) :
          (fieldMatrix J x σ i i - overlapMatrix D σ i i) ^ 2 = 0 := by
        rw [fieldMatrix, overlapMatrix, jOverlap_self hJ, overlap_self D hx, sub_self, zero_pow
          two_ne_zero]
      simp_rw [h1]
      rwa [ident_kacMoment_const]
    · have he : Function.Injective ![i, j] := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]
      refine le_trans (le_of_eq ?_) h
      exact kacMoment_marginal J β he fun τ =>
        (jOverlap J (τ 0) (τ 1) x - overlap D (τ 0) (τ 1)) ^ 2
  calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ident_kacMoment_sum]
        exact Finset.sum_le_sum fun j _ => key i j
    _ = n * (n * ε) := by simp

end Close

section Sequence

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β q2 : ℝ} {Cons : Set Construction}

/-- The mean of the difference of both arrays tends to zero. -/
theorem overlapGap_small (h : LocalInputs β q2 Cons J D) (hx : ∀ᶠ k in atTop, x k ∈ D k) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, kacMoment (J k) β (Fin n) (overlapGap (J k) (D k) (x k)) ≤ ε := by
  have hε' : 0 < ε / ((n : ℝ) * n + 1) := by positivity
  filter_upwards [h.profile, hx, h.cavity _ hε'] with k h1 h2 h3
  refine (kacMoment_overlapGap_le h1.1 h2 hε'.le n (h3 _ h2)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- In a continuous test function the overlaps weighted with the interaction can be replaced by the
window overlaps, also in the presence of a bounded factor. -/
theorem moment_field_close (h : LocalInputs β q2 Cons J D) (hx : ∀ᶠ k in atTop, x k ∈ D k) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : (Fin n → Λ k → Bool) → ℝ, (∀ σ, |P σ| ≤ 1) →
      |kacMoment (J k) β (Fin n) (fun σ => P σ * T (fieldMatrix (J k) (x k) σ)) -
        kacMoment (J k) β (Fin n) (fun σ => P σ * T (overlapMatrix (D k) σ))| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := ident_unif_quadratic T hT (half_pos hε)
  have hε' : 0 < ε / 2 / (C + 1) := by positivity
  filter_upwards [h.profile, overlapGap_small h hx n hε'] with k h1 h2 P hP
  refine (ident_kac_compare (J k) β (Fin n) T hC0 hC P hP _ _
    (fun σ => ident_norm_le2 _ fun i j => jOverlap_abs_le h1.1 _ _ _)
    (fun σ => ident_norm_le2 _ fun i j => ident_abs_overlap_le _ _ _) (overlapGap (J k) (D k) (x k))
    fun σ => ident_dist_sq_le2 _ _).trans ?_
  have h3 : C * kacMoment (J k) β (Fin n) (overlapGap (J k) (D k) (x k)) ≤ C * (ε / 2 / (C + 1)) :=
    mul_le_mul_of_nonneg_left h2 hC0
  have h4 : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Sequence

end KacSpinGlass.Limit.TypedBasic
