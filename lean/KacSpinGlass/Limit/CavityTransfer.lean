-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityReduce

/-!
# The transfer bound and the auxiliary replicas

* `redMoment_le`: `E⟨f⟩⁻ ≤ exp(|ι| β²/2) E⟨f⟩` for a nonnegative function `f` that does not depend
  on the spins at `U`. The proof uses the tangent `x⁻ᵏ ≥ 1 + k (1 - x)` at `x = Z / E Z`.
* `aux_gibbs`: the normalization `Z = ⟨cosh z⟩⁻` can be replaced by the mean of `cosh z` over `m`
  auxiliary replicas, with an error of order `1/√m` that depends only on `β`, on the number of
  replicas and on the sup norm of the test function.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-! ## Two elementary inequalities -/

theorem inv_pow_tangent {x : ℝ} (hx : 0 < x) (k : ℕ) : 1 + k * (1 - x) ≤ (x ^ k)⁻¹ := by
  have h₁ : 1 - x ≤ x⁻¹ - 1 := by
    have h : 0 ≤ (x - 1) ^ 2 * x⁻¹ := by positivity
    have he : (x - 1) ^ 2 * x⁻¹ = x + x⁻¹ - 2 := by
      field_simp
      ring
    linarith
  have h₂ := one_add_mul_le_pow (a := x⁻¹ - 1) (by linarith [inv_pos.mpr hx]) k
  rw [add_sub_cancel, inv_pow] at h₂
  have := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)
  linarith

theorem inv_pow_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (n : ℕ) :
    |(x ^ n)⁻¹ - (y ^ n)⁻¹| ≤ n * |x - y| := by
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans_le hy
  have h₁ : |x⁻¹ - y⁻¹| ≤ |x - y| := by
    rw [inv_sub_inv hx₀.ne' hy₀.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hx₀ hy₀)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)
  induction n with
  | zero => simp
  | succ n ih =>
    have h₂ : (x ^ (n + 1))⁻¹ - (y ^ (n + 1))⁻¹ =
        x⁻¹ * ((x ^ n)⁻¹ - (y ^ n)⁻¹) + (y ^ n)⁻¹ * (x⁻¹ - y⁻¹) := by
      rw [pow_succ, pow_succ, mul_inv, mul_inv]
      ring
    have h₃ : |x⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hx₀)]
      exact inv_le_one_of_one_le₀ hx
    have h₄ : |(y ^ n)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hy₀ n))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hy)
    rw [h₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₅ := mul_le_mul h₃ ih (abs_nonneg _) zero_le_one
    have h₆ := mul_le_mul h₄ h₁ (abs_nonneg _) zero_le_one
    push_cast
    linarith

theorem weighted_mul_le {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    x * y ≤ (1 / 2) * (s⁻¹ * x ^ 2 + s * y ^ 2) := by
  have h : 0 ≤ s⁻¹ * (x - s * y) ^ 2 := by positivity
  have he : s⁻¹ * (x - s * y) ^ 2 = s⁻¹ * x ^ 2 + s * y ^ 2 - 2 * (x * y) := by
    field_simp
    ring
  linarith

theorem cosh_linear {κ : Type} [Fintype κ] (c : κ → ℝ) :
    Integrable (fun g => Real.cosh (∑ k, c k * g k)) (stdGaussian κ) ∧
      ∫ g, Real.cosh (∑ k, c k * g k) ∂stdGaussian κ = Real.exp ((∑ k, c k ^ 2) / 2) := by
  have h₁ := exp_linear c 1
  have h₂ := exp_linear c (-1)
  simp only [one_mul, one_pow, neg_mul, neg_sq] at h₁ h₂
  simp_rw [Real.cosh_eq]
  refine ⟨(h₁.1.add h₂.1).div_const 2, ?_⟩
  rw [integral_div, integral_add h₁.1 h₂.1, h₁.2, h₂.2]
  ring

/-! ## The transfer bound -/

section Transfer

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] {J : Λ → ℝ} (β : ℝ) (U : Λ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem field_congr (J : Λ → ℝ) {g g' : Λ × Λ → ℝ} (h : ∀ p, ¬awayFrom U p → g p = g' p) :
    gaussHam (fieldCoeff J β U) g = gaussHam (fieldCoeff J β U) g' :=
  gaussHam_congr _ (fun p => ¬awayFrom U p)
    (fun σ p hp => fieldCoeff_zero J β U σ p (not_not.mp hp)) h

/-- The mean of `⟨f⟩⁻ ⟨cosh z⟩⁻`. -/
theorem red_mul_cavZ_le (hJ : IsCouplingProfile J) {f : (ι → Λ → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    Integrable (fun g => gibbsAvg (gaussHam (redCoeff J β U) g) ι f * cavZ J β U g)
        (stdGaussian (Λ × Λ)) ∧
      ∫ g, gibbsAvg (gaussHam (redCoeff J β U) g) ι f * cavZ J β U g ∂stdGaussian (Λ × Λ) ≤
        Real.exp (β ^ 2 / 2) * redMoment J β U ι f := by
  let F := fun (σ : ι ⊕ Unit → Λ → Bool) (g : Λ × Λ → ℝ) =>
    f (fun a => σ (.inl a)) * Real.cosh (gaussHam (fieldCoeff J β U) g (σ (.inr ())))
  have he (g : Λ × Λ → ℝ) : gibbsAvg (gaussHam (redCoeff J β U) g) ι f * cavZ J β U g =
      gibbsAvg (gaussHam (redCoeff J β U) g) (ι ⊕ Unit) fun σ => F σ g := by
    rw [cavZ, gibbsOne_eq]
    exact (gibbsAvg_sum_mul _ ι Unit f fun σ =>
      Real.cosh (gaussHam (fieldCoeff J β U) g (σ ()))).symm
  have hi (σ) : Integrable (F σ) (stdGaussian (Λ × Λ)) :=
    (cosh_linear (fieldCoeff J β U (σ (.inr ())))).1.const_mul _
  simp_rw [he]
  refine ⟨gibbs_integrable _ hi, ?_⟩
  rw [gibbs_decouple _ (awayFrom U) (redCoeff_zero J β U)
    (fun σ => by unfold F gaussHam; fun_prop) hi fun σ g g' h => by
      simp only [F, field_congr β U J h]]
  have hb (σ : ι ⊕ Unit → Λ → Bool) : ∫ g, F σ g ∂stdGaussian (Λ × Λ) ≤
      Real.exp (β ^ 2 / 2) * f fun a => σ (.inl a) := by
    have h := (cosh_linear (fieldCoeff J β U (σ (.inr ())))).2
    simp only [F]
    rw [integral_const_mul]
    unfold gaussHam
    rw [h, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf _)
    linarith [field_var_le β U hJ (σ (.inr ()))]
  refine (gibbs_const_mono _ hb).trans_eq ?_
  simp_rw [ident_gibbsAvg_const_mul, gibbsAvg_inl]
  rw [integral_const_mul]
  rfl

theorem kac_eq_red_div {f : (ι → Λ → Bool) → ℝ} (hf : FreeAt U f) (g : Λ × Λ → ℝ) :
    gibbsAvg (gaussHam (kacCoeff J β) g) ι f =
      gibbsAvg (gaussHam (redCoeff J β U) g) ι
        (fun σ => f σ * ∏ a, Real.cosh (gaussHam (fieldCoeff J β U) g (σ a))) /
      cavZ J β U g ^ Fintype.card ι := by
  have h := kac_eq_red J β g (∅ : Finset ι) hf
  simpa [cavNum] using h

/-- The pointwise lower bound of the full average. -/
theorem kac_ge {f : (ι → Λ → Bool) → ℝ} (hf : FreeAt U f) (hf₀ : ∀ σ, 0 ≤ f σ) {c : ℝ}
    (hc : 0 < c) (g : Λ × Λ → ℝ) :
    (1 + Fintype.card ι) * gibbsAvg (gaussHam (redCoeff J β U) g) ι f -
        Fintype.card ι / c * (gibbsAvg (gaussHam (redCoeff J β U) g) ι f * cavZ J β U g) ≤
      c ^ Fintype.card ι * gibbsAvg (gaussHam (kacCoeff J β) g) ι f := by
  set k := Fintype.card ι
  set F := gibbsAvg (gaussHam (redCoeff J β U) g) ι f with hF
  have hZ := zero_lt_one.trans_le (cavZ_ge J β (U := U) g)
  set Z := cavZ J β U g
  have hF₀ : 0 ≤ F := by
    rw [hF, ← ident_gibbsAvg_const (gaussHam (redCoeff J β U) g) ι 0]
    exact ident_gibbsAvg_mono _ ι hf₀
  have h₁ : F ≤ gibbsAvg (gaussHam (redCoeff J β U) g) ι
      (fun σ => f σ * ∏ a, Real.cosh (gaussHam (fieldCoeff J β U) g (σ a))) :=
    ident_gibbsAvg_mono _ ι fun σ => le_mul_of_one_le_right (hf₀ σ)
      (Finset.one_le_prod₀ fun a _ => Real.one_le_cosh _)
  have h₂ := inv_pow_tangent (div_pos hZ hc) k
  have h₃ : F * (((Z / c) ^ k)⁻¹) = c ^ k * (F / Z ^ k) := by
    rw [div_pow]
    field_simp
  calc (1 + (k : ℝ)) * F - k / c * (F * Z) = F * (1 + k * (1 - Z / c)) := by
        field_simp
        ring
    _ ≤ F * ((Z / c) ^ k)⁻¹ := mul_le_mul_of_nonneg_left h₂ hF₀
    _ = c ^ k * (F / Z ^ k) := h₃
    _ ≤ _ := by
        rw [kac_eq_red_div β U hf g]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h₁ (pow_pos hZ k).le) (pow_pos hc k).le

/-- **The transfer bound**: for a nonnegative function `f` that does not depend on the spins at
`U`, `E⟨f⟩⁻ ≤ exp(|ι| β²/2) E⟨f⟩`. -/
theorem redMoment_le (hJ : IsCouplingProfile J) {f : (ι → Λ → Bool) → ℝ} (hf₀ : ∀ σ, 0 ≤ f σ)
    (hf : ∀ σ σ' : ι → Λ → Bool, (∀ a x, x ≠ U → σ a x = σ' a x) → f σ = f σ') :
    redMoment J β U ι f ≤ Real.exp (Fintype.card ι * β ^ 2 / 2) * kacMoment J β ι f := by
  set c := Real.exp (β ^ 2 / 2)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨hi, hb⟩ := red_mul_cavZ_le β U hJ hf₀
  have hr := gibbs_const_integrable (redCoeff J β U) f
  have h := integral_mono ((hr.const_mul (1 + (Fintype.card ι : ℝ))).sub
      (hi.const_mul (Fintype.card ι / c)))
    ((ident_integrable_gibbsAvg J β ι f).const_mul (c ^ Fintype.card ι))
    fun g => kac_ge β U hf hf₀ hc g
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hr.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  change (1 + (Fintype.card ι : ℝ)) * redMoment J β U ι f - _ ≤ _ * kacMoment J β ι f at h
  have hb' := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (Fintype.card ι : ℝ) / c by positivity)
  have he : (Fintype.card ι : ℝ) / c * (c * redMoment J β U ι f) =
      Fintype.card ι * redMoment J β U ι f := by
    field_simp
  have hp : c ^ Fintype.card ι = Real.exp (Fintype.card ι * β ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hb'
  rw [hp] at h
  linarith

end Transfer

/-! ## Auxiliary replicas -/

section Aux

variable {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)

theorem gibbsAvg_sub (ι : Type) [Fintype ι] [DecidableEq ι] (f h : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => f σ - h σ) = gibbsAvg H ι f - gibbsAvg H ι h := by
  have e₁ := ident_gibbsAvg_add H ι f fun σ => (-1) * h σ
  rw [ident_gibbsAvg_const_mul] at e₁
  rw [gibbsAvg_congr H ι (f' := fun σ => f σ + (-1) * h σ) fun σ => by ring, e₁]
  ring

/-- The pointwise error of the auxiliary replicas. -/
theorem aux_error {n m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin n)) (x : Fin n ⊕ Fin m → ℝ) {Z s B : ℝ}
    (hZ : 1 ≤ Z) (hs : 0 < s) {t : ℝ} (ht : |t| ≤ B) :
    |t * cavNum A (fun a => x (.inl a)) * (Z ^ n)⁻¹ - t * cavFun n m A x| ≤
      B * n / 2 * (s⁻¹ * ∏ a, Real.cosh (x (.inl a)) ^ 2 +
        s * (cavDen m (fun j => x (.inr j)) - Z) ^ 2) := by
  set P := ∏ a, Real.cosh (x (.inl a))
  set d := cavDen m fun j => x (.inr j)
  have hB : 0 ≤ B := (abs_nonneg t).trans ht
  have hP : 0 ≤ P := Finset.prod_nonneg fun a _ => (Real.cosh_pos _).le
  have hN : |cavNum A fun a => x (.inl a)| ≤ P := cavNum_abs_le A _
  have h₁ : t * cavNum A (fun a => x (.inl a)) * (Z ^ n)⁻¹ - t * cavFun n m A x =
      t * cavNum A (fun a => x (.inl a)) * ((Z ^ n)⁻¹ - (d ^ n)⁻¹) := by
    rw [cavFun_eq, div_eq_mul_inv]
    ring
  have h₂ := inv_pow_sub_le hZ (cavDen_ge hm fun j => x (.inr j)) n
  have h₃ := weighted_mul_le hs P |Z - d|
  rw [sq_abs, show (Z - d) ^ 2 = (d - Z) ^ 2 by ring] at h₃
  rw [h₁, abs_mul, abs_mul]
  calc |t| * |cavNum A fun a => x (.inl a)| * |(Z ^ n)⁻¹ - (d ^ n)⁻¹|
      ≤ B * P * (n * |Z - d|) := by
        refine mul_le_mul (mul_le_mul ht hN (abs_nonneg _) hB) h₂ (abs_nonneg _)
          (mul_nonneg hB hP)
    _ = B * n * (P * |Z - d|) := by ring
    _ ≤ B * n * ((1 / 2) * (s⁻¹ * P ^ 2 + s * (d - Z) ^ 2)) :=
        mul_le_mul_of_nonneg_left h₃ (mul_nonneg hB (Nat.cast_nonneg n))
    _ = _ := by
        rw [Finset.prod_pow]
        ring

/-- The error of the auxiliary replicas for a fixed Hamiltonian and a fixed field `z`. -/
theorem aux_gibbs {n m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin n)) (z : (S → Bool) → ℝ)
    {f : (Fin n → S → Bool) → ℝ} {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) :
    |gibbsAvg H (Fin n) (fun σ => f σ * cavNum A fun a => z (σ a)) /
          gibbsOne H (fun σ => Real.cosh (z σ)) ^ n -
        gibbsAvg H (Fin n ⊕ Fin m)
          (fun τ => f (fun a => τ (.inl a)) * cavFun n m A fun i => z (τ i))| ≤
      B * n / 2 / Real.sqrt m *
        (gibbsAvg H (Fin n) (fun σ => ∏ a, Real.cosh (z (σ a)) ^ 2) +
          gibbsAvg H Unit fun σ => ∏ a, Real.cosh (z (σ a)) ^ 2) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm₀
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf fun _ _ => true)
  set Z := gibbsOne H fun σ => Real.cosh (z σ) with hZdef
  have hZ : 1 ≤ Z := by
    rw [hZdef, ← gibbsOne_const H 1]
    exact gibbsOne_mono H fun σ => Real.one_le_cosh _
  have h₁ : gibbsAvg H (Fin n) (fun σ => f σ * cavNum A fun a => z (σ a)) / Z ^ n =
      gibbsAvg H (Fin n ⊕ Fin m) fun τ => f (fun a => τ (.inl a)) *
        cavNum A (fun a => z (τ (.inl a))) * (Z ^ n)⁻¹ := by
    have h := gibbsAvg_inl H (Fin n) (Fin m) fun σ => (Z ^ n)⁻¹ * (f σ * cavNum A fun a => z (σ a))
    rw [ident_gibbsAvg_const_mul H (Fin n)] at h
    rw [div_eq_inv_mul, ← h]
    exact gibbsAvg_congr H _ fun τ => by ring
  have h₂ := gibbsAvg_mean_sq H (Fin n) hm fun σ => Real.cosh (z σ)
  have h₃ : gibbsAvg H Unit (fun σ => ∏ a, Real.cosh (z (σ a)) ^ 2) =
      gibbsOne H fun σ => Real.cosh (z σ) ^ 2 := by
    rw [gibbsOne_eq]
    simp
  have h₄ := gibbsAvg_inl H (Fin n) (Fin m) fun σ => ∏ a, Real.cosh (z (σ a)) ^ 2
  have h₅ : Real.sqrt m * (1 / (m : ℝ)) = (Real.sqrt m)⁻¹ := by
    have := Real.mul_self_sqrt hm₀.le
    field_simp
    linarith
  rw [h₁, ← gibbsAvg_sub]
  refine (ident_abs_gibbsAvg_le H _ _).trans ((ident_gibbsAvg_mono H _ fun τ =>
    aux_error hm A (fun i => z (τ i)) hZ hs (hf _)).trans ?_)
  rw [ident_gibbsAvg_const_mul, ident_gibbsAvg_add, ident_gibbsAvg_const_mul,
    ident_gibbsAvg_const_mul, h₄, h₃]
  have h₆ := mul_le_mul_of_nonneg_left h₂ hs.le
  rw [← mul_assoc, h₅] at h₆
  calc _ ≤ B * n / 2 * ((Real.sqrt m)⁻¹ * gibbsAvg H (Fin n) (fun σ => ∏ a, Real.cosh (z (σ a)) ^ 2)
        + (Real.sqrt m)⁻¹ * gibbsOne H fun σ => Real.cosh (z σ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h₆) (by positivity)
    _ = _ := by ring

end Aux

end KacSpinGlass.Limit
