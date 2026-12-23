-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedCavityGauss
public import KacSpinGlass.Limit.TypedCavityReduce

/-!
# Auxiliary replicas for every displayed replica

* `typedCav_aux_gibbs`: for a fixed disorder every normalization `Z a = ⟨cosh (z a)⟩` can be
  replaced by the mean of `cosh (z a)` over the `m` auxiliary replicas `(a, j)`, with an error of
  order `1/√m`.
* `typedCav_field_mean`: given the disorder away from `U` and all replicas, the cavity fields are
  Gaussian with covariance `cutCov`.
* `typedCav_aux`: the resulting identity for the mean over the disorder, with an explicit constant.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-! ## The pointwise error -/

section Pointwise

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- The inverse of a product is Lipschitz on the factors that are at least `1`. -/
theorem typedCav_inv_prod_sub_le {x y : ι → ℝ} (hx : ∀ a, 1 ≤ x a) (hy : ∀ a, 1 ≤ y a)
    (s : Finset ι) : |(∏ a ∈ s, x a)⁻¹ - (∏ a ∈ s, y a)⁻¹| ≤ ∑ a ∈ s, |x a - y a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set X := ∏ a ∈ s, x a
    set Y := ∏ a ∈ s, y a
    have hY : 1 ≤ Y := Finset.one_le_prod₀ fun a _ => hy a
    have h₁ : |(x a)⁻¹ - (y a)⁻¹| ≤ |x a - y a| := by
      simpa using inv_pow_sub_le (hx a) (hy a) 1
    have h₂ : (x a * X)⁻¹ - (y a * Y)⁻¹ =
        (x a)⁻¹ * (X⁻¹ - Y⁻¹) + Y⁻¹ * ((x a)⁻¹ - (y a)⁻¹) := by
      rw [mul_inv, mul_inv]
      ring
    have h₃ : |(x a)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hx a)))]
      exact inv_le_one_of_one_le₀ (hx a)
    have h₄ : |Y⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hY))]
      exact inv_le_one_of_one_le₀ hY
    rw [h₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₅ := mul_le_mul h₃ ih (abs_nonneg _) zero_le_one
    have h₆ := mul_le_mul h₄ h₁ (abs_nonneg _) zero_le_one
    linarith

variable [DecidableEq ι]

/-- The pointwise error of the auxiliary replicas. -/
theorem typedCav_aux_error {m : ℕ} (hm : 1 ≤ m) (A : Finset ι) (x : ι ⊕ ι × Fin m → ℝ)
    {Z : ι → ℝ} (hZ : ∀ a, 1 ≤ Z a) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : |t| ≤ 1) :
    |t * cavNum A (fun a => x (.inl a)) * (∏ a, Z a)⁻¹ - t * typedCavFun m A x| ≤
      ∑ a, (1 / 2) * (s⁻¹ * ∏ c, Real.cosh (x (.inl c)) ^ 2 +
        s * (cavDen m (fun j => x (.inr (a, j))) - Z a) ^ 2) := by
  set P := ∏ a, Real.cosh (x (.inl a))
  set d := fun a => cavDen m fun j => x (.inr (a, j))
  have hP : 0 ≤ P := Finset.prod_nonneg fun a _ => (Real.cosh_pos _).le
  have hN : |cavNum A fun a => x (.inl a)| ≤ P := cavNum_abs_le A _
  have h₁ : t * cavNum A (fun a => x (.inl a)) * (∏ a, Z a)⁻¹ - t * typedCavFun m A x =
      t * cavNum A (fun a => x (.inl a)) * ((∏ a, Z a)⁻¹ - (∏ a, d a)⁻¹) := by
    rw [typedCav_fun_eq, div_eq_mul_inv]
    ring
  have h₂ := typedCav_inv_prod_sub_le hZ (fun a => cavDen_ge hm fun j => x (.inr (a, j)))
    Finset.univ
  have h₃ : |t| * |cavNum A fun a => x (.inl a)| ≤ P := by
    simpa using mul_le_mul ht hN (abs_nonneg _) zero_le_one
  rw [h₁, abs_mul, abs_mul]
  refine (mul_le_mul h₃ h₂ (abs_nonneg _) hP).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₄ := weighted_mul_le hs P |Z a - d a|
  rwa [sq_abs, show (Z a - d a) ^ 2 = (d a - Z a) ^ 2 by ring, ← Finset.prod_pow] at h₄

end Pointwise

/-! ## The error for a fixed disorder -/

section Gibbs

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] {m : ℕ}
  {H z : ι ⊕ ι × Fin m → (S → Bool) → ℝ}

/-- A second moment of one replica is at most the one of the product over all replicas. -/
theorem typedCav_cosh_sq_le (H z : ι → (S → Bool) → ℝ) (a : ι) :
    gibbsOne (H a) (fun σ => Real.cosh (z a σ) ^ 2) ≤
      typedAvg H fun σ => ∏ c, Real.cosh (z c (σ c)) ^ 2 := by
  rw [← typedCav_avg_one H a]
  refine typedCav_avg_mono H fun σ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (Real.one_le_cosh _))

/-- The mean square error of the empirical normalization of the replica `a`. -/
theorem typedCav_den_sq_le (hm : 1 ≤ m) (hH : ∀ p, H (.inr p) = H (.inl p.1))
    (hz : ∀ p, z (.inr p) = z (.inl p.1)) (a : ι) :
    typedAvg H (fun τ => (cavDen m (fun j => z (.inr (a, j)) (τ (.inr (a, j)))) -
        gibbsOne (H (.inl a)) fun σ => Real.cosh (z (.inl a) σ)) ^ 2) ≤
      (1 / (m : ℝ)) * typedAvg (fun c => H (.inl c))
        fun σ => ∏ c, Real.cosh (z (.inl c) (σ c)) ^ 2 := by
  have he : Function.Injective fun j : Fin m => (Sum.inr (a, j) : ι ⊕ ι × Fin m) := by
    intro i j h
    simpa using h
  have h := typedCav_mean_sq H hm he (K := H (.inl a)) (fun j => hH (a, j)) fun σ =>
    Real.cosh (z (.inl a) σ)
  simp only [cavDen, hz]
  exact h.trans (mul_le_mul_of_nonneg_left
    (typedCav_cosh_sq_le (fun c => H (.inl c)) (fun c => z (.inl c)) a) (by positivity))

/-- **The error of the auxiliary replicas** for fixed Hamiltonians and fixed fields. -/
theorem typedCav_aux_gibbs (hm : 1 ≤ m) (A : Finset ι) (hH : ∀ p, H (.inr p) = H (.inl p.1))
    (hz : ∀ p, z (.inr p) = z (.inl p.1)) {f : (ι → S → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    |typedAvg (fun a => H (.inl a)) (fun σ => f σ * cavNum A fun a => z (.inl a) (σ a)) /
          ∏ a, gibbsOne (H (.inl a)) (fun σ => Real.cosh (z (.inl a) σ)) -
        typedAvg H (fun τ => f (fun a => τ (.inl a)) * typedCavFun m A fun i => z i (τ i))| ≤
      Fintype.card ι / Real.sqrt m *
        typedAvg (fun a => H (.inl a)) fun σ => ∏ a, Real.cosh (z (.inl a) (σ a)) ^ 2 := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm₀
  set Z := fun a => gibbsOne (H (.inl a)) fun σ => Real.cosh (z (.inl a) σ) with hZdef
  set E := typedAvg (fun a => H (.inl a)) fun σ => ∏ a, Real.cosh (z (.inl a) (σ a)) ^ 2
  have hZ (a : ι) : 1 ≤ Z a := by
    rw [hZdef, ← gibbsOne_const (H (.inl a)) 1]
    exact gibbsOne_mono _ fun σ => Real.one_le_cosh _
  have h₁ : typedAvg (fun a => H (.inl a)) (fun σ => f σ * cavNum A fun a => z (.inl a) (σ a)) /
      ∏ a, Z a = typedAvg H fun τ => f (fun a => τ (.inl a)) *
        cavNum A (fun a => z (.inl a) (τ (.inl a))) * (∏ a, Z a)⁻¹ := by
    rw [div_eq_inv_mul, ← typedCav_avg_inl H, ← typedCav_avg_const_mul]
    exact typedCav_avg_congr fun τ => mul_comm _ _
  have h₂ : typedAvg H (fun τ => ∏ c, Real.cosh (z (.inl c) (τ (.inl c))) ^ 2) = E :=
    typedCav_avg_inl H fun σ => ∏ c, Real.cosh (z (.inl c) (σ c)) ^ 2
  have h₃ : Real.sqrt m * (1 / (m : ℝ)) = (Real.sqrt m)⁻¹ := by
    have := Real.mul_self_sqrt hm₀.le
    field_simp
    linarith
  rw [h₁, ← typedCav_avg_sub]
  refine (typedCav_abs_avg_le H _).trans ((typedCav_avg_mono H fun τ =>
    typedCav_aux_error hm A (fun i => z i (τ i)) hZ hs (hf _)).trans ?_)
  rw [typedCav_avg_sum]
  have h₄ (a : ι) : typedAvg H (fun τ => (1 / 2) * ((Real.sqrt m)⁻¹ *
      ∏ c, Real.cosh (z (.inl c) (τ (.inl c))) ^ 2 + Real.sqrt m *
        (cavDen m (fun j => z (.inr (a, j)) (τ (.inr (a, j)))) - Z a) ^ 2)) ≤
      (Real.sqrt m)⁻¹ * E := by
    rw [typedCav_avg_const_mul, typedCav_avg_add, typedCav_avg_const_mul, typedCav_avg_const_mul,
      h₂]
    have h := mul_le_mul_of_nonneg_left (typedCav_den_sq_le hm hH hz a) hs.le
    rw [← mul_assoc, h₃] at h
    linarith
  refine (Finset.sum_le_sum fun a _ => h₄ a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Gibbs

/-! ## The mean over the disorder -/

section Mean

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] {W : Λ → Λ → ℝ}
  (b : ι → ℝ) (U : Λ) {m : ℕ} (A : Finset ι)

theorem typedCav_field_fun_integrable (b : ι ⊕ ι × Fin m → ℝ) (τ : ι ⊕ ι × Fin m → Λ → Bool) :
    Integrable (fun g => typedCavFun m A fun i => typedCavField W b U g i (τ i))
      (stdGaussian (Λ × Λ)) := by
  refine (prodCosh_integrable (fun a : ι => bondField W (b (.inl a)) U (τ (.inl a))) 1).mono'
    ((typedCav_fun_measurable A).comp
      (by unfold typedCavField gaussHam; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  simp only [pow_one]
  exact typedCav_fun_abs_le A _

/-- Given the disorder away from `U` and all replicas, the cavity fields are Gaussian with
covariance `cutCov`. -/
theorem typedCav_field_mean (hW : IsBondMatrix W) (b : ι ⊕ ι × Fin m → ℝ)
    (f : (ι → Λ → Bool) → ℝ) :
    ∫ g, typedAvg (typedCavHam W b U g) (fun τ =>
        f (fun a => τ (.inl a)) * typedCavFun m A fun i => typedCavField W b U g i (τ i))
        ∂stdGaussian (Λ × Λ) =
      typedMoment (cutSite W U) b fun τ =>
        f (fun a => τ (.inl a)) * typedGauss m A (cutCov W U b τ) := by
  rw [typedCav_decouple _ (awayFrom U) (fun i => bondCut_zero W (b i) U)
    (f := fun (τ : ι ⊕ ι × Fin m → Λ → Bool) g => f (fun a => τ (.inl a)) *
      typedCavFun m A fun i => typedCavField W b U g i (τ i))
    (fun τ => ((typedCav_fun_measurable A).comp
      (by unfold typedCavField gaussHam; fun_prop)).const_mul _)
    (fun τ => (typedCav_field_fun_integrable U A b τ).const_mul _)
    fun τ g g' h => by simp only [typedCavField, bondField_ham_congr W _ U h]]
  unfold typedMoment
  refine integral_congr_ae (ae_of_all _ fun g => typedCav_avg_congr fun τ => ?_)
  rw [integral_const_mul, ← typedCav_gram b U hW, ← typedCav_gauss_gram]
  rfl

omit [DecidableEq ι] in
theorem typedCav_prodCosh_integrable (σ : ι → Λ → Bool) :
    Integrable (fun g => ∏ a, Real.cosh (typedCavField W b U g a (σ a)) ^ 2)
      (stdGaussian (Λ × Λ)) :=
  prodCosh_integrable (fun a => bondField W (b a) U (σ a)) 2

/-- The second moment of the numerator. -/
theorem typedCav_prodCosh_le (hW : IsBondMatrix W) {B : ℝ} (hb : ∀ a, |b a| ≤ B) :
    ∫ g, typedAvg (typedCavHam W b U g)
        (fun σ => ∏ a, Real.cosh (typedCavField W b U g a (σ a)) ^ 2) ∂stdGaussian (Λ × Λ) ≤
      momBound B (Fintype.card ι) 2 := by
  rw [typedCav_decouple _ (awayFrom U) (fun i => bondCut_zero W (b i) U)
    (fun σ => by unfold typedCavField gaussHam; fun_prop) (typedCav_prodCosh_integrable b U)
    fun σ g g' h => by simp only [typedCavField, bondField_ham_congr W _ U h]]
  refine typedCav_const_le _ fun σ =>
    prodCosh_moment (fun a => bondField W (b a) U (σ a)) 2 fun a =>
      (bondField_var_le (b a) U hW (σ a)).trans ?_
  exact sq_le_sq.mpr ((hb a).trans (le_abs_self B))

/-- **The typed cavity identity with auxiliary replicas.** -/
theorem typedCav_aux (hW : IsBondMatrix W) (hm : 1 ≤ m) {B : ℝ} (hb : ∀ a, |b a| ≤ B)
    {f : (ι → Λ → Bool) → ℝ} (hf₁ : ∀ σ, |f σ| ≤ 1) (hf : SiteFree U f) :
    |typedMoment W b (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) -
        typedMoment (cutSite W U) (auxBeta b m) (fun τ =>
          f (fun a => τ (.inl a)) * typedGauss m A (cutCov W U (auxBeta b m) τ))| ≤
      Fintype.card ι * momBound B (Fintype.card ι) 2 / Real.sqrt m := by
  have hi₁ := typedCav_const_integrable (fun a => bondCoeff W (b a))
    fun σ => f σ * ∏ a ∈ A, spin (σ a U)
  have hi₂ := typedCav_integrable (fun i => bondCoeff (cutSite W U) (auxBeta b m i))
    (f := fun τ g => f (fun a => τ (.inl a)) *
      typedCavFun m A fun i => typedCavField W (auxBeta b m) U g i (τ i))
    fun τ => (typedCav_field_fun_integrable U A (auxBeta b m) τ).const_mul _
  have hi₃ := typedCav_integrable (fun a => bondCoeff (cutSite W U) (b a))
    (typedCav_prodCosh_integrable (W := W) b U)
  rw [← typedCav_field_mean U A hW (auxBeta b m) f]
  unfold typedMoment
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi₃.const_mul (Fintype.card ι / Real.sqrt m))
    (ae_of_all _ fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs, typedCav_eq_cut W b g A hf]
    exact typedCav_aux_gibbs (H := typedCavHam W (auxBeta b m) U g)
      (z := typedCavField W (auxBeta b m) U g) hm A (fun _ => rfl) (fun _ => rfl) hf₁
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (typedCav_prodCosh_le b U hW hb)
      (by positivity)).trans_eq ?_
    ring

end Mean

end KacSpinGlass.Limit
