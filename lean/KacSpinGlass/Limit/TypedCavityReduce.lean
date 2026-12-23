-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondReduce
public import KacSpinGlass.Limit.CavityTransfer
public import KacSpinGlass.Limit.TypedCavityAvg
public import KacSpinGlass.Limit.TypedCavityDefs

/-!
# Removing one site for replicas with their own inverse temperatures

* `typedCav_decouple`: an observable that depends only on the disorder that the Hamiltonians do not
  use can be replaced by its mean over the disorder.
* `typedCav_eq_cut`: the exact identity for a fixed disorder: a Gibbs average with the spins at `U`
  is an average for the system without the bonds at `U`, divided by the product of the
  normalizations `Z a = ⟨cosh (b a z)⟩⁻` of the replicas.
* `typedCav_mul_Z_le`, `typedCav_ge`: the two halves of the transfer bound.
* `typedCav_gram`: the covariance of the cavity fields of all replicas is `cutCov`, so `cutCov` is
  positive semidefinite, and its diagonal is at most `B²` if `|b i| ≤ B`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

/-! ## The mean over the disorder -/

section Disorder

variable {S κ ι : Type} [Fintype S] [DecidableEq S] [Fintype κ] [Fintype ι] [DecidableEq ι]
  (a : ι → (S → Bool) → κ → ℝ)

omit [DecidableEq ι] in
theorem typedCav_wt_measurable (σ : ι → S → Bool) :
    Measurable fun g : κ → ℝ => typedCavWt (fun i => gaussHam (a i) g) σ := by
  unfold typedCavWt gaussHam
  fun_prop

theorem typedCav_wt_mul_integrable (σ : ι → S → Bool) {f : (κ → ℝ) → ℝ}
    (hf : Integrable f (stdGaussian κ)) :
    Integrable (fun g => typedCavWt (fun i => gaussHam (a i) g) σ * f g) (stdGaussian κ) := by
  refine hf.bdd_mul (c := 1) (typedCav_wt_measurable a σ).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (typedCav_wt_nonneg _ σ)]
  exact typedCav_wt_le_one _ σ

theorem typedCav_integrable {f : (ι → S → Bool) → (κ → ℝ) → ℝ}
    (hf : ∀ σ, Integrable (f σ) (stdGaussian κ)) :
    Integrable (fun g => typedAvg (fun i => gaussHam (a i) g) fun σ => f σ g) (stdGaussian κ) := by
  simp_rw [typedCav_avg_eq]
  exact integrable_finsetSum _ fun σ _ => typedCav_wt_mul_integrable a σ (hf σ)

theorem typedCav_const_integrable (f : (ι → S → Bool) → ℝ) :
    Integrable (fun g => typedAvg (fun i => gaussHam (a i) g) f) (stdGaussian κ) :=
  typedCav_integrable a fun σ => integrable_const (f σ)

theorem typedCav_const_mono {f f' : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    ∫ g, typedAvg (fun i => gaussHam (a i) g) f ∂stdGaussian κ ≤
      ∫ g, typedAvg (fun i => gaussHam (a i) g) f' ∂stdGaussian κ :=
  integral_mono (typedCav_const_integrable a f) (typedCav_const_integrable a f') fun _ =>
    typedCav_avg_mono _ h

theorem typedCav_const_le {f : (ι → S → Bool) → ℝ} {c : ℝ} (h : ∀ σ, f σ ≤ c) :
    ∫ g, typedAvg (fun i => gaussHam (a i) g) f ∂stdGaussian κ ≤ c := by
  refine (typedCav_const_mono a (f' := fun _ => c) h).trans_eq ?_
  simp only [typedCav_avg_const, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- An observable that uses only the coordinates without `p`, for Hamiltonians that use only the
coordinates with `p`, can be replaced by its mean. -/
theorem typedCav_decouple (p : κ → Prop) [DecidablePred p] (ha : ∀ i σ k, ¬p k → a i σ k = 0)
    {f : (ι → S → Bool) → (κ → ℝ) → ℝ} (hm : ∀ σ, Measurable (f σ))
    (hi : ∀ σ, Integrable (f σ) (stdGaussian κ))
    (hf : ∀ σ g g', (∀ k, ¬p k → g k = g' k) → f σ g = f σ g') :
    ∫ g, typedAvg (fun i => gaussHam (a i) g) (fun σ => f σ g) ∂stdGaussian κ =
      ∫ g, typedAvg (fun i => gaussHam (a i) g) (fun σ => ∫ g', f σ g' ∂stdGaussian κ)
        ∂stdGaussian κ := by
  simp_rw [typedCav_avg_eq]
  rw [integral_finsetSum _ fun σ _ => typedCav_wt_mul_integrable a σ (hi σ),
    integral_finsetSum _ fun σ _ => typedCav_wt_mul_integrable a σ (integrable_const _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_mul_const]
  exact integral_mul_split p (typedCav_wt_measurable a σ) (hm σ)
    (fun g g' h => by rw [funext fun i => gaussHam_congr (a i) p (ha i) h]) (hf σ)

end Disorder

/-! ## The exact identity -/

section Identity

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (b : ι → ℝ) (U : Λ)

/-- The Hamiltonians of the replicas without the bonds at `U`. -/
noncomputable abbrev typedCavHam (g : Λ × Λ → ℝ) : ι → (Λ → Bool) → ℝ :=
  fun i => gaussHam (bondCoeff (cutSite W U) (b i)) g

/-- The cavity fields of the replicas at `U`. -/
noncomputable abbrev typedCavField (g : Λ × Λ → ℝ) : ι → (Λ → Bool) → ℝ :=
  fun i => gaussHam (bondField W (b i) U) g

variable [Fintype ι] [DecidableEq ι] {U}

/-- The average over the free spins at `U`. -/
theorem typedCav_average (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ}
    (hf : SiteFree U f) :
    typedAvg (typedCavHam W b U g) (fun σ => (f σ * ∏ a ∈ A, spin (σ a U)) *
        ∏ a, Real.exp (spin (σ a U) * typedCavField W b U g a (σ a))) =
      typedAvg (typedCavHam W b U g)
        (fun σ => f σ * cavNum A fun a => typedCavField W b U g a (σ a)) := by
  let φ := fun (a : ι) (σ : Λ → Bool) => (if a ∈ A then spin (σ U) else 1) *
    Real.exp (spin (σ U) * typedCavField W b U g a σ)
  have h₁ (σ : ι → Λ → Bool) : (f σ * ∏ a ∈ A, spin (σ a U)) *
      ∏ a, Real.exp (spin (σ a U) * typedCavField W b U g a (σ a)) = f σ * ∏ a, φ a (σ a) := by
    simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    ring
  have h₂ (σ : ι → Λ → Bool) (a : ι) : (φ a (σ a) + φ a (flipAt U true (σ a))) / 2 =
      if a ∈ A then Real.sinh (typedCavField W b U g a (σ a))
        else Real.cosh (typedCavField W b U g a (σ a)) := by
    simp only [φ, typedCavField, bondField_flip, flipAt_self, Bool.true_xor]
    exact spin_average (a ∈ A) (σ a U) _
  simp_rw [h₁]
  rw [typedCav_avg_flip U (fun i => bondCut_flip W (b i) U g) f
    (fun b σ => hf _ _ fun a x hx => flipAt_ne U hx (b a) (σ a)) φ]
  simp_rw [h₂]
  rfl

/-- **The exact identity**: a Gibbs average with the spins at `U` is a ratio of averages for the
system without the bonds at `U`, and every replica has its own normalization. -/
theorem typedCav_eq_cut (g : Λ × Λ → ℝ) (A : Finset ι) {f : (ι → Λ → Bool) → ℝ}
    (hf : SiteFree U f) :
    typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) =
      typedAvg (typedCavHam W b U g)
        (fun σ => f σ * cavNum A fun a => typedCavField W b U g a (σ a)) /
      ∏ a, bondZ W (b a) U g := by
  rw [funext fun i => bondHam_split W (b i) U g,
    typedCav_avg_add_const (fun i σ => gaussHam (bondCoeff (cutSite W U) (b i)) g σ +
      spin (σ U) * gaussHam (bondField W (b i) U) g σ)
      fun i => b i * Real.sqrt (W U U / 2) * g (U, U),
    typedCav_avg_add_ham (typedCavHam W b U g) fun i σ =>
      spin (σ U) * gaussHam (bondField W (b i) U) g σ,
    typedCav_average W b g A hf]
  simp only [bondZ_eq]

theorem typedCav_eq_cut_div {f : (ι → Λ → Bool) → ℝ} (hf : SiteFree U f) (g : Λ × Λ → ℝ) :
    typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f =
      typedAvg (typedCavHam W b U g)
        (fun σ => f σ * ∏ a, Real.cosh (typedCavField W b U g a (σ a))) /
      ∏ a, bondZ W (b a) U g := by
  have h := typedCav_eq_cut W b g (∅ : Finset ι) hf
  simpa [cavNum] using h

end Identity

/-! ## The covariance of the cavity fields -/

section Covariance

variable {Λ ι : Type} [DecidableEq Λ] {W : Λ → Λ → ℝ} (b : ι → ℝ) (U : Λ)

theorem typedCav_field_scale (W : Λ → Λ → ℝ) (β : ℝ) (σ : Λ → Bool) (p : Λ × Λ) :
    bondField W β U σ p = β * bondField W 1 U σ p := by
  unfold bondField
  split_ifs <;> ring

variable [Fintype Λ]

/-- The covariance of the cavity fields at two inverse temperatures. -/
theorem typedCav_field_cov (hW : IsBondMatrix W) (β β' : ℝ) (σ τ : Λ → Bool) :
    ∑ p, bondField W β U σ p * bondField W β' U τ p = β * β' * bondOverlap W U σ τ := by
  have h := bondField_cov 1 U hW σ τ
  rw [one_pow, one_mul] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [typedCav_field_scale U W β, typedCav_field_scale U W β']
  ring

/-- The Gram matrix of the coefficients of the cavity fields. -/
theorem typedCav_gram (hW : IsBondMatrix W) (τ : ι → Λ → Bool) :
    gramOf (fun i => bondField W (b i) U (τ i)) = cutCov W U b τ := by
  ext i j
  exact typedCav_field_cov U hW (b i) (b j) (τ i) (τ j)

theorem typedCav_cutCov_posSemidef [Fintype ι] (hW : IsBondMatrix W) (τ : ι → Λ → Bool) :
    (cutCov W U b τ).PosSemidef := by
  rw [← typedCav_gram b U hW]
  exact gramOf_posSemidef _

theorem typedCav_cutCov_diag_le (hW : IsBondMatrix W) {B : ℝ} (hb : ∀ i, |b i| ≤ B)
    (τ : ι → Λ → Bool) (i : ι) : cutCov W U b τ i i ≤ B ^ 2 := by
  have h₁ : cutCov W U b τ i i = b i * b i * bondOverlap W U (τ i) (τ i) := rfl
  have h₂ : b i ^ 2 ≤ B ^ 2 := sq_le_sq.mpr ((hb i).trans (le_abs_self B))
  rw [h₁, ← sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) (bondOverlap_self_le U hW (τ i))).trans h₂

omit [Fintype Λ] [DecidableEq Λ] in
theorem typedCav_auxBeta_abs_le {b : ι → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B) (m : ℕ)
    (i : ι ⊕ ι × Fin m) : |auxBeta b m i| ≤ B := by
  rcases i with a | p
  · exact hb a
  · exact hb p.1

end Covariance

/-! ## The two halves of the transfer bound -/

section Transfer

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] {W : Λ → Λ → ℝ}
  (b : ι → ℝ) (U : Λ)

/-- The mean of `⟨f⟩⁻ Z a`, where `Z a` is the normalization of the replica `a`. -/
theorem typedCav_mul_Z_le (hW : IsBondMatrix W) (a : ι) {f : (ι → Λ → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) :
    Integrable (fun g => typedAvg (typedCavHam W b U g) f * bondZ W (b a) U g)
        (stdGaussian (Λ × Λ)) ∧
      ∫ g, typedAvg (typedCavHam W b U g) f * bondZ W (b a) U g ∂stdGaussian (Λ × Λ) ≤
        Real.exp (b a ^ 2 / 2) * typedMoment (cutSite W U) b f := by
  let b' : ι ⊕ Unit → ℝ := Sum.elim b fun _ => b a
  let F := fun (σ : ι ⊕ Unit → Λ → Bool) (g : Λ × Λ → ℝ) =>
    f (fun a => σ (.inl a)) * Real.cosh (gaussHam (bondField W (b a) U) g (σ (.inr ())))
  have he (g : Λ × Λ → ℝ) : typedAvg (typedCavHam W b U g) f * bondZ W (b a) U g =
      typedAvg (typedCavHam W b' U g) fun σ => F σ g := by
    have h := typedCav_avg_sum_mul (typedCavHam W b' U g) f fun σ =>
      Real.cosh (gaussHam (bondField W (b a) U) g (σ ()))
    rw [typedCav_avg_one _ () fun σ => Real.cosh (gaussHam (bondField W (b a) U) g σ)] at h
    exact h.symm
  have hi (σ) : Integrable (F σ) (stdGaussian (Λ × Λ)) :=
    (cosh_linear (bondField W (b a) U (σ (.inr ())))).1.const_mul _
  simp_rw [he]
  refine ⟨typedCav_integrable _ hi, ?_⟩
  rw [typedCav_decouple _ (awayFrom U) (fun i => bondCut_zero W (b' i) U)
    (fun σ => by unfold F gaussHam; fun_prop) hi fun σ g g' h => by
      simp only [F, bondField_ham_congr W (b a) U h]]
  have hb (σ : ι ⊕ Unit → Λ → Bool) : ∫ g, F σ g ∂stdGaussian (Λ × Λ) ≤
      Real.exp (b a ^ 2 / 2) * f fun a => σ (.inl a) := by
    have h := (cosh_linear (bondField W (b a) U (σ (.inr ())))).2
    simp only [F]
    rw [integral_const_mul]
    unfold gaussHam
    rw [h, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf _)
    linarith [bondField_var_le (b a) U hW (σ (.inr ()))]
  refine (typedCav_const_mono _ hb).trans_eq ?_
  simp_rw [typedCav_avg_const_mul, typedCav_avg_inl]
  rw [integral_const_mul]
  rfl

omit [DecidableEq ι] in
/-- The tangent of `x ↦ ∏ a, (x a)⁻¹` at the point `1`. -/
theorem typedCav_inv_prod_tangent {x : ι → ℝ} (hx : ∀ a, 0 < x a) :
    1 + ∑ a, (1 - x a) ≤ (∏ a, x a)⁻¹ := by
  have h₁ : ∑ a, (1 - x a) ≤ ∑ a, -Real.log (x a) :=
    Finset.sum_le_sum fun a _ => by linarith [Real.log_le_sub_one_of_pos (hx a)]
  have h₂ : (∏ a, x a)⁻¹ = Real.exp (∑ a, -Real.log (x a)) := by
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [Real.exp_neg, Real.exp_log (hx a)]
  rw [h₂]
  linarith [Real.add_one_le_exp (∑ a, -Real.log (x a))]

/-- The pointwise lower bound of the full average. -/
theorem typedCav_ge {f : (ι → Λ → Bool) → ℝ} (hf : SiteFree U f) (hf₀ : ∀ σ, 0 ≤ f σ) {c : ℝ}
    (hc : 0 < c) (g : Λ × Λ → ℝ) :
    (1 + Fintype.card ι) * typedAvg (typedCavHam W b U g) f -
        ∑ a, 1 / c * (typedAvg (typedCavHam W b U g) f * bondZ W (b a) U g) ≤
      c ^ Fintype.card ι * typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f := by
  set F := typedAvg (typedCavHam W b U g) f with hF
  have hZ (a : ι) : 0 < bondZ W (b a) U g := zero_lt_one.trans_le (bondZ_ge W (b a) (U := U) g)
  have hF₀ : 0 ≤ F := typedCav_avg_nonneg _ hf₀
  have h₁ : F ≤ typedAvg (typedCavHam W b U g)
      (fun σ => f σ * ∏ a, Real.cosh (typedCavField W b U g a (σ a))) :=
    typedCav_avg_mono _ fun σ => le_mul_of_one_le_right (hf₀ σ)
      (Finset.one_le_prod₀ fun a _ => Real.one_le_cosh _)
  have h₂ := typedCav_inv_prod_tangent fun a => div_pos (hZ a) hc
  have h₃ : F * (∏ a, bondZ W (b a) U g / c)⁻¹ =
      c ^ Fintype.card ι * (F / ∏ a, bondZ W (b a) U g) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, inv_div]
    ring
  calc (1 + (Fintype.card ι : ℝ)) * F - ∑ a, 1 / c * (F * bondZ W (b a) U g)
      = F * (1 + ∑ a, (1 - bondZ W (b a) U g / c)) := by
        rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have h (a : ι) : 1 / c * (F * bondZ W (b a) U g) = F * (bondZ W (b a) U g / c) := by ring
        simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ F * (∏ a, bondZ W (b a) U g / c)⁻¹ := mul_le_mul_of_nonneg_left h₂ hF₀
    _ = c ^ Fintype.card ι * (F / ∏ a, bondZ W (b a) U g) := h₃
    _ ≤ _ := by
        rw [typedCav_eq_cut_div W b hf g]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h₁ (Finset.prod_pos fun a _ => hZ a).le) (pow_pos hc _).le

end Transfer

end KacSpinGlass.Limit
