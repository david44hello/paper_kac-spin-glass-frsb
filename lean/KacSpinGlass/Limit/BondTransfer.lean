-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondReduce
public import KacSpinGlass.Limit.CavityApprox

/-!
# Moments for a general matrix of bonds and the auxiliary replicas

* `bondRule_*`: the moments `bondMoment W β ι` are linear, monotone and normalized.
* `bondCut_mul_Z_le`, `bond_ge`: the two halves of the transfer bound for the system without the
  site `U`, namely the mean of `⟨f⟩⁻ ⟨cosh z⟩⁻` and the pointwise lower bound of `⟨f⟩`.
* `bond_aux`: the moment of `f · ∏_{a ∈ A} σ^a_U`, for `f` that does not depend on the spins at `U`,
  is the moment of `f · cavGauss n m A C` for the system without `U`, where `C` is the covariance of
  the cavity fields, up to an error of order `1/√m`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-! ## Rules for moments -/

section Rules

variable (W : Λ → Λ → ℝ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]

theorem bondRule_mono {f f' : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    bondMoment W β ι f ≤ bondMoment W β ι f' :=
  gibbs_const_mono _ h

theorem bondRule_const (c : ℝ) : bondMoment W β ι (fun _ => c) = c := by
  unfold bondMoment
  simp [ident_gibbsAvg_const]

theorem bondRule_add (f f' : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f σ + f' σ) = bondMoment W β ι f + bondMoment W β ι f' := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_add]
  exact integral_add (gibbs_const_integrable _ f) (gibbs_const_integrable _ f')

theorem bondRule_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => c * f σ) = c * bondMoment W β ι f := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_const_mul]
  exact integral_const_mul c _

theorem bondRule_sum {κ : Type} (s : Finset κ) (f : κ → (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, bondMoment W β ι (f i) := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_sum]
  exact integral_finsetSum s fun i _ => gibbs_const_integrable _ (f i)

/-- Two functions with `|f - f'| ≤ q` have moments that differ by at most the moment of `q`. -/
theorem bondRule_abs_sub_le {f f' q : (ι → Λ → Bool) → ℝ} (h : ∀ σ, |f σ - f' σ| ≤ q σ) :
    |bondMoment W β ι f - bondMoment W β ι f'| ≤ bondMoment W β ι q := by
  have h₁ : bondMoment W β ι f ≤ bondMoment W β ι fun σ => f' σ + q σ :=
    bondRule_mono W β ι fun σ => by linarith [(abs_le.mp (h σ)).2]
  have h₂ : bondMoment W β ι f' ≤ bondMoment W β ι fun σ => f σ + q σ :=
    bondRule_mono W β ι fun σ => by linarith [(abs_le.mp (h σ)).1]
  rw [bondRule_add] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bondRule_abs_sub_le_const {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, |f σ - f' σ| ≤ c) : |bondMoment W β ι f - bondMoment W β ι f'| ≤ c :=
  (bondRule_abs_sub_le W β ι h).trans_eq (bondRule_const W β ι c)

/-- A function of the replicas `σ (e b)` has the moment of a function of `κ`-indexed replicas. -/
theorem bondRule_marginal {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) (f : (κ → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f fun b => σ (e b)) = bondMoment W β κ f :=
  integral_congr_ae (ae_of_all _ fun g => gibbsAvg_marginal (gaussHam (bondCoeff W β) g) he f)

end Rules

/-! ## The two halves of the transfer bound -/

section Transfer

variable {W : Λ → Λ → ℝ} (β : ℝ) (U : Λ) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of `⟨f⟩⁻ ⟨cosh z⟩⁻`. -/
theorem bondCut_mul_Z_le (hW : IsBondMatrix W) {f : (ι → Λ → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    Integrable (fun g => gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f * bondZ W β U g)
        (stdGaussian (Λ × Λ)) ∧
      ∫ g, gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f * bondZ W β U g
          ∂stdGaussian (Λ × Λ) ≤
        Real.exp (β ^ 2 / 2) * bondMoment (cutSite W U) β ι f := by
  let F := fun (σ : ι ⊕ Unit → Λ → Bool) (g : Λ × Λ → ℝ) =>
    f (fun a => σ (.inl a)) * Real.cosh (gaussHam (bondField W β U) g (σ (.inr ())))
  have he (g : Λ × Λ → ℝ) :
      gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f * bondZ W β U g =
      gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) (ι ⊕ Unit) fun σ => F σ g := by
    rw [bondZ, gibbsOne_eq]
    exact (gibbsAvg_sum_mul _ ι Unit f fun σ =>
      Real.cosh (gaussHam (bondField W β U) g (σ ()))).symm
  have hi (σ) : Integrable (F σ) (stdGaussian (Λ × Λ)) :=
    (cosh_linear (bondField W β U (σ (.inr ())))).1.const_mul _
  simp_rw [he]
  refine ⟨gibbs_integrable _ hi, ?_⟩
  rw [gibbs_decouple _ (awayFrom U) (bondCut_zero W β U)
    (fun σ => by unfold F gaussHam; fun_prop) hi fun σ g g' h => by
      simp only [F, bondField_ham_congr W β U h]]
  have hb (σ : ι ⊕ Unit → Λ → Bool) : ∫ g, F σ g ∂stdGaussian (Λ × Λ) ≤
      Real.exp (β ^ 2 / 2) * f fun a => σ (.inl a) := by
    have h := (cosh_linear (bondField W β U (σ (.inr ())))).2
    simp only [F]
    rw [integral_const_mul]
    unfold gaussHam
    rw [h, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf _)
    linarith [bondField_var_le β U hW (σ (.inr ()))]
  refine (gibbs_const_mono _ hb).trans_eq ?_
  simp_rw [ident_gibbsAvg_const_mul, gibbsAvg_inl]
  rw [integral_const_mul]
  rfl

theorem bond_eq_cut_div {f : (ι → Λ → Bool) → ℝ} (hf : SiteFree U f) (g : Λ × Λ → ℝ) :
    gibbsAvg (gaussHam (bondCoeff W β) g) ι f =
      gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι
        (fun σ => f σ * ∏ a, Real.cosh (gaussHam (bondField W β U) g (σ a))) /
      bondZ W β U g ^ Fintype.card ι := by
  have h := bond_eq_cut W β g (∅ : Finset ι) hf
  simpa [cavNum] using h

/-- The pointwise lower bound of the full average. -/
theorem bond_ge {f : (ι → Λ → Bool) → ℝ} (hf : SiteFree U f) (hf₀ : ∀ σ, 0 ≤ f σ) {c : ℝ}
    (hc : 0 < c) (g : Λ × Λ → ℝ) :
    (1 + Fintype.card ι) * gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f -
        Fintype.card ι / c *
          (gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f * bondZ W β U g) ≤
      c ^ Fintype.card ι * gibbsAvg (gaussHam (bondCoeff W β) g) ι f := by
  set k := Fintype.card ι
  set F := gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι f with hF
  have hZ := zero_lt_one.trans_le (bondZ_ge W β (U := U) g)
  set Z := bondZ W β U g
  have hF₀ : 0 ≤ F := by
    rw [hF, ← ident_gibbsAvg_const (gaussHam (bondCoeff (cutSite W U) β) g) ι 0]
    exact ident_gibbsAvg_mono _ ι hf₀
  have h₁ : F ≤ gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι
      (fun σ => f σ * ∏ a, Real.cosh (gaussHam (bondField W β U) g (σ a))) :=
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
        rw [bond_eq_cut_div β U hf g]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h₁ (pow_pos hZ k).le) (pow_pos hc k).le

end Transfer

/-! ## The exact identity with auxiliary replicas -/

section Aux

variable {W : Λ → Λ → ℝ} (β : ℝ) (U : Λ) {n m : ℕ} (A : Finset (Fin n))

/-- The covariance matrix of the cavity fields of a family of replicas. -/
noncomputable def bondCov {ι : Type} (W : Λ → Λ → ℝ) (β : ℝ) (U : Λ) (τ : ι → Λ → Bool) :
    ι → ι → ℝ :=
  fun i j => β ^ 2 * bondOverlap W U (τ i) (τ j)

theorem bondCov_gram {ι : Type} (hW : IsBondMatrix W) (τ : ι → Λ → Bool) :
    gramOf (fun i => bondField W β U (τ i)) = Matrix.of (bondCov W β U τ) := by
  ext i j
  exact bondField_cov β U hW (τ i) (τ j)

theorem bondField_cavFun_integrable (τ : Fin n ⊕ Fin m → Λ → Bool) :
    Integrable (fun g => cavFun n m A fun i => gaussHam (bondField W β U) g (τ i))
      (stdGaussian (Λ × Λ)) := by
  refine (prodCosh_integrable (fun a : Fin n => bondField W β U (τ (.inl a))) 1).mono'
    ((cavFun_measurable A).comp (by unfold gaussHam; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  simp only [pow_one]
  exact cavFun_abs_le A _

/-- Given the disorder away from `U` and all replicas, the fields are Gaussian with covariance
`bondCov`. -/
theorem bondField_mean (hW : IsBondMatrix W) (f : (Fin n → Λ → Bool) → ℝ) :
    ∫ g, gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) (Fin n ⊕ Fin m) (fun τ =>
        f (fun a => τ (.inl a)) * cavFun n m A fun i => gaussHam (bondField W β U) g (τ i))
        ∂stdGaussian (Λ × Λ) =
      bondMoment (cutSite W U) β (Fin n ⊕ Fin m) fun τ =>
        f (fun a => τ (.inl a)) * cavGauss n m A (Matrix.of (bondCov W β U τ)) := by
  rw [gibbs_decouple _ (awayFrom U) (bondCut_zero W β U)
    (f := fun (τ : Fin n ⊕ Fin m → Λ → Bool) g => f (fun a => τ (.inl a)) *
      cavFun n m A fun i => gaussHam (bondField W β U) g (τ i))
    (fun τ => ((cavFun_measurable A).comp (by unfold gaussHam; fun_prop)).const_mul _)
    (fun τ => (bondField_cavFun_integrable β U A τ).const_mul _)
    fun τ g g' h => by simp only [bondField_ham_congr W β U h]]
  unfold bondMoment
  refine integral_congr_ae (ae_of_all _ fun g => gibbsAvg_congr _ _ fun τ => ?_)
  rw [integral_const_mul, ← bondCov_gram β U hW, ← cavGauss_gram]
  rfl

theorem bondField_prodCosh_le (hW : IsBondMatrix W) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∫ g, gibbsAvg (gaussHam (bondCoeff (cutSite W U) β) g) ι
        (fun σ => ∏ i, Real.cosh (gaussHam (bondField W β U) g (σ i)) ^ 2)
      ∂stdGaussian (Λ × Λ) ≤ momBound β (Fintype.card ι) 2 :=
  gibbs_prodCosh_le _ (awayFrom U) _ (bondCut_zero W β U) (bondField_zero W β U)
    (bondField_var_le β U hW) 2

/-- **The cavity identity with auxiliary replicas**, for a test function that does not depend on
the spins at `U`. -/
theorem bond_aux (hW : IsBondMatrix W) (hm : 1 ≤ m) {f : (Fin n → Λ → Bool) → ℝ} {B : ℝ}
    (hf : SiteFree U f) (hB : ∀ σ, |f σ| ≤ B) :
    |bondMoment W β (Fin n) (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) -
        bondMoment (cutSite W U) β (Fin n ⊕ Fin m) (fun τ =>
          f (fun a => τ (.inl a)) * cavGauss n m A (Matrix.of (bondCov W β U τ)))| ≤
      auxConst β B n / Real.sqrt m := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB fun _ _ => true)
  have hi₁ := gibbs_const_integrable (bondCoeff W β) (ι := Fin n)
    fun σ => f σ * ∏ a ∈ A, spin (σ a U)
  have hi₂ := gibbs_integrable (bondCoeff (cutSite W U) β) (ι := Fin n ⊕ Fin m)
    (f := fun τ g => f (fun a => τ (.inl a)) *
      cavFun n m A fun i => gaussHam (bondField W β U) g (τ i))
    fun τ => (bondField_cavFun_integrable β U A τ).const_mul _
  have hi (ι : Type) [Fintype ι] [DecidableEq ι] := gibbs_integrable (bondCoeff (cutSite W U) β)
    (f := fun (σ : ι → Λ → Bool) g => ∏ i, Real.cosh (gaussHam (bondField W β U) g (σ i)) ^ 2)
    (gibbs_prodCosh_integrable (bondField W β U) 2)
  have h₁ := bondField_prodCosh_le β U hW (Fin n)
  have h₂ := bondField_prodCosh_le β U hW Unit
  rw [Fintype.card_fin] at h₁
  rw [Fintype.card_unit] at h₂
  rw [← bondField_mean β U A hW f]
  unfold bondMoment
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((hi (Fin n)).add (hi Unit)).const_mul (B * n / 2 / Real.sqrt m))
    (ae_of_all _ fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs, bond_eq_cut W β g A hf, Fintype.card_fin]
    exact aux_gibbs _ hm A _ hB
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hi (Fin n)) (hi Unit)]
    calc _ ≤ B * n / 2 / Real.sqrt m * (momBound β n 2 + momBound β 1 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
      _ = _ := by
          unfold auxConst
          ring

end Aux

end KacSpinGlass.Limit
