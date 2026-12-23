-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityTransfer
public import KacSpinGlass.Proofs.IdentificationArray

/-!
# The one-site cavity step in finite volume

`cavity_approx`: for systems with the finite-volume inputs `LocalInputs`, the joint moments of the
overlaps of `n` replicas in the window and of their spins at one site `U` of the window are, up to
`C/√m + o(1)` and uniformly in `U`, the reduced moments of `T(R) · cavGauss n m A (β² R)`, where
`R` is the overlap matrix of the `n` displayed and `m` auxiliary replicas.

The steps: the spins at `U` are taken out of the overlaps (`fixAt`), the exact identity and the
auxiliary replicas give the Gaussian average with the cavity covariance (`kac_aux`), and this
covariance is replaced by `β² R` with the cavity synchronization and the transfer bound
(`red_cov_error`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

/-! ## Rules for reduced moments -/

section Rules

variable (J : Λ → ℝ) (β : ℝ) (U : Λ) (ι : Type) [Fintype ι] [DecidableEq ι]

theorem red_mono {f f' : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    redMoment J β U ι f ≤ redMoment J β U ι f' :=
  gibbs_const_mono _ h

theorem red_const (c : ℝ) : redMoment J β U ι (fun _ => c) = c := by
  unfold redMoment
  simp [ident_gibbsAvg_const]

theorem red_add (f f' : (ι → Λ → Bool) → ℝ) :
    redMoment J β U ι (fun σ => f σ + f' σ) = redMoment J β U ι f + redMoment J β U ι f' := by
  unfold redMoment
  simp_rw [ident_gibbsAvg_add]
  exact integral_add (gibbs_const_integrable _ f) (gibbs_const_integrable _ f')

theorem red_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    redMoment J β U ι (fun σ => c * f σ) = c * redMoment J β U ι f := by
  unfold redMoment
  simp_rw [ident_gibbsAvg_const_mul]
  exact integral_const_mul c _

theorem red_sum {κ : Type} (s : Finset κ) (f : κ → (ι → Λ → Bool) → ℝ) :
    redMoment J β U ι (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, redMoment J β U ι (f i) := by
  unfold redMoment
  simp_rw [ident_gibbsAvg_sum]
  exact integral_finsetSum s fun i _ => gibbs_const_integrable _ (f i)

/-- Two functions with `|f - f'| ≤ q` have moments that differ by at most the moment of `q`. -/
theorem red_abs_sub_le {f f' q : (ι → Λ → Bool) → ℝ} (h : ∀ σ, |f σ - f' σ| ≤ q σ) :
    |redMoment J β U ι f - redMoment J β U ι f'| ≤ redMoment J β U ι q := by
  have h₁ : redMoment J β U ι f ≤ redMoment J β U ι fun σ => f' σ + q σ :=
    red_mono J β U ι fun σ => by linarith [(abs_le.mp (h σ)).2]
  have h₂ : redMoment J β U ι f' ≤ redMoment J β U ι fun σ => f σ + q σ :=
    red_mono J β U ι fun σ => by linarith [(abs_le.mp (h σ)).1]
  rw [red_add] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem kac_abs_sub_le {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ} (h : ∀ σ, |f σ - f' σ| ≤ c) :
    |kacMoment J β ι f - kacMoment J β ι f'| ≤ c := by
  rw [← ident_kacMoment_sub]
  refine (ident_abs_kacMoment_le J β ι _).trans ((ident_kacMoment_mono J β ι h).trans_eq ?_)
  exact ident_kacMoment_const J β ι c

end Rules

/-! ## Taking the site `U` out of the overlaps -/

section Fix

variable (U : Λ) {ι : Type}

/-- The configurations with all spins at `U` set to `1`. -/
def fixAt (σ : ι → Λ → Bool) : ι → Λ → Bool := fun a => Function.update (σ a) U true

omit [AddCommGroup Λ] [Fintype Λ] in
theorem fixAt_eq {σ σ' : ι → Λ → Bool} (h : ∀ a x, x ≠ U → σ a x = σ' a x) :
    fixAt U σ = fixAt U σ' := by
  funext a x
  by_cases hx : x = U
  · subst hx
    simp [fixAt]
  · simp [fixAt, hx, h a x hx]

omit [AddCommGroup Λ] [Fintype Λ] in
/-- Every entry of the overlap matrix changes by at most `2/|D|`. -/
theorem overlap_fix (D : Finset Λ) (σ : ι → Λ → Bool) (a b : ι) :
    |overlapMatrix D σ a b - overlapMatrix D (fixAt U σ) a b| ≤ 2 * (D.card : ℝ)⁻¹ := by
  have h (x : Λ) : |spin (σ a x) * spin (σ b x) -
      spin (fixAt U σ a x) * spin (fixAt U σ b x)| ≤ if x = U then 2 else 0 := by
    split_ifs with hx
    · refine (abs_sub _ _).trans ?_
      rw [ident_abs_spin_mul, ident_abs_spin_mul]
      norm_num
    · simp [fixAt, hx]
  have hs : |∑ x ∈ D, (spin (σ a x) * spin (σ b x) -
      spin (fixAt U σ a x) * spin (fixAt U σ b x))| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  unfold overlapMatrix overlap
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

omit [AddCommGroup Λ] [Fintype Λ] in
theorem overlap_fix_sq (D : Finset Λ) (σ : ι → Λ → Bool) (a b : ι) {η : ℝ}
    (hD : (D.card : ℝ)⁻¹ ≤ η) (hη : η ≤ 1) :
    (overlapMatrix D σ a b - overlapMatrix D (fixAt U σ) a b) ^ 2 ≤ 4 * η := by
  have h₀ : (0 : ℝ) ≤ (D.card : ℝ)⁻¹ := by positivity
  have h := pow_le_pow_left₀ (abs_nonneg _) ((overlap_fix U D σ a b).trans
    (mul_le_mul_of_nonneg_left hD zero_le_two)) 2
  rw [sq_abs] at h
  nlinarith

omit [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] in
theorem overlapMatrix_norm_le [Fintype ι] (D : Finset Λ) (σ : ι → Λ → Bool) :
    ‖overlapMatrix D σ‖ ≤ 1 :=
  ident_norm_le2 _ fun _ _ => ident_abs_overlap_le D _ _

omit [AddCommGroup Λ] [Fintype Λ] in
/-- The test function changes little when the spins at `U` are fixed. -/
theorem test_fix {n : ℕ} {T : (Fin n → Fin n → ℝ) → ℝ} {ε C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ M M', ‖M‖ ≤ 1 → ‖M'‖ ≤ 1 → |T M - T M'| ≤ ε + C * dist M M' ^ 2)
    (D : Finset Λ) {η : ℝ} (hD : (D.card : ℝ)⁻¹ ≤ η) (hη : η ≤ 1) (σ : Fin n → Λ → Bool) :
    |T (overlapMatrix D σ) - T (overlapMatrix D (fixAt U σ))| ≤ ε + C * (4 * n ^ 2 * η) := by
  refine (hT _ _ (overlapMatrix_norm_le D _) (overlapMatrix_norm_le D _)).trans ?_
  have h₁ : ∑ a : Fin n, ∑ b : Fin n,
      (overlapMatrix D σ a b - overlapMatrix D (fixAt U σ) a b) ^ 2 ≤ 4 * n ^ 2 * η := by
    calc _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, 4 * η :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            overlap_fix_sq U D σ a b hD hη
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h₂ := mul_le_mul_of_nonneg_left ((ident_dist_sq_le2 _ _).trans h₁) hC
  linarith

end Fix

/-! ## The exact identity with auxiliary replicas -/

section Aux

variable {J : Λ → ℝ} (β : ℝ) (U : Λ) {n m : ℕ} (A : Finset (Fin n))

/-- The covariance matrix of the cavity fields of a family of replicas. -/
noncomputable def cavCov {ι : Type} (J : Λ → ℝ) (β : ℝ) (U : Λ) (τ : ι → Λ → Bool) :
    ι → ι → ℝ :=
  fun i j => β ^ 2 * cavOverlap J U (τ i) (τ j)

theorem cavCov_gram {ι : Type} (hJ : IsCouplingProfile J) (τ : ι → Λ → Bool) :
    gramOf (fun i => fieldCoeff J β U (τ i)) = Matrix.of (cavCov J β U τ) := by
  ext i j
  exact field_cov β U hJ.1 hJ.2.1 (τ i) (τ j)

theorem cavFun_field_integrable (τ : Fin n ⊕ Fin m → Λ → Bool) :
    Integrable (fun g => cavFun n m A fun i => gaussHam (fieldCoeff J β U) g (τ i))
      (stdGaussian (Λ × Λ)) := by
  refine (prodCosh_integrable (fun a : Fin n => fieldCoeff J β U (τ (.inl a))) 1).mono'
    ((cavFun_measurable A).comp (by unfold gaussHam; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  simp only [pow_one]
  exact cavFun_abs_le A _

/-- Given the reduced disorder and all replicas, the fields are Gaussian with covariance
`cavCov`. -/
theorem red_field_mean (hJ : IsCouplingProfile J) (f : (Fin n → Λ → Bool) → ℝ) :
    ∫ g, gibbsAvg (gaussHam (redCoeff J β U) g) (Fin n ⊕ Fin m) (fun τ =>
        f (fun a => τ (.inl a)) * cavFun n m A fun i => gaussHam (fieldCoeff J β U) g (τ i))
        ∂stdGaussian (Λ × Λ) =
      redMoment J β U (Fin n ⊕ Fin m) fun τ =>
        f (fun a => τ (.inl a)) * cavGauss n m A (Matrix.of (cavCov J β U τ)) := by
  rw [gibbs_decouple _ (awayFrom U) (redCoeff_zero J β U)
    (f := fun (τ : Fin n ⊕ Fin m → Λ → Bool) g => f (fun a => τ (.inl a)) *
      cavFun n m A fun i => gaussHam (fieldCoeff J β U) g (τ i))
    (fun τ => ((cavFun_measurable A).comp (by unfold gaussHam; fun_prop)).const_mul _)
    (fun τ => (cavFun_field_integrable β U A τ).const_mul _)
    fun τ g g' h => by simp only [field_congr β U J h]]
  unfold redMoment
  refine integral_congr_ae (ae_of_all _ fun g => gibbsAvg_congr _ _ fun τ => ?_)
  rw [integral_const_mul, ← cavCov_gram β U hJ, ← cavGauss_gram]
  rfl

/-- The constant of the auxiliary replicas. -/
noncomputable def auxConst (β B : ℝ) (n : ℕ) : ℝ :=
  B * n / 2 * (momBound β n 2 + momBound β 1 2)

theorem prodCosh_mean_le (hJ : IsCouplingProfile J) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∫ g, gibbsAvg (gaussHam (redCoeff J β U) g) ι
        (fun σ => ∏ i, Real.cosh (gaussHam (fieldCoeff J β U) g (σ i)) ^ 2)
      ∂stdGaussian (Λ × Λ) ≤ momBound β (Fintype.card ι) 2 :=
  gibbs_prodCosh_le _ (awayFrom U) _ (redCoeff_zero J β U) (fieldCoeff_zero J β U)
    (field_var_le β U hJ) 2

/-- **The cavity identity with auxiliary replicas**, for a test function that does not depend on
the spins at `U`. -/
theorem kac_aux (hJ : IsCouplingProfile J) (hm : 1 ≤ m) {f : (Fin n → Λ → Bool) → ℝ} {B : ℝ}
    (hf : FreeAt U f) (hB : ∀ σ, |f σ| ≤ B) :
    |kacMoment J β (Fin n) (fun σ => f σ * ∏ a ∈ A, spin (σ a U)) -
        redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
          f (fun a => τ (.inl a)) * cavGauss n m A (Matrix.of (cavCov J β U τ)))| ≤
      auxConst β B n / Real.sqrt m := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB fun _ _ => true)
  have hi₁ := ident_integrable_gibbsAvg J β (Fin n) fun σ => f σ * ∏ a ∈ A, spin (σ a U)
  have hi₂ := gibbs_integrable (redCoeff J β U) (ι := Fin n ⊕ Fin m)
    (f := fun τ g => f (fun a => τ (.inl a)) *
      cavFun n m A fun i => gaussHam (fieldCoeff J β U) g (τ i))
    fun τ => (cavFun_field_integrable β U A τ).const_mul _
  have hi (ι : Type) [Fintype ι] [DecidableEq ι] := gibbs_integrable (redCoeff J β U)
    (f := fun (σ : ι → Λ → Bool) g => ∏ i, Real.cosh (gaussHam (fieldCoeff J β U) g (σ i)) ^ 2)
    (gibbs_prodCosh_integrable (fieldCoeff J β U) 2)
  have h₁ := prodCosh_mean_le β U hJ (Fin n)
  have h₂ := prodCosh_mean_le β U hJ Unit
  rw [Fintype.card_fin] at h₁
  rw [Fintype.card_unit] at h₂
  rw [← red_field_mean β U A hJ f]
  unfold kacMoment
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((hi (Fin n)).add (hi Unit)).const_mul (B * n / 2 / Real.sqrt m))
    (ae_of_all _ fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs, kac_eq_red J β g A hf, Fintype.card_fin]
    exact aux_gibbs _ hm A _ hB
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hi (Fin n)) (hi Unit)]
    calc _ ≤ B * n / 2 / Real.sqrt m * (momBound β n 2 + momBound β 1 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
      _ = _ := by
          unfold auxConst
          ring

end Aux

/-! ## The cavity covariance and the overlaps of the window -/

section Cov

variable {J : Λ → ℝ} (β : ℝ) (U : Λ) (D : Finset Λ) {ι : Type}

omit [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] in
theorem overlap_self {x : Λ} (hx : x ∈ D) (σ : Λ → Bool) : overlap D σ σ = 1 := by
  have h : (D.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  simp [overlap, spin_mul_self, h]

theorem cavCov_mem [Fintype ι] (hJ : IsCouplingProfile J) (τ : ι → Λ → Bool) :
    cavCov J β U τ ∈ covSet ι β := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← cavCov_gram β U hJ]
    exact gramOf_posSemidef _
  · rw [cavCov, cavOverlap_self U hJ]
    nlinarith [sq_nonneg β, hJ.1 0]

omit [AddCommGroup Λ] in
/-- `β²` times an overlap matrix is a Gram matrix. -/
theorem overlap_mem [Fintype ι] (τ : ι → Λ → Bool) :
    (fun i j => β ^ 2 * overlapMatrix D τ i j) ∈ covSet ι β := by
  refine ⟨?_, fun i => ?_⟩
  · have h := gramOf_posSemidef fun (i : ι) (x : Λ) =>
      if x ∈ D then β * Real.sqrt (D.card : ℝ)⁻¹ * spin (τ i x) else 0
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ (D.card : ℝ)⁻¹ by positivity)
    have he : gramOf (fun (i : ι) (x : Λ) =>
        if x ∈ D then β * Real.sqrt (D.card : ℝ)⁻¹ * spin (τ i x) else 0) =
        Matrix.of fun i j => β ^ 2 * overlapMatrix D τ i j := by
      ext i j
      simp only [gramOf, Matrix.of_apply, overlapMatrix, overlap, Finset.mul_sum, ite_mul,
        mul_ite, zero_mul, mul_zero, ← ite_and, and_self]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun x _ => ?_
      linear_combination (β ^ 2 * spin (τ i x) * spin (τ j x)) * hs
    rwa [he] at h
  · have h := (abs_le.mp (ident_abs_overlap_le D (τ i) (τ i))).2
    change β ^ 2 * overlap D (τ i) (τ i) ≤ β ^ 2
    nlinarith [sq_nonneg β]

variable [Fintype ι] [DecidableEq ι]

/-- The cavity synchronization for two replicas out of a larger family. -/
theorem kac_pair_sync (hJ : IsCouplingProfile J) {η : ℝ} (hη : 0 ≤ η) (hU : U ∈ D)
    (hc : kacMoment J β (Fin 2) (fun σ =>
      (∑ y, J (U - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η)
    (i j : ι) :
    kacMoment J β ι (fun τ => (∑ y, J (U - y) * (spin (τ i y) * spin (τ j y)) -
      overlapMatrix D τ i j) ^ 2) ≤ η := by
  by_cases hij : i = j
  · subst hij
    simp only [spin_mul_self, mul_one, FiniteAlgebra_row_sum J hJ.2.2, overlapMatrix,
      overlap_self D hU, sub_self]
    rw [ident_kacMoment_const]
    simpa using hη
  · have he : Function.Injective ![i, j] := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]
    refine le_of_eq_of_le ?_ hc
    unfold kacMoment
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    exact gibbsAvg_marginal (gaussHam (kacCoeff J β) g) he fun σ =>
      (∑ y, J (U - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2

omit [Fintype ι] [DecidableEq ι] in
/-- The cavity overlap against the window overlap with the spins at `U` fixed. -/
theorem cavOverlap_fix_sq (hJ : IsCouplingProfile J) {η : ℝ} (hη : η ≤ 1)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : J 0 ≤ η) (τ : ι → Λ → Bool) (i j : ι) :
    (cavOverlap J U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2 ≤
      2 * (∑ y, J (U - y) * (spin (τ i y) * spin (τ j y)) - overlapMatrix D τ i j) ^ 2 +
        18 * η := by
  rw [cavOverlap_eq]
  set q := ∑ y, J (U - y) * (spin (τ i y) * spin (τ j y))
  have hη₀ : 0 ≤ η := (hJ.1 0).trans h0
  have h₁ := (overlap_fix U D τ i j).trans (mul_le_mul_of_nonneg_left hD zero_le_two)
  have h₂ : |J 0 * (spin (τ i U) * spin (τ j U))| ≤ η := by
    rw [abs_mul, ident_abs_spin_mul, mul_one, abs_of_nonneg (hJ.1 0)]
    exact h0
  set r := overlapMatrix D τ i j
  set r' := overlapMatrix D (fixAt U τ) i j
  set t := J 0 * (spin (τ i U) * spin (τ j U))
  have h₃ : |r - r' - t| ≤ 3 * η := by
    refine (abs_sub _ _).trans ?_
    linarith
  have h₄ : (r - r' - t) ^ 2 ≤ 9 * η := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h
    nlinarith
  have h₅ : q - t - r' = (q - r) + (r - r' - t) := by ring
  rw [h₅]
  nlinarith [sq_nonneg ((q - r) - (r - r' - t))]

/-- The constant of the covariance error for `N` replicas. -/
noncomputable def covConst (β : ℝ) (N : ℕ) : ℝ :=
  N ^ 2 * (β ^ 4 * (40 * Real.exp (N * β ^ 2 / 2) + 8))

/-- **The covariance error**: the mean squared distance of the cavity covariance from `β²` times
the overlap matrix, for the reduced measure. -/
theorem red_cov_error (hJ : IsCouplingProfile J) {η : ℝ} (hη : η ≤ 1) (hU : U ∈ D)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : J 0 ≤ η)
    (hc : kacMoment J β (Fin 2) (fun σ =>
      (∑ y, J (U - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η) :
    redMoment J β U ι (fun τ => ∑ i, ∑ j,
      (cavCov J β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) ≤
        covConst β (Fintype.card ι) * η := by
  have hη₀ : 0 ≤ η := (hJ.1 0).trans h0
  set E := Real.exp (Fintype.card ι * β ^ 2 / 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let w := fun (i j : ι) (τ : ι → Λ → Bool) =>
    (cavOverlap J U (τ i) (τ j) - overlapMatrix D (fixAt U τ) i j) ^ 2
  have h₁ (i j : ι) : redMoment J β U ι (w i j) ≤ E * (20 * η) := by
    have hw : ∀ σ σ' : ι → Λ → Bool, (∀ a x, x ≠ U → σ a x = σ' a x) → w i j σ = w i j σ' := by
      intro σ σ' h
      have hx : cavOverlap J U (σ i) (σ j) = cavOverlap J U (σ' i) (σ' j) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with hy
        · rfl
        · rw [h i y hy, h j y hy]
      simp only [w, hx, fixAt_eq U h]
    refine (redMoment_le β U hJ (fun σ => sq_nonneg _) hw).trans
      (mul_le_mul_of_nonneg_left ?_ hE)
    refine (ident_kacMoment_mono J β ι fun τ => cavOverlap_fix_sq U D hJ hη hD h0 τ i j).trans ?_
    rw [ident_kacMoment_add, ident_kacMoment_const_mul, ident_kacMoment_const]
    linarith [kac_pair_sync β U D hJ hη₀ hU hc i j]
  have h₂ (i j : ι) (τ : ι → Λ → Bool) :
      (cavCov J β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2 ≤
        2 * β ^ 4 * w i j τ + 8 * β ^ 4 * η := by
    have h₃ := overlap_fix_sq U D τ i j hD hη
    simp only [w, cavCov]
    set q := cavOverlap J U (τ i) (τ j)
    set r := overlapMatrix D τ i j
    set r' := overlapMatrix D (fixAt U τ) i j
    have h₄ : (q - r) ^ 2 ≤ 2 * (q - r') ^ 2 + 8 * η := by
      nlinarith [sq_nonneg ((q - r') + (r - r'))]
    calc (β ^ 2 * q - β ^ 2 * r) ^ 2 = β ^ 4 * (q - r) ^ 2 := by ring
      _ ≤ β ^ 4 * (2 * (q - r') ^ 2 + 8 * η) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := by ring
  have h₅ (i j : ι) : redMoment J β U ι
      (fun τ => (cavCov J β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) ≤
        β ^ 4 * (40 * E + 8) * η := by
    refine (red_mono J β U ι (h₂ i j)).trans ?_
    rw [red_add, red_const_mul, red_const]
    have := mul_le_mul_of_nonneg_left (h₁ i j) (show 0 ≤ 2 * β ^ 4 by positivity)
    linarith
  simp_rw [red_sum]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, β ^ 4 * (40 * E + 8) * η :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₅ i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, covConst]
        ring

end Cov

/-! ## The cavity step -/

section Main

variable {n m : ℕ} (A : Finset (Fin n))

theorem mul_sub_mul_abs_le {t t' G G' δ B K e : ℝ} (ht : |t - t'| ≤ δ) (hB : |t'| ≤ B)
    (hG : |G - G'| ≤ e) (hK : |G'| ≤ K) : |t' * G - t * G'| ≤ B * e + δ * K := by
  have h : t' * G - t * G' = t' * (G - G') - (t - t') * G' := by ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hB hG (abs_nonneg _) ((abs_nonneg _).trans hB))
    (mul_le_mul ht hK (abs_nonneg _) ((abs_nonneg _).trans ht))

/-- The replacement of the cavity covariance by `β² R`, and of the fixed spins at `U`. -/
theorem red_replace {J : Λ → ℝ} {β : ℝ} {U : Λ} {D : Finset Λ} (hJ : IsCouplingProfile J)
    {T : (Fin n → Fin n → ℝ) → ℝ} {δ B ε C : ℝ} (hB : ∀ M, ‖M‖ ≤ 1 → |T M| ≤ B)
    (hT : ∀ σ : Fin n → Λ → Bool,
      |T (overlapMatrix D σ) - T (overlapMatrix D (fixAt U σ))| ≤ δ)
    (hG : ∀ M ∈ covSet (Fin n ⊕ Fin m) β, ∀ M' ∈ covSet (Fin n ⊕ Fin m) β,
      |cavGauss n m A (Matrix.of M) - cavGauss n m A (Matrix.of M')| ≤
        ε + C * ∑ i, ∑ j, (M i j - M' i j) ^ 2) :
    |redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
          T (overlapMatrix D (fixAt U fun a => τ (.inl a))) *
            cavGauss n m A (Matrix.of (cavCov J β U τ))) -
        redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j))| ≤
      B * ε + δ * momBound β n 1 + B * C * redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
        ∑ i, ∑ j, (cavCov J β U τ i j - β ^ 2 * overlapMatrix D τ i j) ^ 2) := by
  rw [← red_const J β U (Fin n ⊕ Fin m) (B * ε + δ * momBound β n 1), ← red_const_mul, ← red_add]
  refine red_abs_sub_le J β U _ fun τ => ?_
  have hmem := overlap_mem β D τ
  have h₁ := hG _ (cavCov_mem β U hJ τ) _ hmem
  have h₂ : |cavGauss n m A (Matrix.of fun i j => β ^ 2 * overlapMatrix D τ i j)| ≤
      momBound β n 1 := cavGauss_abs_le A hmem.1 hmem.2
  have h₃ := hT fun a => τ (.inl a)
  have h₄ := hB _ (overlapMatrix_norm_le D (fixAt U fun a => τ (.inl a)))
  have h₅ := mul_sub_mul_abs_le h₃ h₄ h₁ h₂
  refine le_of_le_of_eq h₅ ?_
  ring

/-- The cavity step for one system, with all errors in terms of a small number `η`. -/
theorem cavity_bound {J : Λ → ℝ} {β : ℝ} {U : Λ} {D : Finset Λ} (hJ : IsCouplingProfile J)
    (hm : 1 ≤ m) {T : (Fin n → Fin n → ℝ) → ℝ} {B ε₁ C₁ ε₂ C₂ η : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hB : ∀ M, ‖M‖ ≤ 1 → |T M| ≤ B)
    (hT : ∀ M M', ‖M‖ ≤ 1 → ‖M'‖ ≤ 1 → |T M - T M'| ≤ ε₁ + C₁ * dist M M' ^ 2)
    (hG : ∀ M ∈ covSet (Fin n ⊕ Fin m) β, ∀ M' ∈ covSet (Fin n ⊕ Fin m) β,
      |cavGauss n m A (Matrix.of M) - cavGauss n m A (Matrix.of M')| ≤
        ε₂ + C₂ * ∑ i, ∑ j, (M i j - M' i j) ^ 2)
    (hη : η ≤ 1) (hU : U ∈ D) (hD : (D.card : ℝ)⁻¹ ≤ η) (h0 : J 0 ≤ η)
    (hc : kacMoment J β (Fin 2) (fun σ =>
      (∑ y, J (U - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap D (σ 0) (σ 1)) ^ 2) ≤ η) :
    |kacMoment J β (Fin n) (fun σ => T (overlapMatrix D σ) * ∏ a ∈ A, spin (σ a U)) -
        redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j))| ≤
      auxConst β B n / Real.sqrt m + ((1 + momBound β n 1) * ε₁ + B * ε₂) +
        ((1 + momBound β n 1) * (C₁ * (4 * n ^ 2)) + B * C₂ * covConst β (n + m)) * η := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hδ := test_fix U hC₁ hT D hD hη
  set δ := ε₁ + C₁ * (4 * n ^ 2 * η) with hδdef
  let f := fun σ : Fin n → Λ → Bool => T (overlapMatrix D (fixAt U σ))
  have hf : FreeAt U f := fun σ σ' h => by simp only [f, fixAt_eq U h]
  have h₁ : |kacMoment J β (Fin n) (fun σ => T (overlapMatrix D σ) * ∏ a ∈ A, spin (σ a U)) -
      kacMoment J β (Fin n) (fun σ => f σ * ∏ a ∈ A, spin (σ a U))| ≤ δ := by
    refine kac_abs_sub_le J β (Fin n) fun σ => ?_
    have hs : |∏ a ∈ A, spin (σ a U)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun a _ => chaos_abs_spin _
    rw [← sub_mul, abs_mul, hs, mul_one]
    exact hδ σ
  have h₂ := kac_aux β U A hJ hm hf fun σ => hB _ (overlapMatrix_norm_le D (fixAt U σ))
  have h₃ := red_replace A hJ hB hδ hG
  have h₄ := red_cov_error (ι := Fin n ⊕ Fin m) β U D hJ hη hU hD h0 hc
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hB₀ hC₂)
  have h₆ := abs_sub_le
    (kacMoment J β (Fin n) (fun σ => T (overlapMatrix D σ) * ∏ a ∈ A, spin (σ a U)))
    (kacMoment J β (Fin n) (fun σ => f σ * ∏ a ∈ A, spin (σ a U)))
    (redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
      T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) *
        cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j)))
  have h₇ := abs_sub_le (kacMoment J β (Fin n) (fun σ => f σ * ∏ a ∈ A, spin (σ a U)))
    (redMoment J β U (Fin n ⊕ Fin m) (fun τ => T (overlapMatrix D (fixAt U fun a => τ (.inl a))) *
      cavGauss n m A (Matrix.of (cavCov J β U τ))))
    (redMoment J β U (Fin n ⊕ Fin m) (fun τ =>
      T (fun a b => overlapMatrix D τ (.inl a) (.inl b)) *
        cavGauss n m A (fun i j => β ^ 2 * overlapMatrix D τ i j)))
  have h₈ := h₆.trans (add_le_add h₁ (h₇.trans (add_le_add h₂ h₃)))
  refine h₈.trans ?_
  rw [hδdef] at *
  linarith

/-- **The one-site cavity step in finite volume.** For systems with the finite-volume inputs, a
set `A` of the `n` displayed replicas and a continuous test function `T` of their overlap matrix in
the window, `E⟨T(R) ∏_{a ∈ A} σ^a_U⟩` is, uniformly in the site `U` of the window and up to
`C/√m + ε`, the reduced moment of `T(R) · cavGauss n m A (β² R)` over `n + m` replicas. -/
theorem cavity_approx {β q2 : ℝ} {Cons : Set Construction} {Λ : ℕ → Type}
    [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} (h : LocalInputs β q2 Cons J D)
    (n : ℕ) (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ U ∈ D k,
      |kacMoment (J k) β (Fin n)
          (fun σ => T (overlapMatrix (D k) σ) * ∏ a ∈ A, spin (σ a U)) -
        redMoment (J k) β U (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j))| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).exists_bound_of_continuousOn
    hT.continuousOn
  have hB' : ∀ M : Fin n → Fin n → ℝ, ‖M‖ ≤ 1 → |T M| ≤ B := fun M hM =>
    hB M (mem_closedBall_zero_iff.mpr hM)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB' 0 (by simp))
  have hK : 0 ≤ momBound β n 1 := by unfold momBound; positivity
  refine ⟨auxConst β B n, fun m hm ε hε => ?_⟩
  obtain ⟨C₁, hC₁, hT₁⟩ := ident_unif_quadratic T hT
    (show 0 < ε / (3 * (1 + momBound β n 1)) by positivity)
  obtain ⟨C₂, hC₂, hG⟩ := cavGauss_unif n m A β (show 0 < ε / (3 * (B + 1)) by positivity)
  set W := (1 + momBound β n 1) * (C₁ * (4 * n ^ 2)) + B * C₂ * covConst β (n + m)
  have hW : 0 ≤ W := by unfold W covConst; positivity
  set η := min 1 (ε / (3 * (W + 1)))
  have hη : 0 < η := by positivity
  filter_upwards [h.profile, h.range η hη, h.window.eventually_ge_atTop η⁻¹, h.cavity η hη]
    with k hJ hr hw hc U hU
  have hcard : ((D k).card : ℝ)⁻¹ ≤ η := inv_le_of_inv_le₀ hη hw
  refine (cavity_bound A hJ.1 hm hC₁ hC₂ hB' hT₁ hG (min_le_left _ _) hU hcard (hr 0)
    (hc U hU)).trans ?_
  have e₁ : (1 + momBound β n 1) * (ε / (3 * (1 + momBound β n 1))) = ε / 3 := by field_simp
  have e₂ : B * (ε / (3 * (B + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e₃ : W * η ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hW).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Main

end KacSpinGlass.Limit
