-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ChaosCrossGauss
public import KacSpinGlass.Limit.ChaosCrossRules

/-!
# Uncorrelated fields give uncorrelated spins

* `chaosCross_entry`: the covariance of the cavity fields of two replicas of different types has a
  small second moment in the system without the bonds at the site, if the overlap weighted with the
  bonds at this site has a small second moment in the full system.
* `chaosCross_site`: then the product of the spins of the two replicas at the site, times a bounded
  observable that does not depend on these spins, has a small mean. The bound does not depend on the
  system.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W : Λ → Λ → ℝ} {β₁ β₂ B : ℝ}

/-- The mean square of the overlap of two replicas of different types, weighted with the bonds at
the site `U`. -/
noncomputable def chaosCrossSq (W : Λ → Λ → ℝ) (β₁ β₂ : ℝ) (U : Λ) : ℝ :=
  typedMoment W ![β₁, β₂] fun σ => bondOverlap W U (σ 0) (σ 1) ^ 2

theorem chaosCrossSq_nonneg (W : Λ → Λ → ℝ) (β₁ β₂ : ℝ) (U : Λ) : 0 ≤ chaosCrossSq W β₁ β₂ U :=
  chaosCross_moment_nonneg _ _ fun _ => sq_nonneg _

/-! ## The entries of the covariance -/

theorem chaosCross_beta_le (h₁ : |β₁| ≤ B) (h₂ : |β₂| ≤ B) (i : Fin 2) : |![β₁, β₂] i| ≤ B := by
  fin_cases i
  · exact h₁
  · exact h₂

theorem chaosCross_auxBeta (b : Fin 2 → ℝ) (m : ℕ) (i : Fin 2 ⊕ Fin 2 × Fin m) :
    auxBeta b m i = b (chaosCrossType m i) := by
  rcases i with i | i <;> rfl

theorem chaosCross_overlap_symm (W : Λ → Λ → ℝ) (U : Λ) (σ τ : Λ → Bool) :
    bondOverlap W U σ τ = bondOverlap W U τ σ := by
  unfold bondOverlap
  simp_rw [mul_comm (spin (σ _))]

/-- The second moment in the system without the bonds at `U`, for two replicas. -/
theorem chaosCross_cut_pair (hW : IsBondMatrix W) (h₁ : |β₁| ≤ B) (h₂ : |β₂| ≤ B) (U : Λ) :
    typedMoment (cutSite W U) ![β₁, β₂] (fun σ => bondOverlap W U (σ 0) (σ 1) ^ 2) ≤
      Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U := by
  have hf : SiteFree U fun σ : Fin 2 → Λ → Bool => bondOverlap W U (σ 0) (σ 1) ^ 2 := by
    intro σ σ' h
    simp only [bondOverlap_congr U (h 0) (h 1)]
  refine (typedMoment_cut_le hW (chaosCross_beta_le h₁ h₂) U (fun _ => sq_nonneg _) hf).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rfl

/-- The same for two replicas of different types out of a larger family. -/
theorem chaosCross_cut_types (hW : IsBondMatrix W) (h₁ : |β₁| ≤ B) (h₂ : |β₂| ≤ B) (U : Λ) (m : ℕ)
    {i j : Fin 2 ⊕ Fin 2 × Fin m} (hij : chaosCrossType m i ≠ chaosCrossType m j) :
    typedMoment (cutSite W U) (auxBeta ![β₁, β₂] m)
        (fun τ => bondOverlap W U (τ i) (τ j) ^ 2) ≤
      Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U := by
  have key (i j : Fin 2 ⊕ Fin 2 × Fin m) (hi : chaosCrossType m i = 0)
      (hj : chaosCrossType m j = 1) :
      typedMoment (cutSite W U) (auxBeta ![β₁, β₂] m)
          (fun τ => bondOverlap W U (τ i) (τ j) ^ 2) ≤
        Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U := by
    have hne : i ≠ j := by
      rintro rfl
      exact zero_ne_one (hi.symm.trans hj)
    have h := chaosCross_marginal_pair (cutSite W U) (auxBeta ![β₁, β₂] m) hne
      fun σ τ => bondOverlap W U σ τ ^ 2
    rw [chaosCross_auxBeta, chaosCross_auxBeta, hi, hj] at h
    exact h.trans_le (chaosCross_cut_pair hW h₁ h₂ U)
  by_cases hi : chaosCrossType m i = 0
  · exact key i j hi (by omega)
  · have h := key j i (by omega) (by omega)
    refine (le_of_eq ?_).trans h
    congr 1
    funext τ
    rw [chaosCross_overlap_symm]

theorem chaosCross_entry (hW : IsBondMatrix W) (h₁ : |β₁| ≤ B) (h₂ : |β₂| ≤ B) (U : Λ) (m : ℕ)
    (i j : Fin 2 ⊕ Fin 2 × Fin m) :
    typedMoment (cutSite W U) (auxBeta ![β₁, β₂] m) (fun τ =>
        if chaosCrossType m i = chaosCrossType m j then 0
        else cutCov W U (auxBeta ![β₁, β₂] m) τ i j ^ 2) ≤
      B ^ 4 * (Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U) := by
  have h₀ : 0 ≤ Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U :=
    mul_nonneg (Real.exp_pos _).le (chaosCrossSq_nonneg W β₁ β₂ U)
  split_ifs with hij
  · rw [chaosCross_moment_const]
    positivity
  · simp_rw [chaosCross_cov_eq, mul_pow _ (bondOverlap _ _ _ _)]
    rw [chaosCross_moment_const_mul]
    refine mul_le_mul ?_ (chaosCross_cut_types hW h₁ h₂ U m hij)
      (chaosCross_moment_nonneg _ _ fun _ => sq_nonneg _) (by positivity)
    have hb (l) : auxBeta ![β₁, β₂] m l ^ 2 ≤ B ^ 2 := by
      rw [chaosCross_auxBeta, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (chaosCross_beta_le h₁ h₂ _) 2
    calc _ = auxBeta ![β₁, β₂] m i ^ 2 * auxBeta ![β₁, β₂] m j ^ 2 := by ring
      _ ≤ B ^ 2 * B ^ 2 := mul_le_mul (hb i) (hb j) (sq_nonneg _) (sq_nonneg _)
      _ = B ^ 4 := by ring

/-- The sum of the second moments of all covariances between different types. -/
theorem chaosCross_entries (hW : IsBondMatrix W) (h₁ : |β₁| ≤ B) (h₂ : |β₂| ≤ B) (U : Λ) (m : ℕ) :
    typedMoment (cutSite W U) (auxBeta ![β₁, β₂] m) (fun τ => ∑ i, ∑ j,
        if chaosCrossType m i = chaosCrossType m j then 0
        else cutCov W U (auxBeta ![β₁, β₂] m) τ i j ^ 2) ≤
      (Fintype.card (Fin 2 ⊕ Fin 2 × Fin m) : ℝ) ^ 2 *
        (B ^ 4 * (Real.exp (B ^ 2) * chaosCrossSq W β₁ β₂ U)) := by
  simp_rw [chaosCross_moment_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    chaosCross_entry hW h₁ h₂ U m i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## The mean of the product of the two spins -/

/-- The mean for the reduced system with the Gaussian average of the cavity ratio. -/
theorem chaosCross_reduced (m : ℕ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ β₁ β₂ : ℝ, |β₁| ≤ B → |β₂| ≤ B → ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      (W : Λ → Λ → ℝ), IsBondMatrix W → ∀ (U : Λ) (f : (Fin 2 → Λ → Bool) → ℝ),
      (∀ σ, |f σ| ≤ 1) →
      |typedMoment (cutSite W U) (auxBeta ![β₁, β₂] m) (fun τ => f (fun a => τ (.inl a)) *
        typedGauss m Finset.univ (cutCov W U (auxBeta ![β₁, β₂] m) τ))| ≤
        ε + V * chaosCrossSq W β₁ β₂ U := by
  obtain ⟨K, hK₀, hK⟩ := chaosCross_gauss_small m B hε
  refine ⟨K * ((Fintype.card (Fin 2 ⊕ Fin 2 × Fin m) : ℝ) ^ 2 * (B ^ 4 * Real.exp (B ^ 2))),
    by positivity, fun β₁ β₂ h₁ h₂ Λ _ _ W hW U f hf => ?_⟩
  have hb (l) : |auxBeta ![β₁, β₂] m l| ≤ B := by
    rw [chaosCross_auxBeta]
    exact chaosCross_beta_le h₁ h₂ _
  have hp (τ : Fin 2 ⊕ Fin 2 × Fin m → Λ → Bool) : |f (fun a => τ (.inl a)) *
      typedGauss m Finset.univ (cutCov W U (auxBeta ![β₁, β₂] m) τ)| ≤
        K * (∑ i, ∑ j, if chaosCrossType m i = chaosCrossType m j then 0
          else cutCov W U (auxBeta ![β₁, β₂] m) τ i j ^ 2) + ε := by
    have hd := chaosCross_cov_diag hW U hb τ
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans ?_
    rw [chaosCross_cov_gram hW] at hd ⊢
    exact (hK Λ _ hd).trans_eq (add_comm _ _)
  refine (chaosCross_moment_abs_le _ _ hp).trans ?_
  rw [chaosCross_moment_add, chaosCross_moment_const, chaosCross_moment_const_mul]
  have h := mul_le_mul_of_nonneg_left (chaosCross_entries hW h₁ h₂ U m) hK₀
  linarith

theorem chaosCross_exists_aux (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ C / Real.sqrt m ≤ ε := by
  have h : Tendsto (fun m : ℕ => C / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact ((eventually_ge_atTop 1).and (h.eventually_le_const hε)).exists

/-- **Two spins at one site**: the bound `η` for the overlap weighted with the bonds at the site
does not depend on the system. -/
theorem chaosCross_site (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ β₁ β₂ : ℝ, |β₁| ≤ B → |β₂| ≤ B → ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      (W : Λ → Λ → ℝ), IsBondMatrix W → ∀ (U : Λ) (f : (Fin 2 → Λ → Bool) → ℝ),
      (∀ σ, |f σ| ≤ 1) → SiteFree U f → chaosCrossSq W β₁ β₂ U ≤ η →
      |typedMoment W ![β₁, β₂] (fun σ => f σ * (spin (σ 0 U) * spin (σ 1 U)))| ≤ ε := by
  obtain ⟨C, hC⟩ := typed_cavity_approx (Finset.univ : Finset (Fin 2)) B
  obtain ⟨m, hm, hCm⟩ := chaosCross_exists_aux C (show 0 < ε / 3 by positivity)
  obtain ⟨V, hV₀, hV⟩ := chaosCross_reduced m B (show 0 < ε / 3 by positivity)
  refine ⟨ε / (3 * (V + 1)), by positivity, fun β₁ β₂ h₁ h₂ Λ _ _ W hW U f hf hfU hη => ?_⟩
  have e₁ := (hC ![β₁, β₂] (chaosCross_beta_le h₁ h₂) m hm Λ W hW U f hf hfU).trans hCm
  have e₂ := hV β₁ β₂ h₁ h₂ Λ W hW U f hf
  have e₃ : V * chaosCrossSq W β₁ β₂ U ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left hη hV₀).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  simp only [Fin.prod_univ_two] at e₁
  have e₄ := abs_le.mp e₁
  have e₅ := abs_le.mp e₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end KacSpinGlass.Limit
