-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityGibbs
public import KacSpinGlass.Limit.CavityGauss
public import KacSpinGlass.Proofs.ChaosAverages

/-!
# Gibbs averages and an independent Gaussian field

`gaussHam a g` is a Gaussian Hamiltonian, and the averaged function `f σ g` may depend on the
disorder too.

* `gibbs_integrable`, `gibbs_mono`: integrability in the disorder and monotonicity.
* `gibbs_decouple`: if the Hamiltonian uses only the coordinates with `p` and `f σ` only the other
  ones, `f σ` can be replaced by its mean over the disorder.
* `gibbs_prodCosh_le`: the expected Gibbs average of `∏_a cosh(z(σ^a))^p` for a field `z` that is
  independent of the Hamiltonian.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

variable {S κ ι : Type} [Fintype S] [DecidableEq S] [Fintype κ] [Fintype ι] [DecidableEq ι]
  (a : (S → Bool) → κ → ℝ)

/-! ## Integrability and monotonicity -/

theorem weight_measurable (σ : ι → S → Bool) :
    Measurable fun g : κ → ℝ => chaos_replicaWeight (gaussHam a g) ι σ :=
  ((chaos_replicaWeight_isWeights a ι).2.2 σ).measurable

theorem weight_mul_integrable (σ : ι → S → Bool) {f : (κ → ℝ) → ℝ}
    (hf : Integrable f (stdGaussian κ)) :
    Integrable (fun g => chaos_replicaWeight (gaussHam a g) ι σ * f g) (stdGaussian κ) := by
  have hw := chaos_replicaWeight_isWeights a ι
  refine hf.bdd_mul (c := 1) (weight_measurable a σ).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 g σ)]
  exact chaos_weight_le_one hw g σ

theorem gibbs_integrable {f : (ι → S → Bool) → (κ → ℝ) → ℝ}
    (hf : ∀ σ, Integrable (f σ) (stdGaussian κ)) :
    Integrable (fun g => gibbsAvg (gaussHam a g) ι fun σ => f σ g) (stdGaussian κ) := by
  simp_rw [chaos_gibbsAvg_eq]
  exact integrable_finsetSum _ fun σ _ => weight_mul_integrable a σ (hf σ)

theorem gibbs_mono {f f' : (ι → S → Bool) → (κ → ℝ) → ℝ}
    (hf : ∀ σ, Integrable (f σ) (stdGaussian κ)) (hf' : ∀ σ, Integrable (f' σ) (stdGaussian κ))
    (h : ∀ σ g, f σ g ≤ f' σ g) :
    ∫ g, gibbsAvg (gaussHam a g) ι (fun σ => f σ g) ∂stdGaussian κ ≤
      ∫ g, gibbsAvg (gaussHam a g) ι (fun σ => f' σ g) ∂stdGaussian κ :=
  integral_mono (gibbs_integrable a hf) (gibbs_integrable a hf') fun g =>
    ident_gibbsAvg_mono _ ι fun σ => h σ g

theorem gibbs_const_integrable (f : (ι → S → Bool) → ℝ) :
    Integrable (fun g => gibbsAvg (gaussHam a g) ι f) (stdGaussian κ) :=
  gibbs_integrable a fun σ => integrable_const (f σ)

theorem gibbs_const_mono {f f' : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    ∫ g, gibbsAvg (gaussHam a g) ι f ∂stdGaussian κ ≤
      ∫ g, gibbsAvg (gaussHam a g) ι f' ∂stdGaussian κ :=
  gibbs_mono a (fun σ => integrable_const (f σ)) (fun σ => integrable_const (f' σ)) fun σ _ => h σ

theorem gibbs_const_le {f : (ι → S → Bool) → ℝ} {c : ℝ} (h : ∀ σ, f σ ≤ c) :
    ∫ g, gibbsAvg (gaussHam a g) ι f ∂stdGaussian κ ≤ c := by
  refine (gibbs_const_mono a (f' := fun _ => c) h).trans_eq ?_
  simp only [ident_gibbsAvg_const, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-! ## Decoupling -/

variable (p : κ → Prop) [DecidablePred p]

omit [Fintype S] [DecidableEq S] in
theorem gaussHam_congr (ha : ∀ σ k, ¬p k → a σ k = 0) {g g' : κ → ℝ}
    (h : ∀ k, p k → g k = g' k) : gaussHam a g = gaussHam a g' := by
  funext σ
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : p k
  · rw [h k hk]
  · rw [ha σ k hk, zero_mul, zero_mul]

theorem gibbs_decouple (ha : ∀ σ k, ¬p k → a σ k = 0) {f : (ι → S → Bool) → (κ → ℝ) → ℝ}
    (hm : ∀ σ, Measurable (f σ)) (hi : ∀ σ, Integrable (f σ) (stdGaussian κ))
    (hf : ∀ σ g g', (∀ k, ¬p k → g k = g' k) → f σ g = f σ g') :
    ∫ g, gibbsAvg (gaussHam a g) ι (fun σ => f σ g) ∂stdGaussian κ =
      ∫ g, gibbsAvg (gaussHam a g) ι (fun σ => ∫ g', f σ g' ∂stdGaussian κ) ∂stdGaussian κ := by
  simp_rw [chaos_gibbsAvg_eq]
  rw [integral_finsetSum _ fun σ _ => weight_mul_integrable a σ (hi σ),
    integral_finsetSum _ fun σ _ => weight_mul_integrable a σ (integrable_const _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_mul_const]
  exact integral_mul_split p (weight_measurable a σ) (hm σ)
    (fun g g' h => by rw [gaussHam_congr a p ha h]) (hf σ)

/-! ## Moments of the field -/

variable (b : (S → Bool) → κ → ℝ)

omit [Fintype S] [DecidableEq S] [DecidableEq ι] in
theorem gibbs_prodCosh_integrable (r : ℕ) (σ : ι → S → Bool) :
    Integrable (fun g => ∏ i, Real.cosh (gaussHam b g (σ i)) ^ r) (stdGaussian κ) :=
  prodCosh_integrable (fun i => b (σ i)) r

theorem gibbs_prodCosh_le (ha : ∀ σ k, ¬p k → a σ k = 0) (hb : ∀ σ k, p k → b σ k = 0) {β : ℝ}
    (hv : ∀ σ, ∑ k, b σ k ^ 2 ≤ β ^ 2) (r : ℕ) :
    ∫ g, gibbsAvg (gaussHam a g) ι (fun σ => ∏ i, Real.cosh (gaussHam b g (σ i)) ^ r)
      ∂stdGaussian κ ≤ momBound β (Fintype.card ι) r := by
  rw [gibbs_decouple a p ha (fun σ => by unfold gaussHam; fun_prop)
    (gibbs_prodCosh_integrable b r) fun σ g g' h => ?_]
  · exact gibbs_const_le a fun σ => prodCosh_moment (fun i => b (σ i)) r fun i => hv (σ i)
  · have : gaussHam b g = gaussHam b g' :=
      gaussHam_congr b (fun k => ¬p k) (fun σ k hk => hb σ k (not_not.mp hk)) h
    rw [this]

end KacSpinGlass.Limit
