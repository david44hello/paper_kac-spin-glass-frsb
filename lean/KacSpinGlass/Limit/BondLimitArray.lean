-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Limit.CavityLimitCompact

/-!
# The overlap arrays of systems with a general matrix of bonds

* The disorder average `bondMoment` is linear and monotone in the observable, does not depend on
  the names of the replicas, and does not change when some replicas are reversed.
* `bondLim_exists_law`: the overlaps of infinitely many replicas in a window have the law of a
  positive semidefinite exchangeable array with diagonal `1`. `bondLim_exists_cutLaw`: the same for
  the systems without the bonds at a site `U`, averaged over `U` in the window.
* `bondLim_exists_array`, `bondLim_exists_cutArray`: along a subsequence these laws converge weakly.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## The disorder average -/

section Moments

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

omit [DecidableEq Λ] in
theorem bondLim_measurable_ham (σ : Λ → Bool) :
    Measurable fun g : Λ × Λ → ℝ => gaussHam (bondCoeff W β) g σ := by
  unfold gaussHam
  fun_prop

theorem bondLim_integrable (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g => gibbsAvg (gaussHam (bondCoeff W β) g) ι f) (stdGaussian (Λ × Λ)) :=
  Integrable.of_bound
    (measurable_gibbsAvg (bondLim_measurable_ham W β) f).aestronglyMeasurable (∑ σ, |f σ|)
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]
      exact ident_abs_gibbsAvg_le_sum _ ι f)

theorem bondLim_moment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => c * f σ) = c * bondMoment W β ι f := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_const_mul]
  exact integral_const_mul c _

theorem bondLim_moment_sum {κ : Type} (s : Finset κ) (f : κ → (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, bondMoment W β ι (f i) := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_sum]
  exact integral_finsetSum s fun i _ => bondLim_integrable W β ι (f i)

theorem bondLim_moment_sub (f g : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f σ - g σ) = bondMoment W β ι f - bondMoment W β ι g := by
  have h1 (H : (Λ → Bool) → ℝ) :
      gibbsAvg H ι (fun σ => f σ - g σ) = gibbsAvg H ι f - gibbsAvg H ι g := by
    unfold gibbsAvg
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  unfold bondMoment
  simp_rw [h1]
  exact integral_sub (bondLim_integrable W β ι f) (bondLim_integrable W β ι g)

theorem bondLim_moment_mono {f g : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    bondMoment W β ι f ≤ bondMoment W β ι g :=
  integral_mono (bondLim_integrable W β ι f) (bondLim_integrable W β ι g)
    fun _ => ident_gibbsAvg_mono _ ι h

variable {ι}

/-- A function of the replicas `t a` has the same moment as a function of the replicas `a`. -/
theorem bondLim_moment_marginal {ι' : Type} [Fintype ι'] [DecidableEq ι'] {t : ι' → ι}
    (ht : Function.Injective t) (f : (ι' → Λ → Bool) → ℝ) :
    bondMoment W β ι (fun σ => f fun a => σ (t a)) = bondMoment W β ι' f := by
  unfold bondMoment
  simp_rw [gibbsAvg_marginal _ ht f]

end Moments

/-! ## The laws of the overlap arrays -/

section Law

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The overlap array of one system**, averaged over the disorder. -/
theorem bondLim_exists_law (W : Λ → Λ → ℝ) (β : ℝ) {D : Finset Λ} (hD : D.Nonempty) :
    ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) → ℝ, Continuous F → (∃ B, ∀ x, |F x| ≤ B) →
          bondMoment W β ι (fun τ => F (overlapMatrix D τ)) =
            ∫ R, F (fun i j => R (e i) (e j)) ∂L := by
  have hH := bondLim_measurable_ham W β
  refine ⟨(sampleLaw (stdGaussian (Λ × Λ)) (gibbsKer _ hH)).map fun p => ovArr D p.2,
    ovArr_isGramLaw hD, ?_⟩
  intro ι _ _ e he F hF ⟨B, hB⟩
  exact (integral_ovArr hH D he hF hB).symm

/-- **The overlap array of the systems without the bonds at a site**, averaged over the disorder
and over the site `U` of the window. -/
theorem bondLim_exists_cutLaw (W : Λ → Λ → ℝ) (β : ℝ) {D : Finset Λ} (hD : D.Nonempty) :
    ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) → ℝ, Continuous F → (∃ B, ∀ x, |F x| ≤ B) →
          (D.card : ℝ)⁻¹ * ∑ U ∈ D,
              bondMoment (cutSite W U) β ι (fun τ => F (overlapMatrix D τ)) =
            ∫ R, F (fun i j => R (e i) (e j)) ∂L := by
  let _ : MeasurableSpace Λ := ⊤
  have hp := isProbabilityMeasure_unifLaw hD
  let H : Λ × (Λ × Λ → ℝ) → (Λ → Bool) → ℝ :=
    fun θ => gaussHam (bondCoeff (cutSite W θ.1) β) θ.2
  have hH : ∀ σ, Measurable fun θ => H θ σ := fun σ =>
    Finset.measurable_fun_sum _ fun p _ =>
      ((Measurable.of_discrete (f := fun U => bondCoeff (cutSite W U) β σ p)).comp
        measurable_fst).mul ((measurable_pi_apply p).comp measurable_snd)
  refine ⟨(sampleLaw ((unifLaw D).prod (stdGaussian (Λ × Λ))) (gibbsKer H hH)).map
    fun p => ovArr D p.2, ovArr_isGramLaw hD, ?_⟩
  intro ι _ _ e he F hF ⟨B, hB⟩
  rw [integral_ovArr hH D he hF hB, integral_prod _ (Integrable.of_bound
    (measurable_gibbsAvg hH _).aestronglyMeasurable B
    (ae_of_all _ fun θ => gibbsAvg_abs_le (H θ) fun τ => hB _)), integral_unifLaw]
  rfl

end Law

/-! ## Weak limits along a subsequence -/

section Array

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {D : ∀ k, Finset (Λ k)}

/-- Compactness for sequences of functionals that are given by laws of arrays. -/
theorem bondLim_subseq {I : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ((ι → ι → ℝ) → ℝ) → ℕ → ℝ}
    (h : ∀ᶠ k in atTop, ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) → ℝ, Continuous F → (∃ B, ∀ x, |F x| ≤ B) →
          I ι F k = ∫ R, F (fun i j => R (e i) (e j)) ∂L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) →ᵇ ℝ, Tendsto (fun l => I ι F (φ l)) atTop
          (𝓝 (∫ R, F (fun i j => R (e i) (e j)) ∂L)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 (l : ℕ) := hN (l + N) (Nat.le_add_left N l)
  choose L hL hLF using h1
  obtain ⟨φ, hφ, L', hL', hlim⟩ := exists_gramLaw_subseq hL
  refine ⟨fun l => φ l + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, L', hL', ?_⟩
  intro ι _ _ e he F
  have h2 := hlim (F.compContinuous ⟨fun (R : Arr) i j => R (e i) (e j), by fun_prop⟩)
  refine h2.congr fun l => ?_
  exact (hLF (φ l) ι e he F F.continuous ⟨‖F‖, fun x => F.norm_coe_le_norm x⟩).symm

/-- Along a subsequence, the overlap arrays of the systems converge in law. -/
theorem bondLim_exists_array (h : ∀ᶠ k in atTop, (D k).Nonempty) (W : ∀ k, Λ k → Λ k → ℝ)
    (β : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) →ᵇ ℝ, Tendsto (fun l => bondMoment (W (φ l)) β ι fun τ =>
          F (overlapMatrix (D (φ l)) τ)) atTop (𝓝 (∫ R, F (fun i j => R (e i) (e j)) ∂L)) :=
  bondLim_subseq (I := fun ι _ _ F k => bondMoment (W k) β ι fun τ => F (overlapMatrix (D k) τ))
    (h.mono fun k hk => bondLim_exists_law (W k) β hk)

/-- The window average of the moments without the bonds at the site `U`. -/
noncomputable def bondWindowRed (W : ∀ k, Λ k → Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (F : (ι → ι → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ U ∈ D k,
    bondMoment (cutSite (W k) U) β ι fun τ => F (overlapMatrix (D k) τ)

/-- Along a subsequence, the overlap arrays of the systems without the bonds at a uniform site of
the window converge in law. -/
theorem bondLim_exists_cutArray (h : ∀ᶠ k in atTop, (D k).Nonempty) (W : ∀ k, Λ k → Λ k → ℝ)
    (β : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) →ᵇ ℝ, Tendsto (fun l => bondWindowRed W D β ι F (φ l)) atTop
          (𝓝 (∫ R, F (fun i j => R (e i) (e j)) ∂L)) :=
  bondLim_subseq (I := fun ι _ _ F k => bondWindowRed W D β ι F k)
    (h.mono fun k hk => bondLim_exists_cutLaw (W k) β hk)

end Array

end KacSpinGlass.Limit
