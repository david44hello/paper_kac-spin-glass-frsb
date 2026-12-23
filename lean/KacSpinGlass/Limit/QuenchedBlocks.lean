-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Quenched
public import KacSpinGlass.Proofs.Quenched
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Disjoint blocks of an i.i.d. sequence, and integrals with respect to the overlap-array law

* `integral_infinitePi_comp`: a function of finitely many distinct entries of an i.i.d. sequence is
  integrated with respect to the finite product measure.
* `integral_prod_blocks`: disjoint blocks are independent, so the mean of a product of functions of
  the blocks is the product of the means.
* `integral_overlapArrayLaw`: the integral of a function of the first `m` labels with respect to
  the law of the overlap arrays is the Gibbs average over `m` replicas.
* `measurable_overlapArrayLaw`: the law of the overlap arrays of the Kac model is a random element
  of the space of probability measures.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## Blocks of an i.i.d. sequence -/

section Blocks

variable {E : Type*} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]

/-- Entries of an i.i.d. sequence at distinct places are i.i.d. -/
theorem infinitePi_map_injective {κ : Type*} [Fintype κ] {g : κ → ℕ} (hg : Function.Injective g) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun v a => v (g a)) =
      Measure.pi fun _ : κ => ρ := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h1 : (fun (v : ℕ → E) a => v (g a)) ⁻¹' Set.pi univ s =
      Set.pi (Finset.univ.image g : Finset ℕ) (Function.extend g s fun _ => univ) := by
    ext v
    simp [hg.extend_apply]
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs), h1, Measure.infinitePi_pi]
  · rw [Finset.prod_image fun a _ b _ h => hg h]
    simp only [hg.extend_apply]
  · intro n hn
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
    rw [hg.extend_apply]
    exact hs a

theorem integral_infinitePi_comp {κ : Type*} [Fintype κ] {g : κ → ℕ}
    (hg : Function.Injective g) {F : (κ → E) → ℝ} (hF : Measurable F) :
    ∫ v, F (fun a => v (g a)) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫ w, F w ∂(Measure.pi fun _ : κ => ρ) := by
  rw [← infinitePi_map_injective hg]
  have h : Measurable fun (v : ℕ → E) a => v (g a) := by fun_prop
  exact (integral_map h.aemeasurable hF.aestronglyMeasurable).symm

/-- Disjoint blocks of i.i.d. entries are independent. -/
theorem integral_prod_blocks {r m : ℕ} {F : Fin r → (Fin m → E) → ℝ}
    (hF : ∀ l, Measurable (F l)) :
    ∫ w, ∏ l, F l (fun a => w (l, a)) ∂(Measure.pi fun _ : Fin r × Fin m => ρ) =
      ∏ l, ∫ w, F l w ∂(Measure.pi fun _ : Fin m => ρ) := by
  have h1 := Measure.infinitePi_map_curry (ι := Fin r) (κ := Fin m) fun _ _ => ρ
  simp only [Measure.infinitePi_eq_pi] at h1
  rw [← integral_fintype_prod_eq_prod, ← h1]
  refine (integral_map (f := fun u : Fin r → Fin m → E => ∏ l, F l (u l))
    (MeasurableEquiv.curry (Fin r) (Fin m) E).measurable.aemeasurable ?_).symm
  exact (Finset.measurable_fun_prod _ fun l _ =>
    (hF l).comp (measurable_pi_apply l)).aestronglyMeasurable

end Blocks

/-! ## The Gibbs measure -/

section Gibbs

variable {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)

theorem gibbsMeasure_real_singleton (σ : S → Bool) :
    (gibbsMeasure H).real {σ} = Real.exp (H σ) / ∑ τ, Real.exp (H τ) := by
  have h : gibbsMeasure H {σ} = ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) := by
    simp only [gibbsMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply]
    rw [Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp)]
    simp
  rw [measureReal_def, h, ENNReal.toReal_ofReal]
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- The replica average is the integral with respect to the product of the Gibbs measures. -/
theorem integral_pi_gibbsMeasure (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : (κ → S → Bool) → ℝ) :
    ∫ σ, F σ ∂(Measure.pi fun _ : κ => gibbsMeasure H) = gibbsAvg H κ F := by
  rw [integral_fintype Integrable.of_finite, gibbsAvg, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  simp only [← measureReal_def, gibbsMeasure_real_singleton]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- The integral of a function of the first `m` labels with respect to the overlap-array law. -/
theorem integral_overlapArrayLaw {p m : ℕ} (D : Fin p → Finset S)
    {T : (Fin p → Fin m → Fin m → ℝ) → ℝ} (hT : Measurable T) :
    ∫ y, T (fun j => block m (y j)) ∂(overlapArrayLaw H D : Measure (Fin p → Arr)) =
      gibbsAvg H (Fin m) fun σ => T fun j => overlapMatrix (D j) σ := by
  have h1 : Measurable fun y : Fin p → Arr => T fun j => block m (y j) :=
    hT.comp (by unfold block; fun_prop)
  rw [← integral_pi_gibbsMeasure, ← integral_infinitePi_comp Fin.val_injective
    (measurable_of_countable _)]
  exact integral_map (measurable_windowArrays D).aemeasurable h1.aestronglyMeasurable

end Gibbs

/-! ## Measurability in the disorder -/

section Disorder

variable {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)

/-- The Gibbs measure of the Kac model as a function of the disorder. -/
noncomputable def kacGibbsKernel : Kernel (Λ × Λ → ℝ) (Λ → Bool) where
  toFun g := gibbsMeasure (gaussHam (kacCoeff J β) g)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B _ => ?_
    simp only [gibbsMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, gaussHam]
    fun_prop

instance : IsMarkovKernel (kacGibbsKernel J β) :=
  ⟨fun g => isProbabilityMeasure_gibbsMeasure (gaussHam (kacCoeff J β) g)⟩

theorem measurable_overlapArrayLaw {p : ℕ} (D : Fin p → Finset Λ) :
    Measurable fun g => overlapArrayLaw (gaussHam (kacCoeff J β) g) D :=
  ((Measure.measurable_map _ (measurable_windowArrays D)).comp
    (iidKernel (kacGibbsKernel J β)).measurable).subtype_mk

end Disorder

end KacSpinGlass.Limit
