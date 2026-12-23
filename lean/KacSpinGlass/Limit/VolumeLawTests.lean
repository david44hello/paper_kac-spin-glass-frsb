-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.QuenchedRandomLaw
public import Mathlib.Logic.Function.DependsOn

/-!
# Tests of a random law on `{-1,1}^I` that see finitely many coordinates

`localTests I` are the continuous functions on `{-1,1}^I` that depend on finitely many coordinates.
The products of their means are continuous functions of a probability measure `Γ` on `{-1,1}^I`,
they separate the probability measures, and each of them is a bounded continuous function of the
marginal of `Γ` on a finite list of distinct coordinates (`exists_eq_comp_marginal`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {I : Type*}

/-- The continuous functions on `{-1,1}^I` that depend on finitely many coordinates. -/
def localTests (I : Type*) : Submonoid C(I → Bool, ℝ) where
  carrier := {f | ∃ s : Finset I, DependsOn f (s : Set I)}
  one_mem' := ⟨∅, fun _ _ _ => rfl⟩
  mul_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hs fun i hi => h i ?_,
      ht fun i hi => h i ?_]
    · exact Finset.mem_coe.2 (Finset.mem_union_right s (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_left t (Finset.mem_coe.1 hi))

/-- The local tests separate the points of `{-1,1}^I`. -/
theorem localTests_separates (x y : I → Bool) (h : x ≠ y) : ∃ f ∈ localTests I, f x ≠ f y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨⟨fun σ => if σ i then 1 else 0,
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (continuous_apply i)⟩, ⟨{i}, fun σ τ hστ => ?_⟩, ?_⟩
  · have h1 := hστ i (by simp)
    simp [h1]
  · cases hx : x i <;> cases hy : y i <;> simp_all

/-- Finitely many local tests depend on one finite list of distinct coordinates. -/
theorem exists_common_sites {r : ℕ} {f : Fin r → C(I → Bool, ℝ)}
    (hf : ∀ j, f j ∈ localTests I) :
    ∃ (m : ℕ) (a : Fin m → I), Function.Injective a ∧ ∀ j, DependsOn (f j) (range a) := by
  classical
  choose s hs using hf
  let t := Finset.univ.biUnion s
  refine ⟨t.card, fun k => (t.equivFin.symm k : I),
    Subtype.val_injective.comp t.equivFin.symm.injective, fun j => (hs j).mono fun i hi => ?_⟩
  have hi' : i ∈ t := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hi⟩
  exact ⟨t.equivFin ⟨i, hi'⟩, by simp⟩

/-- The extension of a configuration on the sites `a 1, …, a m` by a constant. -/
noncomputable def extendSites {m : ℕ} (a : Fin m → I) (τ : Fin m → Bool) : I → Bool :=
  Function.extend a τ fun _ => false

/-- A function that depends on the coordinates `a 1, …, a m` as a function on `{-1,1}^m`. -/
theorem apply_extendSites {m : ℕ} {a : Fin m → I} (ha : Function.Injective a)
    {f : (I → Bool) → ℝ} (hf : DependsOn f (range a)) (σ : I → Bool) :
    f (extendSites a fun r => σ (a r)) = f σ := by
  refine hf ?_
  rintro _ ⟨r, rfl⟩
  exact ha.extend_apply _ _ r

/-- The function `f` on the configurations on the sites `a 1, …, a m`. -/
noncomputable def volumeMarginalTest {m : ℕ} (a : Fin m → I) (f : C(I → Bool, ℝ)) :
    C(Fin m → Bool, ℝ) :=
  ⟨fun τ => f (extendSites a τ), continuous_of_discreteTopology⟩

variable [Countable I]

/-- The mean of a test that depends on the coordinates `a 1, …, a m` is a mean of the marginal. -/
theorem evalLaw_eq_marginal {m : ℕ} {a : Fin m → I} (ha : Function.Injective a)
    {f : C(I → Bool, ℝ)} (hf : DependsOn f (range a)) (Γ : ProbabilityMeasure (I → Bool)) :
    evalLaw f Γ = evalLaw (volumeMarginalTest a f) (Γ.map fun σ r => σ (a r)) := by
  have h1 : Measurable fun (σ : I → Bool) (r : Fin m) => σ (a r) :=
    Measurable.of_eval fun r => measurable_pi_apply (a r)
  have h2 : ∫ τ, volumeMarginalTest a f τ ∂((Γ : Measure (I → Bool)).map fun σ r => σ (a r)) =
      ∫ σ, f σ ∂(Γ : Measure (I → Bool)) :=
    (integral_map h1.aemeasurable
      (volumeMarginalTest a f).continuous.measurable.aestronglyMeasurable).trans
      (integral_congr_ae (Eventually.of_forall fun σ => apply_extendSites ha hf σ))
  exact h2.symm

/-- **The tests see finitely many coordinates.** A product of means of local tests is a bounded
continuous function of the marginal on a finite list of distinct coordinates. -/
theorem exists_eq_comp_marginal {F : C(ProbabilityMeasure (I → Bool), ℝ)}
    (hF : F ∈ evalProducts (localTests I)) :
    ∃ (m : ℕ) (a : Fin m → I), Function.Injective a ∧
      ∃ Ψ : ProbabilityMeasure (Fin m → Bool) →ᵇ ℝ,
        ∀ Γ : ProbabilityMeasure (I → Bool), F Γ = Ψ (Γ.map fun σ r => σ (a r)) := by
  obtain ⟨r, f, hf, rfl⟩ := exists_eq_prod_of_mem_evalProducts hF
  obtain ⟨m, a, ha, hdep⟩ := exists_common_sites hf
  refine ⟨m, a, ha, BoundedContinuousFunction.mkOfCompact
      (∏ j, evalLaw (volumeMarginalTest a (f j))),
    fun Γ => ?_⟩
  rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.prod_apply,
    ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun j _ => evalLaw_eq_marginal ha (hdep j) Γ

end KacSpinGlass.Limit
