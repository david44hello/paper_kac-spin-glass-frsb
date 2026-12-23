-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Defs.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Quenched overlap moments and fixed-site spin laws

Conditionally on the disorder, disjoint blocks of replicas are independent. For the Gibbs
average over replicas indexed by `Fin r × ι` this is the finite identity
`⟨∏_j f_j(σ^{(j,·)})⟩ = ∏_j ⟨f_j⟩`, so every quenched moment `E[∏_j ⟨T_j⟩]` is an annealed
moment `E⟨∏_j T_j(R|_{block j})⟩` over the product replica set, both for the Kac model and for the
SK model. Hence the quenched law of Theorem 1.2(b) follows from the overlap-array convergence of
Theorem 1.2(a) applied to the product test, and the variance limit (7) follows from the cases
`r = 2` and `r = 1`.

For Theorem 1.3(b), the reductions of a fixed finite list of distinct sites of `ℤ^d` are distinct
on the torus once `L` exceeds twice their sup norm, and they lie in a fixed cube; Theorem 1.3(a)
with no overlap replicas then gives the infinite-volume spin moments. The sequences are modified
on finitely many terms so that the hypotheses of Theorem 1.3(a) hold for every `n`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Replica blocks -/

/-- Disjoint replica blocks are independent under the Gibbs measure:
`⟨∏_j f_j(σ^{(j,·)})⟩ = ∏_j ⟨f_j⟩` for replicas indexed by `Fin r × ι`. -/
theorem quenched_gibbsAvg_prod {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : Fin r → (ι → S → Bool) → ℝ) :
    gibbsAvg H (Fin r × ι) (fun σ => ∏ j, f j (fun a => σ (j, a))) =
      ∏ j, gibbsAvg H ι (f j) := by
  unfold gibbsAvg
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  · rw [Fintype.prod_sum]
    rw [← (Equiv.curry (Fin r) ι (S → Bool)).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun τ => ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    rfl
  · simp [Fintype.card_prod]

/-- A quenched Kac moment is an annealed Kac moment over the product replica set. -/
theorem quenched_kacQuenchedMoment_eq {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Λ → Bool) → ℝ) :
    kacQuenchedMoment J β r ι f =
      kacMoment J β (Fin r × ι) (fun σ => ∏ j, f j (fun a => σ (j, a))) := by
  unfold kacQuenchedMoment kacMoment
  congr 1
  funext g
  exact (quenched_gibbsAvg_prod _ r ι f).symm

/-- A quenched Kac moment with a single factor is the annealed moment. -/
theorem quenched_kacQuenchedMoment_one {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin 1 → (ι → Λ → Bool) → ℝ) :
    kacQuenchedMoment J β 1 ι f = kacMoment J β ι (f 0) := by
  unfold kacQuenchedMoment kacMoment
  simp only [Fin.prod_univ_one]

/-- Adjoining an empty set of replicas does not change a Gibbs average. -/
theorem quenched_gibbsAvg_sumEmpty {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H (ι ⊕ κ) (fun σ => f (fun a => σ (Sum.inl a))) = gibbsAvg H ι f := by
  unfold gibbsAvg
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι := by simp
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv ((Equiv.sumEmpty ι κ).arrowCongr (Equiv.refl _)) _ _
    fun σ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

/-- Adjoining an empty set of replicas does not change a Kac moment. -/
theorem quenched_kacMoment_sumEmpty {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [IsEmpty κ] (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β (ι ⊕ κ) (fun σ => f (fun a => σ (Sum.inl a))) = kacMoment J β ι f := by
  unfold kacMoment
  congr 1
  funext g
  exact quenched_gibbsAvg_sumEmpty _ ι κ f

/-! ## Cubes and reduced sites -/

/-- Cubes with a common corner are nested by side length. -/
theorem quenched_cube_mono {d L : ℕ} (x₀ : Torus d L) {s t : ℕ} (hst : s ≤ t) :
    cube x₀ s ⊆ cube x₀ t := by
  intro z hz
  unfold cube at hz ⊢
  rw [Finset.mem_image] at hz ⊢
  obtain ⟨y, -, rfl⟩ := hz
  exact ⟨fun i => Fin.castLE hst (y i), Finset.mem_univ _, rfl⟩

/-- A finite list of integer points has a uniform sup-norm bound. -/
theorem quenched_bound {m d : ℕ} (A : Fin m → Fin d → ℤ) : ∃ B : ℕ, ∀ r i, |A r i| ≤ B := by
  refine ⟨∑ r, ∑ i, (A r i).natAbs, fun r i => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.single_le_sum (f := fun i => (A r i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun r => ∑ i, (A r i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))

/-- Distinct integer points of sup norm at most `B` stay distinct modulo `L > 2B`. -/
theorem quenched_reduceMod_injective {m d : ℕ} (A : Fin m → Fin d → ℤ) (hA : Function.Injective A)
    (B : ℕ) (hB : ∀ r i, |A r i| ≤ B) (L : ℕ) (hL : 2 * B < L) :
    Function.Injective fun r => reduceMod d L (A r) := by
  intro r r' h
  apply hA
  funext i
  have hi := congrFun h i
  simp only [reduceMod] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have h1 := abs_le.mp (hB r i)
  have h2 := abs_le.mp (hB r' i)
  have hL' : (2 * B : ℤ) < L := by exact_mod_cast hL
  have h0 := Int.eq_zero_of_abs_lt_dvd hi (abs_lt.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- An integer point of sup norm at most `B` reduces into the cube of side `S ≥ 2B + 1` cornered
at the reduction of `(-B, …, -B)`. -/
theorem quenched_mem_cube {d : ℕ} (L : ℕ) (A : Fin d → ℤ) (B S : ℕ) (hB : ∀ i, |A i| ≤ B)
    (hS : 2 * B + 1 ≤ S) :
    reduceMod d L A ∈ cube (reduceMod d L fun _ => -(B : ℤ)) S := by
  unfold cube
  rw [Finset.mem_image]
  have hnn : ∀ i, 0 ≤ A i + B := fun i => by linarith [(abs_le.mp (hB i)).1]
  have hlt : ∀ i, (A i + B).toNat < S := fun i => by
    have := (abs_le.mp (hB i)).2
    omega
  refine ⟨fun i => ⟨(A i + B).toNat, hlt i⟩, Finset.mem_univ _, ?_⟩
  funext i
  have h0 : (((A i + B).toNat : ℕ) : ℤ) = A i + B := Int.toNat_of_nonneg (hnn i)
  simp only [reduceMod, Pi.add_apply]
  rw [← Int.cast_natCast (R := ZMod L), h0]
  push_cast
  ring

/-! ## Theorem 1.2(b) -/

/-! ## The variance (7) -/

/-! ## Theorem 1.3(b) -/

end KacSpinGlass
