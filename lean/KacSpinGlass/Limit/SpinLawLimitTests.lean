-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.QuenchedLimit
public import KacSpinGlass.Limit.SpinLawLimitWeights

/-!
# Tests for the pair of the spins and the overlap arrays, and their moments

`pairTests m p` is the set of the functions `(e, U) ↦ ∏_{r ∈ B} e_r · t(U)` with a set `B` of sites
and a test `t` of finitely many labels. It contains `1`, is closed under products and separates
points.

For `r` tests, each with `b` labels, take `r` blocks of `b + 1` labels. The label `0` of a block
carries the spins and the other `b` labels carry the overlaps. In this way the product of the means
of the tests is one mean over `r (b + 1)` replicas: for the Gibbs measure
(`integral_prod_pair_gibbs`), and for i.i.d. vectors (`prod_pair_vectors`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction RealInnerProductSpace

/-! ## The tests -/

section Tests

variable {m p : ℕ}

/-- The products of a monomial in the spins and a test of finitely many labels. -/
def pairTests (m p : ℕ) : Submonoid C((Fin m → Bool) × (Fin p → Arr), ℝ) where
  carrier := {f | ∃ B : Finset (Fin m), ∃ t ∈ blockTests p, ∀ e U, f (e, U) = signProd B e * t U}
  one_mem' := ⟨∅, 1, one_mem _, fun e U => by simp [signProd]⟩
  mul_mem' := by
    rintro f g ⟨B, t, ht, hf⟩ ⟨B', t', ht', hg⟩
    refine ⟨symmDiff B B', t * t', mul_mem ht ht', fun e U => ?_⟩
    rw [ContinuousMap.mul_apply, hf, hg, ContinuousMap.mul_apply, ← signProd_mul]
    ring

/-- The test with the set `B` of sites and the function `t` of the arrays. -/
noncomputable def pairTest (B : Finset (Fin m)) (t : C(Fin p → Arr, ℝ)) :
    C((Fin m → Bool) × (Fin p → Arr), ℝ) :=
  ⟨fun z => signProd B z.1 * t z.2, ((continuous_signProd B).comp continuous_fst).mul
    (t.continuous.comp continuous_snd)⟩

theorem pairTest_mem (B : Finset (Fin m)) {t : C(Fin p → Arr, ℝ)} (ht : t ∈ blockTests p) :
    pairTest B t ∈ pairTests m p := ⟨B, t, ht, fun _ _ => rfl⟩

theorem spinLaw_spin_injective : Function.Injective spin := by
  intro b b' h
  cases b <;> cases b' <;> simp [spin] at h ⊢ <;> norm_num at h

/-- The tests separate points. -/
theorem pairTests_separates {z z' : (Fin m → Bool) × (Fin p → Arr)} (h : z ≠ z') :
    ∃ f ∈ pairTests m p, f z ≠ f z' := by
  by_cases h1 : z.1 = z'.1
  · obtain ⟨t, ht, hne⟩ := blockTests_separates fun h2 => h (Prod.ext h1 h2)
    exact ⟨_, pairTest_mem ∅ ht, by simpa [pairTest, signProd] using hne⟩
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 h1
    refine ⟨_, pairTest_mem {r} (one_mem _), ?_⟩
    simpa [pairTest, signProd] using fun h2 => hr (spinLaw_spin_injective h2)

/-- Finitely many tests have a common number of labels. -/
theorem exists_common_pair {r : ℕ} {f : Fin r → C((Fin m → Bool) × (Fin p → Arr), ℝ)}
    (hf : ∀ l, f l ∈ pairTests m p) :
    ∃ (b : ℕ) (B : Fin r → Finset (Fin m)) (T : Fin r → (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ),
      ∀ l z, f l z = signProd (B l) z.1 * T l fun j => block b (z.2 j) := by
  choose B t ht h using hf
  obtain ⟨b, T, hT⟩ := exists_common_block ht
  exact ⟨b, B, T, fun l z => by rw [← hT l z.2, ← h l z.1 z.2]⟩

end Tests

/-! ## The labels -/

section Labels

variable {m p r b : ℕ}

/-- The test `T` of the labels `1, …, b` among the labels `0, …, b`. -/
noncomputable def shiftTest (T : (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    (Fin p → Fin (b + 1) → Fin (b + 1) → ℝ) →ᵇ ℝ :=
  T.compContinuous ⟨fun x j a c => x j a.succ c.succ, by fun_prop⟩

/-- The replicas that carry a spin at the site `s`: the labels `0` of the blocks `l` with
`s ∈ B l`. -/
def spinLabels (b : ℕ) (B : Fin r → Finset (Fin m)) (s : Fin m) : Finset (Fin (r * (b + 1))) :=
  (Finset.univ.filter fun l => s ∈ B l).image fun l => blockLabel l 0

theorem prod_spinLabels (B : Fin r → Finset (Fin m)) (f : Fin (r * (b + 1)) → Fin m → ℝ) :
    ∏ s, ∏ a ∈ spinLabels b B s, f a s = ∏ l, ∏ s ∈ B l, f (blockLabel l 0) s := by
  have h : Function.Injective fun l : Fin r => blockLabel l (0 : Fin (b + 1)) := fun l l' h =>
    congrArg Prod.fst (finProdFinEquiv.injective h)
  simp only [spinLabels, Finset.prod_image fun l _ l' _ hl => h hl]
  exact Finset.prod_comm' fun s l => by simp

end Labels

/-! ## Independent blocks -/

section Blocks

variable {E : Type*} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]

/-- The first label is independent of the others. -/
theorem integral_first_mul_rest {b : ℕ} (φ : E → ℝ) (F : (Fin b → E) → ℝ) :
    ∫ w : Fin (b + 1) → E, φ (w 0) * F (fun a => w a.succ) ∂(Measure.pi fun _ => ρ) =
      (∫ v, φ v ∂ρ) * ∫ w, F w ∂(Measure.pi fun _ : Fin b => ρ) := by
  rw [← integral_prod_mul]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => ρ) 0).integral_comp'
    fun z : E × (Fin b → E) => φ z.1 * F z.2

/-- Products of means over one label and of means over `b` labels are means over `r` blocks of
`b + 1` labels. -/
theorem prod_integral_pair {r b : ℕ} {φ : Fin r → E → ℝ} {F : Fin r → (Fin b → E) → ℝ}
    (hφ : ∀ l, Measurable (φ l)) (hF : ∀ l, Measurable (F l)) :
    ∏ l, ((∫ v, φ l v ∂ρ) * ∫ w, F l w ∂(Measure.pi fun _ : Fin b => ρ)) =
      ∫ w, ∏ l, (φ l (w (l, 0)) * F l fun a => w (l, a.succ))
        ∂(Measure.pi fun _ : Fin r × Fin (b + 1) => ρ) := by
  have h := integral_prod_blocks (ρ := ρ) (F := fun l (w : Fin (b + 1) → E) =>
    φ l (w 0) * F l fun a => w a.succ) fun l => ((hφ l).comp (measurable_pi_apply 0)).mul
      ((hF l).comp (Measurable.of_eval fun a => measurable_pi_apply a.succ))
  rw [h]
  exact Finset.prod_congr rfl fun l _ => (integral_first_mul_rest (φ l) (F l)).symm

end Blocks

/-! ## The moments for the Gibbs measure -/

section Gibbs

variable {m p r b : ℕ}

theorem integral_localSpinLaw {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (A : Fin m → S) (f : (Fin m → Bool) → ℝ) :
    ∫ e, f e ∂(localSpinLaw H A : Measure (Fin m → Bool)) =
      ∫ σ, f (fun s => σ (A s)) ∂gibbsMeasure H :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

/-- The product of the means of the tests for fixed disorder. -/
theorem prod_pair_gibbs {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (A : Fin m → S) (D : Fin p → Finset S) (B : Fin r → Finset (Fin m))
    (T : Fin r → (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    ∏ l, ((∫ e, signProd (B l) e ∂(localSpinLaw H A : Measure (Fin m → Bool))) *
        ∫ U, T l (fun j => block b (U j)) ∂(overlapArrayLaw H D : Measure (Fin p → Arr))) =
      gibbsAvg H (Fin (r * (b + 1))) fun σ =>
        prodTest (fun l => shiftTest (T l)) (fun j => overlapMatrix (D j) σ) *
          ∏ s, ∏ a ∈ spinLabels b B s, spin (σ a (A s)) := by
  simp only [integral_localSpinLaw, integral_overlapArrayLaw H D (T _).continuous.measurable,
    ← integral_pi_gibbsMeasure]
  rw [prod_integral_pair (φ := fun l σ => signProd (B l) fun s => σ (A s))
    (F := fun l σ => T l fun j => overlapMatrix (D j) σ) (fun l => measurable_of_countable _)
    fun l => measurable_of_countable _, integral_pi_gibbsMeasure, integral_pi_gibbsMeasure,
    ident_gibbsAvg_reindex H (Fin r × Fin (b + 1)) finProdFinEquiv]
  congr 1
  funext σ
  rw [prod_spinLabels B fun a s => spin (σ a (A s)), Finset.prod_mul_distrib, mul_comm]
  rfl

/-- **The moments of the pair of random laws** are replica averages with more replicas. -/
theorem integral_prod_pair_gibbs {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (A : Fin m → Λ) (D : Fin p → Finset Λ) (B : Fin r → Finset (Fin m))
    (T : Fin r → (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    ∫ g, ∏ l, ((∫ e, signProd (B l) e
          ∂(localSpinLaw (gaussHam (kacCoeff J β) g) A : Measure (Fin m → Bool))) *
        ∫ U, T l (fun j => block b (U j))
          ∂(overlapArrayLaw (gaussHam (kacCoeff J β) g) D : Measure (Fin p → Arr)))
        ∂stdGaussian (Λ × Λ) =
      kacMoment J β (Fin (r * (b + 1))) fun σ =>
        prodTest (fun l => shiftTest (T l)) (fun j => overlapMatrix (D j) σ) *
          ∏ s, ∏ a ∈ spinLabels b B s, spin (σ a (A s)) := by
  simp only [prod_pair_gibbs]
  rfl

end Gibbs

/-! ## The moments for independent vectors -/

section Vectors

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m p r b : ℕ}

theorem shiftTest_gramFin (T : (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) (w : Fin (b + 1) → E) :
    shiftTest T (fun _ => gramFin w) = T fun _ => gramFin fun a => w a.succ := by
  refine congrArg T (funext fun _ => ?_)
  funext a c
  simp [gramFin]

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E)
  [IsProbabilityMeasure ρ]

/-- The product of the means of the tests is a mean over one i.i.d. sequence of vectors. -/
theorem prod_pair_vectors {h : Fin m → E → ℝ} (hh : ∀ s, Measurable (h s))
    (B : Fin r → Finset (Fin m)) (T : Fin r → (Fin p → Fin b → Fin b → ℝ) →ᵇ ℝ) :
    ∏ l, ((∫ v, ∏ s ∈ B l, h s v ∂ρ) *
        ∫ U, T l (fun j => block b (U j)) ∂(diagLaw p (vectorArrayLaw ρ) : Measure (Fin p → Arr))) =
      ∫ v, prodTest (fun l => shiftTest (T l)) (fun _ => block (r * (b + 1)) (gram v)) *
          ∏ s, ∏ a ∈ spinLabels b B s, h s (v a) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have h1 (l : Fin r) : Measurable fun v => ∏ s ∈ B l, h s v :=
    Finset.measurable_fun_prod _ fun s _ => hh s
  have h2 (l : Fin r) : ∫ U, T l (fun j => block b (U j))
      ∂(diagLaw p (vectorArrayLaw ρ) : Measure (Fin p → Arr)) =
      ∫ w, T l (fun _ => gramFin w) ∂(Measure.pi fun _ : Fin b => ρ) := by
    rw [integral_diagLaw ρ (F := fun U => T l fun j => block b (U j))
      ((T l).continuous.measurable.comp (by unfold block; fun_prop))]
    simp only [block_gram']
    exact integral_infinitePi_comp Fin.val_injective (measurable_test_gramFin T l)
  have h3 : Function.Injective fun q : Fin r × Fin (b + 1) => (finProdFinEquiv q : ℕ) :=
    Fin.val_injective.comp finProdFinEquiv.injective
  have h4 : Measurable fun w : Fin r × Fin (b + 1) → E =>
      ∏ l, ((∏ s ∈ B l, h s (w (l, 0))) * T l fun _ => gramFin fun a => w (l, a.succ)) :=
    Finset.measurable_fun_prod _ fun l _ => ((h1 l).comp (measurable_pi_apply (l, 0))).mul
      ((measurable_test_gramFin T l).comp (Measurable.of_eval fun a =>
        measurable_pi_apply (l, a.succ)))
  simp only [h2]
  rw [prod_integral_pair h1 (measurable_test_gramFin T), ← integral_infinitePi_comp h3 h4]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [prodTest_gram, prod_spinLabels B fun a s => h s (v a), Finset.prod_mul_distrib, mul_comm]
  simp only [shiftTest_gramFin]
  rfl

end Vectors

end KacSpinGlass.Limit
