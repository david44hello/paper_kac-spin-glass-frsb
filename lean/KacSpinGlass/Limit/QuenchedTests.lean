-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.QuenchedBlocks
public import KacSpinGlass.Proofs.IdentificationInputs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Test functions of finitely many labels, and their moments

`blockTests p` is the set of bounded continuous functions of the arrays of `p` windows that depend
on finitely many labels only. It contains `1`, is closed under products and separates points.

The product of the means of `T 1, …, T r`, functions of `m` labels, is the mean of one function
`prodTest T` of `r m` labels: for the law of the overlap arrays of the Kac model
(`integral_prod_overlapArrayLaw`), and for the law of the overlap array of i.i.d. vectors
(`integral_prodTest_gram`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction RealInnerProductSpace

/-! ## The test functions -/

section Tests

variable {p : ℕ}

/-- `f` is a bounded continuous function of the first `m` labels. -/
def IsBlockTest (p m : ℕ) (f : C(Fin p → Arr, ℝ)) : Prop :=
  ∃ T : (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ, ∀ y, f y = T fun j => block m (y j)

theorem IsBlockTest.mono {m m' : ℕ} (h : m ≤ m') {f : C(Fin p → Arr, ℝ)}
    (hf : IsBlockTest p m f) : IsBlockTest p m' f := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨T.compContinuous ⟨fun x j a b => x j (Fin.castLE h a) (Fin.castLE h b), by fun_prop⟩, hT⟩

/-- The bounded continuous functions of finitely many labels. -/
def blockTests (p : ℕ) : Submonoid C(Fin p → Arr, ℝ) where
  carrier := {f | ∃ m, IsBlockTest p m f}
  one_mem' := ⟨0, 1, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨m, hf⟩ ⟨m', hg⟩
    obtain ⟨T, hT⟩ := hf.mono (le_max_left m m')
    obtain ⟨T', hT'⟩ := hg.mono (le_max_right m m')
    exact ⟨_, T * T', fun y => by
      rw [ContinuousMap.mul_apply, hT, hT', BoundedContinuousFunction.mul_apply]⟩

/-- Finitely many tests are functions of a common block of labels. -/
theorem exists_common_block {r : ℕ} {f : Fin r → C(Fin p → Arr, ℝ)}
    (hf : ∀ l, f l ∈ blockTests p) : ∃ (m : ℕ) (T : Fin r → (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ),
      ∀ l y, f l y = T l fun j => block m (y j) := by
  choose m hm using hf
  choose T hT using fun l => (hm l).mono (Finset.le_sup (Finset.mem_univ l) (f := m))
  exact ⟨_, T, hT⟩

/-- The tests separate points. -/
theorem blockTests_separates {x y : Fin p → Arr} (h : x ≠ y) : ∃ f ∈ blockTests p, f x ≠ f y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hj
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  have hac : Continuous Real.arctan := Real.continuous_arctan
  let T : (Fin p → Fin (max a b + 1) → Fin (max a b + 1) → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => Real.arctan (z j ⟨a, by omega⟩ ⟨b, by omega⟩)) (by fun_prop) (Real.pi / 2)
      fun z => abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  refine ⟨⟨fun z => Real.arctan (z j a b), by fun_prop⟩, ⟨_, T, fun z => rfl⟩, ?_⟩
  exact fun h => hb (Real.arctan_injective h)

/-- The arrays with entries in `[-1, 1]`. -/
def boundedArrays (p : ℕ) : Set (Fin p → Arr) := {y | ∀ j a b, |y j a b| ≤ 1}

theorem isCompact_boundedArrays : IsCompact (boundedArrays p) := by
  have h : boundedArrays p = Set.pi univ fun _ : Fin p => Set.pi univ fun _ : ℕ =>
      Set.pi univ fun _ : ℕ => Icc (-1 : ℝ) 1 := by
    ext y
    simp only [boundedArrays, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc

end Tests

/-! ## The product test -/

section Product

variable {p r m : ℕ}

/-- The label number `a` of the block number `l`. -/
def blockLabel (l : Fin r) (a : Fin m) : Fin (r * m) := finProdFinEquiv (l, a)

/-- The product of tests of the blocks number `0, …, r - 1` of `m` labels. -/
noncomputable def prodTest (T : Fin r → (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ)
    (x : Fin p → Fin (r * m) → Fin (r * m) → ℝ) : ℝ :=
  ∏ l, T l fun j a b => x j (blockLabel l a) (blockLabel l b)

variable (T : Fin r → (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ)

theorem continuous_prodTest : Continuous (prodTest T) :=
  continuous_finsetProd _ fun l _ => (T l).continuous.comp (by fun_prop)

theorem abs_prodTest_le (x : Fin p → Fin (r * m) → Fin (r * m) → ℝ) :
    |prodTest T x| ≤ ∏ l, ‖T l‖ := by
  rw [prodTest, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => (T l).norm_coe_le_norm _

/-- **The moments of the law of the overlap arrays** are replica averages with more replicas. -/
theorem integral_prod_overlapArrayLaw {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (D : Fin p → Finset Λ) :
    ∫ g, ∏ l, ∫ y, T l (fun j => block m (y j))
        ∂(overlapArrayLaw (gaussHam (kacCoeff J β) g) D : Measure (Fin p → Arr))
        ∂stdGaussian (Λ × Λ) =
      kacMoment J β (Fin (r * m)) fun σ => prodTest T fun j => overlapMatrix (D j) σ := by
  have h1 := quenched_kacQuenchedMoment_eq J β r (Fin m)
    fun l σ => T l fun j => overlapMatrix (D j) σ
  rw [ident_kacMoment_reindex J β (Fin r × Fin m) finProdFinEquiv] at h1
  refine Eq.trans ?_ h1
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact Finset.prod_congr rfl fun l _ =>
    integral_overlapArrayLaw _ D (T l).continuous.measurable

end Product

/-! ## Independent vectors -/

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The overlap matrix of finitely many vectors, with diagonal `1`. -/
noncomputable def gramFin {m : ℕ} (w : Fin m → E) : Fin m → Fin m → ℝ :=
  fun a b => if a = b then 1 else ⟪w a, w b⟫

theorem block_gram' (m : ℕ) (v : ℕ → E) : block m (gram v) = gramFin fun a : Fin m => v a := by
  funext a b
  simp only [block, gram, gramFin, Fin.val_inj]

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_gram_vectors : Measurable (gram : (ℕ → E) → Arr) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases hij : i = j
  · simp [gram, hij]
  · simp only [gram, hij, ite_false]
    fun_prop

theorem measurable_gramFin {m : ℕ} : Measurable (gramFin : (Fin m → E) → Fin m → Fin m → ℝ) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases hij : i = j
  · simp [gramFin, hij]
  · simp only [gramFin, hij, ite_false]
    fun_prop

variable {p r m : ℕ} (T : Fin r → (Fin p → Fin m → Fin m → ℝ) →ᵇ ℝ) (ρ : Measure E)
  [IsProbabilityMeasure ρ]

theorem measurable_test_gramFin (l : Fin r) :
    Measurable fun w : Fin m → E => T l fun _ => gramFin w :=
  (T l).continuous.measurable.comp (Measurable.of_eval fun _ => measurable_gramFin)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The block number `l` of the overlap array is the overlap matrix of the vectors of this
block. -/
theorem prodTest_gram (v : ℕ → E) : prodTest T (fun _ => block (r * m) (gram v)) =
    ∏ l, T l fun _ => gramFin fun a => v (blockLabel l a) := by
  refine Finset.prod_congr rfl fun l _ => congrArg (T l) (funext fun _ => ?_)
  funext a b
  have h : blockLabel l a = blockLabel l b ↔ a = b := by simp [blockLabel]
  simp only [block, gram, gramFin, Fin.val_inj, h]

/-- **The moments of the law of the overlap array of i.i.d. vectors.** -/
theorem integral_prodTest_gram :
    ∫ v, prodTest T (fun _ => block (r * m) (gram v)) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∏ l, ∫ v, T l (fun _ => block m (gram v)) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  simp_rw [prodTest_gram, block_gram']
  have h1 : Measurable fun w : Fin r × Fin m → E => ∏ l, T l fun _ => gramFin fun a => w (l, a) :=
    Finset.measurable_fun_prod _ fun l _ => (measurable_test_gramFin T l).comp
      (Measurable.of_eval fun a => measurable_pi_apply (l, a))
  have h2 : Function.Injective fun q : Fin r × Fin m => (finProdFinEquiv q : ℕ) :=
    Fin.val_injective.comp finProdFinEquiv.injective
  refine (integral_infinitePi_comp h2 h1).trans ?_
  rw [integral_prod_blocks (measurable_test_gramFin T)]
  exact Finset.prod_congr rfl fun l _ =>
    (integral_infinitePi_comp Fin.val_injective (measurable_test_gramFin T l)).symm

end Vectors

end KacSpinGlass.Limit
