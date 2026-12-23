-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.InfiniteVolume
public import KacSpinGlass.Limit.AssemblyRestrict
public import KacSpinGlass.Limit.QuenchedBlocks
public import KacSpinGlass.Limit.VolumeLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Local statistics of a state are continuous, and their values for periodic Gibbs measures

* `continuous_sequenceLaw`: `Γ ↦ Γ^{⊗∞}` is weakly continuous on a compact metrizable space.
* `continuous_stateArrayLaw`, `continuous_pairMean`: the law of the overlap arrays in finite windows
  and the mean of a function of the overlap of two replicas depend continuously on the states.
* `stateArrayLaw_periodicLaw`, `pairMean_periodicLaw`, `integral_pairMean_periodicLaw`: for a
  periodic Gibbs measure on a torus that is not smaller than the windows they are the finite-volume
  quantities.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

/-! ## Continuity of infinite products -/

section Product

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The continuous functions of finitely many coordinates of a sequence. -/
def firstTests (X : Type) [TopologicalSpace X] : Submonoid C(ℕ → X, ℝ) where
  carrier := {f | ∃ (n : ℕ) (T : C(Fin n → X, ℝ)), ∀ x, f x = T fun i => x i}
  one_mem' := ⟨0, 1, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨n, T, hT⟩ ⟨m, S, hS⟩
    refine ⟨max n m, ⟨fun x => T (fun i => x (Fin.castLE (le_max_left n m) i)) *
      S fun i => x (Fin.castLE (le_max_right n m) i), by fun_prop⟩, fun x => ?_⟩
    simp [hT, hS]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem firstTests_separates (x y : ℕ → X) (h : x ≠ y) : ∃ f ∈ firstTests X, f x ≠ f y := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨⟨fun z => dist (z i) (y i), by fun_prop⟩, ⟨i + 1,
    ⟨fun z => dist (z (Fin.last i)) (y i), by fun_prop⟩, fun z => by simp⟩, ?_⟩
  simpa using hi

/-- The law of an i.i.d. sequence with the law `Γ`. -/
noncomputable def sequenceLaw (Γ : ProbabilityMeasure X) : ProbabilityMeasure (ℕ → X) :=
  ⟨Measure.infinitePi fun _ : ℕ => (Γ : Measure X), inferInstance⟩

/-- On a compact metrizable space the law of an i.i.d. sequence depends continuously on the law of
its members. -/
theorem continuous_sequenceLaw : Continuous (sequenceLaw (X := X)) := by
  refine continuous_iff_continuousAt.2 fun Γ₀ => ?_
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  refine tendsto_integral_of_separates (X := ℕ → X) (S := firstTests X) (l := 𝓝 Γ₀)
    (P' := fun Γ : ProbabilityMeasure X => (sequenceLaw Γ : Measure (ℕ → X)))
    (P := (sequenceLaw Γ₀ : Measure (ℕ → X))) (x' := fun _ => id) (x := id)
    firstTests_separates (fun Γ g _ => g.continuous.aestronglyMeasurable)
    (fun g _ => g.continuous.aestronglyMeasurable) ?_ f.toContinuousMap
  rintro g ⟨n, T, hT⟩
  have hm : Measurable fun (v : ℕ → X) (l : Fin n) => v l :=
    Measurable.of_eval fun l => measurable_pi_apply _
  have key : ∀ Γ : ProbabilityMeasure X, ∫ x, g (id x) ∂(sequenceLaw Γ : Measure (ℕ → X)) =
      ∫ x, T x ∂(ProbabilityMeasure.pi fun _ : Fin n => Γ : Measure (Fin n → X)) := by
    intro Γ
    have h := Assembly.infinitePi_map_fin (Γ : Measure X) n
    rw [ProbabilityMeasure.toMeasure_pi, ← h,
      integral_map hm.aemeasurable T.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => hT x)
  simp only [key]
  have hc : Continuous fun Γ : ProbabilityMeasure X => ProbabilityMeasure.pi fun _ : Fin n => Γ :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact ((ProbabilityMeasure.continuous_integral_continuousMap T).comp hc).tendsto Γ₀

end Product

/-! ## Continuity of the local statistics -/

section Continuity

variable {I : Type} [Countable I] {p : ℕ}

theorem continuous_stateArrayLaw (C : Fin p → Finset I) : Continuous (stateArrayLaw C) :=
  (ProbabilityMeasure.continuous_map (continuous_stateArrays C)).comp continuous_sequenceLaw

omit [Countable I] in
/-- A function of the overlap in a finite window is continuous, for any `f`. -/
theorem continuous_apply_overlap (C : Finset I) (f : ℝ → ℝ) :
    Continuous fun q : (I → Bool) × (I → Bool) => f (overlap C q.1 q.2) := by
  classical
  let F : (C → Bool) × (C → Bool) → ℝ := fun q =>
    f (((C.card : ℝ))⁻¹ * ∑ x : C, spin (q.1 x) * spin (q.2 x))
  have hF : Continuous F := continuous_of_discreteTopology
  have h : (fun q : (I → Bool) × (I → Bool) => f (overlap C q.1 q.2)) =
      F ∘ fun q => (fun x : C => q.1 x, fun x : C => q.2 x) := by
    funext q
    simp only [F, Function.comp_apply, overlap]
    rw [← Finset.sum_coe_sort C fun x => spin (q.1 x) * spin (q.2 x)]
  rw [h]
  exact hF.comp (by fun_prop)

/-- The mean of a function of the overlap of two replicas is continuous in the two states. -/
theorem continuous_pairMean (C : Finset I) (f : ℝ → ℝ) :
    Continuous fun Γ : ProbabilityMeasure (I → Bool) × ProbabilityMeasure (I → Bool) =>
      pairMean C f Γ.1 Γ.2 := by
  have h1 := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, continuous_apply_overlap C f⟩ : C((I → Bool) × (I → Bool), ℝ))
  exact h1.comp ProbabilityMeasure.continuous_prod

theorem continuous_pairMean_self (C : Finset I) (f : ℝ → ℝ) :
    Continuous fun Γ : ProbabilityMeasure (I → Bool) => pairMean C f Γ Γ := by
  have h : Continuous fun Γ : ProbabilityMeasure (I → Bool) => (Γ, Γ) := by fun_prop
  exact (continuous_pairMean C f).comp h

omit [Countable I] in
/-- The mean of a bounded function of the overlap is bounded. -/
theorem abs_pairMean_le (C : Finset I) {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |f t| ≤ M)
    (Γ Γ' : ProbabilityMeasure (I → Bool)) : |pairMean C f Γ Γ'| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := (Γ : Measure (I → Bool)).prod
    (Γ' : Measure (I → Bool))) (f := fun q => f (overlap C q.1 q.2)) (C := M)
    (Eventually.of_forall fun q => by simpa using hM _)
  simpa [pairMean] using h

end Continuity

/-! ## Windows of the lattice on the torus -/

section Windows

variable {d : ℕ}

/-- The window of `ℤ^d` covers the window of the torus with the reduced corner. -/
theorem image_latticeCube (L : ℕ) (z : Fin d → ℤ) (s : ℕ) :
    (latticeCube z s).image (reduceMod d L) = cube (reduceMod d L z) s := by
  ext w
  simp only [latticeCube, cube, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => ⟨(y i - z i).toNat, by have := hy i; omega⟩, ?_⟩
    funext i
    have h1 : (((y i - z i).toNat : ℕ) : ℤ) = y i - z i :=
      Int.toNat_of_nonneg (by linarith [(hy i).1])
    have h2 : (((y i - z i).toNat : ℕ) : ZMod L) = (y i : ZMod L) - z i := by
      rw [← Int.cast_natCast, h1]
      push_cast
      ring
    simp only [reduceMod, Pi.add_apply, h2]
    ring
  · rintro ⟨y, rfl⟩
    refine ⟨fun i => z i + (y i : ℕ), fun i => ?_, ?_⟩
    · have := (y i).2
      constructor <;> dsimp only <;> omega
    funext i
    simp [reduceMod]

/-- On a window that is not larger than the torus the reduction is injective. -/
theorem injOn_latticeCube {L : ℕ} (z : Fin d → ℤ) {s : ℕ} (hs : s ≤ L) :
    Set.InjOn (reduceMod d L) (latticeCube z s : Set (Fin d → ℤ)) := by
  intro y hy w hw h
  simp only [latticeCube, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico] at hy hw
  funext i
  have h1 : ((y i : ℤ) : ZMod L) = (w i : ZMod L) := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := hy i
  have h3 := hw i
  have h4 : |w i - y i| < L := by rw [abs_lt]; constructor <;> omega
  have h5 : w i - y i = 0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ h4
  omega

/-- The overlap of the periodic extensions is the overlap on the torus. -/
theorem overlap_latticeCube {L : ℕ} (z : Fin d → ℤ) {s : ℕ} (hs : s ≤ L)
    (σ τ : Torus d L → Bool) :
    overlap (latticeCube z s) (fun y => σ (reduceMod d L y)) (fun y => τ (reduceMod d L y)) =
      overlap (cube (reduceMod d L z) s) σ τ := by
  have h := injOn_latticeCube (L := L) z hs
  rw [overlap, overlap, ← image_latticeCube, Finset.card_image_of_injOn h, Finset.sum_image h]

/-- Windows of the lattice in a common cube give windows of the torus in a common cube. -/
theorem cube_subset_of_latticeCube {L : ℕ} {z z₀ : Fin d → ℤ} {s t : ℕ}
    (h : latticeCube z s ⊆ latticeCube z₀ t) :
    cube (reduceMod d L z) s ⊆ cube (reduceMod d L z₀) t := by
  rw [← image_latticeCube, ← image_latticeCube]
  exact Finset.image_subset_image h

theorem mem_cube_of_latticeCube {L : ℕ} {a z₀ : Fin d → ℤ} {t : ℕ} (h : a ∈ latticeCube z₀ t) :
    reduceMod d L a ∈ cube (reduceMod d L z₀) t := by
  rw [← image_latticeCube]
  exact Finset.mem_image_of_mem _ h

end Windows

/-! ## The local statistics of a periodic Gibbs measure -/

section Periodic

variable {d L : ℕ} [NeZero L] {p : ℕ}

/-- The laws of the overlap arrays of a periodic Gibbs measure in windows that are not larger than
the torus. -/
theorem stateArrayLaw_periodicLaw (H : (Torus d L → Bool) → ℝ) (z : Fin p → Fin d → ℤ)
    (s : Fin p → ℕ) (hs : ∀ j, s j ≤ L) :
    stateArrayLaw (fun j => latticeCube (z j) (s j)) (periodicLaw H) =
      overlapArrayLaw H fun j => cube (reduceMod d L (z j)) (s j) := by
  refine Subtype.ext ?_
  have hm : Measurable fun (σ : Torus d L → Bool) (y : Fin d → ℤ) => σ (reduceMod d L y) :=
    measurable_of_countable _
  have h1 := Measure.infinitePi_map_pi (fun _ : ℕ => gibbsMeasure H) fun _ => hm
  change (Measure.infinitePi fun _ : ℕ => (gibbsMeasure H).map _).map _ =
    (Measure.infinitePi fun _ : ℕ => gibbsMeasure H).map _
  rw [← h1, Measure.map_map (continuous_stateArrays _).measurable (by fun_prop)]
  congr 1
  funext σ j a b
  exact overlap_latticeCube (z j) (hs j) (σ a) (σ b)

/-- The mean of a function of the overlap of two replicas from periodic Gibbs measures. -/
theorem pairMean_periodicLaw_eq (H H' : (Torus d L → Bool) → ℝ) (z : Fin d → ℤ) {s : ℕ}
    (hs : s ≤ L) (f : ℝ → ℝ) :
    pairMean (latticeCube z s) f (periodicLaw H) (periodicLaw H') =
      ∫ q, f (overlap (cube (reduceMod d L z) s) q.1 q.2)
        ∂((gibbsMeasure H).prod (gibbsMeasure H')) := by
  have hm : Measurable fun (σ : Torus d L → Bool) (y : Fin d → ℤ) => σ (reduceMod d L y) :=
    measurable_of_countable _
  change ∫ q, _ ∂(((gibbsMeasure H).map _).prod ((gibbsMeasure H').map _)) = _
  rw [Measure.map_prod_map _ _ hm hm, integral_map (hm.prodMap hm).aemeasurable
    (continuous_apply_overlap _ f).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (overlap_latticeCube z hs q.1 q.2)

/-- One temperature: the Gibbs average over two replicas. -/
theorem pairMean_periodicLaw (H : (Torus d L → Bool) → ℝ) (z : Fin d → ℤ) {s : ℕ}
    (hs : s ≤ L) (f : ℝ → ℝ) :
    pairMean (latticeCube z s) f (periodicLaw H) (periodicLaw H) =
      gibbsAvg H (Fin 2) fun σ => f (overlap (cube (reduceMod d L z) s) (σ 0) (σ 1)) := by
  rw [pairMean_periodicLaw_eq H H z hs f, ← integral_pi_gibbsMeasure]
  have h := (measurePreserving_finTwoArrow (gibbsMeasure H)).integral_comp'
    (g := fun q => f (overlap (cube (reduceMod d L z) s) q.1 q.2))
  exact h.symm

/-- Two temperatures with common disorder. -/
theorem integral_pairMean_periodicLaw (J : Torus d L → ℝ) (β₁ β₂ : ℝ) (z : Fin d → ℤ) {s : ℕ}
    (hs : s ≤ L) (f : ℝ → ℝ) :
    ∫ g, pairMean (latticeCube z s) f (periodicLaw (gaussHam (kacCoeff J β₁) g))
        (periodicLaw (gaussHam (kacCoeff J β₂) g)) ∂stdGaussian (Torus d L × Torus d L) =
      kacCrossMoment J β₁ β₂ fun σ τ => f (overlap (cube (reduceMod d L z) s) σ τ) := by
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [pairMean_periodicLaw_eq _ _ z hs f]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, gibbsMeasure_real_singleton,
    gibbsMeasure_real_singleton, smul_eq_mul]
  ring

end Periodic

end KacSpinGlass
