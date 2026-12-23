-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# De Finetti's theorem for sequences in a standard Borel space

If the law `M` of a random sequence does not change when the labels are permuted, then it is a
mixture of laws of i.i.d. sequences: there is a random law `G` with
`(sampleLaw M G).map Prod.snd = M`.

Proof. The labels `2 i` are references `Y`, the labels `2 l + 1` are main labels `X_l`, and `G` is
the conditional law of `X_0` given `Y`. Adding the main labels before `l` to the references changes
neither the law of the references nor the joint law with `X_l`, so it does not change the second
moment of the conditional probability of `{X_l ∈ A}`, hence not the conditional probability itself.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

/-! ## Relabelling by injections -/

/-- A map that is injective on a finite set of labels agrees there with a permutation. -/
theorem exists_perm_eqOn (s : Finset ℕ) (t : ℕ → ℕ) (ht : Set.InjOn t s) :
    ∃ σ : Equiv.Perm ℕ, ∀ i ∈ s, σ i = t i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih (ht.mono (by simp))
    refine ⟨Equiv.swap (σ a) (t a) * σ, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp
    · have hia : i ≠ a := fun h => ha (h ▸ hi)
      have h1 : σ i ≠ σ a := fun h => hia (σ.injective h)
      have h2 : t i ≠ t a := fun h => hia (ht (by simp [hi]) (by simp) h)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1
          (by rw [hσ i hi]; exact h2), hσ i hi]

section DeFinetti

variable {E : Type*} [MeasurableSpace E]

/-- Two finite measures on sequences agree if they agree on boxes. -/
theorem seq_ext {M M' : Measure (ℕ → E)} [IsFiniteMeasure M] (h : ∀ (s : Finset ℕ) (A : ℕ → Set E),
    (∀ i, MeasurableSet (A i)) → M {x | ∀ i ∈ s, x i ∈ A i} = M' {x | ∀ i ∈ s, x i ∈ A i}) :
    M = M' := by
  refine ext_of_generate_finite _ (generateFrom_squareCylinders (α := fun _ : ℕ => E)).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) ?_ ?_
  · rintro _ ⟨s, A, hA, rfl⟩
    exact h s A fun i => hA i (mem_univ i)
  · simpa using h ∅ (fun _ => univ) fun _ => MeasurableSet.univ

/-- Invariance under permutations implies invariance under injections. -/
theorem map_injective_eq {M : Measure (ℕ → E)} [IsProbabilityMeasure M]
    (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) {t : ℕ → ℕ}
    (ht : Function.Injective t) : M.map (fun x i => x (t i)) = M := by
  have hmt : ∀ t : ℕ → ℕ, Measurable fun (x : ℕ → E) i => x (t i) := fun t => by fun_prop
  refine seq_ext fun s A hA => ?_
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn s t ht.injOn
  have hbox : MeasurableSet {x : ℕ → E | ∀ i ∈ s, x i ∈ A i} := by
    have : {x : ℕ → E | ∀ i ∈ s, x i ∈ A i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' A i := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply i (hA i)
  conv_rhs => rw [← hM σ]
  rw [Measure.map_apply (hmt t) hbox, Measure.map_apply (hmt σ) hbox]
  congr 1
  ext x
  simp only [mem_preimage, mem_setOf_eq]
  exact forall₂_congr fun i hi => by rw [hσ i hi]

/-- The references: the even labels, after the main labels before `l`. -/
def refLab (l i : ℕ) : ℕ := if i < l then 2 * i + 1 else 2 * (i - l)

/-- `refLab l` on the even labels, and the main labels from `l` on on the odd labels. -/
def allLab (l i : ℕ) : ℕ := if i % 2 = 0 then refLab l (i / 2) else 2 * (l + i / 2) + 1

theorem refLab_injective (l : ℕ) : Function.Injective (refLab l) := by
  intro i j h
  unfold refLab at h
  split_ifs at h <;> omega

theorem allLab_injective (l : ℕ) : Function.Injective (allLab l) := by
  intro i j h
  unfold allLab refLab at h
  split_ifs at h <;> omega

variable {M : Measure (ℕ → E)} [IsProbabilityMeasure M]

/-- The joint law of the references of level `l` and the main label `l` does not depend on `l`. -/
theorem map_ref_main (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) (l : ℕ) :
    M.map (fun x => ((fun i => x (refLab l i)), x (2 * l + 1)))
      = M.map fun x => ((fun i => x (2 * i)), x 1) := by
  have h1 : Measurable fun x : ℕ → E => ((fun i => x (2 * i)), x 1) := by fun_prop
  have h2 : Measurable fun (x : ℕ → E) i => x (allLab l i) := by fun_prop
  conv_rhs => rw [← map_injective_eq hM (allLab_injective l)]
  rw [Measure.map_map h1 h2]
  congr 1
  funext x
  refine Prod.ext (funext fun i => ?_) ?_
  · have : allLab l (2 * i) = refLab l i := by
      unfold allLab
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    simp only [Function.comp, this]
  · have : allLab l 1 = 2 * l + 1 := by
      unfold allLab
      rw [ite_eq_right (by omega)]
      omega
    simp only [Function.comp, this]

variable [StandardBorelSpace E] [Nonempty E]

/-- The conditional law of a main label given the references. -/
noncomputable def mixKernel (M : Measure (ℕ → E)) [IsProbabilityMeasure M] : Kernel (ℕ → E) E :=
  condDistrib (fun x : ℕ → E => x 1) (fun x i => x (2 * i)) M

instance : IsMarkovKernel (mixKernel M) := by
  unfold mixKernel
  infer_instance

theorem map_ref_main_eq (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) (l : ℕ) :
    M.map (fun x => ((fun i => x (refLab l i)), x (2 * l + 1))) = M ⊗ₘ mixKernel M := by
  rw [map_ref_main hM l]
  have hY : Measurable fun (x : ℕ → E) (i : ℕ) => x (2 * i) := by fun_prop
  have h := compProd_map_condDistrib (μ := M) (X := fun (x : ℕ → E) i => x (2 * i))
    (Y := fun x : ℕ → E => x 1) hY.aemeasurable (measurable_pi_apply 1).aemeasurable
  rw [map_injective_eq hM (t := fun i => 2 * i) fun i j h => by simpa using h] at h
  exact h.symm

theorem measurable_mixReal (A : Set E) (hA : MeasurableSet A) :
    Measurable fun y => (mixKernel M y).real A :=
  (Kernel.measurable_coe _ hA).ennreal_toReal

theorem abs_mix_le (A : Set E) (y : ℕ → E) : |(mixKernel M y).real A| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem abs_prod_le_one' {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 :=
  Finset.prod_induction f (fun a => |a| ≤ 1) (fun _ _ => abs_mul_le_one') (by simp) fun i _ => h i

theorem integrable_of_bdd' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

/-- Conditioning on the references of level `l`. -/
theorem integral_ref_main (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) (l : ℕ)
    {g : (ℕ → E) → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) {A : Set E}
    (hA : MeasurableSet A) :
    ∫ x, g (fun i => x (refLab l i)) * A.indicator 1 (x (2 * l + 1)) ∂M
      = ∫ x, g (fun i => x (refLab l i)) * (mixKernel M fun i => x (refLab l i)).real A ∂M := by
  have hm : Measurable fun x : ℕ → E => ((fun i => x (refLab l i)), x (2 * l + 1)) := by fun_prop
  have hr : Measurable fun (x : ℕ → E) i => x (refLab l i) := by fun_prop
  have hind : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  have hF : Measurable fun p : (ℕ → E) × E => g p.1 * A.indicator 1 p.2 :=
    (hg.comp measurable_fst).mul (hind.comp measurable_snd)
  have hFb : ∀ p : (ℕ → E) × E, |g p.1 * A.indicator 1 p.2| ≤ B := fun p => by
    have h0 : 0 ≤ B := (abs_nonneg _).trans (hB p.1)
    by_cases hp : p.2 ∈ A
    · simpa [hp] using hB p.1
    · simpa [hp] using h0
  have h1 := integral_map (μ := M) hm.aemeasurable (f := fun p : (ℕ → E) × E =>
    g p.1 * A.indicator 1 p.2) hF.aestronglyMeasurable
  rw [← h1, map_ref_main_eq hM l, Measure.integral_compProd (integrable_of_bdd' hF hFb)]
  have h2 : ∀ y, ∫ e, g y * A.indicator 1 e ∂mixKernel M y = g y * (mixKernel M y).real A := by
    intro y
    rw [integral_const_mul, integral_indicator_one hA]
  simp only [h2]
  have h3 := integral_map (μ := M) hr.aemeasurable (f := fun y => g y * (mixKernel M y).real A)
    (hg.mul (measurable_mixReal A hA)).aestronglyMeasurable
  rw [map_injective_eq hM (refLab_injective l)] at h3
  exact h3

/-- More references do not change the conditional probability. -/
theorem mix_ref_ae (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) (l : ℕ) {A : Set E}
    (hA : MeasurableSet A) :
    (fun x : ℕ → E => (mixKernel M fun i => x (refLab l i)).real A)
      =ᵐ[M] fun x => (mixKernel M fun i => x (2 * i)).real A := by
  set F : (ℕ → E) → ℝ := fun y => (mixKernel M y).real A with hF
  have hFm : Measurable F := measurable_mixReal A hA
  have hFb : ∀ y, |F y| ≤ 1 := abs_mix_le A
  let e : (ℕ → E) → ℕ → E := fun z i => z (i + l)
  have he : Measurable e := by fun_prop
  have hZ : Measurable fun (x : ℕ → E) i => x (refLab l i) := by fun_prop
  have hY : Measurable fun (x : ℕ → E) (i : ℕ) => x (2 * i) := by fun_prop
  have heZ : ∀ x : ℕ → E, e (fun i => x (refLab l i)) = fun i => x (2 * i) := fun x => by
    funext i
    have : refLab l (i + l) = 2 * i := by
      unfold refLab
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    simp only [e, this]
  have hrl : ∀ i, refLab 0 i = 2 * i := fun i => by simp [refLab]
  -- the three second moments
  have h1 := integral_ref_main hM l (hFm.comp he) (fun y => hFb _) hA
  have h2 : ∫ x, F (fun i => x (2 * i)) * A.indicator 1 (x (2 * l + 1)) ∂M
      = ∫ x, F (fun i => x (2 * i)) * F (fun i => x (2 * i)) ∂M := by
    have h3 := integral_ref_main hM 0 hFm hFb hA
    simp only [hrl] at h3
    rw [← h3]
    have hσ : Function.Injective fun i => (Equiv.swap 1 (2 * l + 1)) i := Equiv.injective _
    have hG : Measurable fun x : ℕ → E => F (fun i => x (2 * i)) * A.indicator 1 (x (2 * 0 + 1)) :=
      (hFm.comp hY).mul ((measurable_one.indicator hA).comp (measurable_pi_apply _))
    have hsw : Measurable fun (x : ℕ → E) i => x ((Equiv.swap 1 (2 * l + 1)) i) := by fun_prop
    have h4 := integral_map (μ := M) (φ := fun x i => x ((Equiv.swap 1 (2 * l + 1)) i))
      hsw.aemeasurable (f := fun x : ℕ → E => F (fun i => x (2 * i)) * A.indicator 1
          (x (2 * 0 + 1)))
      hG.aestronglyMeasurable
    rw [hM] at h4
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h5 : ∀ i, (Equiv.swap 1 (2 * l + 1)) (2 * i) = 2 * i := fun i =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h6 : (Equiv.swap 1 (2 * l + 1)) (2 * 0 + 1) = 2 * l + 1 := by simp
    simp only [h5, h6]
  have h3 : ∫ x : ℕ → E, F (fun i => x (refLab l i)) * F (fun i => x (refLab l i)) ∂M
      = ∫ x : ℕ → E, F (fun i => x (2 * i)) * F (fun i => x (2 * i)) ∂M := by
    have hFF : Measurable fun y => F y * F y := hFm.mul hFm
    have h4 := integral_map (μ := M) hZ.aemeasurable (f := fun y => F y * F y)
      hFF.aestronglyMeasurable
    have h5 := integral_map (μ := M) hY.aemeasurable (f := fun y => F y * F y)
      hFF.aestronglyMeasurable
    rw [map_injective_eq hM (refLab_injective l)] at h4
    rw [map_injective_eq hM (t := fun i => 2 * i) fun i j h => by simpa using h] at h5
    exact h4.symm.trans h5
  simp only [Function.comp, heZ] at h1
  rw [h2] at h1
  -- the square of the difference has mean zero
  have hiZ := hFm.comp hZ
  have hiY := hFm.comp hY
  have i1 : Integrable (fun x : ℕ → E => F (fun i => x (refLab l i)) * F (fun i => x (refLab l i)))
    M := integrable_of_bdd' (hiZ.mul hiZ) fun x => abs_mul_le_one' (hFb _) (hFb _)
  have i2 : Integrable (fun x : ℕ → E => F (fun i => x (2 * i)) * F (fun i => x (refLab l i))) M :=
    integrable_of_bdd' (hiY.mul hiZ) fun x => abs_mul_le_one' (hFb _) (hFb _)
  have i3 : Integrable (fun x : ℕ → E => F (fun i => x (2 * i)) * F (fun i => x (2 * i))) M :=
    integrable_of_bdd' (hiY.mul hiY) fun x => abs_mul_le_one' (hFb _) (hFb _)
  have hsq : ∫ x : ℕ → E, (F (fun i => x (refLab l i)) - F (fun i => x (2 * i))) ^ 2 ∂M = 0 := by
    have : ∀ x : ℕ → E, (F (fun i => x (refLab l i)) - F (fun i => x (2 * i))) ^ 2
        = F (fun i => x (refLab l i)) * F (fun i => x (refLab l i))
          - 2 * (F (fun i => x (2 * i)) * F (fun i => x (refLab l i)))
          + F (fun i => x (2 * i)) * F (fun i => x (2 * i)) := fun x => by ring
    simp only [this]
    have h5 := integral_add (i1.sub (i2.const_mul 2)) i3
    have h6 := integral_sub i1 (i2.const_mul 2)
    simp only [Pi.sub_apply] at h5
    rw [h5, h6, integral_const_mul, h3, ← h1]
    ring
  have hint : Integrable (fun x : ℕ → E =>
      (F (fun i => x (refLab l i)) - F (fun i => x (2 * i))) ^ 2) M := by
    refine integrable_of_bdd' ((hiZ.sub hiY).pow_const 2) (B := 4) fun x => ?_
    have h5 := abs_le.1 (hFb fun i => x (refLab l i))
    have h6 := abs_le.1 (hFb fun i => x (2 * i))
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hsq] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- Given the references, the main labels are independent with the law `mixKernel M`. -/
theorem integral_prod_main (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M)
    {A : ℕ → Set E} (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    ∀ {g : (ℕ → E) → ℝ}, Measurable g → (∀ y, |g y| ≤ 1) →
    ∫ x, g (fun i => x (2 * i)) * ∏ m ∈ Finset.range n, (A m).indicator 1 (x (2 * m + 1)) ∂M
      = ∫ x, g (fun i => x (2 * i))
          * ∏ m ∈ Finset.range n, (mixKernel M fun i => x (2 * i)).real (A m) ∂M := by
  induction n with
  | zero => intro g _ _; simp
  | succ n ih =>
    intro g hg hb
    -- the first factors are a function of the references of level `n`
    let G : (ℕ → E) → ℝ := fun z =>
      g (fun i => z (i + n)) * ∏ m ∈ Finset.range n, (A m).indicator 1 (z m)
    have hind : ∀ m, Measurable ((A m).indicator (1 : E → ℝ)) := fun m =>
      measurable_one.indicator (hA m)
    have hind1 : ∀ (m : ℕ) (e : E), |(A m).indicator (1 : E → ℝ) e| ≤ 1 := fun m e => by
      by_cases he : e ∈ A m <;> simp [he]
    have hG : Measurable G := (hg.comp (by fun_prop)).mul
      (Finset.measurable_fun_prod _ fun m _ => (hind m).comp (measurable_pi_apply m))
    have hGb : ∀ z, |G z| ≤ 1 := fun z =>
      abs_mul_le_one' (hb _) (abs_prod_le_one' fun m => hind1 m _)
    have hGZ : ∀ x : ℕ → E, G (fun i => x (refLab n i))
        = g (fun i => x (2 * i)) * ∏ m ∈ Finset.range n, (A m).indicator 1 (x (2 * m + 1)) := by
      intro x
      have h1 : ∀ i, refLab n (i + n) = 2 * i := fun i => by
        unfold refLab
        rw [ite_eq_right (by omega)]
        congr 1
        omega
      simp only [G, h1]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have h2 : refLab n m = 2 * m + 1 := by
        unfold refLab
        rw [ite_eq_left (Finset.mem_range.1 hm)]
      rw [h2]
    have h1 := integral_ref_main hM n hG hGb (hA n)
    simp only [hGZ] at h1
    simp only [Finset.prod_range_succ, ← mul_assoc]
    rw [h1]
    have h2 : ∫ x, g (fun i => x (2 * i)) * (∏ m ∈ Finset.range n, (A m).indicator 1
        (x (2 * m + 1)))
          * (mixKernel M fun i => x (refLab n i)).real (A n) ∂M
        = ∫ x, (g (fun i => x (2 * i)) * (mixKernel M fun i => x (2 * i)).real (A n))
          * ∏ m ∈ Finset.range n, (A m).indicator 1 (x (2 * m + 1)) ∂M := by
      refine integral_congr_ae ?_
      filter_upwards [mix_ref_ae hM n (hA n)] with x hx
      rw [hx]
      ring
    rw [h2, ih (g := fun y => g y * (mixKernel M y).real (A n))
        (hg.mul (measurable_mixReal _ (hA n)))
      fun y => abs_mul_le_one' (hb y) (abs_mix_le _ y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    ring

/-- **De Finetti's theorem.** -/
theorem map_snd_sampleLaw_mixKernel (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) :
    (sampleLaw M (mixKernel M)).map Prod.snd = M := by
  refine seq_ext fun s A hA => ?_
  classical
  let A' : ℕ → Set E := fun i => if i ∈ s then A i else univ
  have hA' : ∀ i, MeasurableSet (A' i) := fun i => by
    simp only [A']; split_ifs; exacts [hA i, MeasurableSet.univ]
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n := s.exists_nat_subset_range
  have hbox : MeasurableSet {x : ℕ → E | ∀ i ∈ s, x i ∈ A i} := by
    have : {x : ℕ → E | ∀ i ∈ s, x i ∈ A i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' A i := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply i (hA i)
  have hev : Measurable fun (x : ℕ → E) (i : ℕ) => x (2 * i) := by fun_prop
  have hod : Measurable fun (x : ℕ → E) (i : ℕ) => x (2 * i + 1) := by fun_prop
  have key := integral_prod_main hM hA' n (g := fun _ => 1) measurable_const (by simp)
  simp only [one_mul] at key
  -- the left side
  have hR : ∫ x, ∏ m ∈ Finset.range n, (mixKernel M fun i => x (2 * i)).real (A' m) ∂M
      = (((sampleLaw M (mixKernel M)).map Prod.snd) {x | ∀ i ∈ s, x i ∈ A i}).toReal := by
    have h1 : Measurable fun y : ℕ → E => ∏ m ∈ Finset.range n, (mixKernel M y).real (A' m) :=
      Finset.measurable_fun_prod _ fun m _ => measurable_mixReal _ (hA' m)
    have h2 := integral_map (μ := M) (φ := fun x (i : ℕ) => x (2 * i)) hev.aemeasurable
      (f := fun y : ℕ → E => ∏ m ∈ Finset.range n, (mixKernel M y).real (A' m))
      h1.aestronglyMeasurable
    rw [map_injective_eq hM (t := fun i => 2 * i) fun i j h => by simpa using h] at h2
    rw [← h2, Measure.map_apply measurable_snd hbox, sampleLaw,
      Measure.compProd_apply (measurable_snd hbox), ← integral_toReal]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have h3 : Prod.mk y ⁻¹' (Prod.snd ⁻¹' {x : ℕ → E | ∀ i ∈ s, x i ∈ A i})
          = (s : Set ℕ).pi A := rfl
      beta_reduce
      rw [h3]
      change _ = ((Measure.infinitePi fun _ : ℕ => mixKernel M y) ((s : Set ℕ).pi A)).toReal
      rw [Measure.infinitePi_pi _ fun i _ => hA i, ENNReal.toReal_prod,
        ← Finset.prod_subset hn fun i _ hi => by simp [A', hi]]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [A', hi, measureReal_def]
    · exact (Kernel.measurable_kernel_prodMk_left (κ := iidKernel (mixKernel M))
        (measurable_snd hbox)).aemeasurable
    · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _
  have hL : ∫ x, ∏ m ∈ Finset.range n, (A' m).indicator (1 : E → ℝ) (x (2 * m + 1)) ∂M
      = (M {x | ∀ i ∈ s, x i ∈ A i}).toReal := by
    have hodd : Function.Injective fun i => 2 * i + 1 := fun i j h => by simpa using h
    have h1 : ∀ x : ℕ → E, ∏ m ∈ Finset.range n, (A' m).indicator (1 : E → ℝ) (x (2 * m + 1))
        = {x : ℕ → E | ∀ i ∈ s, x i ∈ A i}.indicator 1 fun i => x (2 * i + 1) := by
      intro x
      rw [← Finset.prod_subset hn fun i _ hi => by simp [A', hi]]
      by_cases hx : ∀ i ∈ s, x (2 * i + 1) ∈ A i
      · rw [indicator_of_mem (by exact hx), Pi.one_apply]
        exact Finset.prod_eq_one fun i hi => by simp [A', hi, hx i hi]
      · rw [indicator_of_notMem (by exact hx)]
        push Not at hx
        obtain ⟨i, hi, hxi⟩ := hx
        exact Finset.prod_eq_zero hi (by simp [A', hi, hxi])
    simp only [h1]
    have h2 := integral_map (μ := M) (φ := fun x (i : ℕ) => x (2 * i + 1)) hod.aemeasurable
      (f := {x : ℕ → E | ∀ i ∈ s, x i ∈ A i}.indicator (1 : (ℕ → E) → ℝ))
      (measurable_one.indicator hbox).aestronglyMeasurable
    rw [map_injective_eq hM hodd] at h2
    rw [← h2, integral_indicator_one hbox, measureReal_def]
  rw [hL, hR] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end DeFinetti

end KacSpinGlass.Limit
