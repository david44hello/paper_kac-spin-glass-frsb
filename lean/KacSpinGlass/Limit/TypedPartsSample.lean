-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsBracket
public import KacSpinGlass.Limit.TypedDefs

/-!
# Typed samples: finitely many labels

`typedLaw A` is the law of a sequence of pairs, whose sample of the label `(a, i)` has the law
`A a`, all independent.

* `typedLaw_map`: the samples of finitely many different labels are independent.
* `integral_typedLaw_split`: the samples of the labels of `I` and of one further label of each type.
* `integral_typedLaw_density`: a density of the laws gives a density of finitely many samples.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

section Law

variable {V ι : Type*} [MeasurableSpace V]

theorem parts_measurable_tsample (l : TLabel) : Measurable fun v : ℕ → V × V => tsample v l := by
  have h1 : Measurable fun v : ℕ → V × V => v l.2 := measurable_pi_apply l.2
  rcases l with ⟨a, i⟩
  cases a
  · change Measurable fun v : ℕ → V × V => (v i).1
    exact measurable_fst.comp h1
  · change Measurable fun v : ℕ → V × V => (v i).2
    exact measurable_snd.comp h1

/-- The law of a sequence of pairs of independent draws, one from each of the two laws. -/
noncomputable def typedLaw (A : Bool → Measure V) : Measure (ℕ → V × V) :=
  Measure.infinitePi fun _ : ℕ => (A false).prod (A true)

variable (A : Bool → Measure V) [∀ b, IsProbabilityMeasure (A b)]

instance isProbabilityMeasure_typedLaw : IsProbabilityMeasure (typedLaw A) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

open Classical in
/-- The samples of a box of labels are a box of pairs. -/
theorem tsample_preimage_pi (s : Finset TLabel) (t : TLabel → Set V) :
    (fun (v : ℕ → V × V) (l : TLabel) => tsample v l) ⁻¹' (Set.pi s t)
      = Set.pi (s.image Prod.snd : Finset ℕ) fun n =>
        (if (false, n) ∈ s then t (false, n) else Set.univ) ×ˢ
          (if (true, n) ∈ s then t (true, n) else Set.univ) := by
  ext v
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, Set.mem_prod]
  constructor
  · rintro h n -
    constructor
    · split_ifs with h1
      · simpa [tsample] using h _ h1
      · trivial
    · split_ifs with h1
      · simpa [tsample] using h _ h1
      · trivial
  · rintro h ⟨a, n⟩ hl
    have h1 := h n ⟨(a, n), hl, rfl⟩
    cases a
    · simpa [tsample, hl] using h1.1
    · simpa [tsample, hl] using h1.2

/-- All samples are independent, the sample of `l` has the law `A l.1`. -/
theorem typedLaw_map_all : (typedLaw A).map (fun v (l : TLabel) => tsample v l)
    = Measure.infinitePi fun l : TLabel => A l.1 := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : ∀ l : TLabel, MeasurableSet (if l ∈ s then t l else Set.univ) := fun l => by
    split_ifs; exacts [ht l, MeasurableSet.univ]
  rw [Measure.map_apply (Measurable.of_eval fun l => parts_measurable_tsample l)
    (MeasurableSet.pi (Finset.countable_toSet s) fun l _ => ht l), tsample_preimage_pi, typedLaw,
    Measure.infinitePi_pi _ fun n _ => (hm (false, n)).prod (hm (true, n))]
  simp only [Measure.prod_prod]
  have h1 : s ⊆ Finset.univ ×ˢ s.image Prod.snd := fun l hl =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hl⟩
  have h2 : ∀ l : TLabel, A l.1 (if l ∈ s then t l else Set.univ)
      = if l ∈ s then A l.1 (t l) else 1 := fun l => by split_ifs <;> simp
  calc _ = ∏ n ∈ s.image Prod.snd, ∏ b : Bool,
        A b (if (b, n) ∈ s then t (b, n) else Set.univ) := by
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [Fintype.prod_bool, mul_comm]
    _ = ∏ l ∈ Finset.univ ×ˢ s.image Prod.snd, if l ∈ s then A l.1 (t l) else 1 := by
        rw [Finset.prod_product_right]
        exact Finset.prod_congr rfl fun n _ => Finset.prod_congr rfl fun b _ => h2 (b, n)
    _ = _ := by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 h1]

variable [Fintype ι]

/-- The samples of finitely many different labels. -/
theorem typedLaw_map {t : ι → TLabel} (ht : Function.Injective t) :
    (typedLaw A).map (fun v l => tsample v (t l)) = Measure.pi fun l => A (t l).1 := by
  have h1 : Measurable fun (v : ℕ → V × V) (l : TLabel) => tsample v l :=
    Measurable.of_eval fun l => parts_measurable_tsample l
  have h2 : Measurable fun (u : TLabel → V) (l : ι) => u (t l) :=
    Measurable.of_eval fun l => measurable_pi_apply _
  rw [← Measure.infinitePi_eq_pi,
    ← Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => A l.1) ht,
    ← typedLaw_map_all, Measure.map_map h2 h1]
  rfl

theorem measurable_tsample_family (t : ι → TLabel) :
    Measurable fun (v : ℕ → V × V) (l : ι) => tsample v (t l) :=
  Measurable.of_eval fun l => parts_measurable_tsample (t l)

theorem integral_typedLaw {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → V) → ℝ}
    (hH : Measurable H) :
    ∫ v, H (fun l => tsample v (t l)) ∂typedLaw A
      = ∫ u, H u ∂Measure.pi fun l => A (t l).1 := by
  rw [← typedLaw_map A ht, integral_map (measurable_tsample_family t).aemeasurable
    hH.aestronglyMeasurable]

theorem integrable_typedLaw_iff {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → V) → ℝ}
    (hH : Measurable H) :
    Integrable (fun v => H fun l => tsample v (t l)) (typedLaw A)
      ↔ Integrable H (Measure.pi fun l => A (t l).1) := by
  rw [← typedLaw_map A ht, integrable_map_measure hH.aestronglyMeasurable
    (measurable_tsample_family t).aemeasurable]
  rfl

/-- One sample. -/
theorem typedLaw_map_eval (l : TLabel) : (typedLaw A).map (fun v => tsample v l) = A l.1 := by
  have h1 := typedLaw_map_all A
  have h2 : Measurable fun (v : ℕ → V × V) (l : TLabel) => tsample v l :=
    Measurable.of_eval fun l => parts_measurable_tsample l
  rw [← Measure.infinitePi_map_eval (fun l : TLabel => A l.1) l, ← h1,
    Measure.map_map (measurable_pi_apply l) h2]
  rfl

theorem ae_typedLaw {p : V → Prop} {b : Bool} (hp : ∀ᵐ w ∂A b, p w) (i : ℕ) :
    ∀ᵐ v ∂typedLaw A, p (tsample v (b, i)) := by
  refine ae_of_ae_map (f := fun v : ℕ → V × V => tsample v (b, i))
    (parts_measurable_tsample (b, i)).aemeasurable ?_
  rwa [typedLaw_map_eval]

/-- A property of all samples. -/
theorem ae_typedLaw_all {p : Bool → V → Prop} (hp : ∀ b, ∀ᵐ w ∂A b, p b w) :
    ∀ᵐ v ∂typedLaw A, ∀ l : TLabel, p l.1 (tsample v l) :=
  ae_all_iff.2 fun l => ae_typedLaw A (hp l.1) l.2

end Law

/-! ## The labels of `I` and one further label of each type -/

section Split

variable {V : Type*} [MeasurableSpace V] (A : Bool → Measure V) [∀ b, IsProbabilityMeasure (A b)]

/-- The labels of `I` and the further labels `(b, N b)`. -/
def splitLabel (I : Finset TLabel) (N : Bool → ℕ) : I ⊕ Bool → TLabel :=
  Sum.elim (fun l => l) fun b => (b, N b)

theorem splitLabel_injective {I : Finset TLabel} {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) :
    Function.Injective (splitLabel I N) := by
  refine Function.Injective.sumElim Subtype.val_injective (fun b b' h => congrArg Prod.fst h) ?_
  rintro l b h
  exact hN b (h ▸ l.2)

/-- The samples of the labels of `I` are independent of the samples of the further labels. -/
theorem integral_typedLaw_split {I : Finset TLabel} {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I)
    {H : (I → V) → (Bool → V) → ℝ} (hH : Measurable (Function.uncurry H))
    (hi : Integrable (fun v => H (fun l => tsample v l) fun b => tsample v (b, N b))
      (typedLaw A)) :
    ∫ v, H (fun l => tsample v l) (fun b => tsample v (b, N b)) ∂typedLaw A
      = ∫ v, ∫ w, H (fun l => tsample v l) w ∂(Measure.pi A) ∂typedLaw A := by
  let K : (I ⊕ Bool → V) → ℝ := fun u => H (fun l => u (.inl l)) fun b => u (.inr b)
  have hr : Measurable fun u : I ⊕ Bool → V =>
      ((fun l : I => u (.inl l)), fun b : Bool => u (.inr b)) :=
    (Measurable.of_eval fun l => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun b => measurable_pi_apply _)
  have hK : Measurable K := hH.comp hr
  have hinj := splitLabel_injective hN
  have mp := measurePreserving_sumPiEquivProdPi_symm fun l : I ⊕ Bool => A (splitLabel I N l).1
  have h1 : Integrable K (Measure.pi fun l => A (splitLabel I N l).1) :=
    (integrable_typedLaw_iff A hinj hK).1 hi
  have h2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
  have h3 : Measurable fun u : I → V => ∫ w, H u w ∂(Measure.pi A) :=
    (hH.stronglyMeasurable.integral_prod_right' (ν := Measure.pi A)).measurable
  rw [integral_typedLaw A (t := fun l : I => (l : TLabel)) Subtype.val_injective h3]
  refine (integral_typedLaw A hinj hK).trans ?_
  rw [← mp.integral_comp']
  exact integral_prod _ h2

/-- One coordinate of the further labels. -/
theorem integral_pi_bool_eval {k : V → ℝ} (hk : Measurable k) (b : Bool) :
    ∫ w : Bool → V, k (w b) ∂(Measure.pi A) = ∫ w, k w ∂A b := by
  have mp := measurePreserving_eval A b
  have h1 := integral_map (μ := Measure.pi A) mp.measurable.aemeasurable (f := k)
    hk.aestronglyMeasurable
  rw [mp.map_eq] at h1
  exact h1.symm

end Split

/-! ## Densities -/

section Density

variable {V ι : Type*} [MeasurableSpace V] [Fintype ι]

/-- The product of laws with densities. -/
theorem pi_withDensity_family (μ : ι → Measure V) [∀ l, IsProbabilityMeasure (μ l)]
    {d : ι → V → ℝ≥0∞} (hd : ∀ l, Measurable (d l))
    [∀ l, IsProbabilityMeasure ((μ l).withDensity (d l))] :
    (Measure.pi fun l => (μ l).withDensity (d l))
      = (Measure.pi μ).withDensity fun v => ∏ l, d l (v l) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have h1 : ∀ v : ι → V, (Set.univ.pi s).indicator (fun v => ∏ l, d l (v l)) v
      = ∏ l, (s l).indicator (d l) (v l) := fun v => by
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun l _ =>
        (Set.indicator_of_mem (hv l (Set.mem_univ l)) (d l)).symm
    · rw [Set.indicator_of_notMem hv]
      obtain ⟨l, hl⟩ : ∃ l, v l ∉ s l := by simpa [Set.mem_pi] using hv
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl (d l))).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr h1,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun l (v : ι → V) => (s l).indicator (d l) (v l))
      (iIndepFun_pi fun l => ((hd l).indicator (hs l)).aemeasurable)
      fun l => ((hd l).indicator (hs l)).comp (measurable_pi_apply l)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [(measurePreserving_eval μ l).lintegral_comp ((hd l).indicator (hs l)),
    lintegral_indicator (hs l), withDensity_apply _ (hs l)]

/-- **Densities of typed samples.** -/
theorem integral_typedLaw_density (A : Bool → Measure V) [∀ b, IsProbabilityMeasure (A b)]
    {d : Bool → V → ℝ} (hd : ∀ b, Measurable (d b)) (hd0 : ∀ b w, 0 ≤ d b w)
    [∀ b, IsProbabilityMeasure ((A b).withDensity fun w => ENNReal.ofReal (d b w))]
    {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → V) → ℝ} (hH : Measurable H) :
    ∫ v, H (fun l => tsample v (t l))
        ∂typedLaw (fun b => (A b).withDensity fun w => ENNReal.ofReal (d b w))
      = ∫ v, (∏ l, d (t l).1 (tsample v (t l))) * H (fun l => tsample v (t l)) ∂typedLaw A := by
  have hm : Measurable fun u : ι → V => ∏ l, d (t l).1 (u l) :=
    Finset.measurable_prod _ fun l _ => (hd _).comp (measurable_pi_apply l)
  have hD : Measurable fun u : ι → V => ∏ l, ENNReal.ofReal (d (t l).1 (u l)) :=
    Finset.measurable_prod _ fun l _ => ((hd _).comp (measurable_pi_apply l)).ennreal_ofReal
  rw [integral_typedLaw _ ht hH, integral_typedLaw A ht (H := fun u => (∏ l, d (t l).1 (u l)) * H u)
    (hm.mul hH), pi_withDensity_family (fun l => A (t l).1)
      (d := fun l w => ENNReal.ofReal (d (t l).1 w)) fun l => (hd _).ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hD
      (.of_forall fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hd0 _ _), smul_eq_mul]

theorem integrable_typedLaw_density (A : Bool → Measure V) [∀ b, IsProbabilityMeasure (A b)]
    {d : Bool → V → ℝ} (hd : ∀ b, Measurable (d b)) (hd0 : ∀ b w, 0 ≤ d b w)
    [∀ b, IsProbabilityMeasure ((A b).withDensity fun w => ENNReal.ofReal (d b w))]
    {t : ι → TLabel} (ht : Function.Injective t) {H : (ι → V) → ℝ} (hH : Measurable H) :
    Integrable (fun v => H fun l => tsample v (t l))
        (typedLaw fun b => (A b).withDensity fun w => ENNReal.ofReal (d b w))
      ↔ Integrable (fun v => (∏ l, d (t l).1 (tsample v (t l))) * H fun l => tsample v (t l))
        (typedLaw A) := by
  have hm : Measurable fun u : ι → V => ∏ l, d (t l).1 (u l) :=
    Finset.measurable_prod _ fun l _ => (hd _).comp (measurable_pi_apply l)
  have hD : Measurable fun u : ι → V => ∏ l, ENNReal.ofReal (d (t l).1 (u l)) :=
    Finset.measurable_prod _ fun l _ => ((hd _).comp (measurable_pi_apply l)).ennreal_ofReal
  rw [integrable_typedLaw_iff _ ht hH,
    integrable_typedLaw_iff A ht (H := fun u => (∏ l, d (t l).1 (u l)) * H u) (hm.mul hH),
    pi_withDensity_family (fun l => A (t l).1)
      (d := fun l w => ENNReal.ofReal (d (t l).1 w)) fun l => (hd _).ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul' hD
      (.of_forall fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hd0 _ _), smul_eq_mul]

end Density

end KacSpinGlass.Limit
