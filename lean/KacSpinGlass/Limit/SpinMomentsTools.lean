-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.StrongLaw

/-!
# Tools for the law of an i.i.d. sequence from a random law

* `sampleLaw_map_comp`: `sampleLaw P κ` does not change under `v ↦ v ∘ s`, `s` injective.
* `integral_sampleLaw_labels`: a function of `a` and of finitely many distinct labels.
* `glue J v y` replaces the entries of `v` with labels in `J` by those of `y`;
  `measurePreserving_glue`: fresh entries do not change the law `sampleLaw P κ`.
* `integral_resample_one`, `ae_resample_one`, `integral_resample_prod`: integrate out one label,
  and finitely many labels.
* `tendsto_freq`: conditional strong law of large numbers along an infinite set of labels.
* `IsArr P κ f`: `f` is almost surely a measurable function of the overlap array.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Fresh entries -/

section Glue

variable {E : Type*}

open Classical in
/-- Replace the entries of `v` with labels in `J` by those of `y`. -/
noncomputable def glue (J : Set ℕ) (v y : ℕ → E) : ℕ → E := fun m => if m ∈ J then y m else v m

lemma glue_mem {J : Set ℕ} {m : ℕ} (hm : m ∈ J) (v y : ℕ → E) : glue J v y m = y m := by
  simp [glue, hm]

lemma glue_notMem {J : Set ℕ} {m : ℕ} (hm : m ∉ J) (v y : ℕ → E) : glue J v y m = v m := by
  simp [glue, hm]

variable [MeasurableSpace E]

@[fun_prop]
lemma measurable_glue (J : Set ℕ) :
    Measurable fun q : (ℕ → E) × (ℕ → E) => glue J q.1 q.2 := by
  refine Measurable.of_eval fun m => ?_
  by_cases hm : m ∈ J
  · simp only [glue_mem hm]; fun_prop
  · simp only [glue_notMem hm]; fun_prop

omit [MeasurableSpace E] in
open Classical in
lemma glue_preimage_pi (J : Set ℕ) (s : Finset ℕ) (t : ℕ → Set E) :
    (fun q : (ℕ → E) × (ℕ → E) => glue J q.1 q.2) ⁻¹' (Set.pi s t)
      = (Set.pi (s.filter (· ∉ J) : Finset ℕ) t) ×ˢ (Set.pi (s.filter (· ∈ J) : Finset ℕ) t) := by
  ext q
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [glue_notMem hi.2] using h i hi.1
    · simpa [glue_mem hi.2] using h i hi.1
  · rintro ⟨h1, h2⟩ i hi
    by_cases hJ : i ∈ J
    · simpa [glue_mem hJ] using h2 i ⟨hi, hJ⟩
    · simpa [glue_notMem hJ] using h1 i ⟨hi, hJ⟩

/-- Fresh entries do not change the law of an i.i.d. sequence. -/
lemma map_glue (μ : Measure E) [IsProbabilityMeasure μ] (J : Set ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun q => glue J q.1 q.2) = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_glue J)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i), glue_preimage_pi, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht i, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ J) fun i => μ (t i)

end Glue

/-! ## The sampling law -/

section Law

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
variable (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α E) [IsMarkovKernel κ]

lemma iidKernel_apply (a : α) : iidKernel κ a = Measure.infinitePi fun _ : ℕ => κ a := rfl

lemma lintegral_sampleLaw {K : α × (ℕ → E) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p, K p ∂sampleLaw P κ = ∫⁻ a, ∫⁻ v, K (a, v) ∂iidKernel κ a ∂P :=
  Measure.lintegral_compProd hK

/-- The law `sampleLaw P κ` does not change when the labels are changed by an injective map. -/
theorem sampleLaw_map_comp {s : ℕ → ℕ} (hs : Function.Injective s) :
    (sampleLaw P κ).map (fun p => (p.1, fun m => p.2 (s m))) = sampleLaw P κ := by
  have hm : Measurable fun p : α × (ℕ → E) => (p.1, fun m => p.2 (s m)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun K hK => ?_
  rw [lintegral_map hK hm, lintegral_sampleLaw P κ hK]
  refine (lintegral_sampleLaw P κ (hK.comp hm)).trans (lintegral_congr fun a => ?_)
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ a) hs
  have hs' : Measurable fun (v : ℕ → E) (m : ℕ) => v (s m) := by fun_prop
  have hK' : Measurable fun v => K (a, v) := hK.comp measurable_prodMk_left
  rw [iidKernel_apply]
  nth_rewrite 2 [← h]
  exact (lintegral_map hK' hs').symm

/-- The fresh entries, as a kernel from the environment and the old entries. -/
noncomputable def freshKernel : Kernel (α × (ℕ → E)) (ℕ → E) :=
  (iidKernel κ).comap Prod.fst measurable_fst

instance : IsMarkovKernel (freshKernel κ) :=
  inferInstanceAs (IsMarkovKernel ((iidKernel κ).comap Prod.fst measurable_fst))

lemma freshKernel_apply (p : α × (ℕ → E)) :
    freshKernel κ p = Measure.infinitePi fun _ : ℕ => κ p.1 := rfl

/-- Replace the entries with labels in `J` by fresh ones. -/
noncomputable def refresh (J : Set ℕ) (q : (α × (ℕ → E)) × (ℕ → E)) : α × (ℕ → E) :=
  (q.1.1, glue J q.1.2 q.2)

@[fun_prop]
lemma measurable_refresh (J : Set ℕ) : Measurable (refresh (α := α) (E := E) J) := by
  unfold refresh
  exact (by fun_prop : Measurable fun q : (α × (ℕ → E)) × (ℕ → E) => q.1.1).prodMk
    ((measurable_glue J).comp (by fun_prop : Measurable
      fun q : (α × (ℕ → E)) × (ℕ → E) => (q.1.2, q.2)))

lemma measurePreserving_glue (J : Set ℕ) :
    MeasurePreserving (refresh J) (sampleLaw P κ ⊗ₘ freshKernel κ) (sampleLaw P κ) := by
  refine ⟨measurable_refresh J, Measure.ext_of_lintegral _ fun K hK => ?_⟩
  have hm := measurable_refresh (α := α) (E := E) J
  rw [lintegral_map hK hm, lintegral_sampleLaw P κ hK]
  refine (Measure.lintegral_compProd (hK.comp hm)).trans ?_
  refine (lintegral_sampleLaw P κ (hK.comp hm).lintegral_kernel_prod_right').trans
    (lintegral_congr fun a => ?_)
  have hK' : Measurable fun v => K (a, v) := hK.comp measurable_prodMk_left
  have hg := measurable_glue (E := E) J
  rw [iidKernel_apply]
  nth_rewrite 2 [← map_glue (κ a) J]
  rw [lintegral_map hK' hg]
  exact (lintegral_prod (μ := Measure.infinitePi fun _ : ℕ => κ a)
    (ν := Measure.infinitePi fun _ : ℕ => κ a) _ (hK'.comp hg).aemeasurable).symm

/-! ### One fresh label -/

variable {P κ}

/-- Almost sure statements about the vector with label `b` hold for almost every new vector. -/
lemma ae_resample_one (b : ℕ) {Q : (α × (ℕ → E)) → E → Prop}
    (hQ : MeasurableSet {q : (α × (ℕ → E)) × E | Q q.1 q.2})
    (hfree : ∀ a v y x, Q (a, glue {b} v y) x → Q (a, v) x)
    (h : ∀ᵐ p ∂sampleLaw P κ, Q p (p.2 b)) : ∀ᵐ p ∂sampleLaw P κ, ∀ᵐ x ∂κ p.1, Q p x := by
  have h1 := (measurePreserving_glue P κ {b}).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with p hp
  have h2 : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => κ p.1), Q p (y b) := by
    refine (freshKernel_apply κ p) ▸ hp.mono fun y hy => ?_
    have := hfree p.1 p.2 y _ hy
    simpa [refresh, glue_mem (Set.mem_singleton b)] using this
  have h3 := Measure.infinitePi_map_eval (fun _ : ℕ => κ p.1) b
  rw [← h3]
  have hQ' : MeasurableSet {x | Q p x} := hQ.preimage (measurable_prodMk_left (x := p))
  exact (ae_map_iff (measurable_pi_apply b).aemeasurable hQ').2 h2

lemma integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)

/-- What holds for almost every new vector holds for the vector with label `b`. -/
lemma ae_of_resample_one (b : ℕ) {Q : (α × (ℕ → E)) → E → Prop}
    (hQ : MeasurableSet {q : (α × (ℕ → E)) × E | Q q.1 q.2})
    (hfree : ∀ a v y x, Q (a, v) x → Q (a, glue {b} v y) x)
    (h : ∀ᵐ p ∂sampleLaw P κ, ∀ᵐ x ∂κ p.1, Q p x) : ∀ᵐ p ∂sampleLaw P κ, Q p (p.2 b) := by
  have hS : MeasurableSet {p : α × (ℕ → E) | Q p (p.2 b)} :=
    hQ.preimage (measurable_id.prodMk (by fun_prop))
  rw [← (measurePreserving_glue P κ {b}).map_eq, ae_map_iff (measurable_refresh _).aemeasurable hS]
  refine (Measure.ae_compProd_iff (hS.preimage (measurable_refresh _))).2 (h.mono fun p hp => ?_)
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => κ p.1) b] at hp
  rw [freshKernel_apply]
  filter_upwards [ae_of_ae_map (measurable_pi_apply b).aemeasurable hp] with y hy
  have := hfree p.1 p.2 y _ hy
  simpa [refresh, glue_mem (Set.mem_singleton b)] using this

/-- The integral of a function of the environment. -/
lemma integral_sampleLaw_fst {F : α → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ a, |F a| ≤ B) :
    ∫ p, F p.1 ∂sampleLaw P κ = ∫ a, F a ∂P := by
  refine (Measure.integral_compProd
    (integrable_of_bdd (hF.comp measurable_fst) fun q => hB _)).trans
    (integral_congr_ae (ae_of_all _ fun a => ?_))
  simp

/-- The integral of a function of the environment and of finitely many distinct labels. -/
theorem integral_sampleLaw_labels {J : Type*} [Fintype J] {t : J → ℕ}
    (ht : Function.Injective t) {F : α × (J → E) → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ q, |F q| ≤ B) :
    ∫ p, F (p.1, fun j => p.2 (t j)) ∂sampleLaw P κ
      = ∫ a, ∫ x, F (a, x) ∂(Measure.pi fun _ : J => κ a) ∂P := by
  have hm : Measurable fun p : α × (ℕ → E) => F (p.1, fun j => p.2 (t j)) :=
    hF.comp (by fun_prop)
  refine (Measure.integral_compProd (integrable_of_bdd hm fun q => hB _)).trans
    (integral_congr_ae (ae_of_all _ fun a => ?_))
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ a) ht
  have hF' : Measurable fun x => F (a, x) := hF.comp measurable_prodMk_left
  have ht' : Measurable fun (v : ℕ → E) (j : J) => v (t j) := by fun_prop
  simp only [iidKernel_apply]
  rw [← Measure.infinitePi_eq_pi, ← h, integral_map ht'.aemeasurable hF'.aestronglyMeasurable]

/-- Integrate out the vector with label `b`. -/
lemma integral_resample_one (b : ℕ) {L : (α × (ℕ → E)) → E → ℝ}
    (hL : Measurable fun q : (α × (ℕ → E)) × E => L q.1 q.2) {B : ℝ} (hB : ∀ p x, |L p x| ≤ B)
    (hfree : ∀ a v y x, L (a, glue {b} v y) x = L (a, v) x) :
    ∫ p, L p (p.2 b) ∂sampleLaw P κ = ∫ p, ∫ x, L p x ∂κ p.1 ∂sampleLaw P κ := by
  have hm : Measurable fun p : α × (ℕ → E) => L p (p.2 b) :=
    hL.comp (measurable_id.prodMk (by fun_prop))
  have h1 := (measurePreserving_glue P κ {b}).map_eq
  nth_rewrite 1 [← h1]
  rw [integral_map (measurable_refresh _).aemeasurable hm.aestronglyMeasurable]
  refine (Measure.integral_compProd (integrable_of_bdd (hm.comp (measurable_refresh _))
      fun q => hB _ _)).trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  have h3 := Measure.infinitePi_map_eval (fun _ : ℕ => κ p.1) b
  have h4 : Measurable fun x => L p x := hL.comp measurable_prodMk_left
  simp only [freshKernel_apply, Function.comp_apply, refresh, hfree,
    glue_mem (Set.mem_singleton b)]
  nth_rewrite 2 [← h3]
  rw [integral_map (measurable_pi_apply b).aemeasurable h4.aestronglyMeasurable]

/-- Integrate out the vectors with labels `t j`, `j ∈ s`. -/
lemma integral_resample_prod {J : Type*} [DecidableEq J] {t : J → ℕ} (ht : Function.Injective t)
    {H : J → (α × (ℕ → E)) → E → ℝ} {C : ℝ}
    (hH : ∀ j, Measurable fun q : (α × (ℕ → E)) × E => H j q.1 q.2)
    (hC : ∀ j p x, |H j p x| ≤ C)
    (hHfree : ∀ j j' a v y x, H j (a, glue {t j'} v y) x = H j (a, v) x) (s : Finset J) :
    ∀ {G : α × (ℕ → E) → ℝ} {B : ℝ}, Measurable G → (∀ p, |G p| ≤ B) →
      (∀ j a v y, G (a, glue {t j} v y) = G (a, v)) →
      ∫ p, G p * ∏ j ∈ s, H j p (p.2 (t j)) ∂sampleLaw P κ
        = ∫ p, G p * ∏ j ∈ s, ∫ x, H j p x ∂κ p.1 ∂sampleLaw P κ := by
  induction s using Finset.induction_on with
  | empty => intro G B _ _ _; simp
  | insert j s hj ih =>
    intro G B hG hB hGfree
    have hI : Measurable fun p : α × (ℕ → E) => ∫ x, H j p x ∂κ p.1 :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
        (hH j).stronglyMeasurable).measurable
    have hIC : ∀ p : α × (ℕ → E), |∫ x, H j p x ∂κ p.1| ≤ C := fun p => by
      simpa using norm_integral_le_of_norm_le_const (μ := κ p.1)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC j p x))
    have h1 : ∀ j', Measurable fun p : α × (ℕ → E) => H j' p (p.2 (t j')) := fun j' =>
      (hH j').comp (measurable_id.prodMk (by fun_prop))
    have hprod : ∀ p : α × (ℕ → E), |∏ j ∈ s, H j p (p.2 (t j))| ≤ C ^ s.card := fun p => by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hC j _ _
    have h2 := integral_resample_one (P := P) (κ := κ) (t j)
      (L := fun p x => (G p * ∏ j ∈ s, H j p (p.2 (t j))) * H j p x) (B := B * C ^ s.card * C)
      (((hG.mul (Finset.measurable_prod _ fun j' _ => h1 j')).comp measurable_fst).mul (hH j))
      (fun p x => by
        have hB0 := (abs_nonneg _).trans (hB p)
        have hC0 := (abs_nonneg _).trans (hprod p)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hB p) (hprod p) (abs_nonneg _) hB0) (hC j p x)
          (abs_nonneg _) (mul_nonneg hB0 hC0))
      (fun a v y x => by
        have : ∀ j' ∈ s, H j' (a, glue {t j} v y) (glue {t j} v y (t j'))
            = H j' (a, v) (v (t j')) := fun j' hj' => by
          rw [hHfree, glue_notMem]
          intro h
          exact hj ((ht h : j' = j) ▸ hj')
        simp only [hGfree, hHfree j]
        rw [Finset.prod_congr rfl this])
    have h3 := ih (G := fun p => G p * ∫ x, H j p x ∂κ p.1) (B := B * C) (hG.mul hI)
      (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hB p) (hIC p) (abs_nonneg _) ((abs_nonneg _).trans (hB p)))
      (fun j' a v y => by simp only [hGfree, hHfree])
    simp only [Finset.prod_insert hj]
    calc _ = ∫ p, (G p * ∏ j ∈ s, H j p (p.2 (t j))) * H j p (p.2 (t j)) ∂sampleLaw P κ :=
          integral_congr_ae (ae_of_all _ fun p => by ring)
      _ = _ := h2
      _ = ∫ p, (G p * ∫ x, H j p x ∂κ p.1) * ∏ j ∈ s, H j p (p.2 (t j)) ∂sampleLaw P κ :=
          integral_congr_ae (ae_of_all _ fun p => by
            simp only [integral_const_mul]; ring)
      _ = _ := h3
      _ = _ := integral_congr_ae (ae_of_all _ fun p => by ring)

/-- What holds for `κ a`-almost every vector holds for the vector with label `m`. -/
lemma ae_label (m : ℕ) {Q : α → E → Prop} (hQ : MeasurableSet {q : α × E | Q q.1 q.2})
    (h : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, Q a x) : ∀ᵐ p ∂sampleLaw P κ, Q p.1 (p.2 m) := by
  have hQ' : MeasurableSet {p : α × (ℕ → E) | Q p.1 (p.2 m)} :=
    hQ.preimage (measurable_fst.prodMk (by fun_prop))
  refine (Measure.ae_compProd_iff hQ').2 (h.mono fun a ha => ?_)
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => κ a) m] at ha
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable ha

/-! ### Frequencies -/

/-- Conditional strong law of large numbers along the labels `g m`. -/
lemma tendsto_freq {g : ℕ → ℕ} (hg : Function.Injective g) {G : (α × (ℕ → E)) → E → ℝ}
    (hG : Measurable fun q : (α × (ℕ → E)) × E => G q.1 q.2) {B : ℝ} (hB : ∀ p x, |G p x| ≤ B)
    (hfree : ∀ a v y x, G (a, glue (Set.range g) v y) x = G (a, v) x) :
    ∀ᵐ p ∂sampleLaw P κ, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, G p (p.2 (g m))) / n)
      atTop (𝓝 (∫ x, G p x ∂κ p.1)) := by
  have hI : Measurable fun p : α × (ℕ → E) => ∫ x, G p x ∂κ p.1 :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
      hG.stronglyMeasurable).measurable
  have hm : ∀ m, Measurable fun p : α × (ℕ → E) => G p (p.2 (g m)) := fun m =>
    hG.comp (measurable_id.prodMk (by fun_prop))
  have hS : MeasurableSet {p : α × (ℕ → E) | Tendsto (fun n : ℕ =>
      (∑ m ∈ Finset.range n, G p (p.2 (g m))) / n) atTop (𝓝 (∫ x, G p x ∂κ p.1))} :=
    measurableSet_tendsto_fun
      (fun n => (Finset.measurable_sum _ fun m _ => hm m).div_const _) hI
  rw [← (measurePreserving_glue P κ (Set.range g)).map_eq,
    ae_map_iff (measurable_refresh _).aemeasurable hS]
  refine (Measure.ae_compProd_iff (hS.preimage (measurable_refresh _))).2 (ae_of_all _ fun p => ?_)
  have hGp : Measurable fun x => G p x := hG.comp measurable_prodMk_left
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => κ p.1) (X := fun _ x => G p x)
    fun _ => hGp
  have hid : ∀ m, ∫ y, G p (y (g m)) ∂(Measure.infinitePi fun _ : ℕ => κ p.1)
      = ∫ x, G p x ∂κ p.1 := fun m => by
    have h3 := Measure.infinitePi_map_eval (fun _ : ℕ => κ p.1) (g m)
    nth_rewrite 2 [← h3]
    rw [integral_map (measurable_pi_apply (g m)).aemeasurable hGp.aestronglyMeasurable]
  have key := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => κ p.1)
    (fun m y => G p (y (g m))) (integrable_of_bdd (hGp.comp (by fun_prop)) fun y => hB _ _)
    (fun m m' hmm => hind.indepFun (hg.ne hmm)) (fun m => by
      refine ⟨(hGp.comp (by fun_prop)).aemeasurable, (hGp.comp (by fun_prop)).aemeasurable, ?_⟩
      have h3 := fun m => Measure.infinitePi_map_eval (fun _ : ℕ => κ p.1) (g m)
      have h4 := fun m => Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => κ p.1) hGp
        (measurable_pi_apply (g m))
      simp only [h3] at h4
      exact (h4 m).symm.trans (h4 0))
  rw [freshKernel_apply]
  filter_upwards [key] with y hy
  simpa [refresh, hfree, glue_mem (Set.mem_range_self _), hid] using hy

end Law

/-! ## Functions of the overlap array -/

section IsArr

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- `f` is almost surely a measurable function of the overlap array. -/
def IsArr (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] {β : Type*} [MeasurableSpace β]
    (f : α × (ℕ → E) → β) : Prop :=
  ∃ g : Arr → β, Measurable g ∧ ∀ᵐ p ∂sampleLaw P κ, f p = g (gram p.2)

variable {P : Measure α} {κ : Kernel α E} [IsMarkovKernel κ]
  {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

lemma isArr_gram {g : Arr → β} (hg : Measurable g) : IsArr P κ fun p => g (gram p.2) :=
  ⟨g, hg, ae_of_all _ fun _ => rfl⟩

lemma isArr_const (b : β) : IsArr P κ fun _ => b := ⟨fun _ => b, measurable_const, by simp⟩

lemma IsArr.comp {u : β → γ} (hu : Measurable u) {f : α × (ℕ → E) → β} (hf : IsArr P κ f) :
    IsArr P κ fun p => u (f p) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨fun R => u (g R), hu.comp hg, h.mono fun p hp => congrArg u hp⟩

lemma IsArr.congr {f f' : α × (ℕ → E) → β} (hf : IsArr P κ f)
    (h : ∀ᵐ p ∂sampleLaw P κ, f' p = f p) : IsArr P κ f' := by
  obtain ⟨g, hg, h'⟩ := hf
  exact ⟨g, hg, by filter_upwards [h, h'] with p h1 h2 using h1.trans h2⟩

lemma IsArr.pi {ι : Type*} [Countable ι] {f : ι → α × (ℕ → E) → β} (hf : ∀ i, IsArr P κ (f i)) :
    IsArr P κ fun p i => f i p := by
  choose g hg h using hf
  exact ⟨fun R i => g i R, Measurable.of_eval hg,
    (ae_all_iff.2 h).mono fun p hp => funext hp⟩

lemma IsArr.prodMk {f : α × (ℕ → E) → β} {f' : α × (ℕ → E) → γ} (hf : IsArr P κ f)
    (hf' : IsArr P κ f') : IsArr P κ fun p => (f p, f' p) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨g', hg', h'⟩ := hf'
  exact ⟨fun R => (g R, g' R), hg.prodMk hg', by filter_upwards [h, h'] with p h1 h2; rw [h1, h2]⟩

lemma IsArr.mul {f f' : α × (ℕ → E) → ℝ} (hf : IsArr P κ f) (hf' : IsArr P κ f') :
    IsArr P κ fun p => f p * f' p :=
  (hf.prodMk hf').comp (u := fun q : ℝ × ℝ => q.1 * q.2) (by fun_prop)

lemma IsArr.finset_sum {ι : Type*} (s : Finset ι) {f : ι → α × (ℕ → E) → ℝ}
    (hf : ∀ i, IsArr P κ (f i)) : IsArr P κ fun p => ∑ i ∈ s, f i p := by
  choose g hg h using hf
  exact ⟨fun R => ∑ i ∈ s, g i R, Finset.measurable_sum _ fun i _ => hg i,
    ((Finset.eventually_all s).2 fun i _ => h i).mono fun p hp => Finset.sum_congr rfl hp⟩

lemma IsArr.finset_prod {ι : Type*} (s : Finset ι) {f : ι → α × (ℕ → E) → ℝ}
    (hf : ∀ i, IsArr P κ (f i)) : IsArr P κ fun p => ∏ i ∈ s, f i p := by
  choose g hg h using hf
  exact ⟨fun R => ∏ i ∈ s, g i R, Finset.measurable_prod _ fun i _ => hg i,
    ((Finset.eventually_all s).2 fun i _ => h i).mono fun p hp => Finset.prod_congr rfl hp⟩

/-- An almost sure limit of functions of the array is a function of the array. -/
lemma IsArr.of_tendsto {f : ℕ → α × (ℕ → E) → ℝ} {l : α × (ℕ → E) → ℝ}
    (hf : ∀ n, IsArr P κ (f n))
    (h : ∀ᵐ p ∂sampleLaw P κ, Tendsto (fun n => f n p) atTop (𝓝 (l p))) : IsArr P κ l := by
  choose g hg h' using hf
  refine ⟨fun R => limsup (fun n => g n R) atTop, Measurable.limsup hg, ?_⟩
  filter_upwards [h, ae_all_iff.2 h'] with p h1 h2
  simp only [h2] at h1
  exact h1.limsup_eq.symm

lemma isArr_inner {i j : ℕ} (hij : i ≠ j) : IsArr P κ fun p => (⟪p.2 i, p.2 j⟫ : ℝ) :=
  (isArr_gram (g := fun R : Arr => R i j) (by fun_prop)).congr
    (ae_of_all _ fun p => by simp [gram, hij])

end IsArr

end KacSpinGlass.Limit
