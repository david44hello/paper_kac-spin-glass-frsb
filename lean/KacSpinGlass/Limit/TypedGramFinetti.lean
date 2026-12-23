-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DeFinetti
public import KacSpinGlass.Limit.TypedDefs

/-!
# De Finetti's theorem for two types

`M` is the law of a random sequence of pairs that does not change when the first coordinates and the
second coordinates are permuted separately. Then `M` is a mixture of laws of sequences whose entries
are all independent, the first coordinates with a common random law and the second coordinates with
a common random law (`typed_deFinetti`).

Proof. By de Finetti's theorem the pairs are i.i.d. given a random law `ρ`. The law does not change
if the first coordinates are read off at the labels `tcode (false, i)` and the second ones at the
labels `tcode (true, i)`. These labels are all different, so given `ρ` the entries are independent.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set

/-- The coding of the labels of both types: `(false, i) ↦ 2 i` and `(true, i) ↦ 2 i + 1`. -/
def tcode : TLabel ≃ ℕ := Equiv.boolProdNatEquivNat

theorem tcode_injective (a : Bool) : Function.Injective fun i => tcode (a, i) := fun _ _ h =>
  (Prod.ext_iff.1 (tcode.injective h)).2

theorem tcode_strictMono (a : Bool) : StrictMono fun i => tcode (a, i) := by
  intro i j h
  cases a <;> simp [tcode, Equiv.boolProdNatEquivNat, Nat.bit] <;> omega

section Finetti

variable {E : Type*} [MeasurableSpace E]

/-- The first and the second coordinates of a sequence of pairs, relabelled separately. -/
def pairShift (t : Bool → ℕ → ℕ) (v : ℕ → E × E) (i : ℕ) : E × E :=
  ((v (t false i)).1, (v (t true i)).2)

theorem measurable_pairShift (t : Bool → ℕ → ℕ) : Measurable (pairShift (E := E) t) := by
  unfold pairShift
  fun_prop

/-- Invariance under separate permutations implies invariance under separate injections. -/
theorem map_pairShift_injective {M : Measure (ℕ → E × E)} [IsProbabilityMeasure M]
    (hM : ∀ s : Bool → Equiv.Perm ℕ, M.map (pairShift fun a => s a) = M) {t : Bool → ℕ → ℕ}
    (ht : ∀ a, Function.Injective (t a)) : M.map (pairShift t) = M := by
  refine seq_ext fun s A hA => ?_
  choose σ hσ using fun a => exists_perm_eqOn s (t a) (ht a).injOn
  have hbox : MeasurableSet {x : ℕ → E × E | ∀ i ∈ s, x i ∈ A i} := by
    have : {x : ℕ → E × E | ∀ i ∈ s, x i ∈ A i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' A i := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply i (hA i)
  conv_rhs => rw [← hM σ]
  rw [Measure.map_apply (measurable_pairShift _) hbox,
    Measure.map_apply (measurable_pairShift _) hbox]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, pairShift]
  exact forall₂_congr fun i hi => by rw [hσ false i hi, hσ true i hi]

/-- One coordinate of each of two independent pairs. -/
theorem infinitePi_bool_map (ρ : Measure (E × E)) [IsProbabilityMeasure ρ] :
    (Measure.infinitePi fun _ : Bool => ρ).map (fun u => ((u false).1, (u true).2))
      = ρ.fst.prod ρ.snd := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  let A : Bool → Set (E × E) := fun a => if a then Prod.snd ⁻¹' t else Prod.fst ⁻¹' s
  have hA : ∀ a, MeasurableSet (A a) := by
    intro a
    cases a
    · exact measurable_fst hs
    · exact measurable_snd ht
  have h1 : (fun u : Bool → E × E => ((u false).1, (u true).2)) ⁻¹' s ×ˢ t
      = Set.pi (Finset.univ : Finset Bool) A := by
    ext u
    simp [A, and_comm]
  rw [Measure.map_apply (by fun_prop) (hs.prod ht), h1, Measure.infinitePi_pi _ fun a _ => hA a,
    Fintype.prod_bool, Measure.fst_apply hs, Measure.snd_apply ht, mul_comm]
  simp [A]

/-- The entries of an i.i.d. sequence, arranged in pairs of labels. -/
theorem infinitePi_map_tcode (ρ : Measure E) [IsProbabilityMeasure ρ] :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun v (i : ℕ) (a : Bool) => v (tcode (a, i)))
      = Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Bool => ρ := by
  let e : ℕ ≃ ℕ × Bool := tcode.symm.trans (Equiv.prodComm Bool ℕ)
  have h1 := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ × Bool => E) (fun _ => ρ) e
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Bool) (X := E) fun _ _ => ρ
  rw [← h2, ← h1, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  congr 1
  funext v i a
  have h3 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ × Bool => E) e v
    (tcode (a, i))
  have h4 : e (tcode (a, i)) = (i, a) := by simp [e]
  rw [h4] at h3
  exact h3.symm

/-- The first coordinates and the second coordinates of an i.i.d. sequence of pairs, read off at
different labels, are independent. -/
theorem infinitePi_map_pairShift (ρ : Measure (E × E)) [IsProbabilityMeasure ρ] :
    (Measure.infinitePi fun _ : ℕ => ρ).map (pairShift fun a i => tcode (a, i))
      = Measure.infinitePi fun _ : ℕ => ρ.fst.prod ρ.snd := by
  have h1 : Measurable fun u : Bool → E × E => ((u false).1, (u true).2) := by fun_prop
  have h2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => Measure.infinitePi fun _ : Bool => ρ)
    (f := fun _ => fun u : Bool → E × E => ((u false).1, (u true).2)) fun _ => h1
  simp only [infinitePi_bool_map] at h2
  rw [← h2, ← infinitePi_map_tcode ρ, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

section Mix

variable [StandardBorelSpace E] [Nonempty E]

/-- A property of the entries holds for almost every random law. -/
theorem ae_mixKernel {M : Measure (ℕ → E)} [IsProbabilityMeasure M]
    (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) {B : Set E} (hB : MeasurableSet B)
    (h : ∀ᵐ x ∂M, x 0 ∈ B) : ∀ᵐ y ∂M, ∀ᵐ v ∂mixKernel M y, v ∈ B := by
  have hB0 : MeasurableSet {x : ℕ → E | x 0 ∈ B} := hB.preimage (measurable_pi_apply 0)
  have h0 : ∀ᵐ x ∂(sampleLaw M (mixKernel M)).map Prod.snd, x 0 ∈ B := by
    rwa [map_snd_sampleLaw_mixKernel hM]
  rw [ae_map_iff measurable_snd.aemeasurable hB0] at h0
  filter_upwards [Measure.ae_ae_of_ae_compProd h0] with y hy
  change ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => mixKernel M y), x 0 ∈ B at hy
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => mixKernel M y) 0]
  exact (ae_map_iff (p := fun v : E => v ∈ B) (f := fun x : ℕ → E => x 0)
    (measurable_pi_apply 0).aemeasurable hB).2 hy

/-- **De Finetti's theorem for two types.** -/
theorem typed_deFinetti {M : Measure (ℕ → E × E)} [IsProbabilityMeasure M]
    (hM : ∀ s : Bool → Equiv.Perm ℕ, M.map (pairShift fun a => s a) = M)
    {F : (ℕ → E × E) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, |F v| ≤ B) :
    ∫ v, F v ∂M = ∫ y, ∫ v, F v ∂(Measure.infinitePi fun _ : ℕ =>
      (mixKernel M y).fst.prod (mixKernel M y).snd) ∂M := by
  let t : Bool → ℕ → ℕ := fun a i => tcode (a, i)
  have ht := measurable_pairShift (E := E) t
  have h1 : M.map (pairShift t) = M := map_pairShift_injective hM tcode_injective
  have h2 : (sampleLaw M (mixKernel M)).map Prod.snd = M :=
    map_snd_sampleLaw_mixKernel fun s => hM fun _ => s
  have h3 : ∫ v, F v ∂M = ∫ p, F (pairShift t p.2) ∂sampleLaw M (mixKernel M) := by
    conv_lhs => rw [← h1, integral_map ht.aemeasurable hF.aestronglyMeasurable, ← h2]
    exact integral_map measurable_snd.aemeasurable (hF.comp ht).aestronglyMeasurable
  have h4 : Integrable (fun p : (ℕ → E × E) × (ℕ → E × E) => F (pairShift t p.2))
      (M ⊗ₘ iidKernel (mixKernel M)) :=
    integrable_of_bdd' ((hF.comp ht).comp measurable_snd) fun p => hB _
  rw [h3, sampleLaw, Measure.integral_compProd h4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← infinitePi_map_pairShift, integral_map ht.aemeasurable hF.aestronglyMeasurable]
  rfl

/-- A random law that is carried by `B` for almost every environment can be changed on a null set so
that it is carried by `B` for every environment. -/
theorem exists_kernel_carried {Ω₀ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace E]
    {Q : Measure Ω₀} (κ : Kernel Ω₀ E) [IsMarkovKernel κ] {B : Set E} (hB : MeasurableSet B)
    {e₀ : E} (he₀ : e₀ ∈ B) (h : ∀ᵐ y ∂Q, ∀ᵐ w ∂κ y, w ∈ B) :
    ∃ G : Kernel Ω₀ E, IsMarkovKernel G ∧ (∀ y, ∀ᵐ w ∂G y, w ∈ B) ∧ ∀ᵐ y ∂Q, G y = κ y := by
  classical
  have hs : MeasurableSet {y | κ y Bᶜ = 0} :=
    (Kernel.measurable_coe _ hB.compl) (measurableSet_singleton 0)
  refine ⟨Kernel.piecewise hs κ (Kernel.const _ (Measure.dirac e₀)), inferInstance,
    fun y => ?_, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with h1
    · exact h1
    · rw [Kernel.const_apply, ae_dirac_iff (p := fun w => w ∈ B) hB]
      exact he₀
  · filter_upwards [h] with y hy
    exact Kernel.piecewise_apply .. |>.trans (ite_eq_left hy)

/-- The random laws of both types, carried by `B` for every environment. -/
theorem typed_exists_kernels {M : Measure (ℕ → E × E)} [IsProbabilityMeasure M]
    (hM : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M) {B : Set E} (hB : MeasurableSet B)
    {e₀ : E} (he₀ : e₀ ∈ B) (h : ∀ᵐ x ∂M, (x 0).1 ∈ B ∧ (x 0).2 ∈ B) :
    ∃ G : Bool → Kernel (ℕ → E × E) E, (∀ a, IsMarkovKernel (G a)) ∧
      (∀ a y, ∀ᵐ w ∂G a y, w ∈ B) ∧
      ∀ᵐ y ∂M, G false y = (mixKernel M y).fst ∧ G true y = (mixKernel M y).snd := by
  have h1 := ae_mixKernel hM (hB.prod hB) h
  have h2 : ∀ᵐ y ∂M, ∀ᵐ w ∂Kernel.fst (mixKernel M) y, w ∈ B := by
    filter_upwards [h1] with y hy
    rw [Kernel.fst_apply]
    exact (ae_map_iff measurable_fst.aemeasurable hB).2 (hy.mono fun p hp => hp.1)
  have h3 : ∀ᵐ y ∂M, ∀ᵐ w ∂Kernel.snd (mixKernel M) y, w ∈ B := by
    filter_upwards [h1] with y hy
    rw [Kernel.snd_apply]
    exact (ae_map_iff measurable_snd.aemeasurable hB).2 (hy.mono fun p hp => hp.2)
  obtain ⟨G₀, a₀, b₀, c₀⟩ := exists_kernel_carried _ hB he₀ h2
  obtain ⟨G₁, a₁, b₁, c₁⟩ := exists_kernel_carried _ hB he₀ h3
  refine ⟨fun a => if a then G₁ else G₀, Bool.forall_bool.2 ⟨a₀, a₁⟩,
    Bool.forall_bool.2 ⟨b₀, b₁⟩, ?_⟩
  filter_upwards [c₀, c₁] with y h4 h5
  exact ⟨h4.trans (Kernel.fst_apply _ _), h5.trans (Kernel.snd_apply _ _)⟩

end Mix

end Finetti

end KacSpinGlass.Limit
