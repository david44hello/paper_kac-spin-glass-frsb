-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimit
public import KacSpinGlass.Limit.TypedDefs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The law of the environment, the field and the samples of both types

* `tsysKernel`: the reweighted law `typedTilt` as a random law; `tsysPair`: one sample of each type.
* `tsysLaw`: the joint law of the environment, the field and the samples; `typedMean` is the
  integral with respect to it (`typedMean_eq_integral`).
* `tsysLaw_shuffle`: the law does not change when the labels of each type are permuted.
* `tsysLaw_ball`: almost surely both coordinates of all samples are in the unit ball.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ## The reweighted law -/

section TiltBy

variable {V : Type*} [MeasurableSpace V]

theorem tiltBy_ac (G : Measure V) (w : V → ℝ) : tiltBy G w ≪ G := by
  unfold tiltBy
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

theorem tsys_isProbabilityMeasure_tiltBy (G : Measure V) [IsProbabilityMeasure G] {w : V → ℝ}
    (hw : ∀ v, 0 < w v) : IsProbabilityMeasure (tiltBy G w) := by
  unfold tiltBy
  split_ifs with h
  · have hZ : 0 < ∫ v, w v ∂G := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hw v).le) h).2 ?_
      rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun v => (hw v).ne']
      simp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Filter.Eventually.of_forall fun v => (div_pos (hw v) hZ).le), integral_div,
      div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

end TiltBy

/-! ## The random laws -/

section Kernel

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] in
theorem typedWeight_pos (b : ℝ) (z : E → Γ → ℝ) (g : Γ) (w : E × E) : 0 < typedWeight b z g w :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem measurable_typedWeight (b : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measurable fun p : (Ω₀ × Γ) × (E × E) => typedWeight b z p.1.2 p.2 := by
  have h1 : Measurable fun p : (Ω₀ × Γ) × (E × E) => z p.2.1 p.1.2 :=
    hz.comp (f := fun p : (Ω₀ × Γ) × (E × E) => (p.2.1, p.1.2)) (by fun_prop)
  exact ((isTiltWeight_radial (E := E) b).meas.comp (measurable_fst.comp measurable_snd)).mul
    (Real.measurable_cosh.comp (h1.const_mul b))

/-- `typedTilt` as a random law. -/
noncomputable def tsysKernel (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (b : ℝ) (z : E → Γ → ℝ)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) : Kernel (Ω₀ × Γ) (E × E) where
  toFun := typedTilt G b z
  measurable' := by
    classical
    let G' : Kernel (Ω₀ × Γ) (E × E) := G.comap Prod.fst measurable_fst
    let f : Ω₀ × Γ → E × E → ℝ := fun q => typedWeight b z q.2
    have hf : Measurable (Function.uncurry f) := measurable_typedWeight b hz
    have hs : MeasurableSet {q | Integrable (f q) (G' q)} := by
      have h : {q | Integrable (f q) (G' q)} = {q | ∫⁻ v, ‖f q v‖ₑ ∂G' q < ⊤} := by
        ext q
        exact ⟨fun h => h.2, fun h => ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
      rw [h]
      exact measurableSet_lt (Measurable.lintegral_kernel_prod_right hf.enorm) measurable_const
    have hZ : Measurable fun q => ∫ v, f q v ∂G' q :=
      (StronglyMeasurable.integral_kernel_prod_right (κ := G') hf.stronglyMeasurable).measurable
    let D : Ω₀ × Γ → E × E → ENNReal := fun q v => ENNReal.ofReal (f q v / ∫ w, f q w ∂G' q)
    have hD : Measurable (Function.uncurry D) :=
      (hf.div (hZ.comp measurable_fst)).ennreal_ofReal
    have key : typedTilt G b z = Kernel.piecewise hs (Kernel.withDensity G' D) G' := by
      funext q
      rw [Kernel.piecewise_apply, Kernel.withDensity_apply _ hD]
      rfl
    rw [key]
    exact Kernel.measurable _

theorem tsysKernel_apply (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (b : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) :
    tsysKernel G b z hz q = typedTilt G b z q := rfl

instance (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (b : ℝ) (z : E → Γ → ℝ)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) : IsMarkovKernel (tsysKernel G b z hz) :=
  ⟨fun q => tsys_isProbabilityMeasure_tiltBy (G q.1) (typedWeight_pos b z q.2)⟩

variable (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)] (β : Bool → ℝ)
  (z : E → Γ → ℝ) (hz : Measurable fun p : E × Γ => z p.1 p.2)

/-- One sample of each type. -/
noncomputable def tsysPair : Kernel (Ω₀ × Γ) ((E × E) × (E × E)) :=
  tsysKernel (G false) (β false) z hz ×ₖ tsysKernel (G true) (β true) z hz

instance : IsMarkovKernel (tsysPair G β z hz) := by unfold tsysPair; infer_instance

theorem tsysPair_apply (q : Ω₀ × Γ) : tsysPair G β z hz q =
    (typedTilt (G false) (β false) z q).prod (typedTilt (G true) (β true) z q) := by
  rw [tsysPair, Kernel.prod_apply]
  rfl

/-- The joint law of the environment, the field and the samples of all labels. -/
noncomputable def tsysLaw (Q₀ : Measure Ω₀) (γ : Measure Γ) :
    Measure ((Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) :=
  sampleLaw (Q₀.prod γ) (tsysPair G β z hz)

variable (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀] (γ : Measure Γ) [IsProbabilityMeasure γ]

instance : IsProbabilityMeasure (tsysLaw G β z hz Q₀ γ) := by unfold tsysLaw; infer_instance

/-- **`typedMean` is the integral with respect to `tsysLaw`.** -/
theorem typedMean_eq_integral {f : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ}
    (hf : Integrable (fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => f p.1 p.2)
      (tsysLaw G β z hz Q₀ γ)) :
    typedMean β G Q₀ γ z f = ∫ p, f p.1 p.2 ∂tsysLaw G β z hz Q₀ γ := by
  unfold tsysLaw at hf ⊢
  rw [sampleLaw_integral hf]
  unfold typedMean
  simp_rw [tsysPair_apply]

end Kernel

/-! ## Labels of both types -/

section Labels

variable {V : Type*}

/-- The sequence of pairs of a family of samples. -/
def tsysZip (u : TLabel → V) : ℕ → V × V := fun i => (u (false, i), u (true, i))

/-- The sequence of pairs after a permutation of the labels of each type. -/
def tsysShuffle (s : Bool → Equiv.Perm ℕ) (v : ℕ → V × V) : ℕ → V × V :=
  fun i => ((v (s false i)).1, (v (s true i)).2)

theorem tsample_tsysShuffle (s : Bool → Equiv.Perm ℕ) (v : ℕ → V × V) (l : TLabel) :
    tsample (tsysShuffle s v) l = tsample v (tperm s l) := by
  obtain ⟨a, i⟩ := l
  cases a <;> rfl

theorem tperm_inj (s : Bool → Equiv.Perm ℕ) : Function.Injective (tperm s) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
  exact congrArg _ ((s a).injective h2)

variable [MeasurableSpace V]

theorem tsys_measurable_tsample (l : TLabel) : Measurable fun v : ℕ → V × V => tsample v l := by
  unfold tsample
  split_ifs <;> fun_prop

theorem measurable_tsysShuffle (s : Bool → Equiv.Perm ℕ) :
    Measurable (tsysShuffle s : (ℕ → V × V) → ℕ → V × V) := by
  unfold tsysShuffle
  fun_prop

theorem measurable_tsysZip : Measurable (tsysZip : (TLabel → V) → ℕ → V × V) := by
  unfold tsysZip
  fun_prop

variable (μ : Bool → Measure V) [∀ a, IsProbabilityMeasure (μ a)]

theorem tsys_map_bool : (Measure.infinitePi μ).map (fun w : Bool → V => (w false, w true)) =
    (μ false).prod (μ true) := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hm : Measurable fun w : Bool → V => (w false, w true) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht), Measure.infinitePi_eq_pi]
  have h : (fun w : Bool → V => (w false, w true)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi fun a : Bool => if a then t else s := by
    ext w
    simp
  rw [h, Measure.pi_pi]
  simp [mul_comm]

/-- The pairs of independent samples of the two types are i.i.d. pairs. -/
theorem tsys_map_zip : (Measure.infinitePi fun l : TLabel => μ l.1).map tsysZip =
    Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true) := by
  have h1 : (Measure.infinitePi fun l : TLabel => μ l.1).map
      (fun u (p : ℕ × Bool) => u p.swap) = Measure.infinitePi fun p : ℕ × Bool => μ p.2 :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => μ l.1)
      (f := (Prod.swap : ℕ × Bool → TLabel)) Prod.swap_injective
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Bool) fun _ a => μ a
  have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => Measure.infinitePi μ)
    (f := fun _ (w : Bool → V) => (w false, w true)) fun _ => by fun_prop
  simp_rw [tsys_map_bool] at h3
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem tsys_map_shuffle (s : Bool → Equiv.Perm ℕ) :
    (Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)).map (tsysShuffle s) =
      Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true) := by
  have h : tsysShuffle s ∘ tsysZip = tsysZip ∘ fun (u : TLabel → V) l => u (tperm s l) := rfl
  conv_lhs => rw [← tsys_map_zip μ]
  rw [Measure.map_map (measurable_tsysShuffle s) measurable_tsysZip, h,
    ← Measure.map_map measurable_tsysZip (by fun_prop),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => μ l.1) (tperm_inj s)]
  exact tsys_map_zip μ

end Labels

/-! ## Symmetry and the unit ball -/

section Law

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]

/-- **Permuting the labels of each type does not change the law.** -/
theorem tsysLaw_shuffle (s : Bool → Equiv.Perm ℕ) :
    MeasurePreserving (fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => (p.1, tsysShuffle s p.2))
      (tsysLaw G β z hz Q₀ γ) (tsysLaw G β z hz Q₀ γ) := by
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => (p.1, tsysShuffle s p.2) :=
    measurable_fst.prodMk ((measurable_tsysShuffle s).comp measurable_snd)
  refine ⟨hm, ?_⟩
  ext t ht
  rw [Measure.map_apply hm ht]
  unfold tsysLaw sampleLaw
  rw [Measure.compProd_apply (hm ht), Measure.compProd_apply ht]
  refine lintegral_congr fun q => ?_
  have h := tsys_map_shuffle (fun a => tsysKernel (G a) (β a) z hz q) s
  change (Measure.infinitePi fun _ : ℕ => tsysPair G β z hz q) _ =
    (Measure.infinitePi fun _ : ℕ => tsysPair G β z hz q) _
  rw [tsysPair_apply]
  simp only [tsysKernel_apply] at h
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_tsysShuffle s) (measurable_prodMk_left ht)]
  rfl

/-- **All samples are in the unit ball**, almost surely. -/
theorem tsysLaw_ball (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) :
    ∀ᵐ p ∂tsysLaw G β z hz Q₀ γ, ∀ l, ‖(tsample p.2 l).1‖ ≤ 1 ∧ ‖(tsample p.2 l).2‖ ≤ 1 := by
  have hn : MeasurableSet {w : E × E | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1} :=
    (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have h1 := sampleLaw_ae_all (P := Q₀.prod γ) (κ := tsysPair G β z hz)
    (p := fun _ (v : (E × E) × (E × E)) => (‖v.1.1‖ ≤ 1 ∧ ‖v.1.2‖ ≤ 1) ∧
      (‖v.2.1‖ ≤ 1 ∧ ‖v.2.2‖ ≤ 1))
    (((measurable_fst.comp measurable_snd) hn).inter ((measurable_snd.comp measurable_snd) hn))
    (Filter.Eventually.of_forall fun q => by
      rw [tsysPair_apply]
      have h2 (a : Bool) : ∀ᵐ w ∂typedTilt (G a) (β a) z q, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 :=
        (tiltBy_ac _ _).ae_le (hG a q.1)
      have h3 (a : Bool) : IsProbabilityMeasure (typedTilt (G a) (β a) z q) :=
        inferInstanceAs (IsProbabilityMeasure (tsysKernel (G a) (β a) z hz q))
      exact (Measure.quasiMeasurePreserving_fst.ae (h2 false)).and
        (Measure.quasiMeasurePreserving_snd.ae (h2 true)))
  filter_upwards [h1] with p hp
  rintro ⟨a, i⟩
  cases a
  · exact (hp i).1
  · exact (hp i).2

end Law

end KacSpinGlass.Limit
