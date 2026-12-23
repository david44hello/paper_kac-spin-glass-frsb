-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedSystemExp
public import KacSpinGlass.Limit.TypedSystemFlip
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The limit system with an independent fair sign for each label

A point of the system is `(e, (q, v))`: signs `e` of all labels, the environment and the field `q`,
and the samples `v`. The arrays are `X = signArr e (tgram Prod.fst v)`,
`U = signArr e (tgram Prod.snd v)`, and the magnetizations are `M l = spin (e l) * tanh (β z)`.

* The joint law of `((X, U), M)` does not change when one label is flipped (`tsgn_flip`): this only
  changes the signs. It does not change when the labels of each type are permuted (`tsgn_exch`).
* The law of `(X, U)` is that of the arrays without signs (`tsgn_map_arrays`).
* `tsgn_integral`: an integral is the mean over the signs of `typedMean`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Independent fair signs -/

section Coins

/-- The law of independent fair signs for all labels. -/
noncomputable def tcoinLaw : Measure (TLabel → Bool) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set Bool)

instance : IsProbabilityMeasure tcoinLaw := by unfold tcoinLaw; infer_instance

theorem uniformOn_bool_map_not :
    (uniformOn (Set.univ : Set Bool)).map not = uniformOn (Set.univ : Set Bool) := by
  refine Measure.ext_of_singleton fun b => ?_
  have h : not ⁻¹' {b} = {!b} := by
    ext c
    cases b <;> cases c <;> simp
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), h,
    uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

/-- The sign of the label `l₀` reversed. -/
def tflipAt (l₀ : TLabel) (e : TLabel → Bool) : TLabel → Bool :=
  fun l => if l = l₀ then !e l else e l

theorem tcoinLaw_tflipAt (l₀ : TLabel) : MeasurePreserving (tflipAt l₀) tcoinLaw tcoinLaw := by
  let f : TLabel → Bool → Bool := fun l => if l = l₀ then not else id
  have h1 := Measure.infinitePi_map_pi (μ := fun _ : TLabel => uniformOn (Set.univ : Set Bool))
    (f := f) fun _ => measurable_of_countable _
  have h2 (l : TLabel) : (uniformOn (Set.univ : Set Bool)).map (f l) =
      uniformOn (Set.univ : Set Bool) := by
    simp only [f]
    split_ifs
    · exact uniformOn_bool_map_not
    · exact Measure.map_id
  have h3 : tflipAt l₀ = fun e l => f l (e l) := by
    funext e l
    simp only [tflipAt, f]
    split_ifs <;> rfl
  simp_rw [h2] at h1
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact Measurable.of_eval fun l => (measurable_of_countable (f l)).comp (measurable_pi_apply l)
  · rw [h3]
    exact h1

theorem tcoinLaw_perm (s : Bool → Equiv.Perm ℕ) :
    MeasurePreserving (fun (e : TLabel → Bool) l => e (tperm s l)) tcoinLaw tcoinLaw :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : TLabel => uniformOn (Set.univ : Set Bool)) (tperm_inj s)⟩

theorem spin_tflipAt (l₀ : TLabel) (e : TLabel → Bool) (l : TLabel) :
    spin (tflipAt l₀ e l) = (if l = l₀ then -1 else 1) * spin (e l) := by
  unfold tflipAt
  split_ifs
  · rw [spin_not]; ring
  · rw [one_mul]

end Coins

/-! ## The system -/

section System

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Signs, environment, field, and samples. -/
abbrev TSys (Ω₀ Γ E : Type*) : Type _ :=
  (TLabel → Bool) × ((Ω₀ × Γ) × (ℕ → (E × E) × (E × E)))

/-- Both arrays with signs. -/
noncomputable def tsgnXU (s : TSys Ω₀ Γ E) : TArr × TArr := signPair s.1 (tgrams s.2.2)

/-- The magnetizations with signs. -/
noncomputable def tsgnM (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) : ℝ :=
  spin (s.1 l) * typedMag β z s.2.1 s.2.2 l

/-- The law of the system with signs. -/
noncomputable def tsgnLaw (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)]
    (β : Bool → ℝ) (z : E → Γ → ℝ) (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (Q₀ : Measure Ω₀) (γ : Measure Γ) : Measure (TSys Ω₀ Γ E) :=
  tcoinLaw.prod (tsysLaw G β z hz Q₀ γ)

theorem measurable_typedMag {β : Bool → ℝ} {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (l : TLabel) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => typedMag β z p.1 p.2 l :=
  measurable_tanh.comp (measurable_tfield hz l)

theorem measurable_tsgnM {β : Bool → ℝ} {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measurable (tsgnM β z : TSys Ω₀ Γ E → TLabel → ℝ) :=
  Measurable.of_eval fun l => (measurable_spin.comp (by fun_prop)).mul
    ((measurable_typedMag hz l).comp measurable_snd)

theorem abs_tsgnM_lt (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) :
    |tsgnM β z s l| < 1 := by
  rw [tsgnM, abs_mul, abs_spin_eq_one, one_mul]
  exact Real.abs_tanh_lt_one _

/-- The field with sign. -/
noncomputable def tsgnY (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) : ℝ :=
  spin (s.1 l) * (β l.1 * z (tsample s.2.2 l).1 s.2.1.2)

theorem tanh_tsgnY (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) :
    Real.tanh (tsgnY β z s l) = tsgnM β z s l := by
  unfold tsgnY tsgnM typedMag
  cases s.1 l <;> simp [spin]

theorem artanh_tsgnM (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) :
    Real.artanh (tsgnM β z s l) = tsgnY β z s l := by
  rw [← tanh_tsgnY, Real.artanh_tanh]

theorem measurable_tsgnY {β : Bool → ℝ} {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (l : TLabel) :
    Measurable fun s : TSys Ω₀ Γ E => tsgnY β z s l :=
  (measurable_spin.comp (by fun_prop)).mul ((measurable_tfield hz l).comp measurable_snd)

theorem abs_tsgnY (β : Bool → ℝ) (z : E → Γ → ℝ) (s : TSys Ω₀ Γ E) (l : TLabel) :
    |tsgnY β z s l| = |β l.1 * z (tsample s.2.2 l).1 s.2.1.2| := by
  rw [tsgnY, abs_mul, abs_spin_eq_one, one_mul]

section Second

variable [SecondCountableTopology E]

theorem measurable_tsgnXU : Measurable (tsgnXU : TSys Ω₀ Γ E → TArr × TArr) :=
  measurable_signPair_joint.comp (measurable_fst.prodMk
    (measurable_tgrams.comp (measurable_snd.comp measurable_snd)))

end Second

theorem tsgnXU_symm (s : TSys Ω₀ Γ E) (l l' : TLabel) :
    (tsgnXU s).1 l l' = (tsgnXU s).1 l' l ∧ (tsgnXU s).2 l l' = (tsgnXU s).2 l' l := by
  have h (f : E × E → E) : signArr s.1 (tgram f s.2.2) l l' = signArr s.1 (tgram f s.2.2) l' l := by
    unfold signArr tgram
    rw [mul_comm (spin (s.1 l)), real_inner_comm]
    simp only [eq_comm]
  exact ⟨h _, h _⟩

theorem tsgnXU_diag (s : TSys Ω₀ Γ E) (l : TLabel) :
    (tsgnXU s).1 l l = 1 ∧ (tsgnXU s).2 l l = 1 := by
  simp [tsgnXU, signPair, signArr, tgrams, tgram, spin_mul_self]

end System

/-! ## Symmetries -/

section Symmetry

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]

instance : IsProbabilityMeasure (tsgnLaw G β z hz Q₀ γ) := by unfold tsgnLaw; infer_instance

/-- **One label may be flipped.** -/
theorem tsgn_flip (l₀ : TLabel)
    (e : TLabel → ℝ) (he : ∀ l, e l = if l = l₀ then -1 else 1) :
    (tsgnLaw G β z hz Q₀ γ).map (fun s => ((fun l l' => e l * e l' * (tsgnXU s).1 l l',
        fun l l' => e l * e l' * (tsgnXU s).2 l l'), fun l => e l * tsgnM β z s l)) =
      (tsgnLaw G β z hz Q₀ γ).map fun s => (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s) := by
  have hT := (tcoinLaw_tflipAt l₀).prod (MeasurePreserving.id (tsysLaw G β z hz Q₀ γ))
  have hF : Measurable fun s : TSys Ω₀ Γ E =>
      (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s) :=
    measurable_tsgnXU.prodMk (measurable_tsgnM hz)
  have h1 : (fun s : TSys Ω₀ Γ E => ((fun l l' => e l * e l' * (tsgnXU s).1 l l',
      fun l l' => e l * e l' * (tsgnXU s).2 l l'), fun l => e l * tsgnM β z s l)) =
      (fun s : TSys Ω₀ Γ E => (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s)) ∘
        Prod.map (tflipAt l₀) id := by
    funext s
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext l l'
      simp only [tsgnXU, signPair, signArr, Function.comp_apply, Prod.map, spin_tflipAt, he, id]
      ring
    · funext l l'
      simp only [tsgnXU, signPair, signArr, Function.comp_apply, Prod.map, spin_tflipAt, he, id]
      ring
    · funext l
      simp only [tsgnM, Function.comp_apply, Prod.map, spin_tflipAt, he, id]
      ring
  rw [h1, ← Measure.map_map hF hT.measurable]
  exact congrArg _ hT.map_eq

theorem tgram_shuffle (f : E × E → E) (σ : Bool → Equiv.Perm ℕ) (v : ℕ → (E × E) × (E × E))
    (l l' : TLabel) : tgram f (tsysShuffle σ v) l l' = tgram f v (tperm σ l) (tperm σ l') := by
  unfold tgram
  simp only [tsample_tsysShuffle, (tperm_inj σ).eq_iff]

/-- **The labels of each type may be permuted.** -/
theorem tsgn_exch (σ : Bool → Equiv.Perm ℕ) :
    (tsgnLaw G β z hz Q₀ γ).map (fun s => ((fun l l' => (tsgnXU s).1 (tperm σ l) (tperm σ l'),
        fun l l' => (tsgnXU s).2 (tperm σ l) (tperm σ l')), fun l => tsgnM β z s (tperm σ l))) =
      (tsgnLaw G β z hz Q₀ γ).map fun s => (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s) := by
  have hT := (tcoinLaw_perm σ).prod (tsysLaw_shuffle (G := G) (β := β) (Q₀ := Q₀) (γ := γ) hz σ)
  have hF : Measurable fun s : TSys Ω₀ Γ E =>
      (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s) :=
    measurable_tsgnXU.prodMk (measurable_tsgnM hz)
  have h1 : (fun s : TSys Ω₀ Γ E => ((fun l l' => (tsgnXU s).1 (tperm σ l) (tperm σ l'),
      fun l l' => (tsgnXU s).2 (tperm σ l) (tperm σ l')), fun l => tsgnM β z s (tperm σ l))) =
      (fun s : TSys Ω₀ Γ E => (((tsgnXU s).1, (tsgnXU s).2), tsgnM β z s)) ∘
        Prod.map (fun (e : TLabel → Bool) l => e (tperm σ l))
          (fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => (p.1, tsysShuffle σ p.2)) := by
    funext s
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext l l'
      simp only [tsgnXU, signPair, signArr, tgrams, Function.comp_apply, Prod.map, tgram_shuffle]
    · funext l l'
      simp only [tsgnXU, signPair, signArr, tgrams, Function.comp_apply, Prod.map, tgram_shuffle]
    · funext l
      simp only [tsgnM, typedMag, Function.comp_apply, Prod.map, tsample_tsysShuffle]
      rfl
  rw [h1, ← Measure.map_map hF hT.measurable]
  exact congrArg _ hT.map_eq

end Symmetry

end KacSpinGlass.Limit
