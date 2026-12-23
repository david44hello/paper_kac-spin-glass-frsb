-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedPartsTilt

/-!
# The two sides of the typed integration by parts formula

The labels of the finite set `I` have the samples `u l`, the further labels of both types the
samples `w b`; `l₀ ∈ I`, `F` is a bounded function of the entries of both arrays with labels in `I`.

* `ibpFieldSide`: `F Y_{l₀} g(Y)`;
* `ibpFullSide`: `F` times the bracket, with one further sample of each type;
* `ibpMeanSide`: the same with the further samples integrated out.

All of them have exponential bounds. `integral_ibpFullSide` integrates the further samples.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## The function of the arrays -/

section Block

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Finset TLabel}

open Classical in
/-- The Gram array of finitely many samples, `0` for the other labels. -/
noncomputable def labelArr (I : Finset TLabel) (f : V → E) (u : I → V) : TArr :=
  fun l l' => if h : l ∈ I ∧ l' ∈ I then
    if l = l' then 1 else ⟪f (u ⟨l, h.1⟩), f (u ⟨l', h.2⟩)⟫ else 0

theorem labelArr_eq (f : V → E) (v : ℕ → V × V) {l l' : TLabel} (hl : l ∈ I) (hl' : l' ∈ I) :
    tgram f v l l' = labelArr I f (fun l => tsample v l) l l' := by
  rw [labelArr, dite_eq_left ⟨hl, hl'⟩, tgram]

theorem measurable_labelArr [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace V] {f : V → E} (hf : Measurable f) : Measurable (labelArr I f) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun l' => ?_
  by_cases h : l ∈ I ∧ l' ∈ I
  · by_cases h1 : l = l'
    · simp only [labelArr, h1]
      split_ifs <;> exact measurable_const
    · simp only [labelArr, dite_eq_left h, ite_eq_right h1]
      exact Measurable.inner (hf.comp (measurable_pi_apply _)) (hf.comp (measurable_pi_apply _))
  · simp only [labelArr, dite_eq_right h]
    exact measurable_const

/-- `F` as a function of the samples of the labels of `I`. -/
noncomputable def labelFun (I : Finset TLabel) (F : TArr × TArr → ℝ) (u : I → E × E) : ℝ :=
  F (labelArr I Prod.fst u, labelArr I Prod.snd u)

theorem labelFun_eq {F : TArr × TArr → ℝ} (hI : OnBlock I F) (v : ℕ → (E × E) × (E × E)) :
    F (tgram Prod.fst v, tgram Prod.snd v) = labelFun I F fun l => tsample v l :=
  hI _ _ fun _ hl _ hl' => ⟨labelArr_eq _ v hl hl', labelArr_eq _ v hl hl'⟩

theorem measurable_labelFun [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : TArr × TArr → ℝ} (hF : Measurable F) :
    Measurable (labelFun (E := E) I F) :=
  hF.comp ((measurable_labelArr measurable_fst).prodMk (measurable_labelArr measurable_snd))

end Block

/-! ## The sides -/

section Sides

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {z : E → Γ → ℝ} {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {I : Finset TLabel} {F : TArr × TArr → ℝ} {g : (I → ℝ) → ℝ} {C c B : ℝ}

/-- The fields of the labels of `I`. -/
abbrev labelField (β : Bool → ℝ) (z : E → Γ → ℝ) (g : Γ) (u : I → E × E) : I → ℝ :=
  fun l => β l.1.1 * z (u l).1 g

/-- The covariances of the field of `l₀` with the fields of the labels of `I`. -/
noncomputable abbrev labelCov (β : Bool → ℝ) (l₀ : I) (u : I → E × E) : I → ℝ :=
  fun l => β l₀.1.1 * β l.1.1 * ⟪(u l₀).1, (u l).1⟫

/-- The left side. -/
noncomputable def ibpFieldSide (β : Bool → ℝ) (z : E → Γ → ℝ) (F : TArr × TArr → ℝ)
    (g : (I → ℝ) → ℝ) (l₀ : I) (p : (Ω₀ × Γ) × (I → E × E)) : ℝ :=
  labelFun I F p.2 * (β l₀.1.1 * z (p.2 l₀).1 p.1.2 * g (labelField β z p.1.2 p.2))

/-- One further sample `w` of the type of `l`. -/
noncomputable def furtherTerm (β : Bool → ℝ) (z : E → Γ → ℝ) (g : Γ) (l₀ : I) (x : E) (l : I)
    (w : E × E) : ℝ :=
  β l₀.1.1 * β l.1.1 * ⟪x, w.1⟫ * Real.tanh (β l.1.1 * z w.1 g)

/-- The right side, with one further sample of each type. -/
noncomputable def ibpFullSide (β : Bool → ℝ) (z : E → Γ → ℝ) (F : TArr × TArr → ℝ)
    (g : (I → ℝ) → ℝ) (l₀ : I) (q : Ω₀ × Γ) (u : I → E × E) (w : Bool → E × E) : ℝ :=
  labelFun I F u * partsTerm g (labelCov β l₀ u) (labelField β z q.2 u)
    fun l => furtherTerm β z q.2 l₀ (u l₀).1 l (w l.1.1)

/-- The right side, with the further samples integrated out. -/
noncomputable def ibpMeanSide (G : Bool → Kernel Ω₀ (E × E)) (β : Bool → ℝ) (z : E → Γ → ℝ)
    (F : TArr × TArr → ℝ) (g : (I → ℝ) → ℝ) (l₀ : I) (p : (Ω₀ × Γ) × (I → E × E)) : ℝ :=
  labelFun I F p.2 * partsTerm g (labelCov β l₀ p.2) (labelField β z p.1.2 p.2)
    (partsQ (fun l : I => firstLaw (G l.1.1) p.1.1) (fun l => radial (β l.1.1))
      (scaledField (fun l : I => β l.1.1) z p.1.2)
      fun l w => β l₀.1.1 * β l.1.1 * ⟪(p.2 l₀).1, w⟫)

/-! ### Measurability -/

theorem measurable_labelField (hz : Measurable fun p : E × Γ => z p.1 p.2) (l : I) :
    Measurable fun p : (Ω₀ × Γ) × (I → E × E) => labelField β z p.1.2 p.2 l :=
  measurable_label_field hz _ l

theorem measurable_labelCov (l₀ l : I) :
    Measurable fun p : (Ω₀ × Γ) × (I → E × E) => labelCov β l₀ p.2 l :=
  (Measurable.inner (measurable_first l₀) (measurable_first l)).const_mul _

theorem measurable_ibpFieldSide (hz : Measurable fun p : E × Γ => z p.1 p.2) (hF : Measurable F)
    (hg : ContDiff ℝ 1 g) (l₀ : I) :
    Measurable (ibpFieldSide (Ω₀ := Ω₀) β z F g l₀) :=
  ((measurable_labelFun hF).comp measurable_snd).mul ((measurable_labelField hz l₀).mul
    (hg.continuous.measurable.comp (Measurable.of_eval fun l => measurable_labelField hz l)))

theorem measurable_ibpMeanSide (hz : Measurable fun p : E × Γ => z p.1 p.2) (hF : Measurable F)
    (hg : ContDiff ℝ 1 g) (l₀ : I) : Measurable (ibpMeanSide G β z F g l₀) :=
  ((measurable_labelFun hF).comp measurable_snd).mul (measurable_partsTerm hg
    (fun l => measurable_labelCov l₀ l) (fun l => measurable_labelField hz l)
    fun l => measurable_typedQ hz l.1.1 _ l₀)

theorem measurable_furtherTerm (hz : Measurable fun p : E × Γ => z p.1 p.2) (l₀ l : I) {Ξ : Type*}
    [MeasurableSpace Ξ] {gg : Ξ → Γ} {x : Ξ → E} {w : Ξ → E × E} (hgg : Measurable gg)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable fun ξ => furtherTerm β z (gg ξ) l₀ (x ξ) l (w ξ) :=
  ((Measurable.inner hx (measurable_fst.comp hw)).const_mul _).mul (measurable_tanh.comp
    ((measurable_scaled hz (β l.1.1)).comp ((measurable_fst.comp hw).prodMk hgg)))

theorem measurable_ibpFullSide (hz : Measurable fun p : E × Γ => z p.1 p.2) (hF : Measurable F)
    (hg : ContDiff ℝ 1 g) (l₀ : I) : Measurable fun p : (Ω₀ × Γ) × ((I → E × E) × (Bool → E × E)) =>
      ibpFullSide β z F g l₀ p.1 p.2.1 p.2.2 := by
  have h1 : Measurable fun p : (Ω₀ × Γ) × ((I → E × E) × (Bool → E × E)) => (p.1, p.2.1) := by
    fun_prop
  refine ((measurable_labelFun hF).comp (measurable_fst.comp measurable_snd)).mul
    (measurable_partsTerm hg (fun l => (measurable_labelCov l₀ l).comp h1)
      (fun l => (measurable_labelField hz l).comp h1) fun l => ?_)
  exact measurable_furtherTerm hz l₀ l (measurable_snd.comp measurable_fst)
    ((measurable_first l₀).comp h1)
    ((measurable_pi_apply l.1.1).comp (measurable_snd.comp measurable_snd))

/-! ### Bounds -/

/-- A bound for the covariances. -/
noncomputable def covBound (β : Bool → ℝ) (l₀ : I) : ℝ := |β l₀.1.1| * ∑ l : I, |β l.1.1|

theorem covBound_nonneg (l₀ : I) : 0 ≤ covBound β l₀ :=
  mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem abs_cov_le (l₀ l : I) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |β l₀.1.1 * β l.1.1 * ⟪x, y⟫| ≤ covBound β l₀ := by
  rw [abs_mul, abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (abs_inner_le_one hx hy)).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_le_sum_abs (fun l : I => β l.1.1) l) (abs_nonneg _)

theorem abs_furtherTerm_le (g : Γ) (l₀ l : I) {x : E} {w : E × E} (hx : ‖x‖ ≤ 1)
    (hw : ‖w.1‖ ≤ 1) : |furtherTerm β z g l₀ x l w| ≤ covBound β l₀ := by
  rw [furtherTerm, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _)).trans (abs_cov_le l₀ l hx hw)

theorem abs_ibpFieldSide_le (hB : ∀ R, |F R| ≤ B) (hg : IsPartsTest g C c) (l₀ : I)
    (p : (Ω₀ × Γ) × (I → E × E)) : |ibpFieldSide β z F g l₀ p|
      ≤ B * C * Real.exp ((1 + c) * ∑ l, |labelField β z p.1.2 p.2 l|) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC := hg.C_nonneg
  set T := ∑ l, |labelField β z p.1.2 p.2 l| with hT
  have h1 : |labelField β z p.1.2 p.2 l₀| ≤ Real.exp T :=
    ((abs_le_sum_abs (labelField β z p.1.2 p.2) l₀).trans (by linarith)).trans
      (Real.add_one_le_exp T)
  rw [ibpFieldSide, abs_mul, abs_mul]
  calc _ ≤ B * (Real.exp T * (C * Real.exp (c * T))) :=
        mul_le_mul (hB _) (mul_le_mul h1 (hg.bound _) (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity) hB0
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

/-- The constant of the bound of the right side. -/
noncomputable def sideBound (β : Bool → ℝ) (l₀ : I) (B C : ℝ) : ℝ :=
  B * (covBound β l₀ * C * (1 + 2 * Fintype.card I))

theorem abs_ibpFullSide_le (hB : ∀ R, |F R| ≤ B) (hg : IsPartsTest g C c) (l₀ : I) (q : Ω₀ × Γ)
    {u : I → E × E} {w : Bool → E × E} (hu : ∀ l, ‖(u l).1‖ ≤ 1) (hw : ∀ b, ‖(w b).1‖ ≤ 1) :
    |ibpFullSide β z F g l₀ q u w|
      ≤ sideBound β l₀ B C * Real.exp (c * ∑ l, |labelField β z q.2 u l|) := by
  rw [ibpFullSide, abs_mul, sideBound, mul_assoc B]
  exact mul_le_mul (hB _) (abs_partsTerm_le hg (covBound_nonneg l₀)
    (fun l => abs_cov_le l₀ l (hu l₀) (hu l))
    fun l => abs_furtherTerm_le q.2 l₀ l (hu l₀) (hw l.1.1)) (abs_nonneg _)
    ((abs_nonneg _).trans (hB 0))

theorem abs_ibpMeanSide_le (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) (hB : ∀ R, |F R| ≤ B)
    (hg : IsPartsTest g C c) (l₀ : I) (q : Ω₀ × Γ) {u : I → E × E} (hu : ∀ l, ‖(u l).1‖ ≤ 1) :
    |ibpMeanSide G β z F g l₀ (q, u)|
      ≤ sideBound β l₀ B C * Real.exp (c * ∑ l, |labelField β z q.2 u l|) := by
  rw [ibpMeanSide, abs_mul, sideBound, mul_assoc B]
  exact mul_le_mul (hB _) (abs_partsTerm_le hg (covBound_nonneg l₀)
    (fun l => abs_cov_le l₀ l (hu l₀) (hu l)) (abs_partsQ_le (fun l => isTiltWeight_radial _)
      (fun l => ae_firstLaw (hG l.1.1 q.1)) _ (covBound_nonneg l₀)
      fun l _ hw => abs_cov_le l₀ l (hu l₀) hw)) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))

/-! ### The further samples -/

theorem integral_partsTerm {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (s y : ι → ℝ) {q : Ξ → ι → ℝ}
    (hq : ∀ l, Integrable (fun ξ => q ξ l) P) :
    ∫ ξ, partsTerm f s y (q ξ) ∂P = partsTerm f s y fun l => ∫ ξ, q ξ l ∂P := by
  have h1 : Integrable (fun ξ => ∑ l, q ξ l) P := integrable_finsetSum _ fun l _ => hq l
  have h2 : Integrable (fun ξ => ∑ l, s l * Real.tanh (y l) - ∑ l, q ξ l) P :=
    (integrable_const _).sub h1
  have h3 : Integrable (fun ξ => f y * (∑ l, s l * Real.tanh (y l) - ∑ l, q ξ l)) P :=
    h2.const_mul _
  simp only [partsTerm]
  rw [integral_add (integrable_const _) h3, integral_const_mul, integral_sub (integrable_const _)
      h1, integral_finsetSum _ fun l _ => hq l]
  simp

/-- The mean over the further samples. -/
theorem integral_ibpFullSide (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) {q : Ω₀ × Γ} (hq : GoodEnv G β z q) (l₀ : I)
    {u : I → E × E} (hu : ‖(u l₀).1‖ ≤ 1) :
    ∫ w, ibpFullSide β z F g l₀ q u w ∂(Measure.pi fun b => typedTilt (G b) (β b) z q)
      = ibpMeanSide G β z F g l₀ (q, u) := by
  have hk : ∀ l : I, Measurable (furtherTerm β z q.2 l₀ (u l₀).1 l) := fun l =>
    measurable_furtherTerm hz l₀ l measurable_const measurable_const measurable_id
  have hi : ∀ l : I, Integrable (fun w : Bool → E × E =>
      furtherTerm β z q.2 l₀ (u l₀).1 l (w l.1.1))
      (Measure.pi fun b => typedTilt (G b) (β b) z q) := fun l => by
    have h1 : ∀ᵐ w ∂typedTilt (G l.1.1) (β l.1.1) z q, ‖w.1‖ ≤ 1 :=
      (tiltBy_absolutelyContinuous _ _).ae_le (hG l.1.1 q.1)
    refine Integrable.of_bound ((hk l).comp (measurable_pi_apply l.1.1)).aestronglyMeasurable
      (covBound β l₀) ?_
    exact (Measure.quasiMeasurePreserving_eval (fun b => typedTilt (G b) (β b) z q) l.1.1).ae
      (h1.mono fun w hw => abs_furtherTerm_le q.2 l₀ l hu hw)
  simp only [ibpFullSide, ibpMeanSide]
  rw [integral_const_mul, integral_partsTerm _ _ _ hi]
  refine congrArg (fun k => labelFun I F u * partsTerm g _ _ k) (funext fun l => ?_)
  rw [integral_pi_bool_eval (fun b => typedTilt (G b) (β b) z q) (hk l) l.1.1]
  exact integral_typedTilt hz hq l.1.1 ((measurable_inner_left (u l₀).1).const_mul _)

end Sides

end KacSpinGlass.Limit
