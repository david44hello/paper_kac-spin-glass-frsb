-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsNorm

/-!
# Cells of near replicas

The labels `≥ n` are split into three infinite families: reference labels `n + 3 r`, labels
`n + 3 r + 1` for frequencies, and labels `n + 3 r + 2` for the replicas of a group.

* `cell n ε p x`: the least `r` such that `x` is `ε`-close to the reference vector `r`.
* `cellInt`, `mass`, `avg`: integral over the cell of `x`, mass of this cell, conditional mean.
* `norm_sub_lt_of_cell`: two vectors in one cell are close to each other.
* `ae_mass_pos`: almost every vector is in a cell of positive mass.
* `integral_abs_avg_le`: the conditional mean is a contraction in `L¹`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Cells -/

/-- The least index with a value below `ε` (`0` if there is none). -/
noncomputable def cellOf (ε : ℝ) (d : ℕ → ℝ) : ℕ := sInf {r | d r < ε}

lemma cellOf_eq_iff (ε : ℝ) (d : ℕ → ℝ) (m : ℕ) :
    cellOf ε d = m ↔ (d m < ε ∧ ∀ r < m, ¬ d r < ε) ∨ (m = 0 ∧ ∀ r, ¬ d r < ε) := by
  unfold cellOf
  constructor
  · rintro rfl
    rcases Set.eq_empty_or_nonempty {r | d r < ε} with h | h
    · exact Or.inr ⟨by rw [h, Nat.sInf_empty], fun r hr => (h ▸ hr : r ∈ (∅ : Set ℕ))⟩
    · exact Or.inl ⟨Nat.sInf_mem h, fun r hr => Nat.notMem_of_lt_sInf hr⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
    · exact le_antisymm (Nat.sInf_le h1)
        (le_of_not_gt fun hlt => h2 _ hlt (Nat.sInf_mem (s := {r | d r < ε}) ⟨m, h1⟩))
    · have : {r | d r < ε} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
      rw [this, Nat.sInf_empty]

lemma measurable_cellOf (ε : ℝ) : Measurable (cellOf ε) := by
  refine measurable_to_countable' fun m => ?_
  have h : cellOf ε ⁻¹' {m} = ({d : ℕ → ℝ | d m < ε} ∩ ⋂ r, ⋂ (_ : r < m), {d | d r < ε}ᶜ) ∪
      ({_d | m = 0} ∩ ⋂ r, {d | d r < ε}ᶜ) := by
    ext d
    simp [cellOf_eq_iff]
  have hs : ∀ r, MeasurableSet {d : ℕ → ℝ | d r < ε} := fun r =>
    measurableSet_lt (measurable_pi_apply r) measurable_const
  rw [h]
  exact ((hs m).inter
    (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => (hs r).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun r => (hs r).compl))

section Cell

variable {α E : Type*} [NormedAddCommGroup E]

/-- The least `r` such that `x` is `ε`-close to the vector with the reference label `n + 3 r`. -/
noncomputable def cell (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) : ℕ :=
  cellOf ε fun r => ‖x - p.2 (n + 3 * r)‖

/-- The indicator that `y` is in the cell of `x`. -/
noncomputable def same (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x y : E) : ℝ :=
  if cell n ε p y = cell n ε p x then 1 else 0

lemma same_nonneg (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x y : E) : 0 ≤ same n ε p x y := by
  unfold same; split_ifs <;> simp

lemma same_le_one (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x y : E) : same n ε p x y ≤ 1 := by
  unfold same; split_ifs <;> simp

/-- The cells do not use the labels outside the reference family. -/
lemma cell_glue {n : ℕ} {J : Set ℕ} (hJ : ∀ r, n + 3 * r ∉ J) (ε : ℝ) (a : α) (v y : ℕ → E)
    (x : E) : cell n ε (a, glue J v y) x = cell n ε (a, v) x := by
  unfold cell
  congr 1
  funext r
  simp only
  rw [glue_notMem (hJ r)]

/-- Two vectors in one cell are close to each other. -/
lemma norm_sub_lt_of_cell {n : ℕ} {ε : ℝ} {p : α × (ℕ → E)} {x y : E}
    (hx : ∃ r : ℕ, ‖x - p.2 (n + 3 * r)‖ < ε) (hy : ∃ r : ℕ, ‖y - p.2 (n + 3 * r)‖ < ε)
    (h : cell n ε p y = cell n ε p x) : ‖y - x‖ < 2 * ε := by
  have hx' : ‖x - p.2 (n + 3 * cell n ε p x)‖ < ε := Nat.sInf_mem hx
  have hy' : ‖y - p.2 (n + 3 * cell n ε p y)‖ < ε := Nat.sInf_mem hy
  rw [h] at hy'
  have := norm_sub_le_norm_sub_add_norm_sub y (p.2 (n + 3 * cell n ε p x)) x
  rw [norm_sub_rev (p.2 _) x] at this
  linarith

variable [MeasurableSpace α] [MeasurableSpace E]

/-- The integral of `f` over the cell of `x`. -/
noncomputable def cellInt (κ : Kernel α E) (n : ℕ) (ε : ℝ) (f : α → E → ℝ) (p : α × (ℕ → E))
    (x : E) : ℝ := ∫ y, same n ε p x y * f p.1 y ∂κ p.1

/-- The mass of the cell of `x`. -/
noncomputable def mass (κ : Kernel α E) (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) : ℝ :=
  cellInt κ n ε (fun _ _ => 1) p x

/-- The conditional mean of `f` over the cell of `x`. -/
noncomputable def avg (κ : Kernel α E) (n : ℕ) (ε : ℝ) (f : α → E → ℝ) (p : α × (ℕ → E))
    (x : E) : ℝ := cellInt κ n ε f p x / mass κ n ε p x

lemma cellInt_glue {n : ℕ} {J : Set ℕ} (hJ : ∀ r, n + 3 * r ∉ J) (κ : Kernel α E) (ε : ℝ)
    (f : α → E → ℝ) (a : α) (v y : ℕ → E) (x : E) :
    cellInt κ n ε f (a, glue J v y) x = cellInt κ n ε f (a, v) x := by
  simp only [cellInt, same, cell_glue hJ]

variable [SecondCountableTopology E] [BorelSpace E]

lemma measurable_cell (n : ℕ) (ε : ℝ) :
    Measurable fun q : (α × (ℕ → E)) × E => cell n ε q.1 q.2 :=
  (measurable_cellOf ε).comp (Measurable.of_eval fun r => by fun_prop)

lemma measurable_same (n : ℕ) (ε : ℝ) :
    Measurable fun q : ((α × (ℕ → E)) × E) × E => same n ε q.1.1 q.1.2 q.2 := by
  have h1 : Measurable fun q : ((α × (ℕ → E)) × E) × E => cell n ε q.1.1 q.2 :=
    (measurable_cell n ε).comp (by fun_prop : Measurable
      fun q : ((α × (ℕ → E)) × E) × E => (q.1.1, q.2))
  have h2 : Measurable fun q : ((α × (ℕ → E)) × E) × E => cell n ε q.1.1 q.1.2 :=
    (measurable_cell n ε).comp measurable_fst
  exact Measurable.ite (measurableSet_eq_fun h1 h2) measurable_const measurable_const

lemma measurable_same_right (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    Measurable (same n ε p x) :=
  (measurable_same n ε).comp (measurable_prodMk_left (x := (p, x)))

variable {κ : Kernel α E} [IsMarkovKernel κ] {f : α → E → ℝ}

lemma measurable_cellInt (hf : Measurable fun q : α × E => f q.1 q.2) (n : ℕ) (ε : ℝ) :
    Measurable fun q : (α × (ℕ → E)) × E => cellInt κ n ε f q.1 q.2 := by
  have hm : Measurable fun q : ((α × (ℕ → E)) × E) × E =>
      same n ε q.1.1 q.1.2 q.2 * f q.1.1.1 q.2 :=
    (measurable_same n ε).mul (hf.comp (by fun_prop : Measurable
      fun q : ((α × (ℕ → E)) × E) × E => (q.1.1.1, q.2)))
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap (fun q : (α × (ℕ → E)) × E => q.1.1) (by fun_prop))
    hm.stronglyMeasurable).measurable

lemma measurable_mass (n : ℕ) (ε : ℝ) :
    Measurable fun q : (α × (ℕ → E)) × E => mass κ n ε q.1 q.2 :=
  measurable_cellInt (f := fun _ _ => 1) measurable_const n ε

lemma measurable_avg (hf : Measurable fun q : α × E => f q.1 q.2) (n : ℕ) (ε : ℝ) :
    Measurable fun q : (α × (ℕ → E)) × E => avg κ n ε f q.1 q.2 :=
  (measurable_cellInt hf n ε).div (measurable_mass n ε)

/-! ## Bounds for the conditional means -/

lemma integrable_same (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    Integrable (same n ε p x) (κ p.1) :=
  integrable_of_bdd (measurable_same_right n ε p x) (B := 1) fun y => by
    rw [abs_of_nonneg (same_nonneg ..)]; exact same_le_one ..

lemma integrable_same_mul (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ}
    (hB : ∀ a x, |f a x| ≤ B) (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    Integrable (fun y => same n ε p x y * f p.1 y) (κ p.1) :=
  integrable_of_bdd ((measurable_same_right n ε p x).mul (hf.comp measurable_prodMk_left)) (B := B)
    fun y => by
      rw [abs_mul, abs_of_nonneg (same_nonneg ..)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (same_le_one ..)).trans (hB _ _)

omit [SecondCountableTopology E] [BorelSpace E] [IsMarkovKernel κ] in
lemma mass_eq (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    mass κ n ε p x = ∫ y, same n ε p x y ∂κ p.1 := by simp [mass, cellInt]

omit [SecondCountableTopology E] [BorelSpace E] [IsMarkovKernel κ] in
lemma mass_nonneg (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) : 0 ≤ mass κ n ε p x := by
  rw [mass_eq]; exact integral_nonneg fun y => same_nonneg ..

omit [IsMarkovKernel κ] in
lemma mass_eq_real (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    mass κ n ε p x = (κ p.1).real {y | cell n ε p y = cell n ε p x} := by
  have hs : MeasurableSet {y : E | cell n ε p y = cell n ε p x} :=
    measurableSet_eq_fun ((measurable_cell n ε).comp measurable_prodMk_left) measurable_const
  rw [mass_eq, ← integral_indicator_one hs]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [same, Set.indicator_apply]

/-- If `f` is within `δ` of the constant `c` on the cell, so is its integral. -/
lemma abs_cellInt_sub_le (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ}
    (hB : ∀ a x, |f a x| ≤ B) {n : ℕ} {ε : ℝ} {p : α × (ℕ → E)} {x : E} {c δ : ℝ}
    (h : ∀ᵐ y ∂κ p.1, cell n ε p y = cell n ε p x → |f p.1 y - c| ≤ δ) :
    |cellInt κ n ε f p x - c * mass κ n ε p x| ≤ δ * mass κ n ε p x := by
  have h0 : cellInt κ n ε f p x - c * mass κ n ε p x
      = ∫ y, (same n ε p x y * f p.1 y - c * same n ε p x y) ∂κ p.1 := by
    rw [integral_sub (integrable_same_mul hf hB n ε p x) ((integrable_same n ε p x).const_mul c),
      integral_const_mul, mass_eq, cellInt]
  rw [h0, mass_eq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_same n ε p x).const_mul δ) (h.mono fun y hy => ?_)
  rw [Real.norm_eq_abs, mul_comm c, ← mul_sub, abs_mul, abs_of_nonneg (same_nonneg ..), mul_comm δ]
  by_cases hc : cell n ε p y = cell n ε p x
  · exact mul_le_mul_of_nonneg_left (hy hc) (same_nonneg ..)
  · simp [same, hc]

lemma abs_cellInt_le (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ}
    (hB : ∀ a x, |f a x| ≤ B) (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    |cellInt κ n ε f p x| ≤ B * mass κ n ε p x := by
  simpa using abs_cellInt_sub_le (κ := κ) (n := n) (ε := ε) (p := p) (x := x) (c := 0) (δ := B)
    hf hB (ae_of_all _ fun y _ => by simpa using hB p.1 y)

lemma abs_avg_le (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a x, |f a x| ≤ B) (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    |avg κ n ε f p x| ≤ B := by
  rw [avg, abs_div, abs_of_nonneg (mass_nonneg ..)]
  exact div_le_of_le_mul₀ (mass_nonneg ..) hB0 (abs_cellInt_le hf hB n ε p x)

lemma abs_avg_sub_le (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ}
    (hB : ∀ a x, |f a x| ≤ B) {n : ℕ} {ε : ℝ} {p : α × (ℕ → E)} {x : E} {c δ : ℝ}
    (hpos : 0 < mass κ n ε p x)
    (h : ∀ᵐ y ∂κ p.1, cell n ε p y = cell n ε p x → |f p.1 y - c| ≤ δ) :
    |avg κ n ε f p x - c| ≤ δ := by
  have h1 := abs_cellInt_sub_le (κ := κ) hf hB h
  have h2 : avg κ n ε f p x - c = (cellInt κ n ε f p x - c * mass κ n ε p x) / mass κ n ε p x := by
    rw [avg]; field_simp
  rw [h2, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact h1

lemma avg_sub (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ} (hB : ∀ a x, |f a x| ≤ B)
    {f' : α → E → ℝ} (hf' : Measurable fun q : α × E => f' q.1 q.2) (hB' : ∀ a x, |f' a x| ≤ B)
    (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) (x : E) :
    avg κ n ε (fun a y => f a y - f' a y) p x = avg κ n ε f p x - avg κ n ε f' p x := by
  rw [avg, avg, avg, ← sub_div, cellInt, cellInt, cellInt,
    ← integral_sub (integrable_same_mul hf hB n ε p x) (integrable_same_mul hf' hB' n ε p x)]
  simp only [mul_sub]

/-- Almost every vector is in a cell of positive mass. -/
lemma ae_mass_pos (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) : ∀ᵐ x ∂κ p.1, 0 < mass κ n ε p x := by
  have h : ∀ᵐ x ∂κ p.1, ∀ m, cell n ε p x = m → κ p.1 {y | cell n ε p y = m} ≠ 0 := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hm : κ p.1 {y | cell n ε p y = m} = 0
    · have : ∀ᵐ x ∂κ p.1, ¬ cell n ε p x = m := by simpa [ae_iff] using hm
      exact this.mono fun x hx h => absurd h hx
    · exact ae_of_all _ fun _ _ => hm
  filter_upwards [h] with x hx
  rw [mass_eq_real]
  exact ENNReal.toReal_pos (hx _ rfl) (measure_ne_top _ _)

/-- The conditional mean over cells is a contraction in `L¹`. -/
lemma integral_abs_avg_le (hf : Measurable fun q : α × E => f q.1 q.2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a x, |f a x| ≤ B) (n : ℕ) (ε : ℝ) (p : α × (ℕ → E)) :
    ∫ x, |avg κ n ε f p x| ∂κ p.1 ≤ ∫ x, |f p.1 x| ∂κ p.1 := by
  have hc : Measurable fun x => cell n ε p x := (measurable_cell n ε).comp measurable_prodMk_left
  have hs : ∀ m, MeasurableSet {x : E | cell n ε p x = m} := fun m =>
    hc (measurableSet_singleton m)
  have hU : ⋃ m, {x : E | cell n ε p x = m} = Set.univ := by ext x; simp
  have hd : Pairwise (Function.onFun Disjoint fun m => {x : E | cell n ε p x = m}) :=
    fun m m' hmm => Set.disjoint_left.2 fun x (hx : _ = m) (hx' : _ = m') => hmm (hx.symm.trans hx')
  have hf1 : Measurable fun x => f p.1 x := hf.comp measurable_prodMk_left
  have hA : Measurable fun x => avg κ n ε f p x :=
    (measurable_avg hf n ε).comp measurable_prodMk_left
  have i1 : Integrable (fun x => |f p.1 x|) (κ p.1) :=
    (integrable_of_bdd hf1 fun x => hB _ _).abs
  have i2 : Integrable (fun x => |avg κ n ε f p x|) (κ p.1) :=
    (integrable_of_bdd hA fun x => abs_avg_le hf hB0 hB ..).abs
  have h1 := hasSum_integral_iUnion hs hd i1.integrableOn
  have h2 := hasSum_integral_iUnion hs hd i2.integrableOn
  rw [hU, setIntegral_univ] at h1 h2
  refine hasSum_le (fun m => ?_) h2 h1
  rcases Set.eq_empty_or_nonempty {x : E | cell n ε p x = m} with he | ⟨x₀, hx₀⟩
  · rw [he]; simp
  have h3 : ∫ x in {x | cell n ε p x = m}, |avg κ n ε f p x| ∂κ p.1
      = mass κ n ε p x₀ * |avg κ n ε f p x₀| := by
    have : ∀ x ∈ {x | cell n ε p x = m}, |avg κ n ε f p x| = |avg κ n ε f p x₀| := fun x hx => by
      have hxx : cell n ε p x = cell n ε p x₀ := Eq.trans hx (Eq.symm hx₀)
      simp only [avg, mass, cellInt, same, hxx]
    rw [setIntegral_congr_fun (hs m) this, setIntegral_const, mass_eq_real, smul_eq_mul]
    simp only [show cell n ε p x₀ = m from hx₀]
  have h4 : ∫ x in {x | cell n ε p x = m}, |f p.1 x| ∂κ p.1
      = ∫ y, |same n ε p x₀ y * f p.1 y| ∂κ p.1 := by
    rw [← integral_indicator (hs m)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have : cell n ε p x₀ = m := hx₀
    by_cases hy : cell n ε p y = m <;> simp [same, this, hy]
  rw [h3, h4]
  refine le_trans ?_ (abs_integral_le_integral_abs (f := fun y => same n ε p x₀ y * f p.1 y))
  rw [avg, abs_div, abs_of_nonneg (mass_nonneg ..)]
  rcases (mass_nonneg (κ := κ) n ε p x₀).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact abs_nonneg _
  · exact (mul_div_cancel₀ _ h.ne').le

end Cell

end KacSpinGlass.Limit
