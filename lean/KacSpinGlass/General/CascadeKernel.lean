-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B3
public import KacSpinGlass.Limit.Defs
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Theorem C.1: the conditional law of a new row, with the overlap identities for all `θ`

`blockLaw n P T` is the law of the block of the labels `< n`, and `newRow n R` is the row of the
overlaps of the label `n` with the labels `< n`.
* `ae_overlapIdentity`: the identities (6.17), given as integrals against functions of the block,
  hold for the conditional law of the new row, for almost every block and one scalar function;
* `exists_rowLaw`: there is a conditional law of the new row such that, for almost every block, the
  identities hold for all `θ > 0` at once. It uses the continuity of `θ ↦ C θ t`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit

/-! ## The scalar functions -/

section Scalar

variable {K : ℝ} {ρ : Measure ℝ} {c c' : ℝ → ℝ}

theorem oddExt_congr (h : EqOn c c' (Icc 0 K)) {t : ℝ} (ht : |t| ≤ K) :
    oddExt c t = oddExt c' t := by
  rw [oddExt, oddExt, h ⟨abs_nonneg _, ht⟩]

theorem scalarK_congr (hK : 0 ≤ K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (h : EqOn c c' (Icc 0 K))
    {A : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 K) : scalarK K A ρ c r = scalarK K A ρ c' r := by
  have h1 : ∫ t, min r t * c t ∂ρ = ∫ t, min r t * c' t ∂ρ :=
    integral_congr_ae (hρ.mono fun t ht => by simp only [h ht])
  rw [scalarK, scalarK, h hr, h ⟨hK, le_rfl⟩, h1]

theorem measurable_oddExt (hc : Measurable c) : Measurable (oddExt c) :=
  measurable_coe_sign.mul (hc.comp continuous_abs.measurable)

theorem continuous_tailInt [IsFiniteMeasure ρ] : Continuous (tailInt ρ K) := by
  have hmono : Monotone (distFun ρ) := fun s t hst => measureReal_mono (Iic_subset_Iic.2 hst)
  have h1 : Continuous fun t => ∫ s in K..t, distFun ρ s :=
    intervalIntegral.continuous_primitive (fun a b => hmono.intervalIntegrable) K
  have h2 : tailInt ρ K = fun t => -∫ s in K..t, distFun ρ s := by
    funext t
    rw [tailInt, intervalIntegral.integral_symm]
  rw [h2]
  exact h1.neg

theorem measurable_scalarK [IsFiniteMeasure ρ] (hc : Measurable c) :
    Measurable (scalarK K (tailInt ρ K) ρ c) := by
  have h1 : Measurable fun p : ℝ × ℝ => min p.1 p.2 * c p.2 :=
    (measurable_fst.min measurable_snd).mul (hc.comp measurable_snd)
  have h2 : Measurable fun r => ∫ t, min r t * c t ∂ρ :=
    (h1.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  exact ((continuous_tailInt.measurable.mul hc).add (measurable_id.mul_const _)).sub h2

/-- The bound for `𝒦 c` on `[0, K]`, when `|c| ≤ 1`. -/
theorem abs_scalarK_le [IsProbabilityMeasure ρ] (hK : 0 ≤ K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hbd : ∀ t ∈ Icc 0 K, |c t| ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 K) :
    |scalarK K (tailInt ρ K) ρ c r| ≤ 3 * K := by
  have hd : ∀ s, distFun ρ s ∈ Icc (0 : ℝ) 1 := fun s => ⟨measureReal_nonneg, measureReal_le_one⟩
  have h1 : |tailInt ρ K r| ≤ K := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := K) (C := 1)
      (f := distFun ρ) fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hd s).1]; exact (hd s).2
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.2 hr.2)] at h2
    exact h2.trans (by linarith [hr.1])
  have h3 : |∫ t, min r t * c t ∂ρ| ≤ K := by
    have h4 := norm_integral_le_of_norm_le_const (μ := ρ) (C := K) (f := fun t => min r t * c t) (by
      filter_upwards [hρ] with t ht
      have h5 : 0 ≤ min r t := le_min hr.1 ht.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h5]
      exact (mul_le_of_le_one_right h5 (hbd t ht)).trans ((min_le_left _ _).trans hr.2))
    simpa using h4
  have h6 : |tailInt ρ K r * c r| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hbd r hr)).trans h1
  have h7 : |r * c K| ≤ K := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 (hbd K ⟨hK, le_rfl⟩)).trans hr.2
  rw [scalarK]
  rw [abs_le] at *
  constructor <;> linarith [h3.1, h3.2, h6.1, h6.2, h7.1, h7.2]

theorem abs_oddExt_le (hbd : ∀ t ∈ Icc 0 K, |c t| ≤ 1) {t : ℝ} (ht : |t| ≤ K) :
    |oddExt c t| ≤ 1 := by
  rw [oddExt, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coe_sign_le t)).trans
    (hbd _ ⟨abs_nonneg _, ht⟩)

end Scalar

/-! ## The block and the new row -/

/-- The overlaps of the label `n` with the labels `< n`. -/
def newRow (n : ℕ) (R : Arr) : Fin n → ℝ := fun i => R i n

theorem measurable_block (n : ℕ) : Measurable (block n) := by
  unfold block
  fun_prop

theorem measurable_newRow (n : ℕ) : Measurable (newRow n) := by
  unfold newRow
  fun_prop

section BlockLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the block of the labels `< n`. -/
noncomputable def blockLaw (n : ℕ) (P : Measure Ω) (T : Ω → Arr) :
    Measure (Fin n → Fin n → ℝ) :=
  P.map fun ω => block n (T ω)

/-- `κ` is a conditional law of the new row, given the block of the labels `< n`. -/
def IsRowLaw (n : ℕ) (P : Measure Ω) (T : Ω → Arr)
    (κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)) : Prop :=
  P.map (fun ω => (block n (T ω), newRow n (T ω))) = blockLaw n P T ⊗ₘ κ

variable {K : ℝ} {P : Measure Ω} {T : Ω → Arr} {n : ℕ}
  {κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)}

theorem measurable_pair (hT : Measurable T) (n : ℕ) :
    Measurable fun ω => (block n (T ω), newRow n (T ω)) :=
  ((measurable_block n).comp hT).prodMk ((measurable_newRow n).comp hT)

theorem measurable_blockOf (hT : Measurable T) (n : ℕ) : Measurable fun ω => block n (T ω) :=
  (measurable_block n).comp hT

theorem isProbabilityMeasure_blockLaw [IsProbabilityMeasure P] (hT : Measurable T) (n : ℕ) :
    IsProbabilityMeasure (blockLaw n P T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_blockOf hT n).aemeasurable).2 inferInstance

/-- The regular conditional law of the new row exists. -/
theorem exists_isRowLaw [IsProbabilityMeasure P] (hT : Measurable T) (n : ℕ) :
    ∃ κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧ IsRowLaw n P T κ :=
  ⟨condDistrib (fun ω => newRow n (T ω)) (fun ω => block n (T ω)) P, inferInstance,
    (compProd_map_condDistrib (measurable_blockOf hT n).aemeasurable
      ((measurable_newRow n).comp hT).aemeasurable).symm⟩

/-- A property of the block and the new row passes to the conditional law. -/
theorem IsRowLaw.ae_ae [IsProbabilityMeasure P] [IsMarkovKernel κ] (hκ : IsRowLaw n P T κ)
    (hT : Measurable T) {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Prop}
    (hp : MeasurableSet {y | p y})
    (h : ∀ᵐ ω ∂P, p (block n (T ω), newRow n (T ω))) :
    ∀ᵐ x ∂blockLaw n P T, ∀ᵐ z ∂κ x, p (x, z) := by
  have := isProbabilityMeasure_blockLaw (P := P) hT n
  refine Measure.ae_ae_of_ae_compProd ?_
  rw [← hκ]
  exact (ae_map_iff (measurable_pair hT n).aemeasurable hp).2 h

/-- A property that holds under the conditional law holds for the array. -/
theorem IsRowLaw.ae_of_ae_ae [IsProbabilityMeasure P] [IsMarkovKernel κ] (hκ : IsRowLaw n P T κ)
    (hT : Measurable T) {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Prop}
    (hp : MeasurableSet {y | p y})
    (h : ∀ᵐ x ∂blockLaw n P T, ∀ᵐ z ∂κ x, p (x, z)) :
    ∀ᵐ ω ∂P, p (block n (T ω), newRow n (T ω)) := by
  have := isProbabilityMeasure_blockLaw (P := P) hT n
  have h1 := Measure.ae_compProd_of_ae_ae hp h
  rw [← hκ] at h1
  exact ae_of_ae_map (measurable_pair hT n).aemeasurable h1

theorem ae_block_abs_le (hT : IsExchArray K P T) (n : ℕ) :
    ∀ᵐ x ∂blockLaw n P T, ∀ i j, |x i j| ≤ K := by
  refine (ae_map_iff (measurable_blockOf hT.meas n).aemeasurable ?_).2
    (hT.bound.mono fun ω hω i j => hω i j)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (by fun_prop) measurable_const

theorem IsRowLaw.ae_abs_le [IsProbabilityMeasure P] [IsMarkovKernel κ] (hκ : IsRowLaw n P T κ)
    (hT : IsExchArray K P T) : ∀ᵐ x ∂blockLaw n P T, ∀ᵐ z ∂κ x, ∀ i, |z i| ≤ K := by
  refine hκ.ae_ae hT.meas (p := fun y => ∀ i, |y.2 i| ≤ K) ?_
    (hT.bound.mono fun ω hω i => hω i n)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

end BlockLaw

/-! ## From integrals against functions of the block to an identity for almost every block -/

theorem integral_indicator_one_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (g : X → ℝ) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x * g x ∂μ = ∫ x in s, g x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

theorem ae_integral_eq_of_forall_indicator {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Z} [IsMarkovKernel κ] {h : Z → ℝ}
    (hm : Measurable h) {B : ℝ} (hb : ∀ᵐ x ∂μ, ∀ᵐ z ∂κ x, |h z| ≤ B) {g : X → ℝ}
    (hg : Measurable g) {B' : ℝ} (hgb : ∀ᵐ x ∂μ, |g x| ≤ B') {a : ℝ}
    (H : ∀ s, MeasurableSet s →
      a * ∫ p, s.indicator (fun _ => (1 : ℝ)) p.1 * h p.2 ∂(μ ⊗ₘ κ)
        = ∫ x, s.indicator (fun _ => (1 : ℝ)) x * g x ∂μ) :
    ∀ᵐ x ∂μ, a * ∫ z, h z ∂κ x = g x := by
  have hLm : Measurable fun x => ∫ z, h z ∂κ x := (hm.stronglyMeasurable.integral_kernel).measurable
  have hLb : ∀ᵐ x ∂μ, ‖∫ z, h z ∂κ x‖ ≤ B := by
    filter_upwards [hb] with x hx
    have h1 := norm_integral_le_of_norm_le_const (μ := κ x) (C := B) (f := h) hx
    simpa using h1
  have hLi : Integrable (fun x => a * ∫ z, h z ∂κ x) μ :=
    (Integrable.of_bound hLm.aestronglyMeasurable B hLb).const_mul a
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable B' hgb
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hLi hgi fun s hs _ => ?_
  have hbp : ∀ᵐ p ∂(μ ⊗ₘ κ), ‖s.indicator (fun _ => (1 : ℝ)) p.1 * h p.2‖ ≤ B := by
    have h1 : ∀ᵐ p ∂(μ ⊗ₘ κ), |h p.2| ≤ B :=
      Measure.ae_compProd_of_ae_ae (p := fun p => |h p.2| ≤ B)
        (measurableSet_le (by fun_prop) measurable_const) hb
    filter_upwards [h1] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hp
    by_cases hx : p.1 ∈ s <;> simp [hx]
  have hpm : Measurable fun p : X × Z => s.indicator (fun _ => (1 : ℝ)) p.1 * h p.2 :=
    ((measurable_const.indicator hs).comp measurable_fst).mul (hm.comp measurable_snd)
  have h2 := H s hs
  rw [Measure.integral_compProd (Integrable.of_bound hpm.aestronglyMeasurable B hbp)] at h2
  simp only [integral_const_mul] at h2
  rw [integral_indicator_one_mul hs, integral_indicator_one_mul hs] at h2
  rw [integral_const_mul]
  exact h2

/-! ## The overlap identities for the conditional law -/

section Identity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Arr}
  {K : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {n : ℕ}
  {κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]

/-- The right side of (6.17). -/
noncomputable def rowRhs (K : ℝ) (ρ : Measure ℝ) (c : ℝ → ℝ) (i j : Fin n)
    (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ l, x i l * oddExt c (x j l)
    - (SignType.sign (x i j) : ℝ) * scalarK K (tailInt ρ K) ρ c |x i j|

omit [IsProbabilityMeasure ρ] in
theorem rowRhs_congr (hK : 0 ≤ K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {c c' : ℝ → ℝ}
    (h : EqOn c c' (Icc 0 K)) {x : Fin n → Fin n → ℝ} (hx : ∀ i j, |x i j| ≤ K) (i j : Fin n) :
    rowRhs K ρ c i j x = rowRhs K ρ c' i j x := by
  rw [rowRhs, rowRhs, scalarK_congr hK hρ h ⟨abs_nonneg _, hx i j⟩]
  simp only [oddExt_congr h (hx _ _)]

theorem measurable_rowRhs {c : ℝ → ℝ} (hc : Measurable c) (i j : Fin n) :
    Measurable (rowRhs K ρ c i j) := by
  have h1 := measurable_oddExt hc
  have h2 := measurable_scalarK (K := K) (ρ := ρ) hc
  have h3 := measurable_coe_sign
  have h4 : ∀ a b : Fin n, Measurable fun x : Fin n → Fin n → ℝ => x a b := fun a b => by fun_prop
  exact (Finset.measurable_fun_sum _ fun l _ => (h4 i l).mul (h1.comp (h4 j l))).sub
    ((h3.comp (h4 i j)).mul (h2.comp (continuous_abs.measurable.comp (h4 i j))))

theorem abs_rowRhs_le (hK : 0 ≤ K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {c : ℝ → ℝ}
    (hbd : ∀ t ∈ Icc 0 K, |c t| ≤ 1) {x : Fin n → Fin n → ℝ} (hx : ∀ i j, |x i j| ≤ K)
    (i j : Fin n) : |rowRhs K ρ c i j x| ≤ n * K + 3 * K := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => ?_ : _ ≤ ∑ _l : Fin n, K).trans (by simp)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_oddExt_le hbd (hx j l))).trans (hx i l)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coe_sign_le _)).trans
      (abs_scalarK_le hK hρ hbd ⟨abs_nonneg _, hx i j⟩)

/-- (6.17) for almost every block, for one scalar function `c` that is measurable on all of `ℝ`. -/
theorem ae_identity_of_measurable (hK : 0 ≤ K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hT : IsExchArray K P T) (hκ : IsRowLaw n P T κ) {c : ℝ → ℝ} (hc : Measurable c)
    (hbd : ∀ t ∈ Icc 0 K, |c t| ≤ 1) (i j : Fin n)
    (hid : ∀ Φ : (Fin n → Fin n → ℝ) → ℝ, Measurable Φ → (∃ B, ∀ x, |Φ x| ≤ B) →
      n * ∫ ω, Φ (block n (T ω)) * (T ω i n * oddExt c (T ω j n)) ∂P
        = ∫ ω, Φ (block n (T ω)) * rowRhs K ρ c i j (block n (T ω)) ∂P) :
    ∀ᵐ x ∂blockLaw n P T, n * ∫ z, z i * oddExt c (z j) ∂κ x = rowRhs K ρ c i j x := by
  have := isProbabilityMeasure_blockLaw (P := P) hT.meas n
  have hm : Measurable fun z : Fin n → ℝ => z i * oddExt c (z j) :=
    (measurable_pi_apply i).mul ((measurable_oddExt hc).comp (measurable_pi_apply j))
  refine ae_integral_eq_of_forall_indicator hm (B := K) ?_ (measurable_rowRhs hc i j)
    ((ae_block_abs_le hT n).mono fun x hx => abs_rowRhs_le hK hρ hbd hx i j) fun s hs => ?_
  · filter_upwards [hκ.ae_abs_le hT] with x hx
    filter_upwards [hx] with z hz
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_oddExt_le hbd (hz j))).trans (hz i)
  · have hsm : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
    have h1 := hid (s.indicator fun _ => 1) hsm ⟨1, fun x => by by_cases hx : x ∈ s <;> simp [hx]⟩
    have h2 : Measurable fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
        s.indicator (fun _ => (1 : ℝ)) p.1 * (p.2 i * oddExt c (p.2 j)) :=
      (hsm.comp measurable_fst).mul (hm.comp measurable_snd)
    have h3 : Measurable fun x => s.indicator (fun _ => (1 : ℝ)) x * rowRhs K ρ c i j x :=
      hsm.mul (measurable_rowRhs hc i j)
    rw [← hκ, integral_map (measurable_pair hT.meas n).aemeasurable h2.aestronglyMeasurable,
      blockLaw, integral_map (measurable_blockOf hT.meas n).aemeasurable h3.aestronglyMeasurable]
    exact h1

/-- **(6.17) for the conditional law,** for almost every block and one scalar function `c`. -/
theorem ae_overlapIdentity (hK : 0 < K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hT : IsExchArray K P T) (hκ : IsRowLaw n P T κ) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 K))
    (hbd : ∀ t ∈ Icc 0 K, |c t| ≤ 1)
    (hid : ∀ i j : Fin n, ∀ Φ : (Fin n → Fin n → ℝ) → ℝ, Measurable Φ → (∃ B, ∀ x, |Φ x| ≤ B) →
      n * ∫ ω, Φ (block n (T ω)) * (T ω i n * oddExt c (T ω j n)) ∂P
        = ∫ ω, Φ (block n (T ω)) * rowRhs K ρ c i j (block n (T ω)) ∂P) :
    ∀ᵐ x ∂blockLaw n P T, OverlapIdentity K (tailInt ρ K) ρ x (κ x) c := by
  set c' : ℝ → ℝ := fun t => c (projIcc 0 K hK.le t) with hc'
  have hcc : Continuous c' :=
    hc.comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
  have heq : EqOn c c' (Icc 0 K) := fun t ht => by simp only [hc', projIcc_of_mem hK.le ht]
  have hbd' : ∀ t ∈ Icc 0 K, |c' t| ≤ 1 := fun t ht => by rw [← heq ht]; exact hbd t ht
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  have h1 := ae_identity_of_measurable hK.le hρ hT hκ hcc.measurable hbd' i j fun Φ hΦ hB => by
    have h2 : ∀ᵐ ω ∂P, Φ (block n (T ω)) * (T ω i n * oddExt c' (T ω j n))
        = Φ (block n (T ω)) * (T ω i n * oddExt c (T ω j n)) :=
      hT.bound.mono fun ω hω => by rw [oddExt_congr heq (hω j n)]
    have h3 : ∀ᵐ ω ∂P, Φ (block n (T ω)) * rowRhs K ρ c i j (block n (T ω))
        = Φ (block n (T ω)) * rowRhs K ρ c' i j (block n (T ω)) :=
      hT.bound.mono fun ω hω => by
        rw [rowRhs_congr hK.le hρ heq (x := block n (T ω)) (fun a b => hω a b)]
    rw [integral_congr_ae h2, hid i j Φ hΦ hB, integral_congr_ae h3]
  filter_upwards [h1, ae_block_abs_le hT n, hκ.ae_abs_le hT] with x hx hxb hxz
  have h4 : ∫ z, z i * oddExt c (z j) ∂κ x = ∫ z, z i * oddExt c' (z j) ∂κ x :=
    integral_congr_ae (hxz.mono fun z hz => by simp only [oddExt_congr heq (hz j)])
  rw [h4, hx, ← rowRhs_congr hK.le hρ heq hxb]
  rfl

end Identity

/-! ## One null set for all `θ` -/

section AllTheta

variable {K : ℝ} {C : ℝ → ℝ → ℝ} {ρ : Measure ℝ} {n : ℕ} {Q : Measure (Fin n → ℝ)}

theorem continuousOn_oddExt (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0)) {t : ℝ}
    (ht : |t| ≤ K) : ContinuousOn (fun θ => oddExt (C θ) t) (Ioi 0) :=
  continuousOn_const.mul (hθ _ ⟨abs_nonneg _, ht⟩)

theorem aestronglyMeasurable_row (hK : 0 < K) (hnew : ∀ᵐ z ∂Q, ∀ i, |z i| ≤ K) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 K)) (i j : Fin n) :
    AEStronglyMeasurable (fun z : Fin n → ℝ => z i * oddExt c (z j)) Q := by
  have hcc : Continuous fun t : ℝ => c (projIcc 0 K hK.le t) :=
    hc.comp_continuous (by fun_prop) fun x => (projIcc 0 K hK.le x).2
  have hm : Measurable fun z : Fin n → ℝ =>
      z i * oddExt (fun t : ℝ => c (projIcc 0 K hK.le t)) (z j) :=
    (measurable_pi_apply i).mul ((measurable_oddExt hcc.measurable).comp (measurable_pi_apply j))
  refine hm.aestronglyMeasurable.congr (hnew.mono fun z hz => ?_)
  simp only [oddExt, projIcc_of_mem hK.le ⟨abs_nonneg _, hz j⟩]

theorem continuousOn_integral_row [IsFiniteMeasure Q] (hK : 0 < K)
    (hcont : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hbd : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Icc 0 K, |C θ t| ≤ 1)
    (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0))
    (hnew : ∀ᵐ z ∂Q, ∀ i, |z i| ≤ K) (i j : Fin n) :
    ContinuousOn (fun θ => ∫ z, z i * oddExt (C θ) (z j) ∂Q) (Ioi 0) := by
  refine continuousOn_of_dominated (bound := fun _ => K)
    (fun θ h => aestronglyMeasurable_row hK hnew (hcont θ h) i j) (fun θ h => ?_)
    (integrable_const _) ?_
  · filter_upwards [hnew] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_oddExt_le (hbd θ h) (hz j))).trans (hz i)
  · filter_upwards [hnew] with z hz
    exact continuousOn_const.mul (continuousOn_oddExt hθ (hz j))

theorem continuousOn_scalarK [IsFiniteMeasure ρ] (hK : 0 < K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hcont : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hbd : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Icc 0 K, |C θ t| ≤ 1)
    (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0)) (A : ℝ → ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 K) : ContinuousOn (fun θ => scalarK K A ρ (C θ) r) (Ioi 0) := by
  refine ((continuousOn_const.mul (hθ r hr)).add
    (continuousOn_const.mul (hθ K ⟨hK.le, le_rfl⟩))).sub ?_
  refine continuousOn_of_dominated (bound := fun _ => K) (fun θ h => ?_) (fun θ h => ?_)
    (integrable_const _) ?_
  · have h1 := hcont θ h
    exact (integrable_of_continuousOn_Icc hρ
      (f := fun t => min r t * C θ t) (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hρ] with t ht
    have h5 : 0 ≤ min r t := le_min hr.1 ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h5]
    exact (mul_le_of_le_one_right h5 (hbd θ h t ht)).trans ((min_le_left _ _).trans hr.2)
  · filter_upwards [hρ] with t ht
    exact continuousOn_const.mul (hθ t ht)

/-- The identities for all rational `θ > 0` give the identities for all `θ > 0`. -/
theorem overlapIdentity_of_rat [IsFiniteMeasure ρ] [IsFiniteMeasure Q] (hK : 0 < K)
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (hcont : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hbd : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Icc 0 K, |C θ t| ≤ 1)
    (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0)) {A : ℝ → ℝ}
    {x : Fin n → Fin n → ℝ} (hx : ∀ i j, |x i j| ≤ K) (hnew : ∀ᵐ z ∂Q, ∀ i, |z i| ≤ K)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → OverlapIdentity K A ρ x Q (C q)) :
    ∀ θ : ℝ, 0 < θ → OverlapIdentity K A ρ x Q (C θ) := by
  intro θ hθ0 i j
  have hl : ContinuousOn (fun θ => n * ∫ z, z i * oddExt (C θ) (z j) ∂Q) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_integral_row hK hcont hbd hθ hnew i j)
  have hr : ContinuousOn (fun θ => ∑ l, x i l * oddExt (C θ) (x j l)
      - (SignType.sign (x i j) : ℝ) * scalarK K A ρ (C θ) |x i j|) (Ioi 0) :=
    (continuousOn_finsetSum _ fun l _ =>
      continuousOn_const.mul (continuousOn_oddExt hθ (hx j l))).sub
      (continuousOn_const.mul (continuousOn_scalarK hK hρ hcont hbd hθ A ⟨abs_nonneg _, hx i j⟩))
  have hrat : EqOn (fun θ => n * ∫ z, z i * oddExt (C θ) (z j) ∂Q)
      (fun θ => ∑ l, x i l * oddExt (C θ) (x j l)
        - (SignType.sign (x i j) : ℝ) * scalarK K A ρ (C θ) |x i j|)
      (Ioi 0 ∩ range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨hq, q, rfl⟩
    exact h q hq i j
  exact hrat.of_subset_closure hl hr inter_subset_left
    (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi) hθ0

/-- **The conditional law of a new row, with the identities (6.17) for all `θ > 0`.** -/
theorem exists_rowLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Arr} [IsProbabilityMeasure ρ] (hK : 0 < K) (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (hcont : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hbd : ∀ θ : ℝ, 0 < θ → ∀ t ∈ Icc 0 K, |C θ t| ≤ 1)
    (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0)) (hT : IsExchArray K P T) (n : ℕ)
    (hid : ∀ θ : ℝ, 0 < θ → ∀ i j : Fin n, ∀ Φ : (Fin n → Fin n → ℝ) → ℝ, Measurable Φ →
      (∃ B, ∀ x, |Φ x| ≤ B) →
      n * ∫ ω, Φ (block n (T ω)) * (T ω i n * oddExt (C θ) (T ω j n)) ∂P
        = ∫ ω, Φ (block n (T ω)) * ((∑ l : Fin n, T ω i l * oddExt (C θ) (T ω j l))
            - (SignType.sign (T ω i j) : ℝ) * scalarK K (tailInt ρ K) ρ (C θ) |T ω i j|) ∂P) :
    ∃ κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧ IsRowLaw n P T κ ∧
      ∀ᵐ x ∂blockLaw n P T, ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C θ) := by
  obtain ⟨κ, hκm, hκ⟩ := exists_isRowLaw (P := P) hT.meas n
  refine ⟨κ, hκm, hκ, ?_⟩
  have h1 : ∀ᵐ x ∂blockLaw n P T, ∀ q : ℚ, 0 < (q : ℝ) →
      OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C q) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [ae_overlapIdentity hK hρ hT hκ (hcont q hq) (hbd q hq) (hid q hq)]
        with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hq
  filter_upwards [h1, ae_block_abs_le hT n, hκ.ae_abs_le hT] with x hx hxb hxz
  exact overlapIdentity_of_rat hK hρ hcont hbd hθ hxb hxz hx

end AllTheta

end KacSpinGlass.General
