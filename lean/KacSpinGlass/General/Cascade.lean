-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.CascadeCharge

/-!
# Theorem C.1: exchangeable arrays with the overlap identities have the cascade law

* `IdentityArray.ae_newLaw_eq_of_gap`: Step 7, `ρ` does not charge an interval `(0, a)`;
* `IdentityArray.ae_newLaw_eq`: Steps 6 and 7 together, for almost every block;
* `hasCascadeLaw_of_identities`: the main theorem. The law of a new overlap given the old block is
  the Ghirlanda–Guerra law, the array is ultrametric, and the signs are consistent.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped ENNReal

/-! ## Step 7 -/

/-- **Step 7** for one fixed conditional law: if `etaNeg` does not charge `(0, a)`, then
`n Π = etaNeg`. -/
theorem newLaw_eq_of_gap {n : ℕ} {K : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {C : ℝ → ℝ → ℝ} {x : Fin n → Fin n → ℝ} {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hK : 0 < K) (hC : ScalarFamily K C) (hgeo : RowGeometry K ρ x Q)
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ x Q (C θ)) (i : Fin n) {a : ℝ}
    (ha : a ∈ Ioc 0 K) (hA : TheoremAOn C a K) (hgap : etaNeg ρ x i (Ioo 0 a) = 0) :
    (n : ℝ≥0∞) • newLaw Q i = etaNeg ρ x i := by
  have hm : Measurable fun z : Fin n → ℝ => |z i| :=
    continuous_abs.measurable.comp (measurable_pi_apply i)
  have hlaw : ∀ᵐ t ∂newLaw Q i, t ∈ Icc 0 K :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).2
      (hgeo.new_abs_le.mono fun _ hz => ⟨abs_nonneg _, hz i⟩)
  have hprob : IsProbabilityMeasure (newLaw Q i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hfin : IsFiniteMeasure ((n : ℝ≥0∞) • newLaw Q i) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  refine eq_of_identity_of_gap hC ha hA (Measure.ae_smul_measure hlaw _) (etaNeg_mem hgeo i) hgap
    ?_ fun θ hθ => ?_
  · rw [etaNeg_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  · have hc : ContinuousOn (fun t => t * C θ t) (Icc 0 K) :=
      continuousOn_id.mul (hC.cont θ hθ)
    rw [← diagonal_etaNeg hK (IdentityArray.tailInt_top ρ K) hgeo (hC.cont θ hθ) (hid θ hθ) i,
      integral_smul_measure, newLaw, integral_map hm.aemeasurable
        (integrable_of_continuousOn_Icc hlaw hc).aestronglyMeasurable]
    simp

/-- `etaNeg` does not charge a set without atoms that `ρ` does not charge. -/
theorem etaNeg_eq_zero {n : ℕ} {ρ : Measure ℝ} {x : Fin n → Fin n → ℝ} {i : Fin n} {s : Set ℝ}
    (hs : MeasurableSet s) (hρ : ρ s = 0) (hx : ∀ l, l ≠ i → |x i l| ∉ s) :
    etaNeg ρ x i s = 0 := by
  rw [etaNeg, Measure.add_apply, hρ, zero_add, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Measure.dirac_apply' _ hs]
  exact indicator_of_notMem (hx l (Finset.ne_of_mem_erase hl)) _

namespace IdentityArray

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
  {C : ℝ → ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Arr} {m : ℕ}

/-- If `ρ` does not charge `(0, a)`, then the overlaps of the labels `0` and `1` are not in
`(0, a)`: this is Step 7 for one old replica. -/
theorem ae_overlap_notMem (h : IdentityArray K ρ C P T) {a : ℝ} (ha : a ∈ Ioc 0 K)
    (hA : TheoremAOn C a K) (hgap : ρ (Ioo 0 a) = 0) : ∀ᵐ ω ∂P, |T ω 0 1| ∉ Ioo 0 a := by
  obtain ⟨κ, hκm, hκ, hid⟩ := h.exists_row 1 le_rfl
  have hset : MeasurableSet {y : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) | |y.2 0| ∉ Ioo 0 a} := by
    have h1 : Measurable fun y : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) => |y.2 0| :=
      (measurable_abs_zero 0).comp measurable_snd
    exact (h1 measurableSet_Ioo).compl
  refine hκ.ae_of_ae_ae h.array.meas (p := fun y => |y.2 0| ∉ Ioo 0 a) hset ?_
  filter_upwards [hid, h.ae_rowGeometry hκ] with x hx hgeo
  have h0 : etaNeg ρ x 0 (Ioo 0 a) = 0 :=
    etaNeg_eq_zero measurableSet_Ioo hgap fun l hl => absurd (Subsingleton.elim l 0) hl
  have h1 := newLaw_eq_of_gap h.pos h.family hgeo hx 0 ha hA h0
  rw [Nat.cast_one, one_smul] at h1
  rw [← h1] at h0
  exact ae_of_ae_map (measurable_abs_zero 0).aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0)

/-- The overlaps of the label `0` with all other labels are not in `(0, a)`. -/
theorem ae_overlap_notMem_all (h : IdentityArray K ρ C P T) {a : ℝ} (ha : a ∈ Ioc 0 K)
    (hA : TheoremAOn C a K) (hgap : ρ (Ioo 0 a) = 0) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, j ≠ 0 → |T ω 0 j| ∉ Ioo 0 a := by
  refine ae_all_iff.2 fun j => ?_
  by_cases hj : j = 0
  · exact Eventually.of_forall fun ω h1 => absurd hj h1
  have hset : MeasurableSet {R : Arr | |R 0 1| ∉ Ioo 0 a} := by
    have h1 : Measurable fun R : Arr => |R 0 1| := continuous_abs.measurable.comp (by fun_prop)
    exact (h1 measurableSet_Ioo).compl
  have h2 := ae_perm h.array (p := fun R => |R 0 1| ∉ Ioo 0 a) hset (h.ae_overlap_notMem ha hA hgap)
    (Equiv.swap 1 j)
  have h3 : Equiv.swap 1 j 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one (Ne.symm hj)
  simp only [h3, Equiv.swap_apply_left] at h2
  exact h2.mono fun ω hω _ => hω

/-- **Theorem C.1, Step 7,** for almost every block of `m + 1` labels. -/
theorem ae_newLaw_eq_of_gap (h : IdentityArray K ρ C P T) {a : ℝ} (ha : a ∈ Ioc 0 K)
    (hA : TheoremAOn C a K) (hgap : ρ (Ioo 0 a) = 0)
    {κ : Kernel (Fin (m + 1) → Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)} [IsMarkovKernel κ]
    (hκ : IsRowLaw (m + 1) P T κ) (hid : ∀ᵐ x ∂blockLaw (m + 1) P T, ∀ θ : ℝ, 0 < θ →
      OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C θ)) :
    ∀ᵐ x ∂blockLaw (m + 1) P T, ((m + 1 : ℕ) : ℝ≥0∞) • newLaw (κ x) 0 = etaNeg ρ x 0 := by
  have h1 : ∀ᵐ x ∂blockLaw (m + 1) P T, ∀ l, l ≠ 0 → |x 0 l| ∉ Ioo 0 a := by
    refine (ae_map_iff (measurable_blockOf h.array.meas _).aemeasurable ?_).2
      ((h.ae_overlap_notMem_all ha hA hgap).mono fun ω hω l hl => hω l (Fin.val_ne_zero_iff.2 hl))
    refine measurableSet_forall fun l => ?_
    have h2 : Measurable fun x : Fin (m + 1) → Fin (m + 1) → ℝ => |x 0 l| :=
      continuous_abs.measurable.comp (by fun_prop)
    exact (MeasurableSet.const (l ≠ 0)).imp (h2 measurableSet_Ioo).compl
  filter_upwards [h1, hid, h.ae_rowGeometry hκ] with x hx hidx hgeo
  exact newLaw_eq_of_gap h.pos h.family hgeo hidx 0 ha hA
    (etaNeg_eq_zero measurableSet_Ioo hgap hx)

/-- **Theorem C.1, Steps 6 and 7:** for almost every block, the conditional law `Π` of the absolute
new overlap of the label `0` satisfies `(m + 1) Π = ρ + ∑_{l ≠ 0} δ_{|x 0 l|}`. -/
theorem ae_newLaw_eq (h : IdentityArray K ρ C P T) (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K)
    {κ : Kernel (Fin (m + 1) → Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)} [IsMarkovKernel κ]
    (hκ : IsRowLaw (m + 1) P T κ) (hid : ∀ᵐ x ∂blockLaw (m + 1) P T, ∀ θ : ℝ, 0 < θ →
      OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C θ)) :
    ∀ᵐ x ∂blockLaw (m + 1) P T, ((m + 1 : ℕ) : ℝ≥0∞) • newLaw (κ x) 0 = etaNeg ρ x 0 := by
  by_cases hch : ∀ ε : ℝ, 0 < ε → ρ (Ioo 0 ε) ≠ 0
  · exact h.ae_newLaw_eq_of_charge hA hch hκ hid
  · push Not at hch
    obtain ⟨ε, hε, h0⟩ := hch
    have ha : min ε K ∈ Ioc 0 K := ⟨lt_min hε h.pos, min_le_right _ _⟩
    exact h.ae_newLaw_eq_of_gap ha (hA _ ha)
      (measure_mono_null (Ioo_subset_Ioo_right (min_le_left _ _)) h0) hκ hid

/-! ## The Ghirlanda–Guerra law in integrated form -/

theorem sum_erase_zero (g : ℕ → ℝ) (m : ℕ) :
    ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, g l = ∑ j ∈ Finset.Ico 1 (m + 1), g j := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range fun i => g (1 + i)]
  exact Finset.sum_congr rfl fun l _ => by simp [add_comm]

/-- The integral of `f` for the law of the new overlap, for one block. -/
theorem integral_new_overlap {x : Fin (m + 1) → Fin (m + 1) → ℝ} {Q : Measure (Fin (m + 1) → ℝ)}
    (hQ : ((m + 1 : ℕ) : ℝ≥0∞) • newLaw Q 0 = etaNeg ρ x 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∃ B, ∀ t, |f t| ≤ B) :
    (m + 1 : ℕ) * ∫ z, f |z 0| ∂Q
      = ∫ t, f t ∂ρ + ∑ l ∈ Finset.univ.erase 0, f |x 0 l| := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [← integral_etaNeg hi x 0, ← hQ, integral_smul_measure, newLaw,
    integral_map (measurable_abs_zero m).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- The integral of `Φ · f(|T 0 n|)`, `n = m + 1`, by the conditional law of the new row. -/
theorem integral_eq_blockLaw (hT : Measurable T)
    {κ : Kernel (Fin (m + 1) → Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)} [IsMarkovKernel κ]
    (hκ : IsRowLaw (m + 1) P T κ) {Φ : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ} (hΦ : Measurable Φ)
    (hΦb : ∃ B, ∀ x, |Φ x| ≤ B) {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) :
    ∫ ω, Φ (block (m + 1) (T ω)) * f |T ω 0 (m + 1)| ∂P
      = ∫ x, Φ x * ∫ z, f |z 0| ∂κ x ∂blockLaw (m + 1) P T := by
  have := isProbabilityMeasure_blockLaw (P := P) hT (m + 1)
  obtain ⟨B, hB⟩ := hΦb
  obtain ⟨B', hB'⟩ := hb
  have hm : Measurable fun p : (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      Φ p.1 * f |p.2 0| :=
    (hΦ.comp measurable_fst).mul (hf.comp ((measurable_abs_zero m).comp measurable_snd))
  have hi : Integrable (fun p : (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      Φ p.1 * f |p.2 0|) (blockLaw (m + 1) P T ⊗ₘ κ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (B * B') (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (hB' _) (abs_nonneg _) ((abs_nonneg _).trans (hB p.1))
  have h1 := Measure.integral_compProd hi
  rw [← hκ, integral_map (measurable_pair hT _).aemeasurable hm.aestronglyMeasurable] at h1
  simp only [integral_const_mul] at h1
  exact h1

/-- **The Ghirlanda–Guerra law,** tested with functions of the old block. -/
theorem integral_gg (h : IdentityArray K ρ C P T) (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K)
    {Φ : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ} (hΦ : Measurable Φ) (hΦb : ∃ B, ∀ x, |Φ x| ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) :
    (m + 1 : ℕ) * ∫ ω, Φ (block (m + 1) (T ω)) * f |T ω 0 (m + 1)| ∂P
      = ∫ ω, Φ (block (m + 1) (T ω)) * ((∫ t, f t ∂ρ)
          + ∑ j ∈ Finset.Ico 1 (m + 1), f |T ω 0 j|) ∂P := by
  obtain ⟨κ, hκm, hκ, hid⟩ := h.exists_row (m + 1) (by omega)
  have h1 : (m + 1 : ℕ) * ∫ x, Φ x * ∫ z, f |z 0| ∂κ x ∂blockLaw (m + 1) P T
      = ∫ x, Φ x * (∫ t, f t ∂ρ + ∑ l ∈ Finset.univ.erase 0, f |x 0 l|) ∂blockLaw (m + 1) P T := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((h.ae_newLaw_eq hA hκ hid).mono fun x hx => ?_)
    beta_reduce
    rw [← integral_new_overlap hx hf hb]
    ring
  have hm : Measurable fun x : Fin (m + 1) → Fin (m + 1) → ℝ =>
      Φ x * (∫ t, f t ∂ρ + ∑ l ∈ Finset.univ.erase 0, f |x 0 l|) := by
    refine hΦ.mul (measurable_const.add (Finset.measurable_fun_sum _ fun l _ => ?_))
    exact hf.comp (continuous_abs.measurable.comp (by fun_prop))
  rw [integral_eq_blockLaw h.array.meas hκ hΦ hΦb hf hb, h1, blockLaw,
    integral_map (measurable_blockOf h.array.meas _).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← sum_erase_zero (fun j => f |T ω 0 j|) m]
  rfl

/-- **Theorem C.1.** -/
theorem hasCascadeLaw (h : IdentityArray K ρ C P T) (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K) :
    HasCascadeLaw P T ρ where
  gg n hn Φ hΦ hΦb f hf hb := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h.integral_gg hA hΦ hΦb hf hb
  ultra := h.ae_good.mono fun ω hω i j k hij hik hjk => hω.min_le hij hik hjk
  sign := by
    filter_upwards [h.ae_good] with ω hω i j k _ _ _ h1 h2
    have h3 := hω.sign h.pos i j k h1
    refine ⟨fun h0 => ?_, h3⟩
    rw [h0, sign_zero] at h3
    rcases lt_or_gt_of_ne h1 with h4 | h4 <;> rcases lt_or_gt_of_ne h2 with h5 | h5 <;>
      simp [h4, h5] at h3

end IdentityArray

end KacSpinGlass.General

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set
open KacSpinGlass.General

/-- **Theorem C.1.** Let `T` be an exchangeable symmetric array with diagonal `K` and entries in
`[-K, K]`, let `ρ` be a probability measure on `[0, K]`, and let `C θ`, `θ > 0`, be a normalised
scalar family (`ScalarFamily`), continuous in `θ`, for which Proposition C.2 holds on every
`[b, K]`, `0 < b ≤ K`. If `T` satisfies the overlap identities (6.17) for all `θ > 0`, tested with
the bounded measurable functions of the old block, then `T` has the cascade law of `ρ`: a new
overlap has the Ghirlanda–Guerra law, the absolute overlaps are ultrametric, and the signs are
consistent. -/
theorem hasCascadeLaw_of_identities {K : ℝ} (hK : 0 < K) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {C : ℝ → ℝ → ℝ} (hC : ScalarFamily K C)
    (hθ : ∀ t ∈ Icc 0 K, ContinuousOn (fun θ => C θ t) (Ioi 0))
    (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Arr}
    (hT : IsExchArray K P T)
    (hid : ∀ θ : ℝ, 0 < θ → ∀ n : ℕ, 1 ≤ n → ∀ i j : Fin n, ∀ Φ : (Fin n → Fin n → ℝ) → ℝ,
      Measurable Φ → (∃ B, ∀ x, |Φ x| ≤ B) →
      n * ∫ ω, Φ (block n (T ω)) * (T ω i n * oddExt (C θ) (T ω j n)) ∂P
        = ∫ ω, Φ (block n (T ω)) * ((∑ l : Fin n, T ω i l * oddExt (C θ) (T ω j l))
            - (SignType.sign (T ω i j) : ℝ) * scalarK K (tailInt ρ K) ρ (C θ) |T ω i j|) ∂P) :
    HasCascadeLaw P T ρ :=
  IdentityArray.hasCascadeLaw ⟨hK, hρ, hC, hθ, hT, hid⟩ hA

end KacSpinGlass.Limit
