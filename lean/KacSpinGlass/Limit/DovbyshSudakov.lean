-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Limit.Residual
public import KacSpinGlass.Limit.DSDefs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The Dovbysh–Sudakov theorem for overlap arrays with diagonal `1`

Proof. The labels `2 n` are references and the labels `2 i + 1` are main labels. The vector of a
main label is the sequence of its coordinates in the directions of the references. The mean square
of the residual of two main labels after `n` references is at most the loss of the mean residual
diagonal when one more reference is eliminated, by exchangeability. These losses tend to `0`, so the
overlap of two main labels is the inner product of their vectors. The sequence of vectors is
exchangeable, so it is a mixture of i.i.d. sequences by de Finetti's theorem.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

/-! ## The Hilbert space -/

instance : BorelSpace HilbertSeq := ⟨rfl⟩

instance : SecondCountableTopology HilbertSeq := by
  have h := (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ HilbertSeq)).dense_span
  have h1 : TopologicalSpace.IsSeparable (Set.univ : Set HilbertSeq) := by
    have h2 := ((Set.countable_range
      (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ HilbertSeq))).isSeparable.span
        (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe, h, Submodule.top_coe] at h2
  have := TopologicalSpace.isSeparable_univ_iff.1 h1
  exact UniformSpace.secondCountable_of_separable _

/-! ## The vector of a label -/

/-- The coordinates, cut off so that the sum of their squares is at most `1` for every array. -/
noncomputable def cutCoord (R : Arr) (r : ℕ → ℕ) (n i : ℕ) : ℝ :=
  if ∑ m ∈ range (n + 1), coord R r m i ^ 2 ≤ 1 then coord R r n i else 0

theorem sum_cutCoord_le (R : Arr) (r : ℕ → ℕ) (n i : ℕ) :
    ∑ m ∈ range n, cutCoord R r m i ^ 2 ≤ 1 ∧
      ∑ m ∈ range n, cutCoord R r m i ^ 2 ≤ ∑ m ∈ range n, coord R r m i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun m => cutCoord R r m i ^ 2), cutCoord]
    split_ifs with h
    · rw [sum_range_succ] at h ⊢
      exact ⟨by linarith [ih.2], by linarith [ih.2]⟩
    · rw [sum_range_succ]
      exact ⟨by simpa using ih.1, by nlinarith [ih.2, sq_nonneg (coord R r n i)]⟩

theorem sum_cutCoord_finset_le (R : Arr) (r : ℕ → ℕ) (i : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, ‖cutCoord R r m i‖ ^ (2 : ℝ≥0∞).toReal ≤ 1 := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  exact (sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => sq_nonneg _).trans
    (sum_cutCoord_le R r n i).1

/-- The vector of the label `i`: its coordinates in the directions of the references `r`. -/
noncomputable def vecOf (R : Arr) (r : ℕ → ℕ) (i : ℕ) : HilbertSeq :=
  ⟨fun n => cutCoord R r n i, memℓp_gen' (sum_cutCoord_finset_le R r i)⟩

theorem norm_vecOf_le (R : Arr) (r : ℕ → ℕ) (i : ℕ) : ‖vecOf R r i‖ ≤ 1 := by
  refine lp.norm_le_of_forall_sum_le (by simp) zero_le_one fun s => ?_
  rw [Real.one_rpow]
  exact sum_cutCoord_finset_le R r i s

theorem measurable_cutCoord (r : ℕ → ℕ) (n i : ℕ) : Measurable fun R : Arr => cutCoord R r n i :=
  Measurable.ite (measurableSet_le (Finset.measurable_fun_sum _ fun m _ =>
    (measurable_coord r m i).pow_const 2) measurable_const) (measurable_coord r n i)
    measurable_const

theorem measurable_vecOf (r : ℕ → ℕ) (i : ℕ) : Measurable fun R : Arr => vecOf R r i := by
  refine measurable_of_tendsto_metrizable (f := fun n (R : Arr) => ∑ m ∈ range n,
    cutCoord R r m i • (lp.single 2 m (1 : ℝ) : HilbertSeq)) (fun n => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun m _ => (measurable_cutCoord r m i).smul_const _
  · refine tendsto_pi_nhds.2 fun R => ?_
    have h := (lp.hasSum_single (p := 2) (by simp) (vecOf R r i)).tendsto_sum_nat
    refine h.congr fun n => sum_congr rfl fun m _ => ?_
    rw [← lp.single_smul, smul_eq_mul, mul_one]
    rfl

theorem cutCoord_eq {R : Arr} (h : IsKer R) (h1 : ∀ i, R i i = 1) (r : ℕ → ℕ) (n i : ℕ) :
    cutCoord R r n i = coord R r n i := by
  rw [cutCoord, ite_eq_left ((sum_coord_sq_le h r (n + 1) i).trans (h1 i).le)]

theorem vecOf_relabel (R : Arr) (s r : ℕ → ℕ) (i : ℕ) :
    vecOf (fun i j => R (s i) (s j)) r i = vecOf R (fun m => s (r m)) (s i) := by
  refine Subtype.ext (funext fun n => ?_)
  change cutCoord _ r n i = cutCoord R _ n (s i)
  simp only [cutCoord, coord_relabel]

/-- The residuals of two labels converge to the defect of the inner product of their vectors. -/
theorem tendsto_resid {R : Arr} (h : IsKer R) (h1 : ∀ i, R i i = 1) (r : ℕ → ℕ) (i j : ℕ) :
    Tendsto (fun n => resid R r n i j) atTop (𝓝 (R i j - ⟪vecOf R r i, vecOf R r j⟫)) := by
  have h2 := (lp.hasSum_inner (𝕜 := ℝ) (vecOf R r i) (vecOf R r j)).tendsto_sum_nat
  have h3 : ∀ n, ∑ m ∈ range n, ⟪(vecOf R r i) m, (vecOf R r j) m⟫ = R i j - resid R r n i j := by
    intro n
    rw [← sum_coord h r n i j]
    refine sum_congr rfl fun m _ => ?_
    change ⟪cutCoord R r m i, cutCoord R r m j⟫ = _
    rw [cutCoord_eq h h1, cutCoord_eq h h1]
    simp [mul_comm]
  simp only [h3] at h2
  simpa using h2.const_sub (R i j)

/-! ## The law of an array that is invariant under relabelling -/

theorem isKer_of_blocks {R : Arr} (hs : ∀ i j, R i j = R j i)
    (h : ∀ n, (Matrix.of (block n R)).PosSemidef) : IsKer R := by
  refine ⟨hs, fun c => ?_⟩
  obtain ⟨n, hn⟩ := c.support.exists_nat_subset_range
  have h1 := (h n).dotProduct_mulVec_nonneg fun i : Fin n => c i
  have h2 : kform R c c = ∑ i ∈ range n, ∑ j ∈ range n, c i * (c j * R i j) := by
    simp only [kform, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ hn _ (by simp), LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hn _ (by simp), smul_eq_mul, mul_sum]
    rfl
  rw [h2]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, block, star_trivial] at h1
  rw [Finset.sum_range]
  refine h1.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_range, mul_sum]
  exact sum_congr rfl fun j _ => by ring

section Law

variable {L : Measure Arr} (hL : IsGramLaw L)
include hL

theorem IsGramLaw.ae_good : ∀ᵐ R ∂L, IsKer R ∧ ∀ i, R i i = 1 := by
  filter_upwards [hL.diag, hL.symm, hL.psd] with R h1 h2 h3
  exact ⟨isKer_of_blocks h2 h3, h1⟩

/-- Invariance under injections of the labels. -/
theorem IsGramLaw.map_injective {t : ℕ → ℕ} (ht : Function.Injective t) :
    L.map (fun R i j => R (t i) (t j)) = L := by
  have := hL.prob
  let c : Arr → ℕ → ℝ := fun R k => R k.unpair.1 k.unpair.2
  let d : (ℕ → ℝ) → Arr := fun x i j => x (Nat.pair i j)
  have hc : Measurable c := by fun_prop
  have hd : Measurable d := by fun_prop
  have hdc : ∀ R, d (c R) = R := fun R => by
    funext i j; simp [c, d]
  have hm : ∀ t : ℕ → ℕ, Measurable fun (R : Arr) i j => R (t i) (t j) := fun t => by fun_prop
  have key : (L.map fun R i j => R (t i) (t j)).map c = L.map c := by
    refine seq_ext fun s A hA => ?_
    obtain ⟨σ, hσ⟩ := exists_perm_eqOn
      (s.image (fun k => k.unpair.1) ∪ s.image fun k => k.unpair.2) t ht.injOn
    have hbox : MeasurableSet {x : ℕ → ℝ | ∀ i ∈ s, x i ∈ A i} := by
      have : {x : ℕ → ℝ | ∀ i ∈ s, x i ∈ A i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' A i := by
        ext x; simp
      rw [this]
      exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply i (hA i)
    conv_rhs => rw [← hL.exch σ]
    rw [Measure.map_map hc (hm t), Measure.map_map hc (hm σ), Measure.map_apply
      (hc.comp (hm t)) hbox, Measure.map_apply (hc.comp (hm σ)) hbox]
    congr 1
    ext R
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp, c]
    refine forall₂_congr fun k hk => ?_
    rw [hσ _ (mem_union_left _ (mem_image_of_mem _ hk)),
      hσ _ (mem_union_right _ (mem_image_of_mem _ hk))]
  have h2 := congrArg (Measure.map d) key
  rw [Measure.map_map hd hc, Measure.map_map hd hc] at h2
  have h3 : d ∘ c = id := funext hdc
  rwa [h3, Measure.map_id, Measure.map_id] at h2

theorem integrable_resid (r : ℕ → ℕ) (n i j : ℕ) : Integrable (fun R => resid R r n i j) L := by
  have := hL.prob
  refine Integrable.of_bound (measurable_resid r n i j).aestronglyMeasurable 1 ?_
  filter_upwards [hL.ae_good] with R hR
  exact abs_resid_le hR.1 hR.2 r n i j

theorem integrable_resid_sq (r : ℕ → ℕ) (n i j : ℕ) :
    Integrable (fun R => resid R r n i j ^ 2) L := by
  have := hL.prob
  refine Integrable.of_bound ((measurable_resid r n i j).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [hL.ae_good] with R hR
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_resid_le hR.1 hR.2 r n i j)

/-- The mean square of a residual is at most the loss of the mean diagonal in the next step. -/
theorem integral_resid_sq_le {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) (n : ℕ) :
    ∫ R, resid R r n i j ^ 2 ∂L
      ≤ ∫ R, resid R r n i i ∂L - ∫ R, resid R r (n + 1) i i ∂L := by
  let r' : ℕ → ℕ := Function.update r n j
  have hstep : ∀ R, resid R r' (n + 1) i i = elim (resid R r n) j i i := fun R => by
    rw [resid, resid_congr R (r' := r) fun m hm => by simp [r', hm.ne]]
    simp [r']
  -- the label `j` in place of the reference `r n`
  have hσ : ∫ R, resid R r (n + 1) i i ∂L = ∫ R, resid R r' (n + 1) i i ∂L := by
    let σ : Equiv.Perm ℕ := Equiv.swap j (r n)
    have h1 := integral_map (μ := L) (φ := fun (R : Arr) i j => R (σ i) (σ j))
      (by fun_prop : Measurable fun (R : Arr) i j => R (σ i) (σ j)).aemeasurable
      (f := fun R => resid R r (n + 1) i i) (measurable_resid r (n + 1) i i).aestronglyMeasurable
    rw [hL.exch σ] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    beta_reduce
    have h2 : σ i = i := Equiv.swap_apply_of_ne_of_ne hij (hi n).symm
    rw [resid_relabel, h2]
    refine congrFun (congrFun (resid_congr R fun m hm => ?_) i) i
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h3 | rfl
    · rw [show σ (r m) = r m from Equiv.swap_apply_of_ne_of_ne (hj m) (hr.ne h3.ne)]
      simp [r', h3.ne]
    · simp [σ, r']
  rw [hσ, ← integral_sub (integrable_resid hL r n i i) (integrable_resid hL r' (n + 1) i i)]
  refine integral_mono_ae (integrable_resid_sq hL r n i j)
    ((integrable_resid hL r n i i).sub (integrable_resid hL r' (n + 1) i i)) ?_
  filter_upwards [hL.ae_good] with R hR
  rw [hstep]
  exact (hR.1.resid r n).sq_le_loss ((resid_diag_le hR.1 r n j).trans (hR.2 j).le) i

theorem tendsto_integral_resid_sq {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) :
    Tendsto (fun n => ∫ R, resid R r n i j ^ 2 ∂L) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => ∫ R, resid R r n i i ∂L
  have ha : Antitone a := antitone_nat_of_succ_le fun n => by
    refine integral_mono_ae (integrable_resid hL r (n + 1) i i) (integrable_resid hL r n i i) ?_
    filter_upwards [hL.ae_good] with R hR
    exact (hR.1.resid r n).elim_diag_le (r n) i
  have ha0 : BddBelow (Set.range a) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    refine integral_nonneg_of_ae ?_
    filter_upwards [hL.ae_good] with R hR
    exact (hR.1.resid r n).diag_nonneg i⟩
  have h1 := tendsto_atTop_ciInf ha ha0
  have h2 : Tendsto (fun n => a n - a (n + 1)) atTop (𝓝 0) := by
    simpa using h1.sub (h1.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero (fun n => integral_nonneg fun R => sq_nonneg _)
    (integral_resid_sq_le hL hr hij hi hj) h2

/-- **The overlap of two main labels is the inner product of their vectors.** -/
theorem inner_vecOf_ae {r : ℕ → ℕ} (hr : Function.Injective r) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ n, r n ≠ i) (hj : ∀ n, r n ≠ j) :
    ∀ᵐ R ∂L, R i j = ⟪vecOf R r i, vecOf R r j⟫ := by
  have := hL.prob
  have hm : Measurable fun R : Arr => R i j - ⟪vecOf R r i, vecOf R r j⟫ :=
    (by fun_prop : Measurable fun R : Arr => R i j).sub
      ((measurable_vecOf r i).inner (measurable_vecOf r j))
  have hbd : ∀ᵐ R ∂L, |R i j - ⟪vecOf R r i, vecOf R r j⟫| ≤ 1 := by
    filter_upwards [hL.ae_good] with R hR
    exact le_of_tendsto (tendsto_resid hR.1 hR.2 r i j).abs
      (Eventually.of_forall fun n => abs_resid_le hR.1 hR.2 r n i j)
  have h1 : Tendsto (fun n => ∫ R, resid R r n i j ^ 2 ∂L) atTop
      (𝓝 (∫ R, (R i j - ⟪vecOf R r i, vecOf R r j⟫) ^ 2 ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_resid r n i j).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hL.ae_good] with R hR
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_resid_le hR.1 hR.2 r n i j)
    · filter_upwards [hL.ae_good] with R hR
      exact (tendsto_resid hR.1 hR.2 r i j).pow 2
  have h2 := tendsto_nhds_unique h1 (tendsto_integral_resid_sq hL hr hij hi hj)
  have h3 : Integrable (fun R : Arr => (R i j - ⟪vecOf R r i, vecOf R r j⟫) ^ 2) L := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hbd] with R hR
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hR
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun R => sq_nonneg _) h3).1 h2] with R hR
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hR)

end Law

/-! ## The theorem -/

/-- The vectors of the main labels. -/
noncomputable def mainVec (R : Arr) (i : ℕ) : HilbertSeq := vecOf R (fun n => 2 * n) (2 * i + 1)

theorem measurable_mainVec : Measurable mainVec :=
  Measurable.of_eval fun i => measurable_vecOf _ (2 * i + 1)

theorem measurable_gram : Measurable (gram : (ℕ → HilbertSeq) → Arr) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold gram
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply i).inner (measurable_pi_apply j)

/-- The permutation of the main labels that belongs to a permutation of `ℕ`. -/
def mainPerm (s : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun k := if k % 2 = 0 then k else 2 * s (k / 2) + 1
  invFun k := if k % 2 = 0 then k else 2 * s.symm (k / 2) + 1
  left_inv k := by
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have h1 : (2 * s (k / 2) + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * s (k / 2) + 1) / 2 = s (k / 2) := by omega
      simp only [hk, ite_false, h1, h2, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have h1 : (2 * s.symm (k / 2) + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * s.symm (k / 2) + 1) / 2 = s.symm (k / 2) := by omega
      simp only [hk, ite_false, h1, h2, Equiv.apply_symm_apply]
      omega

theorem mainVec_relabel (s : Equiv.Perm ℕ) (R : Arr) (i : ℕ) :
    mainVec (fun a b => R (mainPerm s a) (mainPerm s b)) i = mainVec R (s i) := by
  have h1 : ∀ m, mainPerm s (2 * m) = 2 * m := fun m => by
    change (if 2 * m % 2 = 0 then 2 * m else _) = 2 * m
    rw [ite_eq_left (by omega)]
  have h2 : mainPerm s (2 * i + 1) = 2 * s i + 1 := by
    change (if (2 * i + 1) % 2 = 0 then _ else 2 * s ((2 * i + 1) / 2) + 1) = _
    rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
  rw [mainVec, vecOf_relabel, h2]
  simp only [h1]
  rfl

/-- The law of the vectors of the main labels does not change under permutations. -/
theorem map_mainVec_perm {L : Measure Arr} (hL : IsGramLaw L) (s : Equiv.Perm ℕ) :
    (L.map mainVec).map (fun x i => x (s i)) = L.map mainVec := by
  have hs : Measurable fun (x : ℕ → HilbertSeq) i => x (s i) := by fun_prop
  have hr : Measurable fun (R : Arr) a b => R (mainPerm s a) (mainPerm s b) := by fun_prop
  conv_rhs => rw [← hL.exch (mainPerm s)]
  rw [Measure.map_map hs measurable_mainVec, Measure.map_map measurable_mainVec hr]
  congr 1
  funext R i
  exact (mainVec_relabel s R i).symm

/-- The array of the vectors has the law of the original array. -/
theorem map_gram_mainVec {L : Measure Arr} (hL : IsGramLaw L) :
    (L.map mainVec).map gram = L := by
  rw [Measure.map_map measurable_gram measurable_mainVec]
  have hodd : Function.Injective fun i => 2 * i + 1 := fun i j h => by simpa using h
  conv_rhs => rw [← hL.map_injective hodd]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ R ∂L, ∀ i j : ℕ, i ≠ j → R (2 * i + 1) (2 * j + 1) = ⟪mainVec R i, mainVec R j⟫ := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun R h => absurd hij h
    · filter_upwards [inner_vecOf_ae hL (r := fun n => 2 * n) (fun a b h => by simpa using h)
        (i := 2 * i + 1) (j := 2 * j + 1) (by omega) (fun n => by omega) fun n => by omega]
        with R hR _
      exact hR
  filter_upwards [h1, hL.diag] with R h2 h3
  funext i j
  change gram (mainVec R) i j = R (2 * i + 1) (2 * j + 1)
  unfold gram
  split_ifs with h
  · rw [h, h3]
  · exact (h2 i j h).symm

/-- **The Dovbysh–Sudakov theorem** for overlap arrays. -/
theorem dovbyshSudakov_hilbertSeq : DovbyshSudakov HilbertSeq := by
  intro L hL
  have := hL.prob
  set M : Measure (ℕ → HilbertSeq) := L.map mainVec with hMdef
  have hM : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_mainVec.aemeasurable).2 inferInstance
  have hinv : ∀ s : Equiv.Perm ℕ, M.map (fun x i => x (s i)) = M := map_mainVec_perm hL
  have hdf : (sampleLaw M (mixKernel M)).map Prod.snd = M := map_snd_sampleLaw_mixKernel hinv
  have hball : MeasurableSet {v : HilbertSeq | ‖v‖ ≤ 1} := measurableSet_le measurable_norm
    measurable_const
  have hball0 : MeasurableSet {x : ℕ → HilbertSeq | ‖x 0‖ ≤ 1} :=
    hball.preimage (measurable_pi_apply 0)
  -- almost every random law is carried by the ball
  have h0 : ∀ᵐ x ∂M, ‖x 0‖ ≤ 1 := by
    rw [hMdef, ae_map_iff measurable_mainVec.aemeasurable hball0]
    exact Eventually.of_forall fun R => norm_vecOf_le _ _ _
  have hae : ∀ᵐ y ∂M, ∀ᵐ v ∂mixKernel M y, ‖v‖ ≤ 1 := by
    have h0 : ∀ᵐ x ∂(sampleLaw M (mixKernel M)).map Prod.snd, ‖x 0‖ ≤ 1 := by rwa [hdf]
    rw [ae_map_iff measurable_snd.aemeasurable hball0] at h0
    filter_upwards [Measure.ae_ae_of_ae_compProd h0] with y hy
    change ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => mixKernel M y), ‖x 0‖ ≤ 1 at hy
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => mixKernel M y) 0]
    exact (ae_map_iff (p := fun v : HilbertSeq => ‖v‖ ≤ 1) (f := fun x : ℕ → HilbertSeq => x 0)
      (measurable_pi_apply 0).aemeasurable hball).2 hy
  -- the random law, changed on a null set
  have hs : MeasurableSet {y | mixKernel M y {v : HilbertSeq | ‖v‖ ≤ 1}ᶜ = 0} :=
    (Kernel.measurable_coe _ hball.compl) (measurableSet_singleton 0)
  classical
  let G : Kernel (ℕ → HilbertSeq) HilbertSeq :=
    Kernel.piecewise hs (mixKernel M) (Kernel.const _ (Measure.dirac 0))
  have hG : IsMarkovKernel G := by infer_instance
  have hGae : ∀ᵐ y ∂M, G y = mixKernel M y := by
    filter_upwards [hae] with y hy
    exact Kernel.piecewise_apply .. |>.trans (ite_eq_left hy)
  refine ⟨ℕ → HilbertSeq, inferInstance, M, hM, G, hG, fun y => ?_, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · rw [Kernel.const_apply, ae_dirac_iff hball]
      simp
  · have h1 : sampleLaw M G = sampleLaw M (mixKernel M) := by
      refine Measure.compProd_congr ?_
      filter_upwards [hGae] with y hy
      change Measure.infinitePi _ = Measure.infinitePi _
      rw [hy]
    have h2 : ((sampleLaw M (mixKernel M)).map Prod.snd).map gram = L := by
      rw [hdf]
      exact map_gram_mainVec hL
    rw [h1, ← h2, Measure.map_map measurable_gram measurable_snd]
    rfl

end KacSpinGlass.Limit
