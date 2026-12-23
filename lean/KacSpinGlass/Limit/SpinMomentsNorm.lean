-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsTools
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The norms of the vectors are functions of the overlap array

The array `gram v` has `1` on the diagonal, so it does not show the norms directly. They are
recovered from the averages over groups of near replicas:

* `gramNorm_eq`: `gramNorm (gram v) i = ‖v i‖²` for all `i`, almost surely (`norm_measurable`).
* `isArr_normSq`, `isArr_dist`: squared norms and distances are functions of the array.
* `sphere_mass_measurable`: so is the mass of a sphere `{x | ‖x‖² = S}` under `κ a`.
* `ae_hits`: along infinitely many labels there are vectors arbitrarily close to `v i`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## The formula -/

/-- `(2/|J|) ∑_{j ∈ J} R_ij - (1/|J|²) ∑_{j,k ∈ J} R_jk`. -/
noncomputable def groupNorm (i : ℕ) (J : Finset ℕ) (R : Arr) : ℝ :=
  2 * (J.card : ℝ)⁻¹ * ∑ j ∈ J, R i j - (J.card : ℝ)⁻¹ ^ 2 * ∑ j ∈ J, ∑ k ∈ J, R j k

/-- The squared norm with label `i`, read off from the array. -/
noncomputable def gramNorm (R : Arr) (i : ℕ) : ℝ := ⨆ J : Finset ℕ, groupNorm i (J.erase i) R

lemma measurable_groupNorm (i : ℕ) (J : Finset ℕ) : Measurable (groupNorm i J) := by
  unfold groupNorm; fun_prop

lemma measurable_gramNorm : Measurable gramNorm :=
  Measurable.of_eval fun i => Measurable.iSup fun J => measurable_groupNorm i (J.erase i)

section Formula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sum_gram_row {i : ℕ} {J : Finset ℕ} (hi : i ∉ J) (v : ℕ → E) :
    ∑ j ∈ J, gram v i j = ⟪v i, ∑ j ∈ J, v j⟫ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [gram, this]

lemma sum_gram_block (J : Finset ℕ) (v : ℕ → E) :
    ∑ j ∈ J, ∑ k ∈ J, gram v j k = ‖∑ j ∈ J, v j‖ ^ 2 + ∑ j ∈ J, (1 - ‖v j‖ ^ 2) := by
  have h : ∀ j k, gram v j k = ⟪v j, v k⟫ + if j = k then 1 - ‖v j‖ ^ 2 else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk; simp [gram]
    · simp [gram, hjk]
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [h, Finset.sum_add_distrib, inner_sum, Finset.sum_ite_eq, ite_eq_left hj]

lemma groupNorm_gram {i : ℕ} {J : Finset ℕ} (hi : i ∉ J) (v : ℕ → E) :
    groupNorm i J (gram v) = ‖v i‖ ^ 2 - ‖v i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, v j‖ ^ 2
      - (J.card : ℝ)⁻¹ ^ 2 * ∑ j ∈ J, (1 - ‖v j‖ ^ 2) := by
  rw [groupNorm, sum_gram_row hi, sum_gram_block, norm_sub_sq_real, inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma groupNorm_le {i : ℕ} {J : Finset ℕ} (hi : i ∉ J) {v : ℕ → E} (hv : ∀ m, ‖v m‖ ≤ 1) :
    groupNorm i J (gram v) ≤ ‖v i‖ ^ 2 := by
  have h1 : 0 ≤ ∑ j ∈ J, (1 - ‖v j‖ ^ 2) := Finset.sum_nonneg fun j _ => by
    have := pow_le_one₀ (n := 2) (norm_nonneg (v j)) (hv j)
    linarith
  rw [groupNorm_gram hi]
  have h2 := mul_nonneg (sq_nonneg (J.card : ℝ)⁻¹) h1
  have h3 := sq_nonneg ‖v i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, v j‖
  linarith

lemma norm_sub_mean_le {x : E} {J : Finset ℕ} (hJ : J.Nonempty) {v : ℕ → E} {ε : ℝ}
    (h : ∀ j ∈ J, ‖v j - x‖ ≤ ε) : ‖x - (J.card : ℝ)⁻¹ • ∑ j ∈ J, v j‖ ≤ ε := by
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  have h1 : x - (J.card : ℝ)⁻¹ • ∑ j ∈ J, v j = (J.card : ℝ)⁻¹ • ∑ j ∈ J, (x - v j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h' : ∀ j ∈ J, ‖x - v j‖ ≤ ε := fun j hj => (norm_sub_rev _ _).trans_le (h j hj)
  have h2 : ‖∑ j ∈ J, (x - v j)‖ ≤ J.card * ε := by
    simpa using norm_sum_le_of_le J h'
  rw [h1, norm_smul, norm_inv, RCLike.norm_natCast]
  calc _ ≤ (J.card : ℝ)⁻¹ * (J.card * ε) := by gcongr
    _ = ε := by field_simp

lemma le_groupNorm {i : ℕ} {J : Finset ℕ} (hi : i ∉ J) (hJ : J.Nonempty) {v : ℕ → E} {ε : ℝ}
    (h : ∀ j ∈ J, ‖v j - v i‖ ≤ ε) :
    ‖v i‖ ^ 2 - ε ^ 2 - (J.card : ℝ)⁻¹ ≤ groupNorm i J (gram v) := by
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  have h1 : ∑ j ∈ J, (1 - ‖v j‖ ^ 2) ≤ (J.card : ℝ) := by
    calc _ ≤ ∑ _j ∈ J, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => sub_le_self 1 (sq_nonneg ‖v j‖)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (J.card : ℝ)⁻¹ ^ 2 * ∑ j ∈ J, (1 - ‖v j‖ ^ 2) ≤ (J.card : ℝ)⁻¹ := by
    calc _ ≤ (J.card : ℝ)⁻¹ ^ 2 * J.card := by gcongr
      _ = _ := by field_simp
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_mean_le hJ h) 2
  rw [groupNorm_gram hi]
  linarith

/-- The formula, for a sequence that returns near `v i` infinitely often. -/
lemma gramNorm_gram {i : ℕ} {v : ℕ → E} (hv : ∀ m, ‖v m‖ ≤ 1) {g : ℕ → ℕ}
    (hg : Function.Injective g) (hi : i ∉ Set.range g)
    (h : ∀ k : ℕ, ∃ᶠ m in atTop, ‖v (g m) - v i‖ < 1 / ((k : ℝ) + 1)) :
    gramNorm (gram v) i = ‖v i‖ ^ 2 := by
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun J => groupNorm_le (Finset.notMem_erase i J) hv) fun w hw => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 hw))
  obtain ⟨s, hs, hcard⟩ :=
    (Nat.frequently_atTop_iff_infinite.1 (h k)).exists_subset_card_eq (k + 1)
  have hiJ : i ∉ s.image g := fun hmem => by
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hmem
    exact hi ⟨m, hm⟩
  have hne : (s.image g).Nonempty := by
    rw [Finset.image_nonempty, ← Finset.card_pos, hcard]; omega
  refine ⟨s.image g, ?_⟩
  rw [Finset.erase_eq_of_notMem hiJ]
  refine lt_of_lt_of_le ?_ (le_groupNorm hiJ hne (ε := 1 / ((k : ℝ) + 1)) fun j hj => ?_)
  · have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by nlinarith
    rw [Finset.card_image_of_injective _ hg, hcard]
    push_cast
    rw [← one_div]
    linarith
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    exact (hs hm).le

end Formula

/-! ## Near replicas -/

section Hits

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]

omit [InnerProductSpace ℝ E] in
lemma measurable_ball_mass (ε : ℝ) : Measurable fun q : α × E => κ q.1 {y | ‖y - q.2‖ < ε} := by
  have hs : MeasurableSet {r : (α × E) × E | ‖r.2 - r.1.2‖ < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hs

omit [InnerProductSpace ℝ E] in
/-- Every ball around `v i` has positive mass. -/
lemma ae_ball_pos (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂sampleLaw P κ, 0 < κ p.1 {y | ‖y - p.2 i‖ < ε} := by
  refine ae_label i (Q := fun a x => 0 < κ a {y | ‖y - x‖ < ε})
    (measurableSet_lt measurable_const (measurable_ball_mass ε)) (ae_of_all _ fun a => ?_)
  filter_upwards [Measure.support_mem_ae (μ := κ a)] with x hx
  refine (Measure.mem_support_iff_forall x).1 hx _ ?_
  convert! Metric.ball_mem_nhds x hε using 1
  ext y; simp [dist_eq_norm]

/-- A frequency with a positive limit does not vanish eventually. -/
lemma frequently_of_freq {s : ℕ → Prop} [DecidablePred s] {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, if s m then (1 : ℝ) else 0) / n) atTop
      (𝓝 l)) : ∃ᶠ m in atTop, s m := by
  by_contra hcon
  obtain ⟨M, hM⟩ := eventually_atTop.1 (not_frequently.1 hcon)
  have h1 : ∀ n : ℕ, (∑ m ∈ Finset.range n, if s m then (1 : ℝ) else 0) ≤ M := fun n => by
    rw [Finset.sum_boole]
    have : (Finset.range n).filter s ⊆ Finset.range M := fun m hm => by
      by_contra hmM
      exact hM m (by simpa using hmM) (Finset.mem_filter.1 hm).2
    exact_mod_cast (Finset.card_le_card this).trans_eq (Finset.card_range M)
  have h2 := le_of_tendsto_of_tendsto' h (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
    fun n => div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg n)
  linarith

omit [InnerProductSpace ℝ E] in
open Classical in
/-- Along infinitely many labels there are vectors close to `v i`. -/
lemma ae_hits {g : ℕ → ℕ} (hg : Function.Injective g) {i : ℕ} (hi : i ∉ Set.range g) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ k : ℕ, ∃ᶠ m in atTop, ‖p.2 (g m) - p.2 i‖ < 1 / ((k : ℝ) + 1) := by
  refine ae_all_iff.2 fun k => ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hs : MeasurableSet {q : (α × (ℕ → E)) × E | ‖q.2 - q.1.2 i‖ < 1 / ((k : ℝ) + 1)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h1 := tendsto_freq (P := P) (κ := κ) hg
    (G := fun p x => if ‖x - p.2 i‖ < 1 / ((k : ℝ) + 1) then (1 : ℝ) else 0) (B := 1)
    (Measurable.ite hs measurable_const measurable_const)
    (fun p x => by split_ifs <;> simp) (fun a v y x => by simp only [glue_notMem hi])
  filter_upwards [h1, ae_ball_pos (P := P) (κ := κ) i hk] with p hp hpos
  refine frequently_of_freq ?_ hp
  have hs' : MeasurableSet {x : E | ‖x - p.2 i‖ < 1 / ((k : ℝ) + 1)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h2 : ∫ x, (if ‖x - p.2 i‖ < 1 / ((k : ℝ) + 1) then (1 : ℝ) else 0) ∂κ p.1
      = (κ p.1).real {x | ‖x - p.2 i‖ < 1 / ((k : ℝ) + 1)} := by
    rw [← integral_indicator_one hs']
    rfl
  rw [h2]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-! ## Norms, distances and masses of spheres -/

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
lemma ae_norm_le (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ m, ‖p.2 m‖ ≤ 1 :=
  ae_all_iff.2 fun m => ae_label m (Q := fun _ x => ‖x‖ ≤ 1)
    (measurableSet_le (by fun_prop) measurable_const) hball

lemma gramNorm_eq (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ i, gramNorm (gram p.2) i = ‖p.2 i‖ ^ 2 := by
  refine ae_all_iff.2 fun i => ?_
  have hg : Function.Injective fun m : ℕ => i + 1 + m := fun m m' h => by simpa using h
  have hi : i ∉ Set.range fun m : ℕ => i + 1 + m := by
    rintro ⟨m, hm⟩
    simp only at hm
    omega
  filter_upwards [ae_norm_le hball, ae_hits (P := P) (κ := κ) hg hi] with p h1 h2
  exact gramNorm_gram h1 hg hi h2

/-- The squared norms are almost surely a measurable function of the overlap array. -/
theorem norm_measurable (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) :
    ∃ N : Arr → ℕ → ℝ, Measurable N ∧
      ∀ᵐ p ∂sampleLaw P κ, ∀ i, N (gram p.2) i = ‖p.2 i‖ ^ 2 :=
  ⟨gramNorm, measurable_gramNorm, gramNorm_eq hball⟩

lemma isArr_normSq (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (i : ℕ) :
    IsArr P κ fun p => ‖p.2 i‖ ^ 2 :=
  ⟨fun R => gramNorm R i, (measurable_pi_apply i).comp measurable_gramNorm,
    (gramNorm_eq hball).mono fun _ hp => (hp i).symm⟩

lemma isArr_dist (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (i j : ℕ) :
    IsArr P κ fun p => ‖p.2 i - p.2 j‖ := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using isArr_const (0 : ℝ)
  · refine ((((isArr_normSq hball i).prodMk (isArr_inner hij)).prodMk
      (isArr_normSq hball j)).comp
        (u := fun q : (ℝ × ℝ) × ℝ => √(q.1.1 - 2 * q.1.2 + q.2)) (by fun_prop)).congr
          (ae_of_all _ fun p => ?_)
    simp only
    rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]

open Classical in
/-- The mass of a fixed sphere is almost surely a measurable function of the overlap array. -/
theorem sphere_mass_measurable (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (S : ℝ) :
    ∃ w : Arr → ℝ, Measurable w ∧
      ∀ᵐ p ∂sampleLaw P κ, w (gram p.2) = (κ p.1).real {x | ‖x‖ ^ 2 = S} := by
  have hs : MeasurableSet {x : E | ‖x‖ ^ 2 = S} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 := tendsto_freq (P := P) (κ := κ) Function.injective_id
    (G := fun _ x => if ‖x‖ ^ 2 = S then (1 : ℝ) else 0) (B := 1)
    ((Measurable.ite hs measurable_const measurable_const).comp measurable_snd)
    (fun p x => by split_ifs <;> simp) (fun _ _ _ _ => rfl)
  have h2 : IsArr P κ fun p => (κ p.1).real {x | ‖x‖ ^ 2 = S} := by
    refine IsArr.of_tendsto (f := fun n p =>
      (∑ m ∈ Finset.range n, if ‖p.2 m‖ ^ 2 = S then (1 : ℝ) else 0) / n) (fun n => ?_) ?_
    · exact (IsArr.finset_sum _ fun m => (isArr_normSq hball m).comp
        (u := fun x : ℝ => if x = S then (1 : ℝ) else 0)
        (Measurable.ite (measurableSet_singleton S) measurable_const measurable_const)).comp
          (u := fun x : ℝ => x / n) (by fun_prop)
    · refine h1.mono fun p hp => ?_
      have h3 : ∫ x, (if ‖x‖ ^ 2 = S then (1 : ℝ) else 0) ∂κ p.1
          = (κ p.1).real {x | ‖x‖ ^ 2 = S} := by
        rw [← integral_indicator_one hs]
        rfl
      rw [← h3]
      exact hp
  obtain ⟨w, hw, h⟩ := h2
  exact ⟨w, hw, h.mono fun _ hp => hp.symm⟩

end Hits

end KacSpinGlass.Limit
