-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsCell

/-!
# Conditional means over small cells

* `isArr_cell`, `isArr_same`, `isArr_mass`: the cell of `v i`, the event that `v j` is in it, and
  its mass are functions of the overlap array.
* `IsSpinLike P κ f`: `f` is bounded by `1` and an `L¹` limit of functions continuous in the vector.
* `tendsto_avg`: for such `f` the conditional means over the cells of width `1/(k+1)` converge to
  `f` in `L¹`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]

/-! ## Cells and the overlap array -/

lemma isArr_cell (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (n : ℕ) (ε : ℝ) (i : ℕ) :
    IsArr P κ fun p => cell n ε p (p.2 i) :=
  (IsArr.pi fun r => isArr_dist hball i (n + 3 * r)).comp (measurable_cellOf ε)

lemma isArr_same (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (n : ℕ) (ε : ℝ) (i j : ℕ) :
    IsArr P κ fun p => same n ε p (p.2 i) (p.2 j) :=
  ((isArr_cell hball n ε j).prodMk (isArr_cell hball n ε i)).comp
    (u := fun q : ℕ × ℕ => if q.1 = q.2 then (1 : ℝ) else 0) (measurable_of_countable _)

lemma isArr_mass (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) {n i : ℕ} (hi : i < n) (ε : ℝ) :
    IsArr P κ fun p => mass κ n ε p (p.2 i) := by
  have hg : Function.Injective fun m : ℕ => n + 3 * m + 1 := fun m m' h => by
    simp only at h; omega
  have hr : ∀ r, n + 3 * r ∉ Set.range fun m : ℕ => n + 3 * m + 1 := by
    rintro r ⟨m, hm⟩; simp only at hm; omega
  have hi' : i ∉ Set.range fun m : ℕ => n + 3 * m + 1 := by
    rintro ⟨m, hm⟩; simp only at hm; omega
  have h := tendsto_freq (P := P) (κ := κ) hg (G := fun p x => same n ε p (p.2 i) x) (B := 1)
    ((measurable_same n ε).comp (by fun_prop : Measurable
      fun q : (α × (ℕ → E)) × E => ((q.1, q.1.2 i), q.2)))
    (fun p x => by rw [abs_of_nonneg (same_nonneg ..)]; exact same_le_one ..)
    (fun a v y x => by simp only [same, cell_glue hr, glue_notMem hi'])
  refine IsArr.of_tendsto (fun N => ?_)
    (h.mono fun p hp => (mass_eq (κ := κ) n ε p (p.2 i)).symm ▸ hp)
  exact (IsArr.finset_sum _ fun m => isArr_same hball n ε i (n + 3 * m + 1)).comp
    (u := fun x : ℝ => x / N) (by fun_prop)

/-! ## The reference vectors are dense -/

omit [InnerProductSpace ℝ E] in
lemma ae_covered_label {n b : ℕ} (hb : ∀ r, n + 3 * r ≠ b) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ k : ℕ, ∃ r : ℕ, ‖p.2 b - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1) := by
  have hg : Function.Injective fun m : ℕ => n + 3 * m := fun m m' h => by simp only at h; omega
  have hb' : b ∉ Set.range fun m : ℕ => n + 3 * m := by rintro ⟨r, hr⟩; exact hb r hr
  filter_upwards [ae_hits (P := P) (κ := κ) hg hb'] with p hp k
  obtain ⟨r, hr⟩ := (hp k).exists
  exact ⟨r, by rwa [norm_sub_rev]⟩

omit [InnerProductSpace ℝ E] in
lemma ae_covered_new (n : ℕ) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ᵐ x ∂κ p.1, ∀ k : ℕ, ∃ r : ℕ,
      ‖x - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1) := by
  refine ae_resample_one (n + 1) (Q := fun p x => ∀ k : ℕ, ∃ r : ℕ,
      ‖x - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1)) ?_ (fun a v y x h k => ?_)
    (ae_covered_label fun r => by omega)
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r =>
      measurableSet_lt (by fun_prop) measurable_const
  · obtain ⟨r, hr⟩ := h k
    refine ⟨r, ?_⟩
    simp only at hr
    rwa [glue_notMem (by simp)] at hr

omit [InnerProductSpace ℝ E] in
/-- The cell of `v i` has positive mass. -/
lemma ae_mass_label_pos {n i : ℕ} (hi : i < n) (ε : ℝ) :
    ∀ᵐ p ∂sampleLaw P κ, 0 < mass κ n ε p (p.2 i) := by
  refine ae_of_resample_one i (Q := fun p x => 0 < mass κ n ε p x)
    (measurableSet_lt measurable_const (measurable_mass n ε)) (fun a v y x h => ?_)
    (ae_of_all _ fun p => ae_mass_pos n ε p)
  rwa [mass, cellInt_glue (by intro r; simp; omega)]

/-! ## Convergence for functions continuous in the vector -/

omit [InnerProductSpace ℝ E] in
lemma tendsto_avg_of_continuous {ψ : α → E → ℝ} (hψ : Measurable fun q : α × E => ψ q.1 q.2)
    (hB : ∀ a x, |ψ a x| ≤ 1) {n : ℕ} {p : α × (ℕ → E)} (hc : Continuous (ψ p.1)) {x : E}
    (hx : ∀ k : ℕ, ∃ r : ℕ, ‖x - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1))
    (hy : ∀ᵐ y ∂κ p.1, ∀ k : ℕ, ∃ r : ℕ, ‖y - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1))
    (hpos : ∀ k : ℕ, 0 < mass κ n (1 / ((k : ℝ) + 1)) p x) :
    Tendsto (fun k : ℕ => avg κ n (1 / ((k : ℝ) + 1)) ψ p x) atTop (𝓝 (ψ p.1 x)) := by
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨ρ, hρ, h⟩ := Metric.continuous_iff.1 hc x (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hρ)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_avg_sub_le hψ hB (hpos k) (δ := δ / 2) ?_) (half_lt_self hδ)
  filter_upwards [hy] with y hy' hcell
  have h1 := norm_sub_lt_of_cell (hx k) (hy' k) hcell
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := Nat.one_div_le_one_div hk
  have h3 := h y (by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq] at h3
  exact h3.le

/-! ## Convergence in general -/

/-- `f` is bounded by `1` and an `L¹` limit of functions that are continuous in the vector. -/
structure IsSpinLike (P : Measure α) (κ : Kernel α E) (f : α → E → ℝ) : Prop where
  meas : Measurable fun q : α × E => f q.1 q.2
  bound : ∀ a x, |f a x| ≤ 1
  approx : ∀ ε : ℝ, 0 < ε → ∃ ψ : α → E → ℝ, (Measurable fun p : α × E => ψ p.1 p.2) ∧
    (∀ a v, |ψ a v| ≤ 1) ∧ (∀ a, Continuous (ψ a)) ∧ ∫ a, ∫ v, |f a v - ψ a v| ∂κ a ∂P ≤ ε

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P]
  [IsMarkovKernel κ] in
lemma isSpinLike_one : IsSpinLike P κ fun _ _ => 1 where
  meas := measurable_const
  bound := by simp
  approx ε hε :=
    ⟨fun _ _ => 1, measurable_const, by simp, fun _ => continuous_const, by simp [hε.le]⟩

omit [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P] in
lemma IsSpinSystem.isSpinLike {M : α → E → ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (h : IsSpinSystem P κ M c₁ c₂) : IsSpinLike P κ M := ⟨h.meas, h.bound, h.approx⟩

omit [InnerProductSpace ℝ E] in
lemma measurable_avg_label {f : α → E → ℝ} (hf : Measurable fun q : α × E => f q.1 q.2)
    (n : ℕ) (ε : ℝ) (i : ℕ) : Measurable fun p : α × (ℕ → E) => avg κ n ε f p (p.2 i) :=
  (measurable_avg hf n ε).comp (by fun_prop : Measurable fun p : α × (ℕ → E) => (p, p.2 i))

omit [InnerProductSpace ℝ E] in
/-- The `L¹` bound for the conditional mean at the vector `v i`. -/
lemma integral_abs_avg_label_le {f : α → E → ℝ} (hf : Measurable fun q : α × E => f q.1 q.2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a x, |f a x| ≤ B) {n i : ℕ} (hi : i < n) (ε : ℝ) :
    ∫ p, |avg κ n ε f p (p.2 i)| ∂sampleLaw P κ ≤ ∫ a, ∫ x, |f a x| ∂κ a ∂P := by
  have hI : Measurable fun a => ∫ x, |f a x| ∂κ a :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun q : α × E => |f q.1 q.2|) hf.norm.stronglyMeasurable).measurable
  have hIB : ∀ a, |∫ x, |f a x| ∂κ a| ≤ B := fun a => by
    simpa using norm_integral_le_of_norm_le_const (μ := κ a) (f := fun x => |f a x|) (C := B)
      (ae_of_all _ fun x => by simpa using hB a x)
  have hA : Measurable fun q : (α × (ℕ → E)) × E => |avg κ n ε f q.1 q.2| :=
    (measurable_avg hf n ε).norm
  rw [integral_resample_one i (L := fun p x => |avg κ n ε f p x|) (B := B) hA
    (fun p x => by rw [abs_abs]; exact abs_avg_le hf hB0 hB ..)
    (fun a v y x => by
      have hJ : ∀ r, n + 3 * r ∉ ({i} : Set ℕ) := by intro r; simp; omega
      simp only [avg, mass, cellInt_glue hJ]),
    ← integral_sampleLaw_fst (P := P) (κ := κ) hI hIB]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun x => abs_nonneg _)
    (integrable_of_bdd (hI.comp measurable_fst) fun p => hIB _)
    (ae_of_all _ fun p => integral_abs_avg_le hf hB0 hB n ε p)

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E] in
lemma integral_abs_label {f : α → E → ℝ} (hf : Measurable fun q : α × E => f q.1 q.2)
    {B : ℝ} (hB : ∀ a x, |f a x| ≤ B) (i : ℕ) :
    ∫ p, |f p.1 (p.2 i)| ∂sampleLaw P κ = ∫ a, ∫ x, |f a x| ∂κ a ∂P := by
  have hI : Measurable fun a => ∫ x, |f a x| ∂κ a :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun q : α × E => |f q.1 q.2|) hf.norm.stronglyMeasurable).measurable
  have hIB : ∀ a, |∫ x, |f a x| ∂κ a| ≤ B := fun a => by
    simpa using norm_integral_le_of_norm_le_const (μ := κ a) (f := fun x => |f a x|) (C := B)
      (ae_of_all _ fun x => by simpa using hB a x)
  rw [← integral_sampleLaw_fst (P := P) (κ := κ) hI hIB]
  exact integral_resample_one i (L := fun p x => |f p.1 x|) (B := B)
    (hf.norm.comp (by fun_prop : Measurable fun q : (α × (ℕ → E)) × E => (q.1.1, q.2)))
    (fun p x => by rw [abs_abs]; exact hB _ _) (fun _ _ _ _ => rfl)

omit [InnerProductSpace ℝ E] in
lemma tendsto_avg_continuous_label {ψ : α → E → ℝ}
    (hψ : Measurable fun q : α × E => ψ q.1 q.2) (hB : ∀ a x, |ψ a x| ≤ 1)
    (hc : ∀ a, Continuous (ψ a)) {n i : ℕ} (hi : i < n) :
    Tendsto (fun k : ℕ => ∫ p, |avg κ n (1 / ((k : ℝ) + 1)) ψ p (p.2 i) - ψ p.1 (p.2 i)|
      ∂sampleLaw P κ) atTop (𝓝 0) := by
  have hψi : Measurable fun p : α × (ℕ → E) => ψ p.1 (p.2 i) :=
    hψ.comp (by fun_prop : Measurable fun p : α × (ℕ → E) => (p.1, p.2 i))
  have h0 : ∫ _p, (0 : ℝ) ∂sampleLaw P κ = 0 := by simp
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2)
    (fun k => ((measurable_avg_label hψ n _ i).sub hψi).norm.aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun p => ?_) ?_
  · rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_avg_le (κ := κ) hψ zero_le_one hB n (1 / ((k : ℝ) + 1)) p (p.2 i)
    exact (abs_sub _ _).trans (by linarith [hB p.1 (p.2 i)])
  · filter_upwards [ae_covered_label (P := P) (κ := κ) (n := n) (b := i) (fun r => by omega),
      ae_covered_new (P := P) (κ := κ) n,
      ae_all_iff.2 fun k : ℕ => ae_mass_label_pos (P := P) (κ := κ) hi (1 / ((k : ℝ) + 1))]
      with p h1 h2 h3
    have h4 := (tendsto_avg_of_continuous (κ := κ) hψ hB (hc p.1) h1 h2 h3).sub_const
      (ψ p.1 (p.2 i))
    simpa using h4.abs

omit [InnerProductSpace ℝ E] in
/-- The conditional means over small cells converge in `L¹`. -/
lemma tendsto_avg {f : α → E → ℝ} (hf : IsSpinLike P κ f) {n i : ℕ} (hi : i < n) :
    Tendsto (fun k : ℕ => ∫ p, |avg κ n (1 / ((k : ℝ) + 1)) f p (p.2 i) - f p.1 (p.2 i)|
      ∂sampleLaw P κ) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨ψ, hψ, hψB, hc, hint⟩ := hf.approx (δ / 3) (by positivity)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1
    (tendsto_avg_continuous_label (P := P) (κ := κ) hψ hψB hc hi) (δ / 3) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => abs_nonneg _)] at h1 ⊢
  set ε := 1 / ((k : ℝ) + 1)
  have hd : Measurable fun q : α × E => f q.1 q.2 - ψ q.1 q.2 := hf.meas.sub hψ
  have hdB : ∀ a x, |f a x - ψ a x| ≤ 2 := fun a x =>
    (abs_sub _ _).trans (by linarith [hf.bound a x, hψB a x])
  have h2 := integral_abs_avg_label_le (P := P) (κ := κ) hd zero_le_two hdB hi ε
  have h3 := integral_abs_label (P := P) (κ := κ) hd hdB i
  have hlab : Measurable fun p : α × (ℕ → E) => (p.1, p.2 i) := by fun_prop
  have i1 : Integrable (fun p : α × (ℕ → E) => |avg κ n ε (fun a y => f a y - ψ a y) p (p.2 i)|)
      (sampleLaw P κ) := (integrable_of_bdd (measurable_avg_label hd n ε i)
        fun p => abs_avg_le hd zero_le_two hdB ..).abs
  have i2 : Integrable (fun p : α × (ℕ → E) => |avg κ n ε ψ p (p.2 i) - ψ p.1 (p.2 i)|)
      (sampleLaw P κ) := ((integrable_of_bdd (measurable_avg_label hψ n ε i)
        fun p => abs_avg_le hψ zero_le_one hψB ..).sub
          (integrable_of_bdd (hψ.comp hlab) fun p => hψB _ _)).abs
  have i3 : Integrable (fun p : α × (ℕ → E) => |f p.1 (p.2 i) - ψ p.1 (p.2 i)|)
      (sampleLaw P κ) := (integrable_of_bdd (hd.comp hlab) fun p => hdB _ _).abs
  have h4 : ∫ p, |avg κ n ε f p (p.2 i) - f p.1 (p.2 i)| ∂sampleLaw P κ
      ≤ ∫ p, (|avg κ n ε (fun a y => f a y - ψ a y) p (p.2 i)|
        + |avg κ n ε ψ p (p.2 i) - ψ p.1 (p.2 i)| + |f p.1 (p.2 i) - ψ p.1 (p.2 i)|)
          ∂sampleLaw P κ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) ((i1.add i2).add i3)
      (ae_of_all _ fun p => ?_)
    simp only [avg_sub hf.meas hf.bound hψ hψB]
    rw [abs_sub_comm (f p.1 (p.2 i))]
    refine le_trans (le_of_eq ?_) (abs_add_three _ _ _)
    congr 1
    ring
  have i12 : Integrable (fun p : α × (ℕ → E) => |avg κ n ε (fun a y => f a y - ψ a y) p (p.2 i)|
      + |avg κ n ε ψ p (p.2 i) - ψ p.1 (p.2 i)|) (sampleLaw P κ) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2] at h4
  linarith

end KacSpinGlass.Limit
