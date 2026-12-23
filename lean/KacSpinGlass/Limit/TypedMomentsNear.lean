-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ArrayNorm
public import KacSpinGlass.Limit.TypedMomentsSquare

/-!
# Two temperatures: labels near a given label

* `tmom_ae_near`: almost surely every ball around the vector of a label `(a, i)` contains the
  vectors of infinitely many labels of type `a`.
* `tmom_exists_near`: hence there are two disjoint groups of `k` labels near two given labels `i`,
  `j`; the overlaps inside each group are close to `Q`, those between the groups to the overlap of
  `i` and `j`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## An i.i.d. sequence comes back infinitely often -/

section Return

variable {V : Type*} [MeasurableSpace V] {π : Measure V} [IsProbabilityMeasure π]

/-- A set of positive mass is hit after every time. -/
theorem tmom_ae_hit_after {U : Set V} (hU : MeasurableSet U) (h : π U ≠ 0) (N : ℕ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), ∃ n, N ≤ n ∧ v n ∈ U := by
  have hs : Function.Injective fun m : ℕ => N + m := fun _ _ hmn => Nat.add_left_cancel hmn
  have h1 := ArrayNorm.ae_exists_hit hU h
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => π) hs] at h1
  have hm : Measurable fun (v : ℕ → V) (m : ℕ) => v (N + m) := by fun_prop
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with v ⟨m, _, hv⟩
  exact ⟨N + m, Nat.le_add_right _ _, hv⟩

/-- Every open set that contains an entry of the sequence is hit after every time. -/
theorem tmom_ae_return [TopologicalSpace V] [SecondCountableTopology V]
    [OpensMeasurableSpace V] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π), ∀ O : Set V, IsOpen O → ∀ i, v i ∈ O →
      ∀ N : ℕ, ∃ n, N ≤ n ∧ v n ∈ O := by
  have h : ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => π),
      ∀ U ∈ TopologicalSpace.countableBasis V, ∀ i, v i ∈ U → ∀ N : ℕ, ∃ n, N ≤ n ∧ v n ∈ U := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis V)).2 fun U hU => ?_
    have hUm := (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
    by_cases h0 : π U = 0
    · filter_upwards [ae_all_iff.2
        (ArrayNorm.ae_eval_infinitePi (measure_eq_zero_iff_ae_notMem.1 h0))] with v hv i hi
      exact absurd hi (hv i)
    · filter_upwards [ae_all_iff.2 (tmom_ae_hit_after hUm h0)] with v hv i _ N using hv N
  filter_upwards [h] with v hv O hO i hi N
  obtain ⟨U, hU, hiU, hUO⟩ :=
    (TopologicalSpace.isBasis_countableBasis V).exists_subset_of_mem_open hi hO
  obtain ⟨n, hn, hnU⟩ := hv U hU i hiU N
  exact ⟨n, hn, hUO hnU⟩

end Return

/-! ## The samples of one type -/

section Sample

variable {β : Bool → ℝ} {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]
  {z : E → Γ → ℝ} {hz : Measurable fun p : E × Γ => z p.1 p.2}

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem tmom_continuous_one (a : Bool) : Continuous (tmomOne (V := E) a) := by
  cases a
  · exact continuous_fst.comp continuous_fst
  · exact continuous_fst.comp continuous_snd

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ] in
/-- Every ball around the vector of a label contains the vectors of infinitely many labels. -/
theorem tmom_ae_near (a : Bool) : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ i m N : ℕ, ∃ n, N ≤ n ∧
    ‖tmomOne a (p.2 n) - tmomOne a (p.2 i)‖ < 1 / ((m : ℝ) + 1) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ae_all_iff.2 fun N => ?_
  have hm (n : ℕ) : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      tmomOne a (p.2 n) :=
    (tmom_measurable_one a).comp ((measurable_pi_apply n).comp measurable_snd)
  have hS : MeasurableSet {p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) | ∃ n, N ≤ n ∧
      ‖tmomOne a (p.2 n) - tmomOne a (p.2 i)‖ < 1 / ((m : ℝ) + 1)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
      (measurableSet_lt ((hm n).sub (hm i)).norm measurable_const)
  refine Measure.ae_compProd_of_ae_ae hS (ae_of_all _ fun q => ?_)
  have h := tmom_ae_return (π := tmomPair β G hz q)
  rw [iidKernel_apply]
  filter_upwards [h] with v hv
  refine hv {w | ‖tmomOne a w - tmomOne a (v i)‖ < 1 / ((m : ℝ) + 1)}
    (isOpen_lt ((tmom_continuous_one a).sub continuous_const).norm continuous_const) i ?_ N
  change ‖tmomOne a (v i) - tmomOne a (v i)‖ < _
  rw [sub_self, norm_zero]
  positivity

end Sample

/-! ## The choice of the labels -/

section Choice

/-- Distinct elements of finitely many infinite sets. -/
theorem tmom_exists_injective {ι : Type*} [Finite ι] {f : ι → Set ℕ} (h : ∀ x, (f x).Infinite) :
    ∃ t : ι → ℕ, Function.Injective t ∧ ∀ x, t x ∈ f x := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ t : ι → ℕ, Set.InjOn t s ∧ ∀ x ∈ s, t x ∈ f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert y s hy ih =>
      obtain ⟨t, ht, htf⟩ := ih
      obtain ⟨n, hn, hns⟩ := (h y).exists_notMem_finset (s.image t)
      have hne : ∀ x ∈ s, x ≠ y := fun x hx hxy => hy (hxy ▸ hx)
      have hup : ∀ x ∈ s, Function.update t y n x = t x := fun x hx =>
        Function.update_of_ne (hne x hx) _ _
      have hns' : ∀ x ∈ s, t x ≠ n := fun x hx hxn =>
        hns (Finset.mem_image.2 ⟨x, hx, hxn⟩)
      refine ⟨Function.update t y n, ?_, fun x hx => ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hy)]
        refine ⟨fun x hx x' hx' hxx' => ht hx hx' ?_, ?_⟩
        · rwa [hup x hx, hup x' hx'] at hxx'
        · rintro ⟨x, hx, hxn⟩
          rw [hup x hx, Function.update_self] at hxn
          exact hns' x hx hxn
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · rwa [Function.update_self]
        · rw [hup x hx]
          exact htf x hx
  obtain ⟨t, ht, htf⟩ := key Finset.univ
  exact ⟨t, fun x y hxy => ht (by simp) (by simp) hxy, fun x => htf x (Finset.mem_univ x)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The labels `t` are different from `i`, `j` and from each other, `t (0, m)` is near `i` and
`t (1, m)` near `j`, in terms of the array `S`. -/
structure NearGroups (Q θ : ℝ) (i j k : ℕ) (S : Arr) (t : Fin 2 × Fin k → ℕ) : Prop where
  inj : Function.Injective t
  ne : ∀ x, t x ≠ i ∧ t x ≠ j
  left : ∀ m, Q - θ < S i (t (0, m))
  right : ∀ m, Q - θ < S j (t (1, m))
  within : ∀ g, ∀ m m' : Fin k, m ≠ m' → |S (t (g, m)) (t (g, m')) - Q| < θ
  across : ∀ m m' : Fin k, |S (t (0, m)) (t (1, m')) - S i j| < θ

/-- **Groups of near labels** exist for every sequence on the sphere that comes back. -/
theorem tmom_exists_near {u : ℕ → E} {Q θ : ℝ} (hball : ∀ m, ‖u m‖ ≤ 1)
    (hsph : ∀ m, ‖u m‖ ^ 2 = Q)
    (hnear : ∀ i m N : ℕ, ∃ n, N ≤ n ∧ ‖u n - u i‖ < 1 / ((m : ℝ) + 1)) {i j : ℕ} (hij : i ≠ j)
    (k : ℕ) (hθ : 0 < θ) : ∃ t : Fin 2 × Fin k → ℕ, NearGroups Q θ i j k (gram u) t := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (half_pos hθ)
  let base : Fin 2 → ℕ := fun g => if g = 0 then i else j
  let f : Fin 2 × Fin k → Set ℕ := fun x => {n | ‖u n - u (base x.1)‖ < θ / 2} \ {i, j}
  have hf (x : Fin 2 × Fin k) : (f x).Infinite := by
    refine Set.Infinite.sdiff (Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_)
      (Set.toFinite _)
    obtain ⟨n, hn, hnu⟩ := hnear (base x.1) m₀ (N + 1)
    exact absurd (hN (show n ∈ {n | ‖u n - u (base x.1)‖ < θ / 2} from hnu.trans hm₀)) (by omega)
  obtain ⟨t, ht, htf⟩ := tmom_exists_injective hf
  have h0 (m : Fin k) : ‖u (t (0, m)) - u i‖ < θ / 2 := (htf (0, m)).1
  have h1 (m : Fin k) : ‖u (t (1, m)) - u j‖ < θ / 2 := (htf (1, m)).1
  have hne (x : Fin 2 × Fin k) : t x ≠ i ∧ t x ≠ j := by
    have := (htf x).2
    simpa using this
  have hself (i' : ℕ) : ‖u i' - u i'‖ < θ / 2 := by
    rw [sub_self, norm_zero]
    exact half_pos hθ
  have hQ (i' : ℕ) : (⟪u i', u i'⟫ : ℝ) = Q := by rw [real_inner_self_eq_norm_sq, hsph]
  refine ⟨t, ht, hne, fun m => ?_, fun m => ?_, fun g m m' hm => ?_, fun m m' => ?_⟩
  · have h := abs_inner_sub_inner_lt (hball _) (hball _) (hself i) (h0 m)
    rw [gram_of_ne u (hne (0, m)).1.symm]
    rw [hQ] at h
    linarith [(abs_lt.1 h).1]
  · have h := abs_inner_sub_inner_lt (hball _) (hball _) (hself j) (h1 m)
    rw [gram_of_ne u (hne (1, m)).2.symm]
    rw [hQ] at h
    linarith [(abs_lt.1 h).1]
  · rw [gram_of_ne u (ht.ne (by simpa using hm))]
    have h := abs_inner_sub_inner_lt (hball _) (hball _) (htf (g, m)).1 (htf (g, m')).1
    rw [hQ] at h
    linarith
  · rw [gram_of_ne u (ht.ne (by simp)), gram_of_ne u hij]
    have h := abs_inner_sub_inner_lt (hball _) (hball _) (h0 m) (h1 m')
    linarith

end Choice

end KacSpinGlass.Limit
