-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentity
public import KacSpinGlass.Limit.TwoTempLabels

/-!
# Two temperatures: symmetries, bounds, and the overlaps of three labels of the same type

Almost sure properties of the two arrays are invariant under permutations of the labels of each type
and under the flip of a label. All entries are at most `1`, and the entries of two labels of type
`a` are at most `Q a`. For three labels of the same type with one positive overlap `r`, the other
two overlaps are equal, or they have the same sign and the smaller absolute value is `r`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## Symmetries -/

/-- The array with the labels of each type permuted. -/
def relabelT (σ : Bool → Equiv.Perm ℕ) (R : TArr × TArr) : TArr × TArr :=
  (fun l l' => R.1 (tperm σ l) (tperm σ l'), fun l l' => R.2 (tperm σ l) (tperm σ l'))

/-- The array with the signs `e`. -/
def signT (e : TLabel → ℝ) (R : TArr × TArr) : TArr × TArr :=
  (fun l l' => e l * e l' * R.1 l l', fun l l' => e l * e l' * R.2 l l')

@[fun_prop]
theorem measurable_tentry₁ (l l' : TLabel) : Measurable fun R : TArr × TArr => R.1 l l' :=
  (measurable_pi_apply l').comp ((measurable_pi_apply l).comp measurable_fst)

@[fun_prop]
theorem measurable_tentry₂ (l l' : TLabel) : Measurable fun R : TArr × TArr => R.2 l l' :=
  (measurable_pi_apply l').comp ((measurable_pi_apply l).comp measurable_snd)

theorem measurable_relabelT (σ : Bool → Equiv.Perm ℕ) : Measurable (relabelT σ) := by
  refine Measurable.prodMk ?_ ?_ <;>
    exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => by
      first | exact measurable_tentry₁ _ _ | exact measurable_tentry₂ _ _

theorem measurable_signT (e : TLabel → ℝ) : Measurable (signT e) := by
  refine Measurable.prodMk ?_ ?_ <;>
    exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => by
      first
        | exact (measurable_tentry₁ _ _).const_mul _
        | exact (measurable_tentry₂ _ _).const_mul _

theorem TwoTemp.measXU (h : TwoTemp β μ Q c₁ P X U M) : Measurable fun s => (X s, U s) :=
  h.measX.prodMk h.measU

theorem TwoTemp.map_relabel (h : TwoTemp β μ Q c₁ P X U M) (σ : Bool → Equiv.Perm ℕ) :
    P.map (fun s => relabelT σ (X s, U s)) = P.map fun s => (X s, U s) := by
  have hM : Measurable fun s => fun l => M s (tperm σ l) :=
    measurable_pi_iff.2 fun l => (measurable_pi_apply _).comp h.measM
  have key := congrArg (Measure.map Prod.fst) (h.exch σ)
  rw [Measure.map_map measurable_fst (h.measXU.prodMk h.measM)] at key
  have h2 := Measure.map_map (μ := P) measurable_fst
    (((measurable_relabelT σ).comp h.measXU).prodMk hM)
  exact h2.symm.trans key

theorem TwoTemp.map_sign (h : TwoTemp β μ Q c₁ P X U M) (l₀ : TLabel) :
    P.map (fun s => signT (fun l => if l = l₀ then -1 else 1) (X s, U s))
      = P.map fun s => (X s, U s) := by
  set e : TLabel → ℝ := fun l => if l = l₀ then -1 else 1 with he
  have hM : Measurable fun s => fun l => e l * M s l :=
    measurable_pi_iff.2 fun l => ((measurable_pi_apply l).comp h.measM).const_mul _
  have key := congrArg (Measure.map Prod.fst) (h.flip l₀ e fun l => rfl)
  rw [Measure.map_map measurable_fst (h.measXU.prodMk h.measM)] at key
  have h2 := Measure.map_map (μ := P) measurable_fst
    (((measurable_signT e).comp h.measXU).prodMk hM)
  exact h2.symm.trans key

theorem ae_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {f g : S → Ω} (hf : Measurable f)
    (hg : Measurable g) (hfg : P.map f = P.map g) {p : Ω → Prop} (hp : MeasurableSet {R | p R})
    (h : ∀ᵐ s ∂P, p (g s)) : ∀ᵐ s ∂P, p (f s) := by
  have h1 := (ae_map_iff hg.aemeasurable hp).2 h
  rw [← hfg] at h1
  exact (ae_map_iff hf.aemeasurable hp).1 h1

theorem TwoTemp.ae_relabel (h : TwoTemp β μ Q c₁ P X U M) (σ : Bool → Equiv.Perm ℕ)
    {p : TArr × TArr → Prop} (hp : MeasurableSet {R | p R}) (hP : ∀ᵐ s ∂P, p (X s, U s)) :
    ∀ᵐ s ∂P, p (relabelT σ (X s, U s)) :=
  ae_of_map_eq ((measurable_relabelT σ).comp h.measXU) h.measXU (h.map_relabel σ) hp hP

theorem TwoTemp.ae_sign (h : TwoTemp β μ Q c₁ P X U M) (l₀ : TLabel)
    {p : TArr × TArr → Prop} (hp : MeasurableSet {R | p R}) (hP : ∀ᵐ s ∂P, p (X s, U s)) :
    ∀ᵐ s ∂P, p (signT (fun l => if l = l₀ then -1 else 1) (X s, U s)) :=
  ae_of_map_eq ((measurable_signT _).comp h.measXU) h.measXU (h.map_sign l₀) hp hP

theorem TwoTemp.integral_relabel (h : TwoTemp β μ Q c₁ P X U M) (σ : Bool → Equiv.Perm ℕ)
    {F : TArr × TArr → ℝ} (hF : Measurable F) :
    ∫ s, F (relabelT σ (X s, U s)) ∂P = ∫ s, F (X s, U s) ∂P := by
  rw [← integral_map (φ := fun s => relabelT σ (X s, U s))
    ((measurable_relabelT σ).comp h.measXU).aemeasurable hF.aestronglyMeasurable,
    h.map_relabel σ, integral_map h.measXU.aemeasurable hF.aestronglyMeasurable]

theorem not_ne_type (a : Bool) : (!a) ≠ a := by cases a <;> decide

/-- A permutation with prescribed values at `0` and `1`. -/
theorem exists_perm_two {i j : ℕ} (hij : i ≠ j) : ∃ σ : Equiv.Perm ℕ, σ 0 = i ∧ σ 1 = j := by
  refine ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hij
    have h1 : Equiv.swap 0 i 0 = Equiv.swap 0 i 1 := by rw [Equiv.swap_apply_left]; exact h
    exact zero_ne_one ((Equiv.swap 0 i).injective h1)
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-! ## Bounds -/

theorem IsTKer.abs_entry_le_one {R : TArr} (h : IsTKer R) (hs : ∀ l l', R l l' = R l' l)
    (hd : ∀ l, R l l = 1) (l l' : TLabel) : |R l l'| ≤ 1 := by
  by_cases hl : l = l'
  · rw [hl, hd, abs_one]
  have key : ∀ t : ℝ, 0 ≤ 1 + 2 * t * R l l' + t ^ 2 := by
    intro t
    have h1 := h {l, l'} fun k => if k = l then 1 else t
    rw [Finset.sum_pair hl, Finset.sum_pair hl, Finset.sum_pair hl] at h1
    simp only [ite_true, ite_eq_right (Ne.symm hl), hd, hs l' l] at h1
    linarith
  rw [_root_.abs_le]
  constructor
  · linarith [key 1]
  · linarith [key (-1)]

theorem TwoTemp.entry_le (h : TwoTemp β μ Q c₁ P X U M) :
    ∀ᵐ s ∂P, ∀ l l', |X s l l'| ≤ 1 ∧ |U s l l'| ≤ 1 := by
  filter_upwards [h.kerX, h.kerU] with s h1 h2 l l'
  exact ⟨h1.abs_entry_le_one (h.symmX s) (h.diagX s) l l', h2.abs_entry_le_one (h.symmU s)
      (h.diagU s) l l'⟩

theorem abs_diagQ_entry_le (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {R : TArr} {l l' : TLabel}
    (h : |R l l'| ≤ 1) : |diagQ Q R l l'| ≤ 1 := by
  unfold diagQ
  split_ifs
  · rw [abs_of_pos (hQ _).1]
    exact (hQ _).2.le
  · exact h

/-- The overlap of the labels `0, 1` of type `a` is at most `Q a`. -/
theorem TwoTemp.ref_le (h : TwoTemp β μ Q c₁ P X U M) (a : Bool)
    (hμQ : ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, |X s (a, 0) (a, 1)| ≤ Q a := by
  have := h.prob
  have hm : Measurable fun s => |X s (a, 0) (a, 1)| :=
    continuous_abs.measurable.comp ((measurable_tentry₁ (a, 0) (a, 1)).comp h.measXU)
  have key := (h.cascade a).gg 1 le_rfl (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    ((Ioi (Q a)).indicator 1) (measurable_one.indicator measurableSet_Ioi)
    ⟨1, fun x => by by_cases hx : x ∈ Ioi (Q a) <;> simp [hx]⟩
  have h0 : ∫ t, (Ioi (Q a)).indicator (1 : ℝ → ℝ) t ∂μ a = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hμQ] with t ht
    exact indicator_of_notMem (by simpa using ht.2) _
  simp only [h0, Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, add_zero,
    integral_zero, sameType] at key
  have hset : MeasurableSet {s | Q a < |X s (a, 0) (a, 1)|} := measurableSet_lt measurable_const hm
  have h1 : (fun s => (Ioi (Q a)).indicator (1 : ℝ → ℝ) |X s (a, 0) (a, 1)|)
      = {s | Q a < |X s (a, 0) (a, 1)|}.indicator 1 := by
    ext s
    simp only [indicator, mem_Ioi, mem_ofPred_eq, Pi.one_apply]
  rw [h1, integral_indicator_one hset, measureReal_eq_zero_iff] at key
  have h2 : ∀ᵐ s ∂P, s ∉ {s | Q a < |X s (a, 0) (a, 1)|} := measure_eq_zero_iff_ae_notMem.1 key
  filter_upwards [h2] with s hs
  exact not_lt.1 hs

/-- The overlaps of two labels of type `a` are at most `Q a`. -/
theorem TwoTemp.same_le (h : TwoTemp β μ Q c₁ P X U M) (a : Bool)
    (hμQ : ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, ∀ i j : ℕ, i ≠ j → |X s (a, i) (a, j)| ≤ Q a := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun hij => ?_
  obtain ⟨σ, h0, h1⟩ := exists_perm_two hij
  have hp : MeasurableSet {R : TArr × TArr | |R.1 (a, 0) (a, 1)| ≤ Q a} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_tentry₁ _ _)) measurable_const
  filter_upwards [h.ae_relabel (fun _ => σ) hp (h.ref_le a hμQ)] with s hs
  simpa only [relabelT, tperm, h0, h1] using hs

/-! ## Three labels of the same type -/

/-- The possible overlaps `x, y` of a label with two references with the overlap `r`. -/
def RefPair (K r x y : ℝ) : Prop :=
  x = y ∨ (0 < x * y ∧ min |x| |y| = r ∧ |x| ≤ K ∧ |y| ≤ K)

theorem refPair_of {K r x y : ℝ} (hr : 0 < r) (hx : |x| ≤ K) (hy : |y| ≤ K)
    (h1 : min |r| |x| ≤ |y|) (h2 : min |r| |y| ≤ |x|) (h3 : min |x| |y| ≤ |r|)
    (hs : x ≠ 0 → SignType.sign y = SignType.sign x) (hs' : y ≠ 0 → x ≠ 0) : RefPair K r x y := by
  rw [abs_of_pos hr] at h1 h2 h3
  by_cases hx0 : x = 0
  · left
    by_contra hne
    exact hs' (fun hy0 => hne (hx0.trans hy0.symm)) hx0
  have hsg := hs hx0
  have hy0 : y ≠ 0 := fun hy0 => by
    rw [hy0, sign_zero] at hsg
    exact hx0 (sign_eq_zero_iff.1 hsg.symm)
  have hxy : 0 < x * y := by
    rcases lt_or_gt_of_ne hx0 with hx1 | hx1
    · rw [sign_neg hx1] at hsg
      exact mul_pos_of_neg_of_neg hx1 (sign_eq_neg_one_iff.1 hsg)
    · rw [sign_pos hx1] at hsg
      exact mul_pos hx1 (sign_eq_one_iff.1 hsg)
  rcases lt_trichotomy |x| |y| with hlt | heq | hlt
  · refine Or.inr ⟨hxy, ?_, hx, hy⟩
    rw [min_eq_left hlt.le] at h3 ⊢
    refine le_antisymm h3 ?_
    rcases min_le_iff.1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 hlt)
  · left
    rcases abs_eq_abs.1 heq with h4 | h4
    · exact h4
    · rw [h4] at hxy
      nlinarith [sq_nonneg y]
  · refine Or.inr ⟨hxy, ?_, hx, hy⟩
    rw [min_eq_right hlt.le] at h3 ⊢
    refine le_antisymm h3 ?_
    rcases min_le_iff.1 h1 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 hlt)

theorem refPair_left {K r : ℝ} (hr : 0 < r) (hK : r ≤ K) : RefPair K r K r := by
  have h1 : 0 < K := hr.trans_le hK
  refine Or.inr ⟨mul_pos h1 hr, ?_, ?_, ?_⟩ <;> simp [abs_of_pos h1, abs_of_pos hr, hK]

theorem refPair_right {K r : ℝ} (hr : 0 < r) (hK : r ≤ K) : RefPair K r r K := by
  have h1 : 0 < K := hr.trans_le hK
  refine Or.inr ⟨mul_pos hr h1, ?_, ?_, ?_⟩ <;> simp [abs_of_pos h1, abs_of_pos hr, hK]

/-- The overlaps of the references and of the label `2` of type `a` with the references. -/
theorem TwoTemp.refPair (h : TwoTemp β μ Q c₁ P X U M) (a : Bool)
    (hμQ : ∀ᵐ t ∂μ a, t ∈ Icc 0 (Q a)) :
    ∀ᵐ s ∂P, 0 < X s (a, 0) (a, 1) → X s (a, 0) (a, 1) ≤ Q a ∧
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel),
        RefPair (Q a) (X s (a, 0) (a, 1)) (diagQ Q (X s) (a, 0) l) (diagQ Q (X s) (a, 1) l) ∧
        diagQ Q (U s) (a, 0) l = diagQ Q (X s) (a, 0) l := by
  filter_upwards [h.same_le a hμQ, (h.cascade a).ultra, (h.cascade a).sign, h.same]
    with s hle hu hsg hsame hr
  have hrQ : X s (a, 0) (a, 1) ≤ Q a := (le_abs_self _).trans (hle 0 1 (by decide))
  have hsy : ∀ i j, X s (a, i) (a, j) = X s (a, j) (a, i) := fun i j => h.symmX s _ _
  refine ⟨hrQ, fun l hl => ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp only [diagQ, ite_true, Prod.mk.injEq, one_ne_zero, and_false, ite_false, hsy 1 0]
      exact refPair_left hr hrQ
    · simp only [diagQ, ite_true, Prod.mk.injEq, zero_ne_one, and_false, ite_false]
      exact refPair_right hr hrQ
    · have h02 : ((a, 0) : TLabel) ≠ (a, 2) := by simp
      have h12 : ((a, 1) : TLabel) ≠ (a, 2) := by simp
      simp only [diagQ, ite_eq_right h02, ite_eq_right h12]
      have hu1 := hu 0 1 2 (by decide) (by decide) (by decide)
      have hu2 := hu 1 0 2 (by decide) (by decide) (by decide)
      have hu3 := hu 2 0 1 (by decide) (by decide) (by decide)
      simp only [sameType, hsy 1 0, hsy 2 0, hsy 2 1] at hu1 hu2 hu3
      refine refPair_of hr (hle 0 2 (by decide)) (hle 1 2 (by decide)) hu1 hu2 hu3 ?_ ?_
      · intro hx
        have h4 := (hsg 0 1 2 (by decide) (by decide) (by decide) hr.ne' hx).2
        simpa only [sameType, sign_pos hr, one_mul] using h4
      · intro hy
        have hr' : X s (a, 1) (a, 0) ≠ 0 := by rw [hsy 1 0]; exact hr.ne'
        exact (hsg 1 0 2 (by decide) (by decide) (by decide) hr' hy).1
  · unfold diagQ
    split_ifs with h0
    · rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> exact hsame _ _ _

/-- Every interval `[0, ε)` has positive mass. -/
theorem mass_near_zero {ρ : Measure ℝ} {K : ℝ} (hK : 0 < K) (hs : ρ.support = Icc 0 K)
    (hρ : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {ε : ℝ} (hε : 0 < ε) : 0 < ρ (Ico 0 ε) := by
  have h0 : (0 : ℝ) ∈ ρ.support := by rw [hs]; exact ⟨le_rfl, hK.le⟩
  have h1 : 0 < ρ (Ioo (-ε) ε) :=
    (Measure.mem_support_iff_forall _).1 h0 _ (Ioo_mem_nhds (by linarith) hε)
  refine h1.trans_le (measure_mono_ae ?_)
  filter_upwards [hρ] with t ht h2
  exact ⟨ht.1, h2.2⟩

/-- Every interval `[p, q)` inside `[0, K]` has positive mass. -/
theorem mass_interval {ρ : Measure ℝ} {K p q : ℝ} (hs : ρ.support = Icc 0 K) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ K) : 0 < ρ (Ico p q) := by
  have h0 : (p + q) / 2 ∈ ρ.support := by rw [hs]; constructor <;> linarith
  have h1 : 0 < ρ (Ioo p q) :=
    (Measure.mem_support_iff_forall _).1 h0 _ (Ioo_mem_nhds (by linarith) (by linarith))
  exact h1.trans_le (measure_mono Ioo_subset_Ico_self)

end KacSpinGlass.Limit
