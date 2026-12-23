-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedMomentsPairs

/-!
# Two temperatures: almost sure facts on the limit system

The samples lie in the unit ball and their first coordinates on the spheres of radius `√(Q a)`, the
two arrays agree for labels of equal types (`tmom_ae_same`), and the magnetizations of the labels of
one type satisfy the hypotheses of the pair estimate: `tmom_oneTypeMag`, `tmom_ae_nearGroups` and
`tmom_twoGroupBound`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

section System

variable {β Q q2 : Bool → ℝ} {μ : Bool → Measure ℝ} {Cons : Bool → Set Construction}
  {c₁ : Bool → ℕ → ℝ → ℝ} {c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ} {nu : Bool → ℝ → Measure ℝ}
  {pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)} {C : Bool → ℝ → ℝ → ℝ → ℝ}
  (hs : ChaosScalars β Q q2 μ Cons c₁ c₂ nu pair C)
  {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x)
  {Ω₀ Γ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {G : Bool → Kernel Ω₀ (HilbertSeq × HilbertSeq)}
  [∀ a, IsMarkovKernel (G a)] (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) {γ : Measure Γ}
  {z : HilbertSeq → Γ → ℝ} (hz : IsGaussField 1 γ z) (hlim : IsTypedLimit β J D x G Q₀ γ z)

include hG in
theorem tmom_ae_ball [IsProbabilityMeasure γ] : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ l,
    ‖(tsample p.2 l).1‖ ≤ 1 ∧ ‖(tsample p.2 l).2‖ ≤ 1 :=
  tmom_ae_label (C := fun _ w => ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1)
    (fun _ => (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)) fun a => ae_of_all _ (hG a)

theorem tmom_gram_abs_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E × E → E} {v : ℕ → (E × E) × (E × E)} (hv : ∀ l, ‖f (tsample v l)‖ ≤ 1) (l l' : TLabel) :
    |tgram f v l l'| ≤ 1 := by
  unfold tgram
  split_ifs
  · simp
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hv l) (hv l') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

include hG in
theorem tmom_ae_bound [IsProbabilityMeasure γ] : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ l l',
    |(tmomArr p.2).1 l l'| ≤ 1 ∧ |(tmomArr p.2).2 l l'| ≤ 1 := by
  filter_upwards [tmom_ae_ball hG hz] with p hp l l'
  exact ⟨tmom_gram_abs_le (fun l => (hp l).1) l l', tmom_gram_abs_le (fun l => (hp l).2) l l'⟩

theorem tmom_measurable_entry (l l' : TLabel) :
    Measurable (fun R : TArr × TArr => R.1 l l') ∧ Measurable fun R : TArr × TArr => R.2 l l' :=
  ⟨by fun_prop, by fun_prop⟩

include hs h hG hlim

theorem tmom_ae_sphere [IsProbabilityMeasure γ] : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ l : TLabel,
    ‖(tsample p.2 l).1‖ ^ 2 = Q l.1 :=
  tmom_ae_label (C := fun a w => ‖w.1‖ ^ 2 = Q a)
    (fun _ => measurableSet_eq_fun (measurable_fst.norm.pow_const 2) measurable_const)
    fun a => (typed_sphere hs h hG hz hlim a).1

/-- The two arrays agree for labels of equal types. -/
theorem tmom_ae_same [IsProbabilityMeasure γ] : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ a i j,
    (tmomArr p.2).2 (a, i) (a, j) = (tmomArr p.2).1 (a, i) (a, j) := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  have h0 := (typed_same hs h hG hz hlim a).2.2.2 i j
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) ×
      (HilbertSeq × HilbertSeq)) =>
      |(tmomArr p.2).1 (a, i) (a, j) - (tmomArr p.2).2 (a, i) (a, j)| :=
    continuous_abs.measurable.comp
      (((tmom_measurable_entry _ _).1.sub (tmom_measurable_entry _ _).2).comp
        tmom_measurable_arr_snd)
  have hi : Integrable (fun p : (Ω₀ × Γ) × (ℕ → (HilbertSeq × HilbertSeq) ×
      (HilbertSeq × HilbertSeq)) => |(tmomArr p.2).1 (a, i) (a, j) -
        (tmomArr p.2).2 (a, i) (a, j)|) (tmomLaw β G Q₀ γ hz.meas) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (1 + 1) ?_
    filter_upwards [tmom_ae_bound hG hz] with p hp
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hp _ _).1 (hp _ _).2)
  have h1 := (tmom_mean_eq (hz := hz.meas) (f := fun _ v =>
    |(tmomArr v).1 (a, i) (a, j) - (tmomArr v).2 (a, i) (a, j)|) hi).symm.trans h0
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).1 h1
  filter_upwards [h2] with p hp
  exact (sub_eq_zero.1 (abs_eq_zero.1 hp)).symm

/-- The magnetizations of the labels of one type. -/
theorem tmom_oneTypeMag [IsProbabilityMeasure γ] (a : Bool) :
    OneTypeMag (tmomLaw β G Q₀ γ hz.meas) (rowArr (fun p => tmomArr p.2) a)
      (fun p n => typedMag β z p.1 p.2 (a, n)) (Q a) where
  measS := by
    have h1 : Measurable fun R : TArr × TArr => sameType a R.1 := by
      unfold sameType
      fun_prop
    exact h1.comp tmom_measurable_arr_snd
  meas n := tmom_measurable_mag hz.meas β _
  bound p n := tmom_abs_mag_le _ _ _ _ _
  boundS := (tmom_ae_bound hG hz).mono fun p hp i j => (hp _ _).1
  square A hA i := by
    classical
    exact tmom_square hs h hz hlim (tmom_ae_same hs h hG hz hlim)
      (fun a => ae_of_all _ fun ω => (hG a ω).mono fun _ hw => hw.1)
      (tmom_ae_sphere hs h hG hz hlim) a (typed_sphere hs h hG hz hlim a).2 i
      (Φ := fun S => if S ∈ A then 1 else 0) (Measurable.ite hA measurable_const measurable_const)
      ⟨1, fun S => by split_ifs <;> simp⟩
  site A hA i j hij := by
    classical
    let Φ : TArr × TArr → ℝ := fun R => if sameType a R.1 ∈ A then 1 else 0
    have hS : Measurable fun R : TArr × TArr => sameType a R.1 := by
      unfold sameType
      fun_prop
    have hΦ : Measurable Φ := Measurable.ite (hS hA) measurable_const measurable_const
    have hB (R : TArr × TArr) : |Φ R| ≤ 1 := by
      simp only [Φ]
      split_ifs <;> simp
    have hl : ((a, i) : TLabel) ≠ (a, j) := fun he => hij (congrArg Prod.snd he)
    have h1 := typed_site hs h hG hz hlim hΦ ⟨1, hB⟩ hl
    have i1 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz.meas) (C := 1) tmom_measurable_arr_snd
      ((tmom_measurable_mag hz.meas β (a, i)).mul
        (tmom_measurable_mag hz.meas β (a, j))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (tmom_abs_mag_le _ _ _ _ _)).trans
          (tmom_abs_mag_le _ _ _ _ _)) hΦ hB
    have i2 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz.meas) (C := 1) tmom_measurable_arr_snd
      ((tmom_measurable_entry (a, i) (a, j)).2.comp tmom_measurable_arr_snd).aestronglyMeasurable
      ((tmom_ae_bound hG hz).mono fun p hp => (hp _ _).2) hΦ hB
    have e1 := tmom_mean_eq (hz := hz.meas) (f := fun q v => Φ (tmomArr v) *
      (typedMag β z q v (a, i) * typedMag β z q v (a, j))) i1
    have e2 := tmom_mean_eq (hz := hz.meas) (f := fun _ v => Φ (tmomArr v) *
      (tmomArr v).2 (a, i) (a, j)) i2
    refine (e1.symm.trans (h1.trans e2)).trans (integral_congr_ae ?_)
    filter_upwards [tmom_ae_same hs h hG hz hlim] with p hp
    simp only [hp]
    rfl

/-- The overlaps of two different labels of one type are at most `Q a`. -/
theorem tmom_ae_row_le [IsProbabilityMeasure γ] (a : Bool) {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, |rowArr (fun p => tmomArr p.2) a p i j| ≤ Q a := by
  filter_upwards [tmom_ae_sphere hs h hG hz hlim] with p hp
  have h1 : ‖tmomOne a (p.2 i)‖ ^ 2 = Q a := hp (a, i)
  have h2 : ‖tmomOne a (p.2 j)‖ ^ 2 = Q a := hp (a, j)
  rw [rowArr, tmom_sameType_eq, gram_of_ne _ hij]
  have h3 := abs_real_inner_le_norm (tmomOne a (p.2 i)) (tmomOne a (p.2 j))
  nlinarith [sq_nonneg (‖tmomOne a (p.2 i)‖ - ‖tmomOne a (p.2 j)‖)]

/-- Almost surely there are groups of near labels. -/
theorem tmom_ae_nearGroups [IsProbabilityMeasure γ] (a : Bool) {i j : ℕ} (hij : i ≠ j) (k : ℕ) :
    ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ θ, 0 < θ →
      ∃ t, NearGroups (Q a) θ i j k (rowArr (fun p => tmomArr p.2) a p) t := by
  filter_upwards [tmom_ae_sphere hs h hG hz hlim, tmom_ae_ball hG hz, tmom_ae_near a]
    with p hp hb hn θ hθ
  rw [rowArr, tmom_sameType_eq]
  exact tmom_exists_near (fun n => (hb (a, n)).1) (fun n => hp (a, n)) hn hij k hθ

/-- The bound for two groups of labels of one type. -/
theorem tmom_twoGroupBound [IsProbabilityMeasure γ] (a : Bool) {k p q : ℕ} (hpq : 1 ≤ p + q)
    (hp : p ≤ k) (hq : q ≤ k) {r₀ : ℝ} (hr : |r₀| ≤ Q a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ TwoGroupBound (tmomLaw β G Q₀ γ hz.meas) (fun p => tmomArr p.2) a
      (fun p n => typedMag β z p.1 p.2 (a, n)) (Q a) k p q (c₂ a p q r₀ (Q a)) r₀ δ η := by
  have hκ := hs.two a k p q hpq hp hq r₀ (Q a) hr (hs.scal a).top_mem.2
  obtain ⟨η, hη, H⟩ := tmom_construction h hz.meas hlim (tmom_ae_same hs h hG hz hlim) a hκ
    (twoGroup_P0 k p q r₀ (Q a) (c₂ a p q r₀ (Q a))) hδ
  refine ⟨η, hη, fun t ht Φ hΦ hB h0 hcut => ?_⟩
  have h1 := H (fun i => t (groupIdx k i)) (ht.comp (groupIdx_injective k)) (fun _ => true) Φ hΦ hB
    h0 fun R hR i j hij => by
      have h2 := twoGroup_close (a := p) (b := q) (c := c₂ a p q r₀ (Q a)) (R := sameType a R.1)
        (hcut R hR).1 (hcut R hR).2 i j hij
      simpa [spin, sameType] using h2
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h3 : tmomProd β z a (twoSet k p q) (fun i => t (groupIdx k i)) (fun _ => true) w =
      groupProd p q fun y => typedMag β z w.1 w.2 (a, t y) := by
    rw [groupProd_eq, ← prod_twoSet hp fun y => typedMag β z w.1 w.2 (a, t y)]
    exact Finset.prod_congr rfl fun i _ => by simp [spin]
  change Φ (tmomArr w.2) * (_ - _) = Φ (tmomArr w.2) * (tmomProd β z a (twoSet k p q)
    (fun i => t (groupIdx k i)) (fun _ => true) w - c₂ a p q r₀ (Q a))
  rw [h3]

end System

end KacSpinGlass.Limit
