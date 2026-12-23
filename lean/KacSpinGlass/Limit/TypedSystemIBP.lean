-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedParts
public import KacSpinGlass.Limit.TypedSystemArrays

/-!
# The signed limit system: Gaussian integration by parts

For fixed signs `e` the formula `typed_ibp` is applied to the test function `F ∘ signPair e` and to
`g ∘ signMap e`, where `signMap e` multiplies the coordinate `l` by the sign of the label `l`; the
signs of the entries of the arrays and of the fields then cancel. Integrating over the signs gives
`tsgn_ibp`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! ## The signs of the coordinates -/

section SignMap

variable {I : Finset TLabel} (e : TLabel → Bool)

/-- Multiplication of the coordinate `l` by the sign of `l`. -/
noncomputable def signMap (I : Finset TLabel) (e : TLabel → Bool) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun l => spin (e l) • ContinuousLinearMap.proj (R := ℝ) l

theorem signMap_apply (y : I → ℝ) (l : I) : signMap I e y l = spin (e l) * y l := rfl

theorem signMap_single (l : I) :
    signMap I e (Pi.single l 1) = spin (e l) • (Pi.single l 1 : I → ℝ) := by
  funext l'
  rw [signMap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : l' = l
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem norm_signMap_le : ‖signMap I e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun l => ?_
  rw [signMap_apply, norm_mul, Real.norm_eq_abs, abs_spin_eq_one, one_mul]
  exact norm_le_pi_norm y l

variable {g : (I → ℝ) → ℝ}

theorem fderiv_comp_signMap (hg : ContDiff ℝ 1 g) (y : I → ℝ) :
    fderiv ℝ (fun y => g (signMap I e y)) y = (fderiv ℝ g (signMap I e y)).comp (signMap I e) :=
  ((hg.differentiable one_ne_zero _).hasFDerivAt.comp y (signMap I e).hasFDerivAt).fderiv

theorem fderiv_comp_signMap_single (hg : ContDiff ℝ 1 g) (y : I → ℝ) (l : I) :
    fderiv ℝ (fun y => g (signMap I e y)) y (Pi.single l 1) =
      spin (e l) * fderiv ℝ g (signMap I e y) (Pi.single l 1) := by
  rw [fderiv_comp_signMap e hg, ContinuousLinearMap.comp_apply, signMap_single, map_smul,
    smul_eq_mul]

theorem comp_signMap_bound (hg : ContDiff ℝ 1 g) {C c : ℝ}
    (h : ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) (y : I → ℝ) :
    |g (signMap I e y)| + ‖fderiv ℝ (fun y => g (signMap I e y)) y‖ ≤
      C * Real.exp (c * ∑ l, |y l|) := by
  have h1 := h (signMap I e y)
  simp_rw [signMap_apply, abs_mul, abs_spin_eq_one, one_mul] at h1
  refine (add_le_add le_rfl ?_).trans h1
  rw [fderiv_comp_signMap e hg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_signMap_le e))

theorem onBlock_signPair {F : TArr × TArr → ℝ} (hI : OnBlock I F) (c : ℝ) :
    OnBlock I fun R => c * F (signPair e R) := by
  intro R R' h
  refine congrArg _ (hI _ _ fun l hl l' hl' => ?_)
  obtain ⟨h1, h2⟩ := h l hl l' hl'
  simp only [signPair, signArr, h1, h2, and_self]

theorem diagQ_signArr (Q : Bool → ℝ) (R : TArr) (l l' : TLabel) :
    diagQ Q (signArr e R) l l' = spin (e l) * spin (e l') * diagQ Q R l l' := by
  unfold diagQ signArr
  split_ifs with h
  · rw [← h, spin_mul_self, one_mul]
  · rfl

end SignMap

/-! ## The two sides of the formula -/

section Sides

variable (β Q : Bool → ℝ) {I : Finset TLabel} (l₀ : TLabel) (N : Bool → ℕ) (g : (I → ℝ) → ℝ)

/-- The right side of the formula, as a function of the first array `R`, of the fields `y` of the
labels in `I` and of the magnetizations `m`. -/
noncomputable def ibpSide (R : TArr) (y : I → ℝ) (m : TLabel → ℝ) : ℝ :=
  (∑ l : I, β l₀.1 * β l.1.1 * diagQ Q R l₀ l *
      (fderiv ℝ g y (Pi.single l 1) + g y * m l)) -
    g y * ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) *
      (β l₀.1 * β b * R l₀ (b, N b) * m (b, N b))

variable {g}

/-- The signs cancel. -/
theorem ibpSide_sign (hg : ContDiff ℝ 1 g) (e : TLabel → Bool) (R : TArr) (y : I → ℝ)
    (m : TLabel → ℝ) :
    spin (e l₀) * ibpSide β Q l₀ N (fun y => g (signMap I e y)) R y m =
      ibpSide β Q l₀ N g (signArr e R) (signMap I e y) fun l => spin (e l) * m l := by
  unfold ibpSide
  rw [mul_sub, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun l _ => ?_) ?_
  · rw [fderiv_comp_signMap_single e hg, diagQ_signArr]
    linear_combination (-(spin (e l₀) * β l₀.1 * β l.1.1 * diagQ Q R l₀ l *
      g (signMap I e y) * m l)) * spin_mul_self (e l)
  · rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    unfold signArr
    linear_combination (-(spin (e l₀) * ((I.filter fun l => l.1 = b).card : ℝ) *
      (β l₀.1 * β b * R l₀ (b, N b) * m (b, N b)))) * spin_mul_self (e (b, N b))

/-- A bound for the right side by the exponential bound of `g`. -/
theorem abs_ibpSide_le {R : TArr} (hR : ∀ l l', |R l l'| ≤ 1) {m : TLabel → ℝ}
    (hm : ∀ l, |m l| ≤ 1) {y : I → ℝ} {A : ℝ} (hA : |g y| + ‖fderiv ℝ g y‖ ≤ A) :
    |ibpSide β Q l₀ N g R y m| ≤
      ((∑ l : I, |β l₀.1 * β l.1.1| * (1 + |Q false| + |Q true|)) +
        ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * |β l₀.1 * β b|) * A := by
  have hA0 : 0 ≤ A := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans hA
  have hgA : |g y| ≤ A := (le_add_of_nonneg_right (norm_nonneg _)).trans hA
  have hd (l l' : TLabel) : |diagQ Q R l l'| ≤ 1 + |Q false| + |Q true| := by
    unfold diagQ
    split_ifs
    · cases l.1
      · linarith [abs_nonneg (Q true)]
      · linarith [abs_nonneg (Q false)]
    · linarith [hR l l', abs_nonneg (Q true), abs_nonneg (Q false)]
  have h1 (l : I) : |fderiv ℝ g y (Pi.single l 1) + g y * m l| ≤ A := by
    have h2 : |fderiv ℝ g y (Pi.single l 1)| ≤ ‖fderiv ℝ g y‖ := by
      refine ((fderiv ℝ g y).le_opNorm _).trans_eq ?_
      rw [Pi.norm_single, norm_one, mul_one]
    have h3 : |g y * m l| ≤ |g y| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hm l)
    linarith [abs_add_le (fderiv ℝ g y (Pi.single l 1)) (g y * m l)]
  unfold ibpSide
  rw [add_mul, Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _)) (h1 l) (abs_nonneg _)
      (by positivity)
  · rw [abs_mul, mul_comm]
    refine mul_le_mul ?_ hgA (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, Nat.abs_cast, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) (hm _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hR _ _))

theorem measurable_ibpSide (hg : ContDiff ℝ 1 g) {Z : Type*} [MeasurableSpace Z]
    {R : Z → TArr} {y : Z → I → ℝ} {m : Z → TLabel → ℝ} (hR : Measurable R) (hy : Measurable y)
    (hm : Measurable m) : Measurable fun s => ibpSide β Q l₀ N g (R s) (y s) (m s) := by
  have h1 : Measurable fun s => g (y s) := hg.continuous.measurable.comp hy
  have h2 (l : I) : Measurable fun s => fderiv ℝ g (y s) (Pi.single l 1) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.comp hy
  have h3 (l l' : TLabel) : Measurable fun s => R s l l' :=
    (show Measurable fun R : TArr => R l l' by fun_prop).comp hR
  have h4 (l l' : TLabel) : Measurable fun s => diagQ Q (R s) l l' := by
    unfold diagQ
    split_ifs
    · exact measurable_const
    · exact h3 l l'
  have h5 (l : TLabel) : Measurable fun s => m s l := (measurable_pi_apply l).comp hm
  unfold ibpSide
  refine (Finset.measurable_fun_sum _ fun l _ => ((h4 _ _).const_mul _).mul
    ((h2 l).add (h1.mul (h5 _)))).sub (h1.mul (Finset.measurable_fun_sum _ fun b _ =>
      ((((h3 _ _).const_mul _).mul (h5 _)).const_mul _)))

end Sides

/-! ## Integrability -/

section Integrable

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ}

/-- A bounded test times a weight with an exponential bound in the fields is integrable. -/
theorem tsgn_integrable_exp (hz : IsGaussField 1 γ z)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hB : ∃ B, ∀ R, |F R| ≤ B) {w : TSys Ω₀ Γ E → ℝ} (hw : Measurable w) (I : Finset TLabel)
    {K c : ℝ} (hK : ∀ᵐ s ∂tsgnLaw G β z hz.meas Q₀ γ,
      |w s| ≤ K * Real.exp (c * ∑ l ∈ I, |tsgnY β z s l|)) :
    Integrable (fun s => F (tsgnXU s) * w s) (tsgnLaw G β z hz.meas Q₀ γ) := by
  obtain ⟨B, hB⟩ := hB
  refine ((tsgn_exp (G := G) (β := β) (Q₀ := Q₀) hz hG c I).const_mul (B * K)).mono'
    ((hF.comp measurable_tsgnXU).mul hw).aestronglyMeasurable ?_
  filter_upwards [hK] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul (hB _) hs (abs_nonneg _) ((abs_nonneg _).trans (hB (tsgnXU s)))

end Integrable

/-! ## The formula -/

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

include hs h hG hz hlim

/-- The formula for fixed signs. -/
theorem tsgn_ibp_fixed (I : Finset TLabel) {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hB : ∃ B, ∀ R, |F R| ≤ B) (hI : OnBlock I F) {g : (I → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgb : ∃ C c : ℝ, ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|))
    (e : TLabel → Bool) :
    typedMean β G Q₀ γ z (fun q v => F (tsgnXU (e, (q, v))) *
        (tsgnY β z (e, (q, v)) l₀ * g fun l => tsgnY β z (e, (q, v)) l)) =
      typedMean β G Q₀ γ z fun q v => F (tsgnXU (e, (q, v))) *
        ibpSide β Q l₀ N g (tsgnXU (e, (q, v))).1 (fun l => tsgnY β z (e, (q, v)) l)
          (tsgnM β z (e, (q, v))) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨C, c, hgb⟩ := hgb
  have h1 := typed_ibp hs h hG hz hlim I hl₀ hN
    (F := fun R => spin (e l₀) * F (signPair e R))
    ((hF.comp (measurable_signPair e)).const_mul _) ⟨B, fun R => by
      rw [abs_mul, abs_spin_eq_one, one_mul]; exact hB _⟩ (onBlock_signPair e hI _)
    (g := fun y => g (signMap I e y)) (hg.comp (signMap I e).contDiff)
    ⟨C, c, comp_signMap_bound e hg hgb⟩
  refine Eq.trans ?_ (h1.trans ?_)
  · congr 1
    funext q v
    change _ = spin (e l₀) * F (tsgnXU (e, (q, v))) * (β l₀.1 * z (tsample v l₀).1 q.2 *
      g fun l => tsgnY β z (e, (q, v)) l)
    simp only [tsgnY]
    ring
  · congr 1
    funext q v
    change spin (e l₀) * F (tsgnXU (e, (q, v))) * ibpSide β Q l₀ N (fun y => g (signMap I e y))
      (tgram Prod.fst v) (fun l => β l.1.1 * z (tsample v l).1 q.2) (typedMag β z q v) = _
    rw [mul_right_comm, ibpSide_sign β Q l₀ N hg, mul_comm]
    rfl

/-- **Gaussian integration by parts** for the field of the label `l₀`. -/
theorem tsgn_ibp (I : Finset TLabel) {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hB : ∃ B, ∀ R, |F R| ≤ B) (hI : OnBlock I F) {g : (I → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgb : ∃ C c : ℝ, ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) :
    ∫ s, F (tsgnXU s) * (tsgnY β z s l₀ * g fun l => tsgnY β z s l)
        ∂tsgnLaw G β z hz.meas Q₀ γ =
      ∫ s, F (tsgnXU s) * ibpSide β Q l₀ N g (tsgnXU s).1 (fun l => tsgnY β z s l)
        (tsgnM β z s) ∂tsgnLaw G β z hz.meas Q₀ γ := by
  have := hz.prob
  have hY : Measurable fun (s : TSys Ω₀ Γ HilbertSeq) (l : I) => tsgnY β z s l :=
    Measurable.of_eval fun l => measurable_tsgnY hz.meas l.1
  obtain ⟨C, c, hC⟩ := hgb
  have hC' (s : TSys Ω₀ Γ HilbertSeq) := hC fun l : I => tsgnY β z s l
  have hsum (s : TSys Ω₀ Γ HilbertSeq) :
      ∑ l : I, |tsgnY β z s l| = ∑ l ∈ I, |tsgnY β z s l| :=
    Finset.sum_coe_sort I fun l => |tsgnY β z s l|
  simp_rw [hsum] at hC'
  refine tsgn_integral_congr hz.meas ?_ ?_
    (tsgn_ibp_fixed hs h hG hz hlim I hl₀ hN hF hB hI hg ⟨C, c, hC⟩)
  · refine tsgn_integrable_exp hz hG hF hB ((measurable_tsgnY hz.meas l₀).mul
      (hg.continuous.measurable.comp hY)) I (K := C) (c := 1 + c) (ae_of_all _ fun s => ?_)
    have h1 : |tsgnY β z s l₀| ≤ Real.exp (∑ l ∈ I, |tsgnY β z s l|) :=
      (Finset.single_le_sum (f := fun l => |tsgnY β z s l|) (fun _ _ => abs_nonneg _) hl₀).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have h2 := (le_add_of_nonneg_right (norm_nonneg _)).trans (hC' s)
    calc |tsgnY β z s l₀ * g fun l => tsgnY β z s l|
        ≤ Real.exp (∑ l ∈ I, |tsgnY β z s l|) *
            (C * Real.exp (c * ∑ l ∈ I, |tsgnY β z s l|)) := by
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  · refine tsgn_integrable_exp hz hG hF hB (measurable_ibpSide β Q l₀ N hg
      (measurable_fst.comp measurable_tsgnXU) hY (measurable_tsgnM hz.meas)) I
      (K := ((∑ l : I, |β l₀.1 * β l.1.1| * (1 + |Q false| + |Q true|)) +
        ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * |β l₀.1 * β b|) * C) (c := c) ?_
    filter_upwards [tsgn_abs_le hz.meas hG] with s hs
    rw [mul_assoc]
    exact abs_ibpSide_le β Q l₀ N (fun l l' => (hs l l').1)
      (fun l => (abs_tsgnM_lt β z s l).le) (hC' s)

end System

end KacSpinGlass.Limit
