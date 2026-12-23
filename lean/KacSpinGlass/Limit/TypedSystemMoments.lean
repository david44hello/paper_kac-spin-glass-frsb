-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedMoments
public import KacSpinGlass.Limit.TypedSystemArrays

/-!
# The signed limit system: conditional moments of the magnetizations

The identities for `typedMean` hold for every fixed choice of the signs, applied to the test
function `Φ ∘ signPair e`; then the signs are integrated out.

* `tsgn_site`: the correlation of two spins is the entry of `U`.
* `tsgn_square`: the conditional second moment of a magnetization is `Q`.
* `tsgn_pairs`: the conditional moments of two magnetizations of the same type are functions of the
  overlap of the two labels.
* `tsgn_group`: one group of labels of the same type.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! ## Tools -/

section Tools

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]

/-- A bounded test times a bounded weight is integrable. -/
theorem tsgn_integrable_test {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    {w : TSys Ω₀ Γ E → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ᵐ s ∂tsgnLaw G β z hz Q₀ γ, |w s| ≤ C) :
    Integrable (fun s => Φ (tsgnXU s) * w s) (tsgnLaw G β z hz Q₀ γ) := by
  obtain ⟨B, hB⟩ := hB
  refine Integrable.of_bound ((hΦ.comp measurable_tsgnXU).mul hw).aestronglyMeasurable (B * C) ?_
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _) hs (abs_nonneg _) ((abs_nonneg _).trans (hB (tsgnXU s)))

include hz in
/-- `typedMean` depends only on the values of the function almost surely. -/
theorem typedMean_congr_ae {f g : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ}
    (h : ∀ᵐ p ∂tsysLaw G β z hz Q₀ γ, f p.1 p.2 = g p.1 p.2) :
    typedMean β G Q₀ γ z f = typedMean β G Q₀ γ z g := by
  unfold typedMean
  refine integral_congr_ae ?_
  have h1 := Measure.ae_ae_of_ae_compProd h
  filter_upwards [h1] with q hq
  rw [← tsysPair_apply G β z hz q]
  exact integral_congr_ae hq

/-- A property of one sample of type `a` holds for the samples of all labels of type `a`. -/
theorem tsysLaw_ae_label (a : Bool) {p : E × E → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, p w) :
    ∀ᵐ s ∂tsysLaw G β z hz Q₀ γ, ∀ i, p (tsample s.2 (a, i)) := by
  have h1 := sampleLaw_ae_all (P := Q₀.prod γ) (κ := tsysPair G β z hz)
    (p := fun _ (v : (E × E) × (E × E)) => p (if a then v.2 else v.1))
    (by
      have hm : Measurable fun q : (Ω₀ × Γ) × ((E × E) × (E × E)) =>
          if a then q.2.2 else q.2.1 := by
        split_ifs <;> fun_prop
      exact hm hp)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
      rw [tsysPair_apply]
      have h2 : ∀ᵐ w ∂typedTilt (G a) (β a) z q, p w := (tiltBy_ac _ _).ae_le hq
      have h3 (a : Bool) : IsProbabilityMeasure (typedTilt (G a) (β a) z q) :=
        inferInstanceAs (IsProbabilityMeasure (tsysKernel (G a) (β a) z hz q))
      cases a
      · exact Measure.quasiMeasurePreserving_fst.ae h2
      · exact Measure.quasiMeasurePreserving_snd.ae h2)
  exact h1

/-- On the sphere of radius `√Q` the overlaps are at most `Q`. -/
theorem tsysLaw_abs_le (a : Bool) {Q : ℝ} (h : ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, ‖w.1‖ ^ 2 = Q) :
    ∀ᵐ s ∂tsysLaw G β z hz Q₀ γ, ∀ i j : ℕ, i ≠ j →
      |tgram Prod.fst s.2 (a, i) (a, j)| ≤ Q := by
  have hm : MeasurableSet {w : E × E | ‖w.1‖ ^ 2 = Q} :=
    measurableSet_eq_fun (measurable_fst.norm.pow_const 2) measurable_const
  filter_upwards [tsysLaw_ae_label hz a hm h] with s hs i j hij
  have h1 : ((a, i) : TLabel) ≠ (a, j) := fun h => hij (congrArg Prod.snd h)
  rw [tgram, ite_eq_right h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 := hs i
  have h3 := hs j
  nlinarith [sq_nonneg (‖(tsample s.2 (a, i)).1‖ - ‖(tsample s.2 (a, j)).1‖)]

end Tools

theorem abs_mean_le_one {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf : ∀ w, |f w| ≤ 1) : |∫ w, f w ∂ρ| ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := 1) (ae_of_all _ hf)
  rwa [probReal_univ, mul_one] at h1

theorem abs_pow_mul_pow_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p q : ℕ) :
    |u ^ p * v ^ q| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg u) hu) (pow_le_one₀ (abs_nonneg v) hv)
    (pow_nonneg (abs_nonneg v) q) zero_le_one).trans_eq (one_mul 1)

/-- The law of the signs of two different labels. -/
theorem tcoinLaw_pair {l l' : TLabel} (hl : l ≠ l') :
    tcoinLaw.map (fun e (b : Bool) => e (if b then l' else l)) =
      Measure.pi fun _ : Bool => uniformOn (univ : Set Bool) := by
  have hi : Function.Injective fun b : Bool => if b then l' else l := by
    intro b c h
    cases b <;> cases c <;> simp_all
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : TLabel => uniformOn (univ : Set Bool)) hi

theorem spin_beq (b c : Bool) : spin (b == c) = spin b * spin c := by
  cases b <;> cases c <;> simp [spin]

/-! ## The identities -/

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

/-- **The site identity.** -/
theorem tsgn_site {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    {l l' : TLabel} (hl : l ≠ l') :
    ∫ s, Φ (tsgnXU s) * (tsgnM β z s l * tsgnM β z s l') ∂tsgnLaw G β z hz.meas Q₀ γ =
      ∫ s, Φ (tsgnXU s) * (tsgnXU s).2 l l' ∂tsgnLaw G β z hz.meas Q₀ γ := by
  have := hz.prob
  have hM := measurable_tsgnM (Ω₀ := Ω₀) (β := β) hz.meas
  have hU : Measurable fun s : TSys Ω₀ Γ HilbertSeq => (tsgnXU s).2 l l' :=
    (show Measurable fun R : TArr × TArr => R.2 l l' by fun_prop).comp measurable_tsgnXU
  refine tsgn_integral_congr hz.meas (tsgn_integrable_test hz.meas hΦ hB
    (((measurable_pi_apply l).comp hM).mul ((measurable_pi_apply l').comp hM)) (C := 1 * 1)
    (ae_of_all _ fun s => ?_)) (tsgn_integrable_test hz.meas hΦ hB hU (C := 1)
      ((tsgn_abs_le hz.meas hG).mono fun s hs => (hs l l').2)) fun e => ?_
  · rw [abs_mul]
    exact mul_le_mul (abs_tsgnM_lt β z s l).le (abs_tsgnM_lt β z s l').le (abs_nonneg _) zero_le_one
  · obtain ⟨B, hB⟩ := hB
    have h1 := typed_site hs h hG hz hlim
      (Φ := fun R => spin (e l) * spin (e l') * Φ (signPair e R))
      ((hΦ.comp (measurable_signPair e)).const_mul _) ⟨B, fun R => by
        rw [abs_mul, abs_mul, abs_spin_eq_one, abs_spin_eq_one, one_mul, one_mul]
        exact hB _⟩ hl
    refine Eq.trans ?_ (h1.trans ?_)
    · congr 1
      funext q v
      simp only [tsgnXU, tsgnM, tgrams]
      ring
    · congr 1
      funext q v
      simp only [tsgnXU, tgrams, signPair, signArr]
      ring

/-- The coefficient `c₂ a p q r (Q a)`, with `r` cut off at `±Q a`. -/
noncomputable def pairCoef (c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ) (Q : Bool → ℝ) (a : Bool) (p q : ℕ)
    (r : ℝ) : ℝ := c₂ a p q (max (-Q a) (min (Q a) r)) (Q a)

omit h hG hz hlim in
theorem pairCoef_arg (a : Bool) (r : ℝ) : |max (-Q a) (min (Q a) r)| ≤ Q a := by
  have hQ := (hs.scal a).top_mem.1.le
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit h hG hz hlim in
theorem continuous_pairCoef (a : Bool) {p q : ℕ} (hpq : 1 ≤ p + q) :
    Continuous (pairCoef c₂ Q a p q) := by
  have h1 : Continuous fun r : ℝ => (max (-Q a) (min (Q a) r), Q a) := by fun_prop
  exact (hs.cont_two a p q hpq).comp_continuous h1 fun r =>
    ⟨pairCoef_arg hs a r, (hs.scal a).top_mem.2⟩

omit h hG hz hlim in
theorem abs_pairCoef_le (a : Bool) {p q : ℕ} (hpq : 1 ≤ p + q) (r : ℝ) :
    |pairCoef c₂ Q a p q r| ≤ 1 := by
  have hQ : Q a ∈ Icc (Q a) 1 := ⟨le_rfl, (hs.scal a).top_mem.2⟩
  have hP := (hs.scal a).pair_prob (Q a) hQ _ (pairCoef_arg hs a r)
  rw [pairCoef, ← (hs.scal a).pair_moment (Q a) hQ _ (pairCoef_arg hs a r) p q hpq]
  exact abs_mean_le_one _ fun w => abs_pow_mul_pow_le (abs_tanh_le_one _) (abs_tanh_le_one _) p q

/-- The moments of two magnetizations of the same type, with the coefficient cut off. -/
theorem typed_pairs_coef {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    (a : Bool) {i j : ℕ} (hij : i ≠ j) {p q : ℕ} (hpq : 1 ≤ p + q) :
    typedMean β G Q₀ γ z (fun ω v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        (typedMag β z ω v (a, i) ^ p * typedMag β z ω v (a, j) ^ q))
      = typedMean β G Q₀ γ z fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v) *
        pairCoef c₂ Q a p q (tgram Prod.fst v (a, i) (a, j)) := by
  have := hz.prob
  refine (typed_pairs hs h hG hz hlim hΦ hB a hij hpq).trans (typedMean_congr_ae hz.meas ?_)
  filter_upwards [tsysLaw_abs_le hz.meas a (typed_sphere hs h hG hz hlim a).1] with s hs
  obtain ⟨h1, h2⟩ := abs_le.1 (hs i j hij)
  rw [pairCoef, min_eq_right h2, max_eq_right h1]

/-- **The conditional second moment** of a magnetization. -/
theorem tsgn_square {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    (l : TLabel) :
    ∫ s, Φ (tsgnXU s) * tsgnM β z s l ^ 2 ∂tsgnLaw G β z hz.meas Q₀ γ =
      ∫ s, Φ (tsgnXU s) * Q l.1 ∂tsgnLaw G β z hz.meas Q₀ γ := by
  have := hz.prob
  obtain ⟨a, i⟩ := l
  have hM := measurable_tsgnM (Ω₀ := Ω₀) (β := β) hz.meas
  have hQ : Q a ∈ Icc (Q a) 1 := ⟨le_rfl, (hs.scal a).top_mem.2⟩
  have hcoef (r : ℝ) : pairCoef c₂ Q a 2 0 r = Q a := by
    rw [pairCoef, ← (hs.scal a).pair_moment (Q a) hQ _ (pairCoef_arg hs a r) 2 0 (by norm_num)]
    simp only [pow_zero, mul_one]
    rw [(hs.scal a).pair_fst (Q a) hQ _ (pairCoef_arg hs a r) 2 (by norm_num)]
    exact (typed_sphere hs h hG hz hlim a).2
  refine tsgn_integral_congr hz.meas (tsgn_integrable_test hz.meas hΦ hB
    (((measurable_pi_apply (a, i)).comp hM).pow_const 2) (C := 1) (ae_of_all _ fun s => ?_))
    (tsgn_integrable_test hz.meas hΦ hB measurable_const (C := |Q a|)
      (ae_of_all _ fun s => le_rfl)) fun e => ?_
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_tsgnM_lt β z s (a, i)).le
  · obtain ⟨B, hB⟩ := hB
    have h1 := typed_pairs_coef hs h hG hz hlim (Φ := fun R => Φ (signPair e R))
      (hΦ.comp (measurable_signPair e)) ⟨B, fun R => hB _⟩ a (i := i) (j := i + 1) (by omega)
      (p := 2) (q := 0) (by norm_num)
    refine Eq.trans ?_ (h1.trans ?_)
    · congr 1
      funext q v
      simp only [tsgnXU, tsgnM, tgrams, mul_pow, spin_sq_eq_one, one_mul, pow_zero, mul_one]
    · congr 1
      funext q v
      simp only [tsgnXU, tgrams, hcoef]

/-- The kernel of the pairs: the mean over the signs of the two labels. -/
noncomputable def pairSign (c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ) (Q : Bool → ℝ) (a : Bool) (p q : ℕ)
    (y : Bool → Bool) (r : ℝ) : ℝ :=
  spin (y false) ^ p * spin (y true) ^ q *
    pairCoef c₂ Q a p q (spin (y false) * spin (y true) * r)

omit h hG hz hlim in
theorem measurable_pairSign (a : Bool) {p q : ℕ} (hpq : 1 ≤ p + q) :
    Measurable fun w : ℝ × (Bool → Bool) => pairSign c₂ Q a p q w.2 w.1 := by
  have h1 (b : Bool) : Measurable fun w : ℝ × (Bool → Bool) => spin (w.2 b) :=
    measurable_spin.comp (by fun_prop)
  exact (((h1 false).pow_const p).mul ((h1 true).pow_const q)).mul
    ((continuous_pairCoef hs a hpq).measurable.comp
      (((h1 false).mul (h1 true)).mul measurable_fst))

omit h hG hz hlim in
theorem abs_pairSign_le (a : Bool) {p q : ℕ} (hpq : 1 ≤ p + q) (y : Bool → Bool) (r : ℝ) :
    |pairSign c₂ Q a p q y r| ≤ 1 := by
  rw [pairSign, abs_mul, abs_mul, abs_pow, abs_pow, abs_spin_eq_one, abs_spin_eq_one, one_pow,
    one_pow, one_mul, one_mul]
  exact abs_pairCoef_le hs a hpq _

/-- For fixed signs: the moments of two magnetizations as a mean over the law of the arrays. -/
theorem tsgn_pairs_fixed {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B)
    (a : Bool) {i j : ℕ} (hij : i ≠ j) {p q : ℕ} (hpq : 1 ≤ p + q) (e : TLabel → Bool) :
    typedMean β G Q₀ γ z (fun ω v => Φ (tsgnXU (e, (ω, v))) *
        (tsgnM β z (e, (ω, v)) (a, i) ^ p * tsgnM β z (e, (ω, v)) (a, j) ^ q)) =
      ∫ R, Φ R * pairSign c₂ Q a p q (fun b => e (if b then (a, j) else (a, i)))
        (R.1 (a, i) (a, j)) ∂(tsysLaw G β z hz.meas Q₀ γ).map fun p => tgrams p.2 := by
  have := hz.prob
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set y : Bool → Bool := fun b => e (if b then (a, j) else (a, i)) with hy
  set c := spin (e (a, i)) ^ p * spin (e (a, j)) ^ q with hc
  have hc1 : |c| = 1 := by
    rw [hc, abs_mul, abs_pow, abs_pow, abs_spin_eq_one, abs_spin_eq_one, one_pow, one_pow, one_mul]
  have hR : Measurable fun R : TArr × TArr => R.1 (a, i) (a, j) := by fun_prop
  have hΨ : Measurable fun R : TArr × TArr => Φ R * pairSign c₂ Q a p q y (R.1 (a, i) (a, j)) :=
    hΦ.mul ((measurable_pairSign hs a hpq).comp
      (f := fun R : TArr × TArr => (R.1 (a, i) (a, j), y)) (hR.prodMk measurable_const))
  have hΨB : ∃ B, ∀ R : TArr × TArr, |Φ R * pairSign c₂ Q a p q y (R.1 (a, i) (a, j))| ≤ B :=
    ⟨B * 1, fun R => by
      rw [abs_mul]
      exact mul_le_mul (hB R) (abs_pairSign_le hs a hpq y _) (abs_nonneg _) hB0⟩
  rw [← typedMean_tgrams hz.meas hΨ hΨB, ← typedMean_signPair hz.meas hlim hΨ hΨB e]
  have h1 := typed_pairs_coef hs h hG hz hlim (Φ := fun R => c * Φ (signPair e R))
    ((hΦ.comp (measurable_signPair e)).const_mul c) ⟨B, fun R => by
      rw [abs_mul, hc1, one_mul]; exact hB _⟩ a hij hpq
  refine Eq.trans ?_ (h1.trans ?_)
  · congr 1
    funext ω v
    simp only [tsgnXU, tsgnM, tgrams, mul_pow, hc]
    ring
  · congr 1
    funext ω v
    have h2 : spin (e (a, i)) * spin (e (a, j)) *
        (spin (e (a, i)) * spin (e (a, j)) * tgram Prod.fst v (a, i) (a, j)) =
          tgram Prod.fst v (a, i) (a, j) := by
      linear_combination (spin (e (a, j)) * spin (e (a, j)) *
        tgram Prod.fst v (a, i) (a, j)) * spin_mul_self (e (a, i)) +
          tgram Prod.fst v (a, i) (a, j) * spin_mul_self (e (a, j))
    simp only [pairSign, signPair, signArr, hy, hc, Bool.false_eq_true, ite_false, ite_true, h2]
    ring

/-- **The conditional moments of two magnetizations** of the same type are functions of the overlap
of the two labels. -/
theorem tsgn_pairs (a : Bool) (p q : ℕ) : ∃ k : ℝ → ℝ, Measurable k ∧ (∃ B, ∀ r, |k r| ≤ B) ∧
    ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) → ∀ i j : ℕ, i ≠ j →
      ∫ s, Φ (tsgnXU s) * (tsgnM β z s (a, i) ^ p * tsgnM β z s (a, j) ^ q)
          ∂tsgnLaw G β z hz.meas Q₀ γ =
        ∫ s, Φ (tsgnXU s) * k ((tsgnXU s).1 (a, i) (a, j)) ∂tsgnLaw G β z hz.meas Q₀ γ := by
  have := hz.prob
  rcases Nat.eq_zero_or_pos (p + q) with h0 | hpq
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0
    exact ⟨fun _ => 1, measurable_const, ⟨1, fun r => by simp⟩, fun Φ _ _ i j _ => by simp⟩
  let ν : Measure (Bool → Bool) := Measure.pi fun _ => uniformOn (univ : Set Bool)
  let k : ℝ → ℝ := fun r => ∫ y, pairSign c₂ Q a p q y r ∂ν
  have hk : Measurable k :=
    (measurable_pairSign hs a hpq).stronglyMeasurable.integral_prod_right'.measurable
  have hkB (r : ℝ) : |k r| ≤ 1 := abs_mean_le_one ν fun y => abs_pairSign_le hs a hpq y r
  refine ⟨k, hk, ⟨1, hkB⟩, fun Φ hΦ hB i j hij => ?_⟩
  have hM := measurable_tsgnM (Ω₀ := Ω₀) (β := β) hz.meas
  have hR : Measurable fun R : TArr × TArr => R.1 (a, i) (a, j) := by fun_prop
  have hl : ((a, i) : TLabel) ≠ (a, j) := fun h => hij (congrArg Prod.snd h)
  have hi1 : Integrable (fun s => Φ (tsgnXU s) * (tsgnM β z s (a, i) ^ p * tsgnM β z s (a, j) ^ q))
      (tsgnLaw G β z hz.meas Q₀ γ) :=
    tsgn_integrable_test hz.meas hΦ hB ((((measurable_pi_apply (a, i)).comp hM).pow_const p).mul
      (((measurable_pi_apply (a, j)).comp hM).pow_const q)) (C := 1) (ae_of_all _ fun s =>
        abs_pow_mul_pow_le (abs_tsgnM_lt β z s _).le (abs_tsgnM_lt β z s _).le p q)
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [tsgn_integral hz.meas hi1, tsgn_integral_arrays hz.meas hlim
    (Φ := fun R => Φ R * k (R.1 (a, i) (a, j))) (hΦ.mul (hk.comp hR)) ⟨B * 1, fun R => by
      rw [abs_mul]; exact mul_le_mul (hB R) (hkB _) (abs_nonneg _) hB0⟩,
    typedMean_tgrams (Φ := fun R => Φ R * k (R.1 (a, i) (a, j))) hz.meas
      (hΦ.mul (hk.comp hR)) ⟨B * 1, fun R => by
        rw [abs_mul]; exact mul_le_mul (hB R) (hkB _) (abs_nonneg _) hB0⟩]
  simp_rw [tsgn_pairs_fixed hs h hG hz hlim hΦ ⟨B, hB⟩ a hij hpq]
  have hm : Measurable fun w : (TLabel → Bool) × (TArr × TArr) =>
      Φ w.2 * pairSign c₂ Q a p q (fun b => w.1 (if b then (a, j) else (a, i)))
        (w.2.1 (a, i) (a, j)) :=
    (hΦ.comp measurable_snd).mul ((measurable_pairSign hs a hpq).comp
      (f := fun w : (TLabel → Bool) × (TArr × TArr) =>
        (w.2.1 (a, i) (a, j), fun b : Bool => w.1 (if b then (a, j) else (a, i)))) (by fun_prop))
  rw [integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable (B * 1)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, Function.uncurry, abs_mul]
      exact mul_le_mul (hB _) (abs_pairSign_le hs a hpq _ _) (abs_nonneg _) hB0))]
  refine integral_congr_ae (ae_of_all _ fun R => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  have hy : Measurable fun y : Bool → Bool => pairSign c₂ Q a p q y (R.1 (a, i) (a, j)) :=
    measurable_of_countable _
  change _ = ∫ y, pairSign c₂ Q a p q y (R.1 (a, i) (a, j)) ∂ν
  simp only [ν]
  have hp : Measurable fun (e : TLabel → Bool) (b : Bool) => e (if b then (a, j) else (a, i)) :=
    Measurable.of_eval fun b => measurable_pi_apply _
  rw [← tcoinLaw_pair hl, integral_map hp.aemeasurable hy.aestronglyMeasurable]

/-- **One group of labels** of the same type with mutual overlaps close to `q`. -/
theorem tsgn_group (a : Bool) {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin k → ℕ, Function.Injective t → ∀ e : Fin k → Bool,
      ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → ∀ i j, i ≠ j →
        |spin (e i) * spin (e j) * R.1 (a, t i) (a, t j) - q| < η) →
      |∫ s, Φ (tsgnXU s) * ((∏ i, spin (e i) * tsgnM β z s (a, t i)) - c₁ a k q)
          ∂tsgnLaw G β z hz.meas Q₀ γ|
        ≤ δ * ∫ s, Φ (tsgnXU s) ∂tsgnLaw G β z hz.meas Q₀ γ := by
  have := hz.prob
  obtain ⟨η, hη, H⟩ := typed_group hs h hG hz hlim a hk hq hδ
  refine ⟨η, hη, fun t ht e Φ hΦ ⟨B, hB⟩ h0 hsupp => ?_⟩
  have hM := measurable_tsgnM (Ω₀ := Ω₀) (β := β) hz.meas
  have hBa (R : TArr × TArr) : |Φ R| ≤ B := by rw [abs_of_nonneg (h0 R)]; exact hB R
  have hi1 := tsgn_integrable_test (G := G) (β := β) (Q₀ := Q₀) (γ := γ) hz.meas hΦ ⟨B, hBa⟩
    (w := fun s => (∏ i, spin (e i) * tsgnM β z s (a, t i)) - c₁ a k q)
    ((Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply (a, t i)).comp hM).const_mul _).sub_const _) (C := 1 + |c₁ a k q|)
    (ae_of_all _ fun s => by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_mul, abs_spin_eq_one, one_mul]
      exact (abs_tsgnM_lt β z s _).le)
  have hi2 : Integrable (fun s => Φ (tsgnXU s)) (tsgnLaw G β z hz.meas Q₀ γ) :=
    Integrable.of_bound (hΦ.comp measurable_tsgnXU).aestronglyMeasurable B
      (ae_of_all _ fun s => hBa _)
  refine tsgn_integral_abs_le hz.meas hi1 hi2 fun u => ?_
  have h1 := H t ht (fun i => e i == u (a, t i)) (fun R => Φ (signPair u R))
    (hΦ.comp (measurable_signPair u)) ⟨B, fun R => hB _⟩ (fun R => h0 _) fun R hR i j hij => by
      have h2 := hsupp _ hR i j hij
      simp only [signPair, signArr] at h2
      simp only [spin_beq]
      convert h2 using 3
      ring
  refine Eq.trans_le ?_ h1
  congr 2
  funext ω v
  simp only [tsgnXU, tsgnM, tgrams, spin_beq, mul_assoc]

end System

end KacSpinGlass.Limit
