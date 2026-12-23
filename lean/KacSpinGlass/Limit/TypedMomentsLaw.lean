-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitSystem
public import KacSpinGlass.Limit.TypedDefs

/-!
# Two temperatures: the joint law of the environment and of all samples

* `tmomLaw`: the law of `((ω, g), v)`; `tmom_mean_eq`: `typedMean` is the integral with respect to
  it.
* `tmom_ae_label`: what holds for almost every vector of the random law of type `a` holds for the
  samples of all labels of type `a`.
* `tmomArr`: the pair of both arrays.
* `tmom_nonpos_of_cut`: an inequality for all continuous nonnegative functions of finite blocks of
  both arrays extends to bounded measurable nonnegative functions.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The joint law -/

theorem tmom_prob_tilt {V : Type*} [MeasurableSpace V] (G : Measure V) [IsProbabilityMeasure G]
    {a y : V → ℝ} (ha : ∀ v, 0 < a v) : IsProbabilityMeasure (tiltMeasure G a y) := by
  unfold tiltMeasure
  split_ifs with h
  · have hpos : ∀ v, 0 < a v * Real.cosh (y v) := fun v => mul_pos (ha v) (Real.cosh_pos _)
    have hZ : 0 < tiltZ G a y := by
      refine (integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) h).2 ?_
      rw [show Function.support (fun v => a v * Real.cosh (y v)) = Set.univ from
        Set.eq_univ_of_forall fun v => (hpos v).ne']
      simp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.div_const _)
        (Filter.Eventually.of_forall fun v => (div_pos (hpos v) hZ).le), integral_div]
    change ENNReal.ofReal (tiltZ G a y / tiltZ G a y) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

section Law

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem tmom_measurable_radial (β : ℝ) : Measurable fun w : E × E => radial β w.1 :=
  (isTiltWeight_radial β).meas.comp measurable_fst

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tmom_measurable_field {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (β : ℝ) : Measurable fun p : (E × E) × Γ => β * z p.1.1 p.2 :=
  (hz.comp (show Measurable fun p : (E × E) × Γ => (p.1.1, p.2) by fun_prop)).const_mul β

/-- The random law `Ĝ a` as a kernel. -/
noncomputable def tmomKer (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) : Kernel (Ω₀ × Γ) (E × E) :=
  tiltKernel G (fun w : E × E => radial β w.1) (fun (w : E × E) g => β * z w.1 g)
    (tmom_measurable_radial β) (tmom_measurable_field hz β)

theorem tmomKer_apply (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) :
    tmomKer G β hz q = typedTilt G β z q := rfl

instance (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) : IsMarkovKernel (tmomKer G β hz) :=
  ⟨fun _ => tmom_prob_tilt _ fun _ => Real.exp_pos _⟩

theorem tmomKer_ac (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (β : ℝ) {z : E → Γ → ℝ}
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (q : Ω₀ × Γ) : tmomKer G β hz q ≪ G q.1 :=
  tiltMeasure_ac _ _ _

variable (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)]
  (Q₀ : Measure Ω₀) (γ : Measure Γ) {z : E → Γ → ℝ}
  (hz : Measurable fun p : E × Γ => z p.1 p.2)

/-- The random law of one entry of the sample: a pair of independent samples, one of each type. -/
noncomputable def tmomPair : Kernel (Ω₀ × Γ) ((E × E) × (E × E)) :=
  tmomKer (G false) (β false) hz ×ₖ tmomKer (G true) (β true) hz

instance : IsMarkovKernel (tmomPair β G hz) := by
  unfold tmomPair
  infer_instance

/-- The joint law of the environment, the field and the samples of all labels. -/
noncomputable def tmomLaw : Measure ((Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) :=
  sampleLaw (Q₀.prod γ) (tmomPair β G hz)

instance [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (tmomLaw β G Q₀ γ hz) := by
  unfold tmomLaw
  infer_instance

variable {β G Q₀ γ hz}

theorem tmom_mean_eq [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ]
    {f : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ}
    (hf : Integrable (fun p => f p.1 p.2) (tmomLaw β G Q₀ γ hz)) :
    typedMean β G Q₀ γ z f = ∫ p, f p.1 p.2 ∂tmomLaw β G Q₀ γ hz := by
  rw [tmomLaw, sampleLaw_integral hf]
  unfold typedMean
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [tmomPair, Kernel.prod_apply, tmomKer_apply]

theorem tmom_sample_false {V : Type*} (v : ℕ → V × V) (i : ℕ) : tsample v (false, i) = (v i).1 := by
  simp [tsample]

theorem tmom_sample_true {V : Type*} (v : ℕ → V × V) (i : ℕ) : tsample v (true, i) = (v i).2 := by
  simp [tsample]

/-- What holds for the random law of type `a` holds for the samples of all labels of type `a`. -/
theorem tmom_ae_label [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ] {C : Bool → E × E → Prop}
    (hC : ∀ a, MeasurableSet {w | C a w}) (h : ∀ a, ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, C a w) :
    ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ l : TLabel, C l.1 (tsample p.2 l) := by
  have h1 (a : Bool) : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ w ∂tmomKer (G a) (β a) hz q, C a w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h a)] with q hq
    exact (tmomKer_ac _ _ _ _).ae_le hq
  have h2 : ∀ᵐ q ∂Q₀.prod γ, ∀ᵐ w ∂tmomPair β G hz q, C false w.1 ∧ C true w.2 := by
    filter_upwards [h1 false, h1 true] with q hf ht
    rw [tmomPair, Kernel.prod_apply]
    exact (Measure.quasiMeasurePreserving_fst.ae hf).and
      (Measure.quasiMeasurePreserving_snd.ae ht)
  have hm : MeasurableSet {q : (Ω₀ × Γ) × ((E × E) × (E × E)) | C false q.2.1 ∧ C true q.2.2} :=
    ((measurable_fst.comp measurable_snd) (hC false)).inter
      ((measurable_snd.comp measurable_snd) (hC true))
  have h3 : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ i, C false (p.2 i).1 ∧ C true (p.2 i).2 :=
    sampleLaw_ae_all (κ := tmomPair β G hz) (p := fun _ w => C false w.1 ∧ C true w.2) hm h2
  filter_upwards [h3] with p hp l
  obtain ⟨a, i⟩ := l
  cases a
  · rw [tmom_sample_false]
    exact (hp i).1
  · rw [tmom_sample_true]
    exact (hp i).2

end Law

/-! ## Measurability of the arrays and of the magnetizations -/

section Measurable

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

theorem tmom_measurable_sample {V : Type*} [MeasurableSpace V] (l : TLabel) :
    Measurable fun v : ℕ → V × V => tsample v l := by
  unfold tsample
  split_ifs <;> fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem tmom_measurable_mag {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (β : Bool → ℝ) (l : TLabel) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => typedMag β z p.1 p.2 l := by
  have h : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      ((tsample p.2 l).1, p.1.2) :=
    (measurable_fst.comp ((tmom_measurable_sample l).comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  exact continuous_tanh_real.measurable.comp ((hz.comp h).const_mul (β l.1))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ω₀]
  [MeasurableSpace Γ] in
theorem tmom_abs_mag_le (β : Bool → ℝ) (z : E → Γ → ℝ) (q : Ω₀ × Γ) (v : ℕ → (E × E) × (E × E))
    (l : TLabel) : |typedMag β z q v l| ≤ 1 := (Real.abs_tanh_lt_one _).le

variable [BorelSpace E] [SecondCountableTopology E]

theorem tmom_measurable_gram {f : E × E → E} (hf : Measurable f) :
    Measurable fun v : ℕ → (E × E) × (E × E) => tgram f v := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun l' => ?_
  unfold tgram
  split_ifs
  · exact measurable_const
  · exact (hf.comp (tmom_measurable_sample l)).inner (hf.comp (tmom_measurable_sample l'))

/-- The pair of both arrays. -/
noncomputable def tmomArr (v : ℕ → (E × E) × (E × E)) : TArr × TArr :=
  (tgram Prod.fst v, tgram Prod.snd v)

theorem tmom_measurable_arr : Measurable (tmomArr : (ℕ → (E × E) × (E × E)) → TArr × TArr) :=
  (tmom_measurable_gram measurable_fst).prodMk (tmom_measurable_gram measurable_snd)

theorem tmom_measurable_arr_snd :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => tmomArr p.2 :=
  tmom_measurable_arr.comp measurable_snd

end Measurable

/-! ## Two typed arrays as one array -/

section Join

/-- The array, the type and the number that belong to `m`. -/
def tmomDec (m : ℕ) : Bool × TLabel := (m.bodd, (m.div2.bodd, m.div2.div2))

/-- The number that belongs to an array and a label. -/
def tmomEnc (w : Bool) (l : TLabel) : ℕ := Nat.bit w (Nat.bit l.1 l.2)

theorem tmomDec_enc (w : Bool) (l : TLabel) : tmomDec (tmomEnc w l) = (w, l) := by
  simp [tmomDec, tmomEnc, Nat.bodd_bit, Nat.div2_bit]

theorem tmomDec_le (m : ℕ) : (tmomDec m).2.2 ≤ m := by
  simp only [tmomDec, Nat.div2_val]
  omega

/-- Two typed arrays as blocks of one array. -/
def tmomJoin (R : TArr × TArr) : Arr := fun m m' =>
  if (tmomDec m).1 = (tmomDec m').1 then
    (if (tmomDec m).1 then R.2 else R.1) (tmomDec m).2 (tmomDec m').2
  else 0

/-- The two typed arrays from the blocks of one array. -/
def tmomSplit (S : Arr) : TArr × TArr :=
  (fun l l' => S (tmomEnc false l) (tmomEnc false l'),
    fun l l' => S (tmomEnc true l) (tmomEnc true l'))

theorem tmomSplit_join (R : TArr × TArr) : tmomSplit (tmomJoin R) = R := by
  simp [tmomSplit, tmomJoin, tmomDec_enc]

theorem tmom_measurable_split : Measurable tmomSplit := by
  unfold tmomSplit
  fun_prop

theorem tmom_measurable_join : Measurable tmomJoin := by
  refine Measurable.of_eval fun m => Measurable.of_eval fun m' => ?_
  unfold tmomJoin
  split_ifs <;> fun_prop

/-- The block of the joint array as a function of the blocks of the two typed arrays. -/
def tmomJoinBlock (n : ℕ)
    (M : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ)) :
    Fin n → Fin n → ℝ := fun m m' =>
  if (tmomDec m).1 = (tmomDec m').1 then
    (if (tmomDec m).1 then M.2 else M.1)
      ((tmomDec m).2.1, ⟨(tmomDec m).2.2, (tmomDec_le m).trans_lt m.2⟩)
      ((tmomDec m').2.1, ⟨(tmomDec m').2.2, (tmomDec_le m').trans_lt m'.2⟩)
  else 0

theorem tmom_continuous_joinBlock (n : ℕ) : Continuous (tmomJoinBlock n) := by
  refine continuous_pi fun m => continuous_pi fun m' => ?_
  unfold tmomJoinBlock
  split_ifs <;> fun_prop

theorem tmom_block_join (n : ℕ) (R : TArr × TArr) :
    block n (tmomJoin R) = tmomJoinBlock n (tblock n R.1, tblock n R.2) := by
  funext m m'
  unfold block tmomJoin tmomJoinBlock tblock
  split_ifs <;> rfl

end Join

/-! ## Tests by finite blocks -/

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {X : Ω → TArr × TArr} {W : Ω → ℝ} {C : ℝ}

theorem tmom_integrable_test (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ}
    (hB : ∀ R, |Φ R| ≤ B) : Integrable (fun ω => Φ (X ω) * W ω) P := by
  refine Integrable.of_bound ((hΦ.comp hX).aestronglyMeasurable.mul hW) (B * C) ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _) hω (abs_nonneg _) ((abs_nonneg _).trans (hB (X ω)))

/-- **From finite blocks to both arrays, with a cutoff** `χ` that is positive where the test does
not vanish. -/
theorem tmom_nonpos_of_cut (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {χ : TArr × TArr → ℝ} (hχ : Measurable χ) (hχ0 : ∀ R, 0 ≤ χ R)
    (hχ1 : ∀ R, χ R ≤ 1) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ)
      → ℝ, Continuous T → (∀ M, 0 ≤ T M) → (∃ B, ∀ M, T M ≤ B) →
      ∫ ω, T (tblock n (X ω).1, tblock n (X ω).2) * (χ (X ω) * W ω) ∂P ≤ 0)
    {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (h0 : ∀ R, 0 ≤ Φ R) {B : ℝ} (hB : ∀ R, Φ R ≤ B)
    (hcut : ∀ R, Φ R ≠ 0 → 0 < χ R) : ∫ ω, Φ (X ω) * W ω ∂P ≤ 0 := by
  have key := integral_nonpos_of_cut (P := P) (X := fun ω => tmomJoin (X ω)) (W := W) (C := C)
    (tmom_measurable_join.comp hX) hW hC (χ := fun S => χ (tmomSplit S))
    (hχ.comp tmom_measurable_split) (fun S => hχ0 _) (fun S => hχ1 _) (N := N)
    (fun n hn T hT hT0 ⟨B', hB'⟩ => by
      simp only [tmomSplit_join, tmom_block_join]
      exact h n hn (fun M => T (tmomJoinBlock n M)) (hT.comp (tmom_continuous_joinBlock n))
        (fun _ => hT0 _) ⟨B', fun _ => hB' _⟩)
    (Φ := fun S => Φ (tmomSplit S)) (hΦ.comp tmom_measurable_split) (fun S => h0 _)
    (fun S => hB _) fun S hS => hcut _ hS
  simpa only [tmomSplit_join] using key

end Tests

end KacSpinGlass.Limit
