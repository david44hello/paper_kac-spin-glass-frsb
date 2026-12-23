-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedBasicSame

/-!
# The correlation of two spins in the typed limit

* `tarr_integral_eq_zero_of_blocks`: an equality of means for all bounded continuous functions of
  finite blocks of a pair of typed arrays extends to all bounded measurable functions of the pair.
* `typedWindow_site`: in a finite system the average over the window of the product of two spins is
  the entry of the second array.
* `typedMean_site`: the same for the limit, for continuous functions of a finite block.
-/

@[expose] public section

namespace KacSpinGlass.Limit.TypedBasic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

/-! ## Finite blocks of typed arrays -/

section Block

/-- A pair of blocks of typed arrays. -/
abbrev TBlock (n : ℕ) : Type :=
  (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ)

/-- The blocks of a pair of arrays. -/
def tblock₂ (n : ℕ) (R : TArr × TArr) : TBlock n := (tblock n R.1, tblock n R.2)

/-- The array that is `M` on the block of the labels `(a, i)`, `i < n`, and `0` elsewhere. -/
def tunblock (n : ℕ) (M : Bool × Fin n → Bool × Fin n → ℝ) : TArr := fun l l' =>
  if h : l.2 < n ∧ l'.2 < n then M (l.1, ⟨l.2, h.1⟩) (l'.1, ⟨l'.2, h.2⟩) else 0

theorem continuous_tblock (n : ℕ) : Continuous (tblock n) := by
  unfold tblock
  fun_prop

theorem continuous_tblock₂ (n : ℕ) : Continuous (tblock₂ n) :=
  ((continuous_tblock n).comp continuous_fst).prodMk ((continuous_tblock n).comp continuous_snd)

theorem continuous_tunblock (n : ℕ) : Continuous (tunblock n) := by
  refine continuous_pi fun l => continuous_pi fun l' => ?_
  unfold tunblock
  split_ifs <;> fun_prop

theorem tendsto_tunblock (R : TArr) : Tendsto (fun n => tunblock n (tblock n R)) atTop (𝓝 R) := by
  refine tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun l' => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max l.2 l'.2)] with n hn
  have h1 : l.2 < n := (le_max_left _ _).trans_lt hn
  have h2 : l'.2 < n := (le_max_right _ _).trans_lt hn
  simp [tunblock, tblock, h1, h2]

/-- A function of the whole pair of arrays, read on the blocks. -/
noncomputable def blockTest (F : TArr × TArr →ᵇ ℝ) (n : ℕ) (M : TBlock n) : ℝ :=
  F (tunblock n M.1, tunblock n M.2)

theorem continuous_blockTest (F : TArr × TArr →ᵇ ℝ) (n : ℕ) : Continuous (blockTest F n) :=
  F.continuous.comp (((continuous_tunblock n).comp continuous_fst).prodMk
    ((continuous_tunblock n).comp continuous_snd))

theorem tendsto_blockTest (F : TArr × TArr →ᵇ ℝ) (R : TArr × TArr) :
    Tendsto (fun n => blockTest F n (tblock₂ n R)) atTop (𝓝 (F R)) :=
  (F.continuous.tendsto R).comp ((tendsto_tunblock R.1).prodMk_nhds (tendsto_tunblock R.2))

end Block

/-! ## From blocks to all bounded measurable functions -/

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → TArr × TArr}
  {W : Ω → ℝ} {C : ℝ}

theorem tarr_integrable_test (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ}
    (hB : ∀ R, |Φ R| ≤ B) : Integrable (fun ω => Φ (X ω) * W ω) P := by
  refine Integrable.of_bound ((hΦ.comp hX).aestronglyMeasurable.mul hW) (B * C) ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _) hω (abs_nonneg _) ((abs_nonneg _).trans (hB (X ω)))

/-- From finite blocks to bounded continuous functions. -/
theorem tarr_integral_eq_zero_cont (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : TBlock n → ℝ, Continuous T → (∃ B, ∀ M, |T M| ≤ B) →
      ∫ ω, T (tblock₂ n (X ω)) * W ω ∂P = 0) (F : TArr × TArr →ᵇ ℝ) :
    ∫ ω, F (X ω) * W ω ∂P = 0 := by
  have h1 : Tendsto (fun n => ∫ ω, blockTest F n (tblock₂ n (X ω)) * W ω ∂P) atTop
      (𝓝 (∫ ω, F (X ω) * W ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖ * C) (fun n => ?_)
      (integrable_const _) (fun n => ?_)
      (ae_of_all _ fun ω => (tendsto_blockTest F (X ω)).mul_const _)
    · exact (((continuous_blockTest F n).comp (continuous_tblock₂ n)).measurable.comp
        hX).aestronglyMeasurable.mul hW
    · filter_upwards [hC] with ω hω
      rw [norm_mul]
      exact mul_le_mul (F.norm_coe_le_norm _) hω (norm_nonneg _) (norm_nonneg _)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (h n hn _ (continuous_blockTest F n) ⟨‖F‖, fun M => F.norm_coe_le_norm _⟩).symm

/-- A bounded measurable function is close in mean to a bounded continuous one. -/
theorem tarr_exists_cont (hX : Measurable X) {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ}
    (hB : ∀ R, |Φ R| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : TArr × TArr →ᵇ ℝ, ∫ ω, |Φ (X ω) - F (X ω)| ∂P ≤ ε := by
  have : BorelSpace (TArr × TArr) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (TArr × TArr) := inferInstance
  have : IsFiniteMeasure (P.map X) := inferInstance
  have : (P.map X).WeaklyRegular := inferInstance
  have hi : Integrable Φ (P.map X) := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨g, hg, -⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  have hm : Measurable fun R => ‖Φ R - g R‖ := (hΦ.sub g.continuous.measurable).norm
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable] at hg
  exact ⟨g, hg⟩

/-- **From finite blocks to the pair of arrays**: an equality of means for all bounded continuous
functions of finite blocks extends to all bounded measurable functions. -/
theorem tarr_integral_eq_zero_of_blocks (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) (hC0 : 0 ≤ C) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : TBlock n → ℝ, Continuous T → (∃ B, ∀ M, |T M| ≤ B) →
      ∫ ω, T (tblock₂ n (X ω)) * W ω ∂P = 0)
    {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) :
    ∫ ω, Φ (X ω) * W ω ∂P = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : |∫ ω, Φ (X ω) * W ω ∂P| ≤ ε * C := by
    obtain ⟨F, hF⟩ := tarr_exists_cont (P := P) hX hΦ hB hε
    have hiΦ := tarr_integrable_test hX hW hC hΦ hB
    have hiF := tarr_integrable_test hX hW hC F.continuous.measurable F.norm_coe_le_norm
    have hd : Integrable (fun ω => |Φ (X ω) - F (X ω)|) P := by
      refine Integrable.of_bound (continuous_abs.measurable.comp ((hΦ.comp hX).sub
        (F.continuous.measurable.comp hX))).aestronglyMeasurable (B + ‖F‖)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hB _) (F.norm_coe_le_norm _))
    have h1 : ∫ ω, Φ (X ω) * W ω ∂P = ∫ ω, (Φ (X ω) * W ω - F (X ω) * W ω) ∂P := by
      rw [integral_sub hiΦ hiF, tarr_integral_eq_zero_cont hX hW hC h F, sub_zero]
    rw [h1]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (hiΦ.sub hiF).abs (hd.mul_const C) ?_).trans ?_
    · filter_upwards [hC] with ω hω
      simp only [Pi.sub_apply]
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hF hC0
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  refine (key (δ / (C + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Tests

/-! ## The finite systems -/

section Finite

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β : Bool → ℝ}

/-- The window average of the product of two spins is the entry of the second array. -/
theorem typedWindow_site {n : ℕ} (T : TBlock n → ℝ) {p p' : Bool × Fin n} (hp : p ≠ p') {k : ℕ}
    (hD : (D k).Nonempty) :
    typedWindow β J D x n {p, p'} T k =
      typedWindow β J D x n ∅ (fun R => T R * R.2 p p') k := by
  have hc : ((D k).card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  unfold typedWindow
  simp only [Finset.prod_pair hp, Finset.prod_empty, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, ← typedMoment_sum,
    ← typedMoment_const_mul]
  congr 1
  funext σ
  rw [← Finset.mul_sum, mul_left_comm]
  rfl

end Finite

/-! ## The limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β q2 : Bool → ℝ}
  {Cons : Bool → Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} {Q₀ : Measure Ω₀} {γ : Measure Γ} {z : E → Γ → ℝ}

/-- The pair of the arrays of a sample. -/
noncomputable def tgram₂ (v : ℕ → (E × E) × (E × E)) : TArr × TArr :=
  (tgram Prod.fst v, tgram Prod.snd v)

/-- The site identity for continuous functions of a finite block. -/
theorem typedMean_site (h : ChaosInputs β q2 Cons J D x) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    {n : ℕ} {T : TBlock n → ℝ} (hT : Continuous T) {l l' : TLabel} (hl : l ≠ l') (h1 : l.2 < n)
    (h2 : l'.2 < n) :
    typedMean β G Q₀ γ z (fun q v => T (tblock₂ n (tgram₂ v)) *
        (typedMag β z q v l * typedMag β z q v l')) =
      typedMean β G Q₀ γ z fun _ v => T (tblock₂ n (tgram₂ v)) * tgram Prod.snd v l l' := by
  have hp : ((l.1, ⟨l.2, h1⟩) : Bool × Fin n) ≠ (l'.1, ⟨l'.2, h2⟩) := fun h0 =>
    hl (Prod.ext (Prod.ext_iff.1 h0).1 (congrArg Fin.val (Prod.ext_iff.1 h0).2))
  have h3 := hlim n {(l.1, ⟨l.2, h1⟩), (l'.1, ⟨l'.2, h2⟩)} T hT
  have h4 := hlim n ∅ (fun R => T R * R.2 (l.1, ⟨l.2, h1⟩) (l'.1, ⟨l'.2, h2⟩)) (by fun_prop)
  simp only [Finset.prod_pair hp] at h3
  simp only [Finset.prod_empty, mul_one] at h4
  refine tendsto_nhds_unique h3 (h4.congr' ?_)
  filter_upwards [LocalInputs.nonempty (h.inputs false)] with k hk
  exact (typedWindow_site T hp hk).symm

end Limit

/-! ## The samples of all labels -/

section Sample

variable {β : Bool → ℝ} {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ] {z : E → Γ → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_tsample (l : TLabel) :
    Measurable fun v : ℕ → (E × E) × (E × E) => tsample v l :=
  (measurable_typeCoord l.1).comp (measurable_pi_apply l.2)

theorem measurable_tgram [SecondCountableTopology E] {f : E × E → E} (hf : Measurable f) :
    Measurable (tgram f : (ℕ → (E × E) × (E × E)) → TArr) := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => ?_
  unfold tgram
  by_cases h : l = l'
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact (hf.comp (measurable_tsample l)).inner (hf.comp (measurable_tsample l'))

theorem measurable_tgram₂ [SecondCountableTopology E] :
    Measurable (tgram₂ : (ℕ → (E × E) × (E × E)) → TArr × TArr) :=
  (measurable_tgram measurable_fst).prodMk (measurable_tgram measurable_snd)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_typedMag (hz : Measurable fun p : E × Γ => z p.1 p.2) (l : TLabel) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => typedMag β z p.1 p.2 l :=
  continuous_tanh_real.measurable.comp (measurable_const.mul (hz.comp
    ((measurable_fst.comp ((measurable_tsample l).comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))))

/-- **All samples lie in the unit ball**, in both coordinates. -/
theorem typedLaw_ball (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) :
    ∀ᵐ p ∂typedLaw β G Q₀ γ hz, ∀ l : TLabel,
      ‖(tsample p.2 l).1‖ ≤ 1 ∧ ‖(tsample p.2 l).2‖ ≤ 1 := by
  have hm : MeasurableSet {w : E × E | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1} :=
    (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  have h1 (a : Bool) (q : Ω₀ × Γ) : ∀ᵐ w ∂typedPairKernel β G hz q,
      ‖(typeCoord a w).1‖ ≤ 1 ∧ ‖(typeCoord a w).2‖ ≤ 1 := by
    have hP (b : Bool) := isProbabilityMeasure_typedTilt (G b) (β b) z q
    rw [typedPairKernel_apply]
    refine (ae_map_iff (measurable_typeCoord a).aemeasurable hm).1 ?_
    rw [prod_map_typeCoord (fun b => typedTilt (G b) (β b) z q) a]
    exact (tiltBy_ac _ _).ae_le (hG a q.1)
  have h2 (a : Bool) : ∀ᵐ p ∂typedLaw β G Q₀ γ hz, ∀ i : ℕ,
      ‖(typeCoord a (p.2 i)).1‖ ≤ 1 ∧ ‖(typeCoord a (p.2 i)).2‖ ≤ 1 :=
    sampleLaw_ae_all (p := fun (_ : Ω₀ × Γ) (w : (E × E) × (E × E)) =>
        ‖(typeCoord a w).1‖ ≤ 1 ∧ ‖(typeCoord a w).2‖ ≤ 1)
      (((measurable_typeCoord a).comp measurable_snd) hm) (ae_of_all _ fun q => h1 a q)
  filter_upwards [h2 false, h2 true] with p hf ht l
  obtain ⟨a, i⟩ := l
  cases a
  · exact hf i
  · exact ht i

omit [MeasurableSpace E] [BorelSpace E] in
theorem tgram_abs_le {f : E × E → E} {v : ℕ → (E × E) × (E × E)}
    (hv : ∀ l, ‖f (tsample v l)‖ ≤ 1) (l l' : TLabel) : |tgram f v l l'| ≤ 1 := by
  unfold tgram
  split_ifs
  · simp
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hv l) (hv l') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω₀] [MeasurableSpace Γ] in
theorem typedMag_mul_abs_le (q : Ω₀ × Γ) (v : ℕ → (E × E) × (E × E)) (l l' : TLabel) :
    |typedMag β z q v l * typedMag β z q v l'| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- `typedMean` of a bounded function of both arrays times a bounded weight. -/
theorem typedMean_test [SecondCountableTopology E] (hz : Measurable fun p : E × Γ => z p.1 p.2)
    {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B)
    {w : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ} (hw : Measurable fun p : (Ω₀ × Γ) × _ => w p.1 p.2)
    {C : ℝ} (hC : ∀ᵐ p ∂typedLaw β G Q₀ γ hz, |w p.1 p.2| ≤ C) :
    typedMean β G Q₀ γ z (fun q v => Φ (tgram₂ v) * w q v) =
      ∫ p, Φ (tgram₂ p.2) * w p.1 p.2 ∂typedLaw β G Q₀ γ hz :=
  typedMean_eq_integral hz (tarr_integrable_test (measurable_tgram₂.comp measurable_snd)
    hw.aestronglyMeasurable hC hΦ hB)

end Sample

/-! ## The site identity for all bounded measurable functions -/

section Site

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β q2 : Bool → ℝ}
  {Cons : Bool → Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ] {z : E → Γ → ℝ}

/-- **The correlation of two spins is the entry of the second array.** -/
theorem typedMean_site_all (h : ChaosInputs β q2 Cons J D x)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) {l l' : TLabel}
    (hl : l ≠ l') :
    typedMean β G Q₀ γ z (fun q v => Φ (tgram₂ v) * (typedMag β z q v l * typedMag β z q v l')) =
      typedMean β G Q₀ γ z fun _ v => Φ (tgram₂ v) * tgram Prod.snd v l l' := by
  have hX : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => tgram₂ p.2 :=
    measurable_tgram₂.comp measurable_snd
  have hw1 : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      typedMag β z p.1 p.2 l * typedMag β z p.1 p.2 l' :=
    (measurable_typedMag hz l).mul (measurable_typedMag hz l')
  have hw2 : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      tgram Prod.snd p.2 l l' :=
    ((measurable_pi_apply l').comp (measurable_pi_apply l)).comp
      ((measurable_tgram measurable_snd).comp measurable_snd)
  have hC1 : ∀ᵐ p ∂typedLaw β G Q₀ γ hz, |typedMag β z p.1 p.2 l * typedMag β z p.1 p.2 l'| ≤ 1 :=
    ae_of_all _ fun p => typedMag_mul_abs_le p.1 p.2 l l'
  have hC2 : ∀ᵐ p ∂typedLaw β G Q₀ γ hz, |tgram Prod.snd p.2 l l'| ≤ 1 :=
    (typedLaw_ball hz hG).mono fun p hp => tgram_abs_le (fun m => (hp m).2) l l'
  have hsub {Ψ : TArr × TArr → ℝ} (hΨ : Measurable Ψ) {B' : ℝ} (hB' : ∀ R, |Ψ R| ≤ B') :
      ∫ p, Ψ (tgram₂ p.2) * (typedMag β z p.1 p.2 l * typedMag β z p.1 p.2 l' -
          tgram Prod.snd p.2 l l') ∂typedLaw β G Q₀ γ hz =
        typedMean β G Q₀ γ z (fun q v => Ψ (tgram₂ v) *
          (typedMag β z q v l * typedMag β z q v l')) -
        typedMean β G Q₀ γ z fun _ v => Ψ (tgram₂ v) * tgram Prod.snd v l l' := by
    rw [typedMean_test (w := fun q v => typedMag β z q v l * typedMag β z q v l') hz hΨ hB' hw1 hC1,
      typedMean_test (w := fun _ v => tgram Prod.snd v l l') hz hΨ hB' hw2 hC2,
      ← integral_sub (tarr_integrable_test hX hw1.aestronglyMeasurable hC1 hΨ hB')
        (tarr_integrable_test hX hw2.aestronglyMeasurable hC2 hΨ hB')]
    simp_rw [mul_sub]
  rw [← sub_eq_zero, ← hsub hΦ hB]
  refine tarr_integral_eq_zero_of_blocks hX (hw1.sub hw2).aestronglyMeasurable (C := 1 + 1) ?_
    (by norm_num) (N := max l.2 l'.2 + 1) (fun n hn T hT ⟨B', hB'⟩ => ?_) hΦ hB
  · filter_upwards [hC1, hC2] with p h1 h2 using (abs_sub _ _).trans (add_le_add h1 h2)
  · refine (hsub (hT.comp (continuous_tblock₂ n)).measurable fun R => hB' _).trans ?_
    exact sub_eq_zero.2 (typedMean_site h hlim hT hl ((le_max_left _ _).trans_lt hn)
      ((le_max_right _ _).trans_lt hn))

end Site

end KacSpinGlass.Limit.TypedBasic
