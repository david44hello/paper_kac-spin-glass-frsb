-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Tilt
public import KacSpinGlass.Limit.TypedSystemLaw

/-!
# Exponential moments of the fields of finitely many labels

The density of the reweighted law is at most `exp (β² / 2) exp |β z|`, since the normalization is at
least `1` on the unit ball. So the exponential moments under `tsysLaw` are bounded by exponential
moments of a Gaussian field (`tsys_exp_sum`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

section Exp

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] in
theorem typedWeight_le (b : ℝ) (z : E → Γ → ℝ) (g : Γ) (w : E × E) :
    typedWeight b z g w ≤ Real.exp (b ^ 2 / 2) * Real.exp (|b| * |z w.1 g|) := by
  have h1 : radial b w.1 ≤ Real.exp (b ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg (sq_nonneg b) (sq_nonneg ‖w.1‖)
    linarith
  have h2 := cosh_le_exp_abs' (b * z w.1 g)
  rw [abs_mul] at h2
  exact mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.exp_pos _).le

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] in
theorem one_le_typedWeight (b : ℝ) (z : E → Γ → ℝ) (g : Γ) {w : E × E} (hw : ‖w.1‖ ≤ 1) :
    1 ≤ typedWeight b z g w := by
  have h : ‖w.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have h1 : 1 ≤ radial b w.1 := by
    refine Real.one_le_exp ?_
    have := mul_nonneg (sq_nonneg b) (sub_nonneg.2 h)
    linarith
  exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_cosh _)

variable {G : Kernel Ω₀ (E × E)} [IsMarkovKernel G] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {γ : Measure Γ} {z : E → Γ → ℝ}

omit [BorelSpace E] in
theorem measurable_exp_field (hz : IsGaussField 1 γ z) (C : ℝ) :
    Measurable fun p : (Ω₀ × Γ) × (E × E) => ENNReal.ofReal (Real.exp (C * |z p.2.1 p.1.2|)) := by
  have h1 : Measurable fun p : (Ω₀ × Γ) × (E × E) => z p.2.1 p.1.2 :=
    hz.meas.comp (f := fun p : (Ω₀ × Γ) × (E × E) => (p.2.1, p.1.2)) (by fun_prop)
  exact (Real.measurable_exp.comp ((continuous_abs.measurable.comp h1).const_mul C)).ennreal_ofReal

omit [BorelSpace E] in
/-- Exponential moments of the field at one vector of `G`. -/
theorem tsys_lintegral_exp_le (hz : IsGaussField 1 γ z) (hG : ∀ ω, ∀ᵐ w ∂G ω, ‖w.1‖ ≤ 1)
    (C : ℝ) : ∫⁻ q, ∫⁻ w, ENNReal.ofReal (Real.exp (C * |z w.1 q.2|)) ∂G q.1 ∂(Q₀.prod γ) ≤
      ENNReal.ofReal (2 * Real.exp (1 ^ 2 * C ^ 2 / 2)) := by
  have := hz.prob
  have hm := measurable_exp_field (Ω₀ := Ω₀) hz C
  have h1 : Measurable fun q : Ω₀ × Γ =>
      ∫⁻ w, ENNReal.ofReal (Real.exp (C * |z w.1 q.2|)) ∂G q.1 :=
    hm.lintegral_kernel_prod_right' (κ := G.comap Prod.fst measurable_fst)
  rw [lintegral_prod _ h1.aemeasurable]
  have h2 (ω : Ω₀) : ∫⁻ g, ∫⁻ w, ENNReal.ofReal (Real.exp (C * |z w.1 g|)) ∂G ω ∂γ ≤
      ENNReal.ofReal (2 * Real.exp (1 ^ 2 * C ^ 2 / 2)) := by
    have h3 : Measurable fun p : Γ × (E × E) => ENNReal.ofReal (Real.exp (C * |z p.2.1 p.1|)) :=
      hm.comp (g := fun p : (Ω₀ × Γ) × (E × E) => ENNReal.ofReal (Real.exp (C * |z p.2.1 p.1.2|)))
        (f := fun p : Γ × (E × E) => ((ω, p.1), p.2)) (by fun_prop)
    rw [lintegral_lintegral_swap (f := fun g (w : E × E) =>
      ENNReal.ofReal (Real.exp (C * |z w.1 g|))) h3.aemeasurable]
    calc ∫⁻ w, ∫⁻ g, ENNReal.ofReal (Real.exp (C * |z w.1 g|)) ∂γ ∂G ω
        ≤ ∫⁻ _w, ENNReal.ofReal (2 * Real.exp (1 ^ 2 * C ^ 2 / 2)) ∂G ω := by
          refine lintegral_mono_ae ?_
          filter_upwards [hG ω] with w hw
          rw [← ofReal_integral_eq_lintegral_ofReal (hz.law.integrable_exp_abs w.1 C)
            (.of_forall fun g => (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hz.law.integral_exp_abs_le hw C)
      _ = _ := by simp
  calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (2 * Real.exp (1 ^ 2 * C ^ 2 / 2)) ∂Q₀ := lintegral_mono h2
    _ = _ := by simp

theorem measurable_typedWeight_right (hz : Measurable fun p : E × Γ => z p.1 p.2) (b : ℝ) (g : Γ) :
    Measurable (typedWeight b z g) := by
  have h1 : Measurable fun w : E × E => z w.1 g :=
    hz.comp (f := fun w : E × E => (w.1, g)) (by fun_prop)
  exact ((isTiltWeight_radial (E := E) b).meas.comp measurable_fst).mul
    (Real.measurable_cosh.comp (h1.const_mul b))

/-- The weight is integrable for almost every environment and field. -/
theorem tsys_weight_ae (hz : IsGaussField 1 γ z) (hG : ∀ ω, ∀ᵐ w ∂G ω, ‖w.1‖ ≤ 1) (b : ℝ) :
    ∀ᵐ q ∂(Q₀.prod γ), Integrable (typedWeight b z q.2) (G q.1) := by
  have hm := measurable_exp_field (Ω₀ := Ω₀) hz |b|
  have h1 : Measurable fun q : Ω₀ × Γ =>
      ∫⁻ w, ENNReal.ofReal (Real.exp (|b| * |z w.1 q.2|)) ∂G q.1 :=
    hm.lintegral_kernel_prod_right' (κ := G.comap Prod.fst measurable_fst)
  filter_upwards [ae_lt_top h1 ((tsys_lintegral_exp_le hz hG |b|).trans_lt
    ENNReal.ofReal_lt_top).ne] with q hq
  have h2 : Integrable (fun w : E × E => Real.exp (|b| * |z w.1 q.2|)) (G q.1) := by
    have h3 : Measurable fun w : E × E => Real.exp (|b| * |z w.1 q.2|) :=
      Real.measurable_exp.comp ((continuous_abs.measurable.comp (hz.meas.comp
        (f := fun w : E × E => (w.1, q.2)) (by fun_prop))).const_mul _)
    exact ⟨h3.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun w => (Real.exp_pos _).le)).2 hq⟩
  refine (h2.const_mul (Real.exp (b ^ 2 / 2))).mono'
    (measurable_typedWeight_right hz.meas b q.2).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (typedWeight_pos b z q.2 w).le]
  exact typedWeight_le b z q.2 w

/-- The mean of a nonnegative function under the reweighted law. -/
theorem tsys_lintegral_tilt_le (hz : Measurable fun p : E × Γ => z p.1 p.2) {b : ℝ} {ω : Ω₀}
    {g : Γ} (hG : ∀ᵐ w ∂G ω, ‖w.1‖ ≤ 1) (hi : Integrable (typedWeight b z g) (G ω))
    {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂typedTilt G b z (ω, g) ≤
      ∫⁻ w, ENNReal.ofReal (typedWeight b z g w) * f w ∂G ω := by
  have hw := measurable_typedWeight_right hz b g
  have hZ : 1 ≤ ∫ w, typedWeight b z g w ∂G ω := by
    have h1 : ∫ _w : E × E, (1 : ℝ) ∂G ω ≤ ∫ w, typedWeight b z g w ∂G ω :=
      integral_mono_ae (integrable_const _) hi (hG.mono fun w hw => one_le_typedWeight b z g hw)
    simpa using h1
  have he : typedTilt G b z (ω, g) = (G ω).withDensity fun v =>
      ENNReal.ofReal (typedWeight b z g v / ∫ v', typedWeight b z g v' ∂G ω) := by
    unfold typedTilt tiltBy
    exact ite_eq_left hi
  rw [he, lintegral_withDensity_eq_lintegral_mul _ (hw.div_const _).ennreal_ofReal hf]
  refine lintegral_mono fun w => ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (div_le_self (typedWeight_pos b z g w).le hZ)) _

end Exp

section Law

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ}

theorem measurePreserving_tsample {V : Type*} [MeasurableSpace V] (μ : Bool → Measure V)
    [∀ a, IsProbabilityMeasure (μ a)] (l : TLabel) :
    MeasurePreserving (fun v : ℕ → V × V => tsample v l)
      (Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)) (μ l.1) := by
  obtain ⟨a, i⟩ := l
  have h1 := measurePreserving_eval_infinitePi (fun _ : ℕ => (μ false).prod (μ true)) i
  cases a
  · exact measurePreserving_fst.comp h1
  · exact measurePreserving_snd.comp h1

/-- The mean of a function of the environment, the field and the sample of one label. -/
theorem tsys_lintegral_one (hz : Measurable fun p : E × Γ => z p.1 p.2) [IsProbabilityMeasure γ]
    (l : TLabel) {f : (Ω₀ × Γ) × (E × E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (p.1, tsample p.2 l) ∂tsysLaw G β z hz Q₀ γ =
      ∫⁻ q, ∫⁻ w, f (q, w) ∂typedTilt (G l.1) (β l.1) z q ∂(Q₀.prod γ) := by
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => (p.1, tsample p.2 l) :=
    measurable_fst.prodMk ((tsys_measurable_tsample l).comp measurable_snd)
  unfold tsysLaw sampleLaw
  rw [Measure.lintegral_compProd (f := fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
    f (p.1, tsample p.2 l)) (hf.comp hm)]
  refine lintegral_congr fun q => ?_
  have h1 := measurePreserving_tsample (fun a => tsysKernel (G a) (β a) z hz q) l
  change ∫⁻ v, f (q, tsample v l) ∂(Measure.infinitePi fun _ : ℕ => tsysPair G β z hz q) = _
  rw [tsysPair_apply]
  exact h1.lintegral_comp (hf.comp measurable_prodMk_left)

/-- Exponential moments of the field of one label. -/
theorem tsys_exp_one (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (l : TLabel) (c : ℝ) :
    Integrable (fun p => Real.exp (c * |β l.1 * z (tsample p.2 l).1 p.1.2|))
      (tsysLaw G β z hz.meas Q₀ γ) := by
  have := hz.prob
  set b := β l.1
  have hm := measurable_exp_field (Ω₀ := Ω₀) hz (c * |b|)
  have hm' := measurable_exp_field (Ω₀ := Ω₀) hz (|b| + c * |b|)
  have he (p : (Ω₀ × Γ) × (E × E)) : c * |b * z p.2.1 p.1.2| = c * |b| * |z p.2.1 p.1.2| := by
    rw [abs_mul]; ring
  have h0 : Measurable fun p : (Ω₀ × Γ) × (E × E) => Real.exp (c * |b * z p.2.1 p.1.2|) :=
    Real.measurable_exp.comp ((continuous_abs.measurable.comp ((hz.meas.comp
      (f := fun p : (Ω₀ × Γ) × (E × E) => (p.2.1, p.1.2)) (by fun_prop)).const_mul b)).const_mul c)
  refine ⟨(h0.comp (measurable_fst.prodMk ((tsys_measurable_tsample l).comp
    measurable_snd))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => (Real.exp_pos _).le)]
  have h1 := tsys_lintegral_one (G := G) (β := β) (Q₀ := Q₀) (γ := γ) hz.meas l h0.ennreal_ofReal
  refine h1.trans_lt ?_
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (Real.exp (b ^ 2 / 2)) * ∫⁻ w, ENNReal.ofReal
        (Real.exp ((|b| + c * |b|) * |z w.1 q.2|)) ∂G l.1 q.1 ∂(Q₀.prod γ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [tsys_weight_ae (G := G l.1) (Q₀ := Q₀) hz (hG l.1) b] with q hq
        refine (tsys_lintegral_tilt_le hz.meas (hG l.1 q.1) hq
          (h0.ennreal_ofReal.comp measurable_prodMk_left)).trans ?_
        have h2 : Measurable fun w : E × E =>
            ENNReal.ofReal (Real.exp ((|b| + c * |b|) * |z w.1 q.2|)) :=
          hm'.comp (f := fun w : E × E => (q, w)) (by fun_prop)
        rw [← lintegral_const_mul _ h2]
        refine lintegral_mono fun w => ?_
        dsimp only [Function.comp_apply]
        rw [← ENNReal.ofReal_mul (typedWeight_pos b z q.2 w).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, he (q, w)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_mul, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (typedWeight_le b z q.2 w) (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (b ^ 2 / 2)) *
        ENNReal.ofReal (2 * Real.exp (1 ^ 2 * (|b| + c * |b|) ^ 2 / 2)) := by
        have h2 : Measurable fun q : Ω₀ × Γ => ∫⁻ w, ENNReal.ofReal
            (Real.exp ((|b| + c * |b|) * |z w.1 q.2|)) ∂G l.1 q.1 :=
          hm'.lintegral_kernel_prod_right' (κ := (G l.1).comap Prod.fst measurable_fst)
        rw [lintegral_const_mul _ h2]
        exact mul_le_mul_right (tsys_lintegral_exp_le hz (hG l.1) _) _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_tfield (hz : Measurable fun p : E × Γ => z p.1 p.2) (l : TLabel) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => β l.1 * z (tsample p.2 l).1 p.1.2 :=
  (hz.comp (f := fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => ((tsample p.2 l).1, p.1.2))
    ((measurable_fst.comp ((tsys_measurable_tsample l).comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))).const_mul _

/-- **Exponential moments** of the fields of finitely many labels. -/
theorem tsys_exp_sum (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (I : Finset TLabel) (c : ℝ) :
    Integrable (fun p => Real.exp (c * ∑ l ∈ I, |β l.1 * z (tsample p.2 l).1 p.1.2|))
      (tsysLaw G β z hz.meas Q₀ γ) := by
  have := hz.prob
  have h1 : Integrable (fun p => 1 + ∑ l : I, Real.exp (|c| * Fintype.card I *
      |β l.1.1 * z (tsample p.2 l.1).1 p.1.2|)) (tsysLaw G β z hz.meas Q₀ γ) :=
    (integrable_const _).add (integrable_finsetSum _ fun l _ => tsys_exp_one hz hG l.1 _)
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      Real.exp (c * ∑ l ∈ I, |β l.1 * z (tsample p.2 l).1 p.1.2|) :=
    Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun l _ =>
      continuous_abs.measurable.comp (measurable_tfield hz.meas l)).const_mul c)
  refine h1.mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_sum_le (abs_nonneg c)
    fun l : I => |β l.1.1 * z (tsample p.2 l.1).1 p.1.2|)
  rw [Finset.sum_coe_sort I fun l : TLabel => |β l.1 * z (tsample p.2 l).1 p.1.2|]
  exact mul_le_mul_of_nonneg_right (le_abs_self c) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end Law

end KacSpinGlass.Limit
