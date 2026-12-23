-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldLaw
public import KacSpinGlass.Limit.TiltDefs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The cavity reweighting: normalization, density and exponential moments

* `tilt_ae`, `integrable_tiltZ_pow`: the weight is integrable, `1 ≤ Z`, and all moments of `Z` are
  finite.
* `integral_cavityLaw`: an integral over `n` vectors of the cavity law is an integral over the
  field and `n` independent vectors of `G`, with the density `∏ a(v_i) cosh Y(v_i) / Z^n`.
* `exp_moment`: all exponential moments of the field at the sampled vectors are finite.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## Finitely many independent draws -/

section Pi

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

theorem measurable_restr (n : ℕ) : Measurable fun (v : ℕ → E) (l : Fin n) => v l :=
  Measurable.of_eval fun l => measurable_pi_apply (l : ℕ)

/-- `n` independent draws from the random law `κ a`. -/
noncomputable def piKernel (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ) : Kernel α (Fin n → E) :=
  (iidKernel κ).map fun v l => v l

theorem piKernel_apply (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ) (a : α) :
    piKernel κ n a = Measure.pi fun _ => κ a := by
  rw [piKernel, Kernel.map_apply _ (measurable_restr n)]
  change (Measure.infinitePi fun _ : ℕ => κ a).map _ = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun l : Fin n => (l : ℕ)) Fin.val_injective,
    Measure.infinitePi_eq_pi]

instance (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (piKernel κ n) :=
  ⟨fun a => by rw [piKernel_apply]; infer_instance⟩

/-- The law of the environment and of the first `n` vectors. -/
theorem sampleLaw_map (P : Measure α) [SFinite P] (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ) :
    (sampleLaw P κ).map (fun p => (p.1, fun l : Fin n => p.2 l)) = P ⊗ₘ piKernel κ n :=
  (Measure.compProd_map (measurable_restr n)).symm

theorem ae_pi_of_ae {μ : Measure E} [IsProbabilityMeasure μ] {n : ℕ} {p : E → Prop}
    (hp : ∀ᵐ v ∂μ, p v) : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ l, p (v l) := by
  refine ae_all_iff.2 fun l => ?_
  have key : QuasiMeasurePreserving (Function.eval l) (Measure.pi fun _ : Fin n => μ) μ :=
    Measure.quasiMeasurePreserving_eval _ l
  exact key.ae hp

/-- The product of `n` equal laws with a density. -/
theorem pi_withDensity (μ : Measure E) [IsProbabilityMeasure μ] {d : E → ℝ≥0∞} (hd : Measurable d)
    [IsProbabilityMeasure (μ.withDensity d)] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ.withDensity d)
      = (Measure.pi fun _ : Fin n => μ).withDensity fun v => ∏ l, d (v l) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have h1 : ∀ v : Fin n → E, (Set.univ.pi s).indicator (fun v => ∏ l, d (v l)) v
      = ∏ l, (s l).indicator d (v l) := fun v => by
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun l _ => (Set.indicator_of_mem (hv l (Set.mem_univ l)) d).symm
    · rw [Set.indicator_of_notMem hv]
      obtain ⟨l, hl⟩ : ∃ l, v l ∉ s l := by simpa [Set.mem_pi] using hv
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl d)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr h1,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun l (v : Fin n → E) => (s l).indicator d (v l))
      (iIndepFun_pi fun l => (hd.indicator (hs l)).aemeasurable)
      fun l => (hd.indicator (hs l)).comp (measurable_pi_apply l)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin n => μ) l).lintegral_comp (hd.indicator (hs l)),
    lintegral_indicator (hs l), withDensity_apply _ (hs l)]

end Pi

/-! ## The weight for a fixed environment and a fixed field -/

theorem cosh_le_exp_abs' (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|y|) ≤ Real.exp |y| := Real.exp_le_exp.2 (by linarith [abs_nonneg y])
  linarith

theorem abs_sinh_le_cosh (y : ℝ) : |Real.sinh y| ≤ Real.cosh y := by
  rw [abs_le]
  constructor
  · have := Real.exp_pos y; rw [← Real.cosh_add_sinh] at this; linarith
  · exact (Real.sinh_lt_cosh y).le

theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  exact abs_sinh_le_cosh x

theorem measurable_tanh : Measurable Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.measurable_sinh.div Real.measurable_cosh

section One

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {a y : E → ℝ}

/-- The density of `n` vectors of the reweighted law with respect to `n` vectors of `μ`. -/
noncomputable def tiltW (μ : Measure E) (a y : E → ℝ) (n : ℕ) (v : Fin n → E) : ℝ :=
  (∏ l, a (v l) * Real.cosh (y (v l))) / tiltZ μ a y ^ n

theorem one_le_tiltZ (ha : IsTiltWeight a) (hball : ∀ᵐ v ∂μ, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) : 1 ≤ tiltZ μ a y := by
  have h : ∫ _v : E, (1 : ℝ) ∂μ ≤ ∫ v, a v * Real.cosh (y v) ∂μ := by
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [hball] with v hv
    exact one_le_mul_of_one_le_of_one_le (ha.one_le v hv) (Real.one_le_cosh _)
  rwa [integral_const, probReal_univ, one_smul] at h

theorem tiltZ_nonneg (ha : IsTiltWeight a) : 0 ≤ tiltZ μ a y :=
  integral_nonneg fun v => mul_nonneg (ha.pos v).le (Real.cosh_pos _).le

/-- The inverse of the normalization is at most `1`, also where the weight is not integrable. -/
theorem inv_tiltZ_le_one (ha : IsTiltWeight a) (hball : ∀ᵐ v ∂μ, ‖v‖ ≤ 1) :
    (tiltZ μ a y)⁻¹ ≤ 1 := by
  by_cases hi : Integrable (fun v => a v * Real.cosh (y v)) μ
  · exact inv_le_one_of_one_le₀ (one_le_tiltZ ha hball hi)
  · rw [tiltZ, integral_undef hi, inv_zero]; exact zero_le_one

theorem tiltW_nonneg (ha : IsTiltWeight a) (n : ℕ) (v : Fin n → E) : 0 ≤ tiltW μ a y n v :=
  div_nonneg (Finset.prod_nonneg fun _ _ =>mul_nonneg (ha.pos _).le (Real.cosh_pos _).le)
    (pow_nonneg (tiltZ_nonneg ha) n)

theorem prod_weight_le (ha : IsTiltWeight a) {A : ℝ} (hA : ∀ v, ‖v‖ ≤ 1 → a v ≤ A) {n : ℕ}
    {v : Fin n → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    ∏ l, a (v l) * Real.cosh (y (v l)) ≤ A ^ n * Real.exp (∑ l, |y (v l)|) := by
  calc ∏ l, a (v l) * Real.cosh (y (v l))
      ≤ ∏ l, A * Real.exp |y (v l)| := Finset.prod_le_prod₀
        (fun _ _ => mul_nonneg (ha.pos _).le (Real.cosh_pos _).le) fun l _ =>
          mul_le_mul (hA _ (hv l)) (cosh_le_exp_abs' _) (Real.cosh_pos _).le
            ((ha.pos _).le.trans (hA _ (hv l)))
    _ = A ^ n * Real.exp (∑ l, |y (v l)|) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]; simp

theorem tiltW_le (ha : IsTiltWeight a) (hball : ∀ᵐ v ∂μ, ‖v‖ ≤ 1) {A : ℝ}
    (hA : ∀ v, ‖v‖ ≤ 1 → a v ≤ A) {n : ℕ} {v : Fin n → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    tiltW μ a y n v ≤ A ^ n * Real.exp (∑ l, |y (v l)|) := by
  have h0 : 0 ≤ (tiltZ μ a y)⁻¹ := inv_nonneg.2 (tiltZ_nonneg ha)
  have h1 : (tiltZ μ a y)⁻¹ ^ n ≤ 1 := pow_le_one₀ h0 (inv_tiltZ_le_one ha hball)
  have h2 : 0 ≤ ∏ l, a (v l) * Real.cosh (y (v l)) :=
    Finset.prod_nonneg fun l _ => mul_nonneg (ha.pos _).le (Real.cosh_pos _).le
  rw [tiltW, div_eq_mul_inv, ← inv_pow]
  exact (mul_le_of_le_one_right h2 h1).trans (prod_weight_le ha hA hv)

/-- `n` independent draws from the reweighted law. -/
theorem pi_tiltMeasure (ha : IsTiltWeight a) (hy : Measurable y)
    (hi : Integrable (fun v => a v * Real.cosh (y v)) μ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => tiltMeasure μ a y)
      = (Measure.pi fun _ : Fin n => μ).withDensity fun v => ENNReal.ofReal (tiltW μ a y n v) := by
  have hprob := isProbabilityMeasure_tiltMeasure μ (y := y) ha.pos
  have hm : Measurable fun v => ENNReal.ofReal (a v * Real.cosh (y v) / tiltZ μ a y) :=
    ((ha.meas.mul (Real.measurable_cosh.comp hy)).div_const _).ennreal_ofReal
  have he : tiltMeasure μ a y
      = μ.withDensity fun v => ENNReal.ofReal (a v * Real.cosh (y v) / tiltZ μ a y) := by
    rw [tiltMeasure, ite_eq_left hi]
  rw [he] at hprob ⊢
  rw [pi_withDensity μ hm n]
  congr 1
  funext v
  rw [← ENNReal.ofReal_prod_of_nonneg fun l _ =>
    div_nonneg (mul_nonneg (ha.pos _).le (Real.cosh_pos _).le) (tiltZ_nonneg ha),
    Finset.prod_div_distrib, tiltW]
  simp

end One

/-! ## The untilted law -/

section Base

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The joint law of the environment, the field and `n` independent vectors from `G`. -/
noncomputable def baseLaw (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) (γ : Measure Γ)
    (n : ℕ) : Measure ((Ω₀ × Γ) × (Fin n → E)) :=
  (Q.prod γ) ⊗ₘ piKernel (G.comap Prod.fst measurable_fst) n

variable (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) [IsProbabilityMeasure Q]
  (γ : Measure Γ) [IsProbabilityMeasure γ]

instance (n : ℕ) : IsProbabilityMeasure (baseLaw G Q γ n) :=
  inferInstanceAs (IsProbabilityMeasure ((Q.prod γ) ⊗ₘ _))

/-- Under the untilted law the field is independent of the environment and the vectors. -/
theorem baseLaw_eq_map (n : ℕ) : baseLaw G Q γ n
    = ((Q ⊗ₘ piKernel G n).prod γ).map fun q => ((q.1.1, q.2), q.1.2) := by
  have hm : Measurable fun q : (Ω₀ × (Fin n → E)) × Γ => ((q.1.1, q.2), q.1.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm,
    lintegral_prod (fun q : (Ω₀ × (Fin n → E)) × Γ => f ((q.1.1, q.2), q.1.2))
      (hf.comp hm).aemeasurable,
    Measure.lintegral_compProd (f := fun q => ∫⁻ g, f ((q.1, g), q.2) ∂γ)
      (hf.comp hm).lintegral_prod_right', baseLaw, Measure.lintegral_compProd hf,
    lintegral_prod _ hf.lintegral_kernel_prod_right'.aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [piKernel_apply, Kernel.comap_apply]
  exact lintegral_lintegral_swap (hf.comp (by fun_prop : Measurable fun q : Γ × (Fin n → E) =>
    ((ω, q.1), q.2))).aemeasurable

variable {G Q γ}

/-- The slices of an integrable function over the field. -/
theorem integrable_prod_of_base {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hH : Integrable H (baseLaw G Q γ n)) :
    Integrable (fun q : (Ω₀ × (Fin n → E)) × Γ => H ((q.1.1, q.2), q.1.2))
      ((Q ⊗ₘ piKernel G n).prod γ) := by
  rw [baseLaw_eq_map] at hH
  exact hH.comp_measurable (by fun_prop)

/-- The field can be integrated first. -/
theorem integral_base {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hH : Integrable H (baseLaw G Q γ n)) :
    ∫ q, H q ∂baseLaw G Q γ n
      = ∫ q, ∫ g, H ((q.1, g), q.2) ∂γ ∂(Q ⊗ₘ piKernel G n) := by
  have h1 := integrable_prod_of_base hH
  rw [baseLaw_eq_map] at hH ⊢
  rw [integral_map (by fun_prop) hH.aestronglyMeasurable, integral_prod _ h1]

theorem integrable_integral_base {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hH : Integrable H (baseLaw G Q γ n)) :
    Integrable (fun p : Ω₀ × Γ => ∫ v, H (p, v) ∂(Measure.pi fun _ => G p.1)) (Q.prod γ) := by
  rw [baseLaw, Measure.compProd] at hH
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, piKernel_apply, Kernel.comap_apply]
    using hH.integral_compProd

theorem ae_integrable_base {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hH : Integrable H (baseLaw G Q γ n)) :
    ∀ᵐ p ∂Q.prod γ, Integrable (fun v => H (p, v)) (Measure.pi fun _ => G p.1) := by
  rw [baseLaw, Measure.integrable_compProd_iff hH.aestronglyMeasurable] at hH
  simpa only [piKernel_apply, Kernel.comap_apply] using hH.1

/-- The vectors can be integrated first. -/
theorem integral_base' {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ}
    (hH : Integrable H (baseLaw G Q γ n)) :
    ∫ q, H q ∂baseLaw G Q γ n
      = ∫ ω, ∫ g, ∫ v, H ((ω, g), v) ∂(Measure.pi fun _ => G ω) ∂γ ∂Q := by
  have h1 := integrable_integral_base hH
  rw [baseLaw, Measure.integral_compProd hH]
  simp only [piKernel_apply, Kernel.comap_apply]
  exact integral_prod _ h1

theorem ae_base_ball (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂Q, ∀ᵐ v ∂piKernel G n ω, ∀ l, ‖v l‖ ≤ 1 := by
  filter_upwards [hball] with ω hω
  rw [piKernel_apply]
  exact ae_pi_of_ae hω

variable {β : ℝ} {Y : E → Γ → ℝ}

/-- The field at one of the vectors. -/
theorem measurable_field_eval (hY : Measurable fun p : E × Γ => Y p.1 p.2) {ι : Type*} (l : ι) :
    Measurable fun q : (Ω₀ × Γ) × (ι → E) => Y (q.2 l) q.1.2 :=
  hY.comp (f := fun q : (Ω₀ × Γ) × (ι → E) => (q.2 l, q.1.2))
    (((measurable_pi_apply l).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

theorem measurable_sum_abs (hY : Measurable fun p : E × Γ => Y p.1 p.2) (n : ℕ) :
    Measurable fun q : (Ω₀ × Γ) × (Fin n → E) => ∑ l, |Y (q.2 l) q.1.2| :=
  Finset.measurable_sum _ fun l _ =>
    continuous_abs.measurable.comp (measurable_field_eval hY l)

theorem integrable_base_exp (h : IsFieldLaw β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun q : (Ω₀ × Γ) × (Fin n → E) => Real.exp (c * ∑ l, |Y (q.2 l) q.1.2|))
      (baseLaw G Q γ n) := by
  have hm : Measurable fun q : (Ω₀ × Γ) × (Fin n → E) =>
      Real.exp (c * ∑ l, |Y (q.2 l) q.1.2|) :=
    Real.measurable_exp.comp ((measurable_sum_abs h.meas n).const_mul c)
  have hsw : Measurable fun q : (Ω₀ × (Fin n → E)) × Γ => ((q.1.1, q.2), q.1.2) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun q => (Real.exp_pos _).le), baseLaw_eq_map,
    lintegral_map hm.ennreal_ofReal hsw,
    lintegral_prod (fun q : (Ω₀ × (Fin n → E)) × Γ => ENNReal.ofReal
      (Real.exp (c * ∑ l, |Y (q.1.2 l) q.2|))) (hm.ennreal_ofReal.comp hsw).aemeasurable,
    Measure.lintegral_compProd (f := fun q : Ω₀ × (Fin n → E) => ∫⁻ g,
      ENNReal.ofReal (Real.exp (c * ∑ l, |Y (q.2 l) g|)) ∂γ)
      (hm.ennreal_ofReal.comp hsw).lintegral_prod_right']
  calc ∫⁻ ω, ∫⁻ v, ∫⁻ g, ENNReal.ofReal (Real.exp (c * ∑ l, |Y (v l) g|)) ∂γ ∂piKernel G n ω ∂Q
      ≤ ∫⁻ _ω, ∫⁻ _v, ENNReal.ofReal (expBound β c n) ∂piKernel G n _ω ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_base_ball hball n] with ω hω
        refine lintegral_mono_ae ?_
        filter_upwards [hω] with v hv
        rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_sum hc v)
          (.of_forall fun g => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (by simpa using h.integral_exp_sum_le hc hv)
    _ < ∞ := by simp

/-- The integrability test: an exponential bound on the unit ball. -/
theorem integrable_base (h : IsFieldLaw β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    {n : ℕ} {H : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hH : Measurable H) {C c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ ω, (∀ᵐ v ∂G ω, ‖v‖ ≤ 1) → ∀ g (v : Fin n → E), (∀ l, ‖v l‖ ≤ 1) →
      |H ((ω, g), v)| ≤ C * Real.exp (c * ∑ l, |Y (v l) g|)) :
    Integrable H (baseLaw G Q γ n) := by
  refine ((integrable_base_exp h hball n hc).const_mul C).mono' hH.aestronglyMeasurable ?_
  have hω : ∀ᵐ p ∂Q.prod γ, ∀ᵐ v ∂G p.1, ‖v‖ ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hball
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · exact measurableSet_le hH.norm (Real.measurable_exp.comp
      ((measurable_sum_abs h.meas n).const_mul c) |>.const_mul C)
  · filter_upwards [hω] with p hp
    rw [piKernel_apply]
    filter_upwards [ae_pi_of_ae hp] with v hv
    exact hb p.1 hp p.2 v hv

end Base

/-! ## The cavity law -/

section Cavity

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ} {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ}

theorem measurable_weight (ha : Measurable a) (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun q : (Ω₀ × Γ) × E => a q.2 * Real.cosh (Y q.2 q.1.2) :=
  (ha.comp measurable_snd).mul (Real.measurable_cosh.comp
    (hY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

theorem measurable_tiltZ (G : Kernel Ω₀ E) [IsMarkovKernel G] (ha : Measurable a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun p : Ω₀ × Γ => tiltZ (G p.1) a fun v => Y v p.2 :=
  (StronglyMeasurable.integral_kernel_prod_right (κ := G.comap Prod.fst measurable_fst)
    (measurable_weight ha hY).stronglyMeasurable).measurable

theorem measurable_prod_weight (ha : Measurable a) (hY : Measurable fun p : E × Γ => Y p.1 p.2)
    (n : ℕ) : Measurable fun q : (Ω₀ × Γ) × (Fin n → E) =>
      ∏ l, a (q.2 l) * Real.cosh (Y (q.2 l) q.1.2) :=
  Finset.measurable_prod _ fun l _ => (measurable_weight ha hY).comp
    (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))

theorem measurable_tiltW (G : Kernel Ω₀ E) [IsMarkovKernel G] (ha : Measurable a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (n : ℕ) :
    Measurable fun q : (Ω₀ × Γ) × (Fin n → E) =>
      tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 :=
  (measurable_prod_weight ha hY n).div
    (((measurable_tiltZ G ha hY).comp measurable_fst).pow_const n)

theorem integrable_prod_weight (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (n : ℕ) :
    Integrable (fun q : (Ω₀ × Γ) × (Fin n → E) => ∏ l, a (q.2 l) * Real.cosh (Y (q.2 l) q.1.2))
      (baseLaw G Q γ n) := by
  obtain ⟨A, hA⟩ := ha.bdd
  refine integrable_base h hball (measurable_prod_weight ha.meas h.meas n) (C := A ^ n)
    zero_le_one fun ω _ g v hv => ?_
  rw [one_mul, abs_of_nonneg (Finset.prod_nonneg fun l _ =>
    mul_nonneg (ha.pos _).le (Real.cosh_pos _).le)]
  exact prod_weight_le (y := fun v => Y v g) ha hA hv

theorem ae_integrable_weight (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) :
    ∀ᵐ p ∂Q.prod γ, Integrable (fun v => a v * Real.cosh (Y v p.2)) (G p.1) := by
  filter_upwards [ae_integrable_base (integrable_prod_weight h hball ha 1)] with p hp
  have hm : Measurable fun v => a v * Real.cosh (Y v p.2) :=
    (measurable_weight ha.meas h.meas).comp (measurable_const.prodMk measurable_id)
  refine ((measurePreserving_eval (fun _ : Fin 1 => G p.1) 0).integrable_comp
    hm.aestronglyMeasurable).1 ?_
  simpa [Function.comp_def] using hp

/-- **The normalization.** Almost surely the weight is integrable and `Z ≥ 1`. -/
theorem tilt_ae (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) :
    ∀ᵐ p ∂Q.prod γ, Integrable (fun v => a v * Real.cosh (Y v p.2)) (G p.1) ∧
      1 ≤ tiltZ (G p.1) a fun v => Y v p.2 := by
  have := h.prob
  have hω : ∀ᵐ p ∂Q.prod γ, ∀ᵐ v ∂G p.1, ‖v‖ ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hball
  filter_upwards [ae_integrable_weight h.law hball ha, hω] with p hp hb
  exact ⟨hp, one_le_tiltZ ha hb hp⟩

/-- All moments of the normalization are finite. -/
theorem integrable_tiltZ_pow (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) (k : ℕ) :
    Integrable (fun p : Ω₀ × Γ => (tiltZ (G p.1) a fun v => Y v p.2) ^ k) (Q.prod γ) := by
  have := h.prob
  have key := integrable_integral_base (integrable_prod_weight h.law hball ha k)
  refine key.congr (.of_forall fun p => ?_)
  simpa [tiltZ] using integral_fintype_prod_eq_pow (ι := Fin k) (μ := G p.1)
    fun v => a v * Real.cosh (Y v p.2)

/-- The law of the environment, the field and `n` vectors has the density
`∏ a(v_i) cosh Y(v_i) / Z ^ n`. -/
theorem cavityLaw_map (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (n : ℕ) :
    (cavityLaw G Q γ ha h.meas).map (fun p => (p.1, fun l : Fin n => p.2 l))
      = (baseLaw G Q γ n).withDensity
          fun q => ENNReal.ofReal (tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2) := by
  have hM := isMarkovKernel_tiltKernel G ha h.meas
  have hW := (measurable_tiltW G ha.meas h.meas n).ennreal_ofReal
  rw [cavityLaw, sampleLaw_map]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_withDensity_eq_lintegral_mul _ hW hf, baseLaw,
    Measure.lintegral_compProd (hW.mul hf)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_integrable_weight h hball ha] with p hp
  have hy : Measurable fun v => Y v p.2 := h.meas.comp (measurable_id.prodMk measurable_const)
  rw [piKernel_apply, piKernel_apply, Kernel.comap_apply, tiltKernel_apply,
    pi_tiltMeasure ha hy hp]
  exact lintegral_withDensity_eq_lintegral_mul _ (hW.comp measurable_prodMk_left)
    (hf.comp measurable_prodMk_left)

theorem measurable_restr_pair (n : ℕ) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun l : Fin n => p.2 l) :=
  measurable_fst.prodMk ((measurable_restr n).comp measurable_snd)

theorem integral_cavityLaw_base (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) {n : ℕ}
    {F : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hF : Measurable F) :
    ∫ p, F (p.1, fun l => p.2 l) ∂cavityLaw G Q γ ha h.meas
      = ∫ q, tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * F q ∂baseLaw G Q γ n := by
  rw [← integral_map (φ := fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun l : Fin n => p.2 l))
    (measurable_restr_pair n).aemeasurable hF.aestronglyMeasurable, cavityLaw_map h hball ha n,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_tiltW G ha.meas h.meas n).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun q => by
    simp only [ENNReal.toReal_ofReal (tiltW_nonneg ha n _), smul_eq_mul])

theorem integrable_cavityLaw_iff (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) {n : ℕ}
    {F : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hF : Measurable F) :
    Integrable (fun p => F (p.1, fun l => p.2 l)) (cavityLaw G Q γ ha h.meas)
      ↔ Integrable (fun q => tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * F q)
          (baseLaw G Q γ n) := by
  have h1 := integrable_map_measure (μ := cavityLaw G Q γ ha h.meas) (g := F)
    (f := fun p : (Ω₀ × Γ) × (ℕ → E) => (p.1, fun l : Fin n => p.2 l))
    hF.aestronglyMeasurable (measurable_restr_pair n).aemeasurable
  refine h1.symm.trans ?_
  rw [cavityLaw_map h hball ha n, integrable_withDensity_iff_integrable_smul'
    (measurable_tiltW G ha.meas h.meas n).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (tiltW_nonneg ha n _), smul_eq_mul]

/-- **The density formula.** An integral over the environment, the field and `n` vectors of the
cavity law, for an integrable function. -/
theorem integral_cavityLaw (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) {n : ℕ} {F : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hF : Measurable F)
    (hi : Integrable (fun p => F (p.1, fun l => p.2 l)) (cavityLaw G Q γ ha h.meas)) :
    ∫ p, F (p.1, fun l => p.2 l) ∂cavityLaw G Q γ ha h.meas
      = ∫ ω, ∫ g, ∫ v, F ((ω, g), v) * ((∏ l, a (v l) * Real.cosh (Y (v l) g))
          / (tiltZ (G ω) a fun v => Y v g) ^ n) ∂(Measure.pi fun _ => G ω) ∂γ ∂Q := by
  have := h.prob
  rw [integral_cavityLaw_base h.law hball ha hF,
    integral_base' ((integrable_cavityLaw_iff h.law hball ha hF).1 hi)]
  simp only [tiltW, mul_comm]

/-- The integrability test for the cavity law, and for its density form. -/
theorem integrable_base_tiltW (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) {n : ℕ}
    {F : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hF : Measurable F) {C c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ ω, (∀ᵐ v ∂G ω, ‖v‖ ≤ 1) → ∀ g (v : Fin n → E), (∀ l, ‖v l‖ ≤ 1) →
      |F ((ω, g), v)| ≤ C * Real.exp (c * ∑ l, |Y (v l) g|)) :
    Integrable (fun q => tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * F q)
      (baseLaw G Q γ n) := by
  obtain ⟨A, hA⟩ := ha.bdd
  refine integrable_base h hball ((measurable_tiltW G ha.meas h.meas n).mul hF)
    (C := A ^ n * C) (c := 1 + c) (by linarith) fun ω hω g v hv => ?_
  have h1 := tiltW_le (y := fun v => Y v g) ha hω hA hv
  have h2 := hb ω hω g v hv
  have h0 := tiltW_nonneg (μ := G ω) (y := fun v => Y v g) ha n v
  rw [abs_mul, abs_of_nonneg h0]
  calc _ ≤ (A ^ n * Real.exp (∑ l, |Y (v l) g|)) * (C * Real.exp (c * ∑ l, |Y (v l) g|)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (h0.trans h1)
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

theorem integrable_cavityLaw (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) {n : ℕ}
    {F : (Ω₀ × Γ) × (Fin n → E) → ℝ} (hF : Measurable F) {C c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ ω, (∀ᵐ v ∂G ω, ‖v‖ ≤ 1) → ∀ g (v : Fin n → E), (∀ l, ‖v l‖ ≤ 1) →
      |F ((ω, g), v)| ≤ C * Real.exp (c * ∑ l, |Y (v l) g|)) :
    Integrable (fun p => F (p.1, fun l => p.2 l)) (cavityLaw G Q γ ha h.meas) :=
  (integrable_cavityLaw_iff h hball ha hF).2 (integrable_base_tiltW h hball ha hF hc hb)

/-- **Joint exponential moments** of the field at the first `n` sampled vectors. -/
theorem exp_moment_sum (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p => Real.exp (c * ∑ l : Fin n, |Y (p.2 l) p.1.2|))
      (cavityLaw G Q γ ha h.meas) := by
  have := h.prob
  exact integrable_cavityLaw h.law hball ha
    (F := fun q : (Ω₀ × Γ) × (Fin n → E) => Real.exp (c * ∑ l, |Y (q.2 l) q.1.2|))
    (Real.measurable_exp.comp ((measurable_sum_abs h.meas n).const_mul c)) (C := 1) hc
    fun ω _ g v _ => by rw [one_mul, abs_of_pos (Real.exp_pos _)]

/-- **Exponential moments** of the field at one sampled vector. -/
theorem exp_moment (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) (i : ℕ) (c : ℝ) :
    Integrable (fun p => Real.exp (c * |Y (p.2 i) p.1.2|)) (cavityLaw G Q γ ha h.meas) := by
  refine (exp_moment_sum h hball ha (i + 1) (abs_nonneg c)).mono' ?_ (.of_forall fun p => ?_)
  · exact (Real.measurable_exp.comp ((continuous_abs.measurable.comp
      (measurable_field_eval h.meas i)).const_mul c)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : |Y (p.2 i) p.1.2| ≤ ∑ l : Fin (i + 1), |Y (p.2 l) p.1.2| :=
      Finset.single_le_sum (f := fun l : Fin (i + 1) => |Y (p.2 l) p.1.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (Fin.last i))
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)))

end Cavity

end KacSpinGlass.Limit
