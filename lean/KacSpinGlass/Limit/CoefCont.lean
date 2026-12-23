-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Parisi
public import KacSpinGlass.Limit.Diffusion
public import KacSpinGlass.Limit.ScalarFromDensity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The coefficients of the Parisi diffusion are bounded by `1` and continuous in the overlap levels
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {X : ℝ → ℝ → ℝ → Ω → ℝ} {β : ℝ} {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

private lemma coefCont_abs_integral_le_one [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : ∀ ω, |f ω| ≤ 1) :
    |∫ ω, f ω ∂P| ≤ 1 := by
  by_cases hi : Integrable f P
  · calc
      |∫ ω, f ω ∂P| ≤ ∫ ω, |f ω| ∂P := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := P) f)
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        apply integral_mono_ae
          (by simpa only [Real.norm_eq_abs] using hi.norm)
          (integrable_const 1)
        exact Filter.Eventually.of_forall hf
      _ = 1 := by simp
  · rw [integral_undef hi, abs_zero]
    exact zero_le_one

private lemma coefCont_u_neg
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    {t : ℝ} (ht : t ∈ Icc 0 (β ^ 2)) (x : ℝ) :
    u t (-x) = -u t x := by
  have hd : HasDerivAt (fun y : ℝ => φ t (-y)) (-u t (-x)) x := by
    convert! (sol.deriv_phi t ht (-x)).comp x ((hasDerivAt_id x).neg) using 1 <;>
      simp [Function.comp_def]
  have he : (fun y : ℝ => φ t (-y)) = φ t := by
    funext y
    exact sol.even_phi t ht y
  rw [he] at hd
  have h := hd.unique (sol.deriv_phi t ht x)
  linarith

private lemma coefCont_u_sub_le
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    {t : ℝ} (ht : t ∈ Icc 0 (β ^ 2)) (x y : ℝ) :
    |u t x - u t y| ≤ |x - y| := by
  have hbound : ∀ z ∈ (univ : Set ℝ), ‖V t z‖ ≤ (1 : ℝ) := by
    intro z _
    rw [Real.norm_eq_abs, abs_of_pos (sol.V_pos t ht z)]
    exact (sol.V_le t ht z).trans (sub_le_self _ (sq_nonneg _))
  have h :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (_ : z ∈ (univ : Set ℝ)) => (sol.deriv_u t ht z).hasDerivWithinAt)
      hbound convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma coefCont_start
    (hX : IsParisiDiffusionOf β μ u P B X)
    {r : ℝ} (hr : r ∈ Icc 0 (β ^ 2)) (x : ℝ) :
    ∀ᵐ ω ∂P, X r x r ω = x := by
  filter_upwards [(hX.flow r hr x).2] with ω hω
  simpa using hω.2 r ⟨le_rfl, hr.2⟩

/-- The transition moments are bounded by `1`. -/
theorem abs_moment_le (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X) (a : ℕ) {r t : ℝ} (hr : r ∈ Icc 0 (β ^ 2))
    (ht : t ∈ Icc r (β ^ 2)) (x : ℝ) : |∫ ω, u t (X r x t ω) ^ a ∂P| ≤ 1 := by
  letI : IsProbabilityMeasure P := hX.prob
  have ht0 : t ∈ Icc 0 (β ^ 2) := ⟨hr.1.trans ht.1, ht.2⟩
  apply coefCont_abs_integral_le_one
  intro ω
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (sol.abs_u_lt t ht0 _).le

private lemma coefCont_moment_integrable
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X) (a : ℕ) {r t : ℝ}
    (hr : r ∈ Icc 0 (β ^ 2)) (ht : t ∈ Icc r (β ^ 2)) (x : ℝ) :
    Integrable (fun ω => u t (X r x t ω) ^ a) P := by
  letI : IsProbabilityMeasure P := hX.prob
  have ht0 : t ∈ Icc 0 (β ^ 2) := ⟨hr.1.trans ht.1, ht.2⟩
  have hu : Continuous (u t) := by
    exact continuous_iff_continuousAt.2 fun y => (sol.deriv_u t ht0 y).continuousAt
  have hm : Measurable (fun ω => u t (X r x t ω) ^ a) :=
    (hu.pow a).measurable.comp ((hX.flow r hr x).1 t)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (sol.abs_u_lt t ht0 _).le

private lemma coefCont_distFun_bounds [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ distFun (covMeasure β μ) t ∧ distFun (covMeasure β μ) t ≤ 1 := by
  letI : IsProbabilityMeasure (covMeasure β μ) := by
    constructor
    change (μ.map (fun q : ℝ => β ^ 2 * q)) univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  constructor
  · exact ENNReal.toReal_nonneg
  · exact measureReal_le_one

private lemma coefCont_drift_integrableOn [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    {r : ℝ} (hr : r ∈ Icc 0 (β ^ 2)) {Y : ℝ → ℝ}
    (hY : ContinuousOn Y (Icc r (β ^ 2))) :
    IntegrableOn (fun s => distFun (covMeasure β μ) s * u s (Y s))
      (Icc r (β ^ 2)) := by
  letI : IsProbabilityMeasure (covMeasure β μ) := by
    constructor
    change (μ.map (fun q : ℝ => β ^ 2 * q)) univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have ha : Monotone (distFun (covMeasure β μ)) := by
    intro s t hst
    change ((covMeasure β μ) (Iic s)).toReal ≤
      ((covMeasure β μ) (Iic t)).toReal
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Iic_subset_Iic.mpr hst))
  have hu : ContinuousOn (fun s => u s (Y s)) (Icc r (β ^ 2)) := by
    apply sol.cont_u.comp (continuousOn_id.prodMk hY)
    intro s hs
    exact ⟨⟨hr.1.trans hs.1, hs.2⟩, mem_univ _⟩
  have hm :
      AEStronglyMeasurable
        (fun s => distFun (covMeasure β μ) s * u s (Y s))
        (volume.restrict (Icc r (β ^ 2))) :=
    ha.measurable.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable measurableSet_Icc)
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc r (β ^ 2)) :=
    continuousOn_const.integrableOn_Icc
  apply hc.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hd := coefCont_distFun_bounds (β := β) (μ := μ) s
  have hs0 : s ∈ Icc 0 (β ^ 2) := ⟨hr.1.trans hs.1, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd.1]
  calc
    distFun (covMeasure β μ) s * |u s (Y s)| ≤ 1 * 1 :=
      mul_le_mul hd.2 (sol.abs_u_lt s hs0 _).le (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The displacement from the starting point is controlled without comparing two starts. -/
private lemma coefCont_short_bound [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X)
    {r : ℝ} (hr : r ∈ Icc 0 (β ^ 2)) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc r (β ^ 2),
      |X r x t ω - x| ≤ (t - r) + |B t.toNNReal ω - B r.toNNReal ω| := by
  filter_upwards [(hX.flow r hr x).2] with ω hω
  intro t ht
  have hi :
      |∫ s in r..t, distFun (covMeasure β μ) s * u s (X r x s ω)| ≤ t - r := by
    have hh :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := r) (b := t) (C := (1 : ℝ))
        (f := fun s => distFun (covMeasure β μ) s * u s (X r x s ω))
        (by
          intro s hs
          have hs' : s ∈ Ioc r t := by
            simpa only [uIoc_of_le ht.1] using hs
          have hs0 : s ∈ Icc 0 (β ^ 2) :=
            ⟨hr.1.trans hs'.1.le, hs'.2.trans ht.2⟩
          have hd := coefCont_distFun_bounds (β := β) (μ := μ) s
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd.1]
          calc
            distFun (covMeasure β μ) s * |u s (X r x s ω)| ≤ 1 * 1 :=
              mul_le_mul hd.2 (sol.abs_u_lt s hs0 _).le
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hh
  rw [hω.2 t ht]
  calc
    |x + (∫ s in r..t, distFun (covMeasure β μ) s * u s (X r x s ω)) +
        (B t.toNNReal ω - B r.toNNReal ω) - x| =
        |(∫ s in r..t, distFun (covMeasure β μ) s * u s (X r x s ω)) +
          (B t.toNNReal ω - B r.toNNReal ω)| := by
            congr 1
            ring
    _ ≤ |∫ s in r..t, distFun (covMeasure β μ) s * u s (X r x s ω)| +
        |B t.toNNReal ω - B r.toNNReal ω| := abs_add_le _ _
    _ ≤ (t - r) + |B t.toNNReal ω - B r.toNNReal ω| := by
      linarith

/-- Deterministic integral-form Gronwall, with the common forcing already cancelled. -/
private lemma coefCont_integral_stability
    {l k c : ℝ} {Y Z g h : ℝ → ℝ}
    (hlk : l ≤ k)
    (hY : ContinuousOn Y (Icc l k))
    (hZ : ContinuousOn Z (Icc l k))
    (hg : IntervalIntegrable g volume l k)
    (hh : IntervalIntegrable h volume l k)
    (hinit : |Y l - Z l| ≤ c)
    (heq : ∀ t ∈ Icc l k,
      Y t - Z t = (Y l - Z l) + ∫ s in l..t, (g s - h s))
    (hlip : ∀ t ∈ Icc l k, |g t - h t| ≤ |Y t - Z t|) :
    ∀ t ∈ Icc l k, |Y t - Z t| ≤ c * Real.exp (t - l) := by
  let clip : ℝ → ℝ := fun s => max l (min k s)
  have hclip : Continuous clip := by
    dsimp only [clip]
    fun_prop
  have hclip_mem (s : ℝ) : clip s ∈ Icc l k :=
    ⟨le_max_left _ _, max_le hlk (min_le_left _ _)⟩
  let f : ℝ → ℝ := fun s => |Y (clip s) - Z (clip s)|
  have hf : Continuous f := by
    have hYc : Continuous (fun s => Y (clip s)) :=
      continuousOn_univ.mp
        (hY.comp hclip.continuousOn (fun s _ => hclip_mem s))
    have hZc : Continuous (fun s => Z (clip s)) :=
      continuousOn_univ.mp
        (hZ.comp hclip.continuousOn (fun s _ => hclip_mem s))
    exact (hYc.sub hZc).abs
  have hext (s : ℝ) (hs : s ∈ Icc l k) : f s = |Y s - Z s| := by
    dsimp only [f, clip]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let F : ℝ → ℝ := fun t => c + ∫ s in l..t, f s
  have hder (t : ℝ) : HasDerivAt F (f t) t := by
    have hd : HasDerivAt (fun t => ∫ s in l..t, f s) (f t) t := by
      apply intervalIntegral.integral_hasDerivAt_right
      all_goals first
      | exact hf.intervalIntegrable _ _
      | exact hf.continuousAt
      | exact hf.stronglyMeasurable.stronglyMeasurableAtFilter
      | exact hf.stronglyMeasurableAtFilter
      | fun_prop
    simpa only [F] using hd.const_add c
  have hFc : Continuous F :=
    continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hbound (t : ℝ) (ht : t ∈ Icc l k) : |Y t - Z t| ≤ F t := by
    have hi : |∫ s in l..t, (g s - h s)| ≤ ∫ s in l..t, f s := by
      simp only [intervalIntegral.integral_of_le ht.1]
      have hgt : IntegrableOn (fun s => g s - h s) (Ioc l t) :=
        (hg.1.sub hh.1).mono_set (Ioc_subset_Ioc le_rfl ht.2)
      calc
        |∫ s in Ioc l t, (g s - h s)| ≤
            ∫ s in Ioc l t, |g s - h s| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (μ := volume.restrict (Ioc l t)) (fun s => g s - h s))
        _ ≤ ∫ s in Ioc l t, f s := by
          apply integral_mono_ae
            (by simpa only [Real.norm_eq_abs] using hgt.norm)
            ((hf.intervalIntegrable l t).1)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs' : s ∈ Icc l k := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [hext s hs']
          exact hlip s hs'
    change |Y t - Z t| ≤ c + ∫ s in l..t, f s
    rw [heq t ht]
    calc
      |(Y l - Z l) + ∫ s in l..t, (g s - h s)| ≤
          |Y l - Z l| + |∫ s in l..t, (g s - h s)| := abs_add_le _ _
      _ ≤ c + ∫ s in l..t, f s := add_le_add hinit hi
  have hc : 0 ≤ c := (abs_nonneg _).trans hinit
  have hgr : ∀ t ∈ Icc l k, ‖F t‖ ≤ gronwallBound c 1 0 (t - l) := by
    apply norm_le_gronwallBound_of_norm_deriv_right_le (f' := f)
    · exact hFc.continuousOn
    · intro t ht
      exact (hder t).hasDerivWithinAt
    · simp [F, Real.norm_eq_abs, abs_of_nonneg hc]
    · intro t ht
      have ht' : t ∈ Icc l k := ⟨ht.1, ht.2.le⟩
      have hft : 0 ≤ f t := by
        rw [hext t ht']
        exact abs_nonneg _
      have hle : f t ≤ |F t| := by
        rw [hext t ht']
        exact (hbound t ht').trans (le_abs_self _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hft, one_mul, add_zero] using hle
  intro t ht
  calc
    |Y t - Z t| ≤ F t := hbound t ht
    _ ≤ ‖F t‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (F t)
    _ ≤ c * Real.exp (t - l) := by
      simpa only [gronwallBound_ε0, one_mul] using hgr t ht

/-- Two solutions of the diffusion equation with different starts stay close to each other. -/
theorem flow_dist_le [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
    {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (hr' : r' ≤ β ^ 2) (x x' : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc r' (β ^ 2), |X r x t ω - X r' x' t ω|
      ≤ (|x - x'| + (r' - r) + |B r'.toNNReal ω - B r.toNNReal ω|) * Real.exp (t - r') := by
  have hrR : r ∈ Icc 0 (β ^ 2) := ⟨hr, hrr.trans hr'⟩
  have hrR' : r' ∈ Icc 0 (β ^ 2) := ⟨hr.trans hrr, hr'⟩
  filter_upwards [(hX.flow r hrR x).2, (hX.flow r' hrR' x').2,
    coefCont_short_bound sol hX hrR x, coefCont_start hX hrR' x'] with
      ω hω hω' hshort hstart
  let g : ℝ → ℝ :=
    fun s => distFun (covMeasure β μ) s * u s (X r x s ω)
  let h : ℝ → ℝ :=
    fun s => distFun (covMeasure β μ) s * u s (X r' x' s ω)
  have hgi : IntegrableOn g (Icc r (β ^ 2)) :=
    coefCont_drift_integrableOn sol hrR hω.1
  have hhi : IntegrableOn h (Icc r' (β ^ 2)) :=
    coefCont_drift_integrableOn sol hrR' hω'.1
  have hgI : IntervalIntegrable g volume r' (β ^ 2) := by
    have hi : IntegrableOn g (uIcc r' (β ^ 2)) := by
      rw [uIcc_of_le hr']
      exact hgi.mono_set (Icc_subset_Icc hrr le_rfl)
    exact hi.intervalIntegrable
  have hhI : IntervalIntegrable h volume r' (β ^ 2) := by
    have hi : IntegrableOn h (uIcc r' (β ^ 2)) := by
      simpa only [uIcc_of_le hr'] using hhi
    exact hi.intervalIntegrable
  have hgrr : IntervalIntegrable g volume r r' := by
    have hi : IntegrableOn g (uIcc r r') := by
      rw [uIcc_of_le hrr]
      exact hgi.mono_set (Icc_subset_Icc le_rfl hr')
    exact hi.intervalIntegrable
  have hinit :
      |X r x r' ω - X r' x' r' ω| ≤
        |x - x'| + (r' - r) + |B r'.toNNReal ω - B r.toNNReal ω| := by
    rw [hstart]
    have hs := hshort r' ⟨hrr, hr'⟩
    calc
      |X r x r' ω - x'| ≤ |X r x r' ω - x| + |x - x'| :=
        abs_sub_le _ _ _
      _ ≤ |x - x'| + (r' - r) +
          |B r'.toNNReal ω - B r.toNNReal ω| := by
        linarith
  have heq : ∀ t ∈ Icc r' (β ^ 2),
      X r x t ω - X r' x' t ω =
        (X r x r' ω - X r' x' r' ω) +
          ∫ s in r'..t, (g s - h s) := by
    intro t ht
    have hgt : IntervalIntegrable g volume r' t := by
      have hi : IntegrableOn g (uIcc r' t) := by
        rw [uIcc_of_le ht.1]
        exact hgi.mono_set (Icc_subset_Icc hrr ht.2)
      exact hi.intervalIntegrable
    have hht : IntervalIntegrable h volume r' t := by
      have hi : IntegrableOn h (uIcc r' t) := by
        rw [uIcc_of_le ht.1]
        exact hhi.mono_set (Icc_subset_Icc le_rfl ht.2)
      exact hi.intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hgrr hgt
    have hYt :
        X r x t ω = x + (∫ s in r..t, g s) +
          (B t.toNNReal ω - B r.toNNReal ω) :=
      hω.2 t ⟨hrr.trans ht.1, ht.2⟩
    have hYr :
        X r x r' ω = x + (∫ s in r..r', g s) +
          (B r'.toNNReal ω - B r.toNNReal ω) :=
      hω.2 r' ⟨hrr, hr'⟩
    have hZt :
        X r' x' t ω = x' + (∫ s in r'..t, h s) +
          (B t.toNNReal ω - B r'.toNNReal ω) :=
      hω'.2 t ht
    rw [intervalIntegral.integral_sub hgt hht, hYt, hZt, hYr, hstart]
    linarith only [hadd]
  have hlip : ∀ t ∈ Icc r' (β ^ 2),
      |g t - h t| ≤ |X r x t ω - X r' x' t ω| := by
    intro t ht
    have ht0 : t ∈ Icc 0 (β ^ 2) :=
      ⟨(hr.trans hrr).trans ht.1, ht.2⟩
    have hd := coefCont_distFun_bounds (β := β) (μ := μ) t
    change
      |distFun (covMeasure β μ) t * u t (X r x t ω) -
        distFun (covMeasure β μ) t * u t (X r' x' t ω)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hd.1]
    calc
      distFun (covMeasure β μ) t *
          |u t (X r x t ω) - u t (X r' x' t ω)| ≤
          1 * |X r x t ω - X r' x' t ω| :=
        mul_le_mul hd.2
          (coefCont_u_sub_le sol ht0 (X r x t ω) (X r' x' t ω))
          (abs_nonneg _) zero_le_one
      _ = |X r x t ω - X r' x' t ω| := one_mul _
  exact coefCont_integral_stability hr'
    (hω.1.mono (Icc_subset_Icc hrr le_rfl)) hω'.1
    hgI hhI hinit heq hlip

/-- Only a countable family of starts is involved in this pathwise convergence statement. -/
private lemma coefCont_path_tendsto [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X)
    {p : ℝ × ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ β ^ 2)
    {s : ℕ → ℝ × ℝ × ℝ}
    (hs : ∀ n, 0 ≤ (s n).1 ∧ (s n).1 ≤ (s n).2.2 ∧ (s n).2.2 ≤ β ^ 2)
    (hlim : Tendsto s atTop (𝓝 p)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => X (s n).1 (s n).2.1 (s n).2.2 ω) atTop
        (𝓝 (X p.1 p.2.1 p.2.2 ω)) := by
  have hpR : p.1 ∈ Icc 0 (β ^ 2) := ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hsR (n : ℕ) : (s n).1 ∈ Icc 0 (β ^ 2) :=
    ⟨(hs n).1, (hs n).2.1.trans (hs n).2.2⟩
  have hcomparison (n : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (max (s n).1 p.1) (β ^ 2),
        |X (s n).1 (s n).2.1 t ω - X p.1 p.2.1 t ω| ≤
          (|(s n).2.1 - p.2.1| + |(s n).1 - p.1| +
            |B (s n).1.toNNReal ω - B p.1.toNNReal ω|) *
              Real.exp (t - max (s n).1 p.1) := by
    by_cases hn : (s n).1 ≤ p.1
    · have hh := flow_dist_le sol hX (hs n).1 hn hpR.2 (s n).2.1 p.2.1
      filter_upwards [hh] with ω hω
      intro t ht
      have hh' := hω t ⟨(max_le_iff.mp ht.1).2, ht.2⟩
      simpa only [max_eq_right hn,
        abs_of_nonpos (sub_nonpos.mpr hn), neg_sub,
        abs_sub_comm (B (s n).1.toNNReal ω) (B p.1.toNNReal ω)] using hh'
    · have hn' : p.1 ≤ (s n).1 := (le_of_not_ge hn)
      have hh := flow_dist_le sol hX hp.1 hn' (hsR n).2 p.2.1 (s n).2.1
      filter_upwards [hh] with ω hω
      intro t ht
      have hh' := hω t ⟨(max_le_iff.mp ht.1).1, ht.2⟩
      simpa only [max_eq_left hn',
        abs_of_nonneg (sub_nonneg.mpr hn'),
        abs_sub_comm (X p.1 p.2.1 t ω) (X (s n).1 (s n).2.1 t ω),
        abs_sub_comm p.2.1 (s n).2.1] using hh'
  have hshort :
      ∀ᵐ ω ∂P, ∀ n, ∀ t ∈ Icc (s n).1 (β ^ 2),
        |X (s n).1 (s n).2.1 t ω - (s n).2.1| ≤
          (t - (s n).1) + |B t.toNNReal ω - B (s n).1.toNNReal ω| :=
    ae_all_iff.2 fun n => coefCont_short_bound sol hX (hsR n) (s n).2.1
  have hB : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => B t.toNNReal ω) := by
    first
    | filter_upwards [hX.brownian.cont] with ω hω
      exact hω.comp (by fun_prop)
    | exact Eventually.of_forall fun ω => (hX.brownian.cont ω).comp (by fun_prop)
  filter_upwards [hB, ae_all_iff.2 hcomparison, hshort,
    (hX.flow p.1 hpR p.2.1).2, coefCont_start hX hpR p.2.1] with
      ω hBω hcomp hshortω hpω hstart
  have hrn : Tendsto (fun n => (s n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hxn : Tendsto (fun n => (s n).2.1) atTop (𝓝 p.2.1) :=
    (continuous_snd.fst.tendsto p).comp hlim
  have htn : Tendsto (fun n => (s n).2.2) atTop (𝓝 p.2.2) :=
    (continuous_snd.snd.tendsto p).comp hlim
  have hconst : Tendsto (fun _ : ℕ => p.1) atTop (𝓝 p.1) := tendsto_const_nhds
  have hmin : Tendsto (fun n => min p.1 (s n).2.2) atTop (𝓝 p.1) := by
    simpa only [min_eq_left hp.2.1] using hconst.min htn
  have hmax : Tendsto (fun n => max p.1 (s n).2.2) atTop (𝓝 p.2.2) := by
    simpa only [max_eq_right hp.2.1] using hconst.max htn
  have hBr :
      Tendsto (fun n => B (s n).1.toNNReal ω) atTop
        (𝓝 (B p.1.toNNReal ω)) :=
    (hBω.tendsto p.1).comp hrn
  have hBm :
      Tendsto (fun n => B (min p.1 (s n).2.2).toNNReal ω) atTop
        (𝓝 (B p.1.toNNReal ω)) :=
    (hBω.tendsto p.1).comp hmin
  let C : ℕ → ℝ := fun n =>
    |(s n).2.1 - p.2.1| + |(s n).1 - p.1| +
      |B (s n).1.toNNReal ω - B p.1.toNNReal ω|
  let D : ℕ → ℝ := fun n =>
    |B (min p.1 (s n).2.2).toNNReal ω - B (s n).1.toNNReal ω|
  have hC : Tendsto C atTop (𝓝 0) := by
    dsimp only [C]
    simpa only [sub_self, abs_zero, zero_add] using
      (((hxn.sub_const p.2.1).abs.add (hrn.sub_const p.1).abs).add
        (hBr.sub_const (B p.1.toNNReal ω)).abs)
  have hD : Tendsto D atTop (𝓝 0) := by
    dsimp only [D]
    simpa only [sub_self, abs_zero] using (hBm.sub hBr).abs
  have hg :
      Tendsto (fun n => (C n + D n) * Real.exp (β ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_add, zero_mul] using
      (hC.add hD).mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => Real.exp (β ^ 2)) atTop (𝓝 (Real.exp (β ^ 2))))
  have hExp : 1 ≤ Real.exp (β ^ 2) := Real.one_le_exp (sq_nonneg β)
  have hbound (n : ℕ) :
      |X (s n).1 (s n).2.1 (s n).2.2 ω -
        X p.1 p.2.1 (max p.1 (s n).2.2) ω| ≤
          (C n + D n) * Real.exp (β ^ 2) := by
    have hCn : 0 ≤ C n := by
      dsimp only [C]
      positivity
    have hDn : 0 ≤ D n := abs_nonneg _
    by_cases hlate : p.1 ≤ (s n).2.2
    · rw [max_eq_right hlate]
      have he :
          Real.exp ((s n).2.2 - max (s n).1 p.1) ≤ Real.exp (β ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hm0 : 0 ≤ max (s n).1 p.1 :=
          (hs n).1.trans (le_max_left _ _)
        linarith [(hs n).2.2]
      calc
        |X (s n).1 (s n).2.1 (s n).2.2 ω -
            X p.1 p.2.1 (s n).2.2 ω| ≤
            C n * Real.exp ((s n).2.2 - max (s n).1 p.1) :=
          hcomp n (s n).2.2 ⟨max_le (hs n).2.1 hlate, (hs n).2.2⟩
        _ ≤ (C n + D n) * Real.exp (β ^ 2) :=
          mul_le_mul (le_add_of_nonneg_right hDn) he
            (Real.exp_pos _).le (add_nonneg hCn hDn)
    · have hsmall := hshortω n (s n).2.2 ⟨(hs n).2.1, (hs n).2.2⟩
      have hbefore : (s n).2.2 ≤ p.1 := le_of_not_ge hlate
      have hstartbefore : (s n).1 ≤ p.1 := (hs n).2.1.trans hbefore
      have hlength : (s n).2.2 - (s n).1 ≤ |(s n).1 - p.1| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hstartbefore)]
        linarith
      rw [max_eq_left hbefore, hstart]
      calc
        |X (s n).1 (s n).2.1 (s n).2.2 ω - p.2.1| ≤
            |X (s n).1 (s n).2.1 (s n).2.2 ω - (s n).2.1| +
              |(s n).2.1 - p.2.1| :=
          abs_sub_le _ _ _
        _ ≤ ((s n).2.2 - (s n).1 +
            |B (s n).2.2.toNNReal ω - B (s n).1.toNNReal ω|) +
              |(s n).2.1 - p.2.1| := by
          linarith
        _ ≤ C n + D n := by
          dsimp only [C, D]
          rw [min_eq_right hbefore]
          linarith [abs_nonneg (B (s n).1.toNNReal ω - B p.1.toNNReal ω)]
        _ ≤ (C n + D n) * Real.exp (β ^ 2) :=
          le_mul_of_one_le_right (add_nonneg hCn hDn) hExp
  have hdelta :
      Tendsto
        (fun n => X (s n).1 (s n).2.1 (s n).2.2 ω -
          X p.1 p.2.1 (max p.1 (s n).2.2) ω)
        atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n => by simpa only [Real.norm_eq_abs] using hbound n) hg
  have hmaxWithin :
      Tendsto (fun n => max p.1 (s n).2.2) atTop
        (𝓝[Icc p.1 (β ^ 2)] p.2.2) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hmax, Eventually.of_forall fun n => ?_⟩
    exact ⟨le_max_left _ _, max_le hpR.2 (hs n).2.2⟩
  have href :
      Tendsto (fun n => X p.1 p.2.1 (max p.1 (s n).2.2) ω) atTop
        (𝓝 (X p.1 p.2.1 p.2.2 ω)) :=
    Filter.Tendsto.comp (hpω.1 p.2.2 ⟨hp.2.1, hp.2.2⟩) hmaxWithin
  simpa only [zero_add, sub_add_cancel] using hdelta.add href

/-- The transition moments are continuous in the start `(r, x)` and in the time `t`, jointly. -/
theorem continuousOn_moment [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
    (a : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ ω, u p.2.2 (X p.1 p.2.1 p.2.2 ω) ^ a ∂P)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ β ^ 2} := by
  letI : IsProbabilityMeasure P := hX.prob
  apply continuousOn_iff_continuous_restrict.2
  apply continuous_iff_seqContinuous.2
  intro s p hlim
  let f : (ℝ × ℝ × ℝ) → Ω → ℝ :=
    fun q ω => u q.2.2 (X q.1 q.2.1 q.2.2 ω) ^ a
  change Tendsto (fun n => ∫ ω, f (s n).val ω ∂P) atTop
    (𝓝 (∫ ω, f p.val ω ∂P))
  have hlim' : Tendsto (fun n => (s n).val) atTop (𝓝 p.val) :=
    (continuous_subtype_val.tendsto p).comp hlim
  have htime (n : ℕ) : (s n).val.2.2 ∈ Icc 0 (β ^ 2) :=
    ⟨(s n).property.1.trans (s n).property.2.1, (s n).property.2.2⟩
  have hm : ∀ n, AEStronglyMeasurable (f (s n).val) P := by
    intro n
    exact (coefCont_moment_integrable sol hX a
      ⟨(s n).property.1, (s n).property.2.1.trans (s n).property.2.2⟩
      ⟨(s n).property.2.1, (s n).property.2.2⟩
      (s n).val.2.1).aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖f (s n).val ω‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [] with ω
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (sol.abs_u_lt _ (htime n) _).le
  have hpoint : ∀ᵐ ω ∂P,
      Tendsto (fun n => f (s n).val ω) atTop (𝓝 (f p.val ω)) := by
    have hpath := coefCont_path_tendsto sol hX p.property
      (fun n => (s n).property) hlim'
    have htlim : Tendsto (fun n => (s n).val.2.2) atTop (𝓝 p.val.2.2) :=
      (continuous_snd.snd.tendsto p.val).comp hlim'
    filter_upwards [hpath] with ω hω
    have hp' : (p.val.2.2, X p.val.1 p.val.2.1 p.val.2.2 ω) ∈
        Icc 0 (β ^ 2) ×ˢ (univ : Set ℝ) :=
      ⟨⟨p.property.1.trans p.property.2.1, p.property.2.2⟩, mem_univ _⟩
    have hpair :
        Tendsto
          (fun n => ((s n).val.2.2,
            X (s n).val.1 (s n).val.2.1 (s n).val.2.2 ω))
          atTop
          (𝓝[Icc 0 (β ^ 2) ×ˢ (univ : Set ℝ)]
            (p.val.2.2, X p.val.1 p.val.2.1 p.val.2.2 ω)) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨htlim.prodMk_nhds hω, ?_⟩
      exact Eventually.of_forall fun n => ⟨htime n, mem_univ _⟩
    exact (Filter.Tendsto.comp (sol.cont_u _ hp') hpair).pow a
  exact tendsto_integral_of_dominated_convergence
    (fun _ : Ω => (1 : ℝ)) hm (integrable_const 1) hbd hpoint

private lemma coefCont_moment_zero_odd_pos [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ s ∂covMeasure β μ, s ∈ Icc 0 (β ^ 2))
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X)
    {b : ℕ} (hb : Odd b) {t : ℝ} (ht : t ∈ Ioc 0 (β ^ 2)) :
    ∫ ω, u t (X 0 0 t ω) ^ b ∂P = 0 := by
  have hK : 0 < β ^ 2 := ht.1.trans_le ht.2
  have htI : t ∈ Icc 0 (β ^ 2) := ⟨ht.1.le, ht.2⟩
  have hρ : IsProbabilityMeasure (covMeasure β μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hcu : Continuous (u t) :=
    continuous_iff_continuousAt.2 fun x => (sol.deriv_u t htI x).continuousAt
  have hodd : ∀ x, u t (-x) = -u t x := by
    intro x
    have h1 : HasDerivAt (fun y => φ t (-y)) (u t (-x) * -1) x :=
      (sol.deriv_phi t htI (-x)).comp x (hasDerivAt_neg x)
    have h2 : (fun y => φ t (-y)) = φ t := funext (sol.even_phi t htI)
    rw [h2] at h1
    linarith [h1.unique (sol.deriv_phi t htI x)]
  have hgm : Measurable fun y => u t y ^ b := (hcu.pow b).measurable
  rw [integral_flow_eq_diffE hX.brownian hK hsupp sol hX.flow le_rfl htI.1 htI.2 0 hgm]
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hX.brownian
  have hμW := pathLaw_map hK.le hX.brownian.toIsPreBrownianReal hWm hW
  have hev : Measurable fun w : PathC (β ^ 2) => u t (w ⟨t, htI⟩) ^ b :=
    hgm.comp (Continuous.measurable (by fun_prop))
  have hform := diffE_zero hsupp sol hK hX.brownian hWm hW ⟨t, htI⟩ (g := fun y => u t y ^ b) hev
  rw [hform]
  have hdens : ∀ w : PathC (β ^ 2),
      densAt (β ^ 2) (covMeasure β μ) φ ⟨t, htI⟩ (-w) = densAt (β ^ 2) (covMeasure β μ) φ ⟨t, htI⟩
          w := by
    intro w
    have h1 : ∀ (q : Icc (0 : ℝ) (β ^ 2)), φ q ((-w) q) = φ q (w q) := fun q => by
      rw [ContinuousMap.neg_apply, sol.even_phi q q.2]
    have h2 := h1 ⟨t, htI⟩
    unfold densAt
    rw [h2]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun q => h1 q)
  have hm : Measurable fun w : PathC (β ^ 2) =>
      densAt (β ^ 2) (covMeasure β μ) φ ⟨t, htI⟩ w * u t (w ⟨t, htI⟩) ^ b :=
    (expGrowth_densAt hK hsupp sol ⟨t, htI⟩).1.mul hev
  have hneg := integral_map (μ := P.map W) (φ := fun w : PathC (β ^ 2) => -w)
    (Continuous.measurable (by fun_prop)).aemeasurable hm.aestronglyMeasurable
  rw [hμW.wiener.neg_inv] at hneg
  have hpt : ∀ w : PathC (β ^ 2), densAt (β ^ 2) (covMeasure β μ) φ ⟨t, htI⟩ (-w)
      * u t ((-w) ⟨t, htI⟩) ^ b
      = -(densAt (β ^ 2) (covMeasure β μ) φ ⟨t, htI⟩ w * u t (w ⟨t, htI⟩) ^ b) := by
    intro w
    rw [hdens, ContinuousMap.neg_apply, hodd, hb.neg_pow]
    ring
  simp only [hpt, integral_neg] at hneg
  linarith

/-- Odd moments of the diffusion started at the point `0` vanish. -/
theorem moment_zero_odd [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ s ∂covMeasure β μ, s ∈ Icc 0 (β ^ 2))
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
    {b : ℕ} (hb : Odd b) {t : ℝ} (ht : t ∈ Icc 0 (β ^ 2)) : ∫ ω, u t (X 0 0 t ω) ^ b ∂P = 0 := by
  by_cases ht0 : t = 0
  · subst t
    have hu0 : u 0 0 = 0 := by
      have h := coefCont_u_neg sol ht (0 : ℝ)
      simp only [neg_zero] at h
      linarith
    have hb0 : b ≠ 0 := by
      rcases hb with ⟨k, hk⟩
      omega
    apply integral_eq_zero_of_ae
    filter_upwards [coefCont_start hX ht (0 : ℝ)] with ω hω
    change _ = (0 : ℝ)
    rw [hω, hu0, zero_pow hb0]
  · exact coefCont_moment_zero_odd_pos hsupp sol hX hb
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩

theorem abs_coefOne_le (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X) (a : ℕ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |coefOne β u P X a q| ≤ 1 := by
  unfold coefOne
  apply abs_moment_le sol hX a ⟨le_rfl, sq_nonneg β⟩ _ 0
  constructor
  · exact mul_nonneg (sq_nonneg β) hq.1
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg β)

theorem abs_coefTwo_le (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃)
    (hX : IsParisiDiffusionOf β μ u P B X) (a b : ℕ) {r S : ℝ} (hr : |r| ≤ S) (hS : S ≤ 1) :
    |coefTwo β u P X a b r S| ≤ 1 := by
  letI : IsProbabilityMeasure P := hX.prob
  have hstart : β ^ 2 * |r| ∈ Icc 0 (β ^ 2) := by
    constructor
    · exact mul_nonneg (sq_nonneg β) (abs_nonneg r)
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hr.trans hS) (sq_nonneg β)
  have htime : β ^ 2 * S ∈ Icc (β ^ 2 * |r|) (β ^ 2) := by
    constructor
    · exact mul_le_mul_of_nonneg_left hr (sq_nonneg β)
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hS (sq_nonneg β)
  have hsign : |(if r < 0 then (-1 : ℝ) ^ b else 1)| = 1 := by
    split_ifs <;> simp [abs_pow]
  unfold coefTwo
  rw [abs_mul, hsign, one_mul]
  apply coefCont_abs_integral_le_one
  intro ω
  rw [abs_mul]
  simpa only [one_mul] using
    (mul_le_mul
      (abs_moment_le sol hX a hstart htime (X 0 0 (β ^ 2 * |r|) ω))
      (abs_moment_le sol hX b hstart htime (X 0 0 (β ^ 2 * |r|) ω))
      (abs_nonneg _) zero_le_one)

theorem continuousOn_coefOne [IsProbabilityMeasure μ]
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
    (a : ℕ) : ContinuousOn (coefOne β u P X a) (Icc 0 1) := by
  unfold KacSpinGlass.coefOne
  have hc : Continuous (fun q : ℝ => ((0 : ℝ), (0 : ℝ), β ^ 2 * q)) := by
    fun_prop
  have hmaps :
      MapsTo (fun q : ℝ => ((0 : ℝ), (0 : ℝ), β ^ 2 * q))
        (Icc 0 1)
        {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ β ^ 2} := by
    intro q hq
    refine ⟨le_rfl, mul_nonneg (sq_nonneg β) hq.1, ?_⟩
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg β)
  exact (continuousOn_moment sol hX a).comp hc.continuousOn hmaps

private lemma coefCont_signed_continuousOn
    (b : ℕ) {s : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F s)
    (hfix : ∀ q ∈ s, q.1 = 0 → (-1 : ℝ) ^ b * F q = F q) :
    ContinuousOn (fun q => (if q.1 < 0 then (-1 : ℝ) ^ b else 1) * F q) s := by
  intro q hq
  by_cases hq0 : q.1 = 0
  · have hf := hF q hq
    rw [Metric.continuousWithinAt_iff] at hf ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hf ε hε
    refine ⟨δ, hδ, ?_⟩
    intro p hp hdist
    have hfixq := hfix q hq hq0
    have hn : ¬q.1 < 0 := by simp [hq0]
    have heq :
        dist ((if p.1 < 0 then (-1 : ℝ) ^ b else 1) * F p)
            ((if q.1 < 0 then (-1 : ℝ) ^ b else 1) * F q)
          = dist (F p) (F q) := by
      rw [if_neg hn, one_mul]
      by_cases hp0 : p.1 < 0
      · simp only [if_pos hp0, Real.dist_eq]
        have he :
            (-1 : ℝ) ^ b * F p - F q =
              (-1 : ℝ) ^ b * (F p - F q) := by
          rw [mul_sub, hfixq]
        rw [he, abs_mul]
        simp [abs_pow]
      · rw [if_neg hp0, one_mul]
    rw [heq]
    first
    | exact hd hp hdist
    | exact hd p hp hdist
  · change Tendsto
      (fun p : ℝ × ℝ => (if p.1 < 0 then (-1 : ℝ) ^ b else 1) * F p)
      (𝓝[s] q) (𝓝 ((if q.1 < 0 then (-1 : ℝ) ^ b else 1) * F q))
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · have he : ∀ᶠ p : ℝ × ℝ in 𝓝[s] q, p.1 < 0 :=
        nhdsWithin_le_nhds
          ((isOpen_lt continuous_fst continuous_const).mem_nhds hneg)
      have hh :
          Tendsto (fun p : ℝ × ℝ => (-1 : ℝ) ^ b * F p)
            (𝓝[s] q) (𝓝 ((-1 : ℝ) ^ b * F q)) :=
        tendsto_const_nhds.mul (hF q hq)
      have hh' :
          Tendsto
            (fun p : ℝ × ℝ => (if p.1 < 0 then (-1 : ℝ) ^ b else 1) * F p)
            (𝓝[s] q) (𝓝 ((-1 : ℝ) ^ b * F q)) :=
        hh.congr' (by
          filter_upwards [he] with p hp
          simp only [if_pos hp])
      simpa only [if_pos hneg] using hh'
    · have he : ∀ᶠ p : ℝ × ℝ in 𝓝[s] q, 0 < p.1 :=
        nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hpos)
      have hh : Tendsto F (𝓝[s] q) (𝓝 (F q)) := hF q hq
      have hh' :
          Tendsto
            (fun p : ℝ × ℝ => (if p.1 < 0 then (-1 : ℝ) ^ b else 1) * F p)
            (𝓝[s] q) (𝓝 (F q)) :=
        hh.congr' (by
          filter_upwards [he] with p hp
          simp only [if_neg (not_lt_of_ge hp.le), one_mul])
      simpa only [if_neg (not_lt_of_ge hpos.le), one_mul] using hh'

theorem continuousOn_coefTwo [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ s ∂covMeasure β μ, s ∈ Icc 0 (β ^ 2))
    (sol : ParisiSolution (β ^ 2) (covMeasure β μ) φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
    (a b : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => coefTwo β u P X a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1} := by
  letI : IsProbabilityMeasure P := hX.prob
  let D : Set (ℝ × ℝ) := {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1}
  let F : ℝ × ℝ → ℝ := fun q =>
    ∫ ω,
      (∫ ω', u (β ^ 2 * q.2)
        (X (β ^ 2 * |q.1|) (X 0 0 (β ^ 2 * |q.1|) ω) (β ^ 2 * q.2) ω') ^ a ∂P) *
      (∫ ω', u (β ^ 2 * q.2)
        (X (β ^ 2 * |q.1|) (X 0 0 (β ^ 2 * |q.1|) ω) (β ^ 2 * q.2) ω') ^ b ∂P) ∂P
  have h0 : (0 : ℝ) ∈ Icc 0 (β ^ 2) := ⟨le_rfl, sq_nonneg β⟩
  have hlevels (q : ℝ × ℝ) (hq : q ∈ D) :
      0 ≤ β ^ 2 * |q.1| ∧
        β ^ 2 * |q.1| ≤ β ^ 2 * q.2 ∧ β ^ 2 * q.2 ≤ β ^ 2 := by
    change |q.1| ≤ q.2 ∧ q.2 ≤ 1 at hq
    refine ⟨mul_nonneg (sq_nonneg β) (abs_nonneg _),
      mul_le_mul_of_nonneg_left hq.1 (sq_nonneg β), ?_⟩
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg β)
  have hinner (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ D) :
      Continuous (fun x : ℝ =>
        ∫ ω', u (β ^ 2 * q.2)
          (X (β ^ 2 * |q.1|) x (β ^ 2 * q.2) ω') ^ k ∂P) := by
    have hc :
        Continuous (fun x : ℝ => (β ^ 2 * |q.1|, x, β ^ 2 * q.2)) := by
      fun_prop
    apply continuousOn_univ.mp
    exact (continuousOn_moment sol hX k).comp hc.continuousOn (by
      intro x _
      exact hlevels q hq)
  have hbd (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ D) (x : ℝ) :
      |∫ ω', u (β ^ 2 * q.2)
        (X (β ^ 2 * |q.1|) x (β ^ 2 * q.2) ω') ^ k ∂P| ≤ 1 := by
    have hl := hlevels q hq
    exact abs_moment_le sol hX k
      ⟨hl.1, hl.2.1.trans hl.2.2⟩ ⟨hl.2.1, hl.2.2⟩ x
  have hF : ContinuousOn F D := by
    dsimp only [F]
    apply continuousOn_of_dominated (bound := fun _ : Ω => (1 : ℝ))
    · intro q hq
      have hm : Measurable (X 0 0 (β ^ 2 * |q.1|)) :=
        (hX.flow 0 h0 0).1 _
      exact (((hinner a q hq).measurable.comp hm).mul
        ((hinner b q hq).measurable.comp hm)).aestronglyMeasurable
    · intro q hq
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using
        (mul_le_mul
          (hbd a q hq (X 0 0 (β ^ 2 * |q.1|) ω))
          (hbd b q hq (X 0 0 (β ^ 2 * |q.1|) ω))
          (abs_nonneg _) zero_le_one)
    · exact integrable_const 1
    · filter_upwards [(hX.flow 0 h0 0).2] with ω hω
      have hcstart : Continuous (fun q : ℝ × ℝ => β ^ 2 * |q.1|) := by
        fun_prop
      have hcend : Continuous (fun q : ℝ × ℝ => β ^ 2 * q.2) := by
        fun_prop
      have hstartmaps :
          MapsTo (fun q : ℝ × ℝ => β ^ 2 * |q.1|) D (Icc 0 (β ^ 2)) := by
        intro q hq
        have hl := hlevels q hq
        exact ⟨hl.1, hl.2.1.trans hl.2.2⟩
      have hpath :
          ContinuousOn (fun q : ℝ × ℝ => X 0 0 (β ^ 2 * |q.1|) ω) D :=
        hω.1.comp hcstart.continuousOn hstartmaps
      have hp :
          ContinuousOn
            (fun q : ℝ × ℝ =>
              (β ^ 2 * |q.1|, X 0 0 (β ^ 2 * |q.1|) ω, β ^ 2 * q.2)) D :=
        hcstart.continuousOn.prodMk (hpath.prodMk hcend.continuousOn)
      have hmaps :
          MapsTo
            (fun q : ℝ × ℝ =>
              (β ^ 2 * |q.1|, X 0 0 (β ^ 2 * |q.1|) ω, β ^ 2 * q.2))
            D {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ β ^ 2} := by
        intro q hq
        exact hlevels q hq
      exact ((continuousOn_moment sol hX a).comp hp hmaps).mul
        ((continuousOn_moment sol hX b).comp hp hmaps)
  have hfix : ∀ q ∈ D, q.1 = 0 → (-1 : ℝ) ^ b * F q = F q := by
    intro q hq hq0
    rcases Nat.even_or_odd b with hb | hb
    · rw [hb.neg_one_pow, one_mul]
    · have hl := hlevels q hq
      have ht : β ^ 2 * q.2 ∈ Icc 0 (β ^ 2) :=
        ⟨hl.1.trans hl.2.1, hl.2.2⟩
      have hz := moment_zero_odd hsupp sol hX hb ht
      have hstart := coefCont_start hX h0 (0 : ℝ)
      have hFq : F q = 0 := by
        dsimp only [F]
        apply integral_eq_zero_of_ae
        filter_upwards [hstart] with ω hω
        change _ = (0 : ℝ)
        simp only [hq0, abs_zero, mul_zero, hω, hz]
      simp only [hFq, mul_zero]
  change ContinuousOn
    (fun q : ℝ × ℝ => (if q.1 < 0 then (-1 : ℝ) ^ b else 1) * F q) D
  exact coefCont_signed_continuousOn b hF hfix

end KacSpinGlass.Limit
