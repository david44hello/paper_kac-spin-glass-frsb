-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# The Cameron-Martin shift in the direction `s ↦ min(t, s)`

Not in Mathlib v4.35.0. Proof without stochastic calculus: `B_s = (min(t,s)/t) B_t + Z_s`, where the
process `Z` is independent of `B_t` (jointly Gaussian and uncorrelated), and then the shift of one
Gaussian variable.

This one lemma serves Proposition C.2, Step 2 (`t = K`, `c = θ`), the exact formula of Step 4
(`c = -2`), and the integration by parts (6.10) (derivative in `c`).
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The shift of one Gaussian variable: `E[exp(cY - c²v/2) h(Y)] = E[h(Y + cv)]`, `Y ~ N(0,v)`. -/
theorem lintegral_gaussian_shift {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * y - c ^ 2 * v / 2)) * h y ∂gaussianReal 0 v
      = ∫⁻ y, h (y + c * v) ∂gaussianReal 0 v := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_add_right_eq_self _ (c * (v : ℝ))]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 2
  simp only [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : ℝ}

/-- The path `s ↦ min(t, s)` on `[0, K]`. -/
noncomputable def minPath (K : ℝ) (t : ℝ≥0) : C(Icc (0 : ℝ) K, ℝ) :=
  ⟨fun s => min (t : ℝ) s, by fun_prop⟩

/-- Independence of a `C([0,K])`-valued variable can be checked on the coordinate process. -/
theorem indepFun_of_coe {β : Type*} [MeasurableSpace β] {ζ : Ω → C(Icc (0 : ℝ) K, ℝ)} {Y : Ω → β}
    (h : IndepFun (fun ω s => ζ ω s) Y P) : IndepFun ζ Y P := by
  rw [IndepFun_iff_Indep] at h ⊢
  convert h using 1
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- **Cameron-Martin shift**, for nonnegative measurable functions of the path on `[0, K]`. -/
theorem lintegral_cameronMartin [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    {W : Ω → C(Icc (0 : ℝ) K, ℝ)} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (t : ℝ≥0) (c : ℝ)
    {F : C(Icc (0 : ℝ) K, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2)) * F (W ω) ∂P
      = ∫⁻ ω, F (W ω + c • minPath K t) ∂P := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hm : minPath K 0 = 0 := by
      ext s; simp [minPath, s.2.1]
    refine lintegral_congr_ae ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    simp [hm, hω]
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
  set m : C(Icc (0 : ℝ) K, ℝ) := (t : ℝ)⁻¹ • minPath K t with hm
  have hBt : AEMeasurable (B t) P := hB.aemeasurable t
  set ζ : Ω → C(Icc (0 : ℝ) K, ℝ) := fun ω => W ω - B t ω • m with hζ
  have hζm : AEMeasurable ζ P := hWm.sub (hBt.smul_const m)
  -- the coordinate process of `ζ` is independent of `B_t`
  have hindep : IndepFun ζ (B t) P := by
    have hG : IsGaussianProcess (Sum.elim
        (fun (s : Icc (0 : ℝ) K) ω => B (s : ℝ).toNNReal ω - m s * B t ω)
        (fun (_ : Unit) => B t)) P := by
      refine hB.isGaussianProcess.of_isGaussianProcess ?_
      rintro (s | _)
      · exact ⟨{(s : ℝ).toNNReal, t},
          { toFun x := x ⟨(s : ℝ).toNNReal, by simp⟩ - m s * x ⟨t, by simp⟩
            map_add' x y := by simp; ring
            map_smul' r x := by simp; ring }, fun ω => by simp⟩
      · exact ⟨{t},
          { toFun x := x ⟨t, by simp⟩
            map_add' x y := by simp
            map_smul' r x := by simp }, fun ω => by simp⟩
    have h1 := hG.indepFun_of_covariance_eq_zero
      (fun s => (hB.aemeasurable _).sub ((hB.aemeasurable t).const_mul _)) (fun _ => hBt) ?_
    · refine indepFun_of_coe (IndepFun.congr
        (h1.comp measurable_id (measurable_pi_apply (() : Unit))) ?_ ae_eq_rfl)
      filter_upwards [hW] with ω hω
      funext s
      simp [hζ, hω s, mul_comm]
    · intro s _
      have hL : ∀ q, MemLp (B q) 2 P := fun q =>
        (hB.isGaussianProcess.hasGaussianLaw_eval q).memLp_two
      rw [covariance_fun_sub_left (hL _) ((hL t).const_mul _) (hL t), covariance_const_mul_left,
        hB.covariance_eval, hB.covariance_eval, min_self]
      simp only [hm, minPath, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      rw [NNReal.coe_min, Real.coe_toNNReal _ s.2.1, min_comm]
      field_simp
      simp
  have hlaw : P.map (B t) = gaussianReal 0 t := (hB.hasLaw_eval t).map_eq
  have hjoint : P.map (fun ω => (ζ ω, B t ω)) = (P.map ζ).prod (gaussianReal 0 t) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hζm hBt).1 hindep
  have hWζ : ∀ ω, W ω = ζ ω + B t ω • m := fun ω => by simp [hζ]
  have hprob : IsProbabilityMeasure (P.map ζ) := (Measure.isProbabilityMeasure_map_iff hζm).2
      inferInstance
  have hFm : ∀ d : ℝ, Measurable fun p : C(Icc (0 : ℝ) K, ℝ) × ℝ => F (p.1 + (p.2 + d) • m) :=
    fun d => hF.comp (by fun_prop)
  have hleft : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2)) * F (W ω) ∂P
      = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (Real.exp (c * y - c ^ 2 * t / 2)) * F (z + (y + 0) • m)
          ∂gaussianReal 0 t ∂P.map ζ := by
    have hmeas : Measurable fun p : C(Icc (0 : ℝ) K, ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (c * p.2 - c ^ 2 * t / 2)) * F (p.1 + (p.2 + 0) • m) :=
      Measurable.mul (by fun_prop) (hFm 0)
    rw [← lintegral_prod _ hmeas.aemeasurable, ← hjoint,
      lintegral_map' hmeas.aemeasurable (hζm.prodMk hBt)]
    simp only [add_zero, ← hWζ]
  have hright : ∫⁻ ω, F (W ω + c • minPath K t) ∂P
      = ∫⁻ z, ∫⁻ y, F (z + (y + c * t) • m) ∂gaussianReal 0 t ∂P.map ζ := by
    rw [← lintegral_prod _ (hFm (c * t)).aemeasurable, ← hjoint,
      lintegral_map' (hFm (c * t)).aemeasurable (hζm.prodMk hBt)]
    refine lintegral_congr fun ω => ?_
    congr 1
    rw [hWζ ω, add_smul, add_assoc, hm, smul_smul (c * (t : ℝ)), mul_assoc, mul_inv_cancel₀ ht',
      mul_one]
  rw [hleft, hright]
  refine lintegral_congr fun z => ?_
  have hh : Measurable fun y : ℝ => F (z + (y + 0) • m) := hF.comp (by fun_prop)
  rw [lintegral_gaussian_shift ht c hh]
  simp only [add_zero]

/-- **Cameron-Martin shift** for real functions of the path. No integrability is needed. -/
theorem integral_cameronMartin [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    {W : Ω → C(Icc (0 : ℝ) K, ℝ)} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (t : ℝ≥0) (c : ℝ)
    {F : C(Icc (0 : ℝ) K, ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, Real.exp (c * B t ω - c ^ 2 * t / 2) * F (W ω) ∂P
      = ∫ ω, F (W ω + c • minPath K t) ∂P := by
  have hBt : AEMeasurable (B t) P := hB.aemeasurable t
  have hdm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2))) P := by
    fun_prop
  have hWc : AEMeasurable (fun ω => W ω + c • minPath K t) P := hWm.add_const _
  -- the two image measures agree
  have hmap : (P.withDensity fun ω => ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2))).map W
      = P.map fun ω => W ω + c • minPath K t := by
    have hWd : AEMeasurable W
        (P.withDensity fun ω => ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2))) :=
      hWm.mono_ac (withDensity_absolutelyContinuous _ _)
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    rw [lintegral_map' hG.aemeasurable hWd, lintegral_map' hG.aemeasurable hWc]
    exact (lintegral_withDensity_eq_lintegral_mul₀ hdm (hG.comp_aemeasurable hWm)).trans
      (lintegral_cameronMartin hB hWm hW t c hG)
  have hWd : AEMeasurable W
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (c * B t ω - c ^ 2 * t / 2))) :=
    hWm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map (φ := fun ω => W ω + c • minPath K t) hWc hF.aestronglyMeasurable, ← hmap,
    integral_map hWd hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end KacSpinGlass.General
