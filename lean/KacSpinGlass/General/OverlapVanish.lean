-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.OverlapStep
public import KacSpinGlass.General.TheoremAEndSigned
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Theorem C.1, Step 5: the conclusion

`eta` is the finite signed measure `n Π_i - ρ - ∑_{l ≠ i} δ_{|T i l|}`.

* `setIntegral_eta`: `∫_{(r,K]} (t - r) C(t) dη = c C(r)` with `c = step5Const …` free of `C`.
* `eta_restrict_eq_zero`: if Proposition C.2 holds on `[r, K]`, then `η = 0` on `(r, K]`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-- "Proposition C.2 holds on `[r, K]`" for the family `C`, for a pair of finite measures. -/
def TheoremAOn (C : ℝ → ℝ → ℝ) (r K : ℝ) : Prop :=
  ∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
    (∀ᵐ t ∂μ, t ∈ Icc r K) → (∀ᵐ t ∂ν, t ∈ Icc r K) →
    (∀ θ : ℝ, 0 < θ → ∫ t, C θ t ∂μ = ∫ t, C θ t ∂ν) → μ = ν

/-- The bounds `LaplaceBound C b' K` for all `b' ∈ [r, K]` (Steps 1 to 5 of the proof of
Proposition C.2) imply `TheoremAOn C r K`. -/
theorem theoremAOn_of_laplaceBound {C : ℝ → ℝ → ℝ} {r K : ℝ} (hr : 0 < r)
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc r K))
    (hsteps : ∀ b' ∈ Icc r K, LaplaceBound C b' K) : TheoremAOn C r K :=
  fun _ _ _ _ hμ hν hann => eq_of_annihilates hr hC hsteps hμ hν hann

/-- **Proposition C.2 applied with an atom at the left end.** If
`∫ (t - r)⁺ C θ dμ - ∫ (t - r)⁺ C θ dν = c C θ r` for all `θ > 0`, then `μ = ν` on `(r, ∞)`. -/
theorem restrict_Ioi_eq_of_theoremAOn {C : ℝ → ℝ → ℝ} {r K c : ℝ} (hrK : r ≤ K)
    (hA : TheoremAOn C r K) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc r K))
    (hμ : ∀ᵐ t ∂μ, t ≤ K) (hν : ∀ᵐ t ∂ν, t ≤ K)
    (h : ∀ θ : ℝ, 0 < θ →
      ∫ t, max (t - r) 0 * C θ t ∂μ - ∫ t, max (t - r) 0 * C θ t ∂ν = c * C θ r) :
    μ.restrict (Ioi r) = ν.restrict (Ioi r) := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (max (t - r) 0) with hw
  have hwm : Measurable w := by fun_prop
  -- the weighted measure on `(r, K]`, plus an atom at `r`
  have key : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ] (d : ℝ), 0 ≤ d → (∀ᵐ t ∂κ, t ≤ K) →
      IsFiniteMeasure ((κ.restrict (Ioi r)).withDensity w + ENNReal.ofReal d • Measure.dirac r) ∧
      (∀ᵐ t ∂((κ.restrict (Ioi r)).withDensity w + ENNReal.ofReal d • Measure.dirac r),
        t ∈ Icc r K) ∧
      (((κ.restrict (Ioi r)).withDensity w
        + ENNReal.ofReal d • Measure.dirac r).restrict (Ioi r)).withDensity (fun t => (w t)⁻¹)
          = κ.restrict (Ioi r) ∧
      ∀ θ : ℝ, 0 < θ →
        ∫ t, C θ t ∂((κ.restrict (Ioi r)).withDensity w + ENNReal.ofReal d • Measure.dirac r)
          = ∫ t, max (t - r) 0 * C θ t ∂κ + d * C θ r := by
    intro κ _ d hd hκ
    have hκr : ∀ᵐ t ∂κ.restrict (Ioi r), t ∈ Ioc r K := by
      filter_upwards [ae_restrict_of_ae hκ, ae_restrict_mem measurableSet_Ioi] with t ht htr
        using ⟨htr, ht⟩
    have hfin : IsFiniteMeasure ((κ.restrict (Ioi r)).withDensity w) := by
      refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      calc ∫⁻ t, w t ∂κ.restrict (Ioi r)
          ≤ ∫⁻ _, ENNReal.ofReal (K - r) ∂κ.restrict (Ioi r) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hκr] with t ht
            exact ENNReal.ofReal_le_ofReal
              (max_le (sub_le_sub_right ht.2 r) (sub_nonneg.2 hrK))
        _ < ⊤ := by
            rw [lintegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal d • Measure.dirac r) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hsupp1 : ∀ᵐ t ∂(κ.restrict (Ioi r)).withDensity w, t ∈ Icc r K :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (hκr.mono fun t ht => ⟨ht.1.le, ht.2⟩)
    have hsupp2 : ∀ᵐ t ∂(ENNReal.ofReal d • Measure.dirac r), t ∈ Icc r K :=
      Measure.ae_smul_measure
        ((ae_dirac_iff measurableSet_Icc).2 ⟨le_rfl, hrK⟩) _
    refine ⟨inferInstance, ae_add_measure_iff.2 ⟨hsupp1, hsupp2⟩, ?_, fun θ hθ => ?_⟩
    · have hatom : (ENNReal.ofReal d • Measure.dirac r).restrict (Ioi r) = 0 := by
        have hr0 : (Measure.dirac r).restrict (Ioi r) = 0 := by
          rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ measurableSet_Ioi]
          simp
        rw [Measure.restrict_smul, hr0, smul_zero]
      rw [Measure.restrict_add, hatom, add_zero, restrict_withDensity measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_self]
      refine withDensity_inv_same hwm ?_ ?_
      · filter_upwards [hκr] with t ht
        simp only [hw, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact lt_max_of_lt_left (sub_pos.2 ht.1)
      · exact Eventually.of_forall fun t => ENNReal.ofReal_ne_top
    · rw [integral_add_measure (integrable_of_continuousOn_Icc hsupp1 (hC θ hθ))
          (integrable_of_continuousOn_Icc hsupp2 (hC θ hθ)),
        integral_withDensity_eq_integral_toReal_smul hwm
          (Eventually.of_forall fun t => ENNReal.ofReal_lt_top),
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hd, smul_eq_mul]
      congr 1
      have hzero : ∀ t, t ∉ Ioi r → max (t - r) 0 * C θ t = 0 := fun t ht => by
        rw [max_eq_right (sub_nonpos.2 (not_lt.1 ht)), zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hw, ENNReal.toReal_ofReal (le_max_right (t - r) 0), smul_eq_mul]
  obtain ⟨hf1, hs1, hi1, he1⟩ := key μ (max (-c) 0) (le_max_right _ _) hμ
  obtain ⟨hf2, hs2, hi2, he2⟩ := key ν (max c 0) (le_max_right _ _) hν
  have heq := hA _ _ hf1 hf2 hs1 hs2 fun θ hθ => by
    rw [he1 θ hθ, he2 θ hθ]
    have hpm : max c 0 - max (-c) 0 = c := max_zero_sub_max_neg_zero_eq_self c
    have h' := h θ hθ
    calc _ = c * C θ r + ∫ t, max (t - r) 0 * C θ t ∂ν + max (-c) 0 * C θ r := by
          rw [← h']; ring
      _ = _ := by nth_rewrite 1 [← hpm]; ring
  rw [← hi1, ← hi2, heq]

section Eta

variable {n : ℕ} {K : ℝ} {A : ℝ → ℝ} {ρ : Measure ℝ} {T : Fin n → Fin n → ℝ}
  {P : Measure (Fin n → ℝ)}

/-- `Π_i`, the conditional law of `U_{i,n+1} = |T_{i,n+1}|`. -/
noncomputable def newLaw (P : Measure (Fin n → ℝ)) (i : Fin n) : Measure ℝ :=
  P.map fun ω => |ω i|

instance [IsFiniteMeasure P] (i : Fin n) : IsFiniteMeasure (newLaw P i) := by
  unfold newLaw; infer_instance

/-- The signed measure `η = n Π_i - ρ - ∑_{l ≠ i} δ_{|T i l|}`. -/
noncomputable def eta (ρ : Measure ℝ) [IsFiniteMeasure ρ] (T : Fin n → Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P] (i : Fin n) : SignedMeasure ℝ :=
  (n : ℝ≥0) • (newLaw P i).toSignedMeasure - ρ.toSignedMeasure
    - ∑ l ∈ Finset.univ.erase i, (Measure.dirac |T i l|).toSignedMeasure

/-- The negative part of `η` before cancellation. -/
noncomputable def etaNeg (ρ : Measure ℝ) (T : Fin n → Fin n → ℝ) (i : Fin n) : Measure ℝ :=
  ρ + ∑ l ∈ Finset.univ.erase i, Measure.dirac |T i l|

instance [IsFiniteMeasure ρ] (i : Fin n) : IsFiniteMeasure (etaNeg ρ T i) := by
  unfold etaNeg; infer_instance

theorem toSignedMeasure_finsetSum {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    [∀ l, IsFiniteMeasure (m l)] :
    (∑ l ∈ s, m l).toSignedMeasure = ∑ l ∈ s, (m l).toSignedMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∑ l ∈ insert a s, m l = m a + ∑ l ∈ s, m l := Finset.sum_insert ha
    refine (Measure.toSignedMeasure_congr h1).trans ?_
    rw [Finset.sum_insert ha, ← ih, Measure.toSignedMeasure_add]

theorem eta_eq_sub [IsFiniteMeasure ρ] [IsFiniteMeasure P] (i : Fin n) :
    eta ρ T P i
      = ((n : ℝ≥0) • newLaw P i).toSignedMeasure - (etaNeg ρ T i).toSignedMeasure := by
  simp only [eta, etaNeg, Measure.toSignedMeasure_smul, Measure.toSignedMeasure_add,
    toSignedMeasure_finsetSum, sub_sub]

theorem newLaw_mem (hgeo : RowGeometry K ρ T P) (i : Fin n) :
    ∀ᵐ t ∂(n : ℝ≥0) • newLaw P i, t ∈ Icc 0 K := by
  refine Measure.ae_smul_measure ?_ _
  have hm : Measurable fun ω : Fin n → ℝ => |ω i| :=
    continuous_abs.measurable.comp (measurable_pi_apply i)
  exact (ae_map_iff hm.aemeasurable measurableSet_Icc).2
    (hgeo.new_abs_le.mono fun ω hω => ⟨abs_nonneg _, hω i⟩)

theorem etaNeg_mem (hgeo : RowGeometry K ρ T P) (i : Fin n) :
    ∀ᵐ t ∂etaNeg ρ T i, t ∈ Icc 0 K := by
  rw [etaNeg, ae_add_measure_iff]
  refine ⟨hgeo.rho_mem, ?_⟩
  rw [ae_finsetSum_measure_iff]
  exact fun l _ => (ae_dirac_iff measurableSet_Icc).2 ⟨abs_nonneg _, hgeo.abs_le i l⟩

/-- Equation (7), as an identity between integrals for the two parts of `η`. -/
theorem integral_parts_eta [IsFiniteMeasure ρ] [IsFiniteMeasure P] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T P) {C : ℝ → ℝ} (hC : ContinuousOn C (Icc 0 K))
    (hid : OverlapIdentity K A ρ T P C) {i j : Fin n} (hij : i ≠ j) (hT : T i j ≠ 0) :
    ∫ t, max (t - |T i j|) 0 * C t ∂(n : ℝ≥0) • newLaw P i
        - ∫ t, max (t - |T i j|) 0 * C t ∂etaNeg ρ T i
      = step5Const K A T P i j * C |T i j| := by
  have hF : ContinuousOn (fun t => max (t - |T i j|) 0 * C t) (Icc 0 K) := by fun_prop
  have hm : Measurable fun ω : Fin n → ℝ => |ω i| :=
    continuous_abs.measurable.comp (measurable_pi_apply i)
  have hlaw : ∀ᵐ t ∂newLaw P i, t ∈ Icc 0 K :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).2
      (hgeo.new_abs_le.mono fun ω hω => ⟨abs_nonneg _, hω i⟩)
  have h1 : ∫ t, max (t - |T i j|) 0 * C t ∂(n : ℝ≥0) • newLaw P i
      = n * ∫ ω, max (|ω i| - |T i j|) 0 * C |ω i| ∂P := by
    rw [integral_smul_nnreal_measure, newLaw,
      integral_map hm.aemeasurable (integrable_of_continuousOn_Icc hlaw hF).1]
    simp [NNReal.smul_def]
  have h2 : ∫ t, max (t - |T i j|) 0 * C t ∂etaNeg ρ T i
      = ∫ t, max (t - |T i j|) 0 * C t ∂ρ
        + ∑ l ∈ Finset.univ.erase i, max (|T i l| - |T i j|) 0 * C |T i l| := by
    have hd : ∀ l ∈ Finset.univ.erase i,
        Integrable (fun t => max (t - |T i j|) 0 * C t) (Measure.dirac |T i l|) := fun l _ =>
      integrable_of_continuousOn_Icc
        ((ae_dirac_iff measurableSet_Icc).2 ⟨abs_nonneg _, hgeo.abs_le i l⟩) hF
    rw [etaNeg, integral_add_measure (integrable_of_continuousOn_Icc hgeo.rho_mem hF)
      (integrable_finsetSum_measure.2 hd), integral_finsetSum_measure hd]
    simp only [integral_dirac]
  rw [h1, h2, ← step5_identity hK hA hgeo hC hid hij hT]
  ring

/-- **Theorem C.1, Step 5, equation (7).** `∫_{(r,K]} (t - r) C(t) dη = c C(r)`, `r = |T i j|`. -/
theorem setIntegral_eta [IsFiniteMeasure ρ] [IsFiniteMeasure P] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T P) {C : ℝ → ℝ} (hC : ContinuousOn C (Icc 0 K))
    (hid : OverlapIdentity K A ρ T P C) {i j : Fin n} (hij : i ≠ j) (hT : T i j ≠ 0) :
    ∫ᵛ t in Ioc |T i j| K, (t - |T i j|) * C t ∂<•eta ρ T P i
      = step5Const K A T P i j * C |T i j| := by
  set r := |T i j| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have hG : ContinuousOn (fun t => (t - r) * C t) (Icc 0 K) := by fun_prop
  have hpart : ∀ {κ : Measure ℝ}, (∀ᵐ t ∂κ, t ∈ Icc 0 K) →
      ∫ t in Ioc r K, (t - r) * C t ∂κ = ∫ t, max (t - r) 0 * C t ∂κ := by
    intro κ hκ
    have hsw : ∫ t in Ioc r K, (t - r) * C t ∂κ = ∫ t in Ioc r K, max (t - r) 0 * C t ∂κ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [max_eq_left (sub_nonneg.2 ht.1.le)]
    rw [hsw]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (hκ.mono fun t ht hnot => ?_)
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun hlt => hnot ⟨hlt, ht.2⟩)), zero_mul]
  have hrest : ∀ {κ : Measure ℝ} [IsFiniteMeasure κ], (∀ᵐ t ∂κ, t ∈ Icc 0 K) →
      (κ.toSignedMeasure.restrict (Ioc r K)).Integrable (fun t => (t - r) * C t) := by
    intro κ _ hκ
    rw [VectorMeasure.restrict_toSignedMeasure measurableSet_Ioc]
    exact integrable_toSignedMeasure
      ((integrable_of_continuousOn_Icc hκ hG).integrableOn (s := Ioc r K))
  have hsub : (eta ρ T P i).restrict (Ioc r K)
      = ((n : ℝ≥0) • newLaw P i).toSignedMeasure.restrict (Ioc r K)
        - (etaNeg ρ T i).toSignedMeasure.restrict (Ioc r K) := by
    rw [eta_eq_sub]
    ext s hs
    simp [VectorMeasure.restrict_apply _ measurableSet_Ioc hs]
  rw [hsub, VectorMeasure.integral_sub_vectorMeasure (hrest (newLaw_mem hgeo i))
      (hrest (etaNeg_mem hgeo i)),
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
    hpart (newLaw_mem hgeo i), hpart (etaNeg_mem hgeo i)]
  exact integral_parts_eta hK hA hgeo hC hid hij hT

/-- **Theorem C.1, Step 5.** If some old overlap `r = |T i j|` is positive and Proposition C.2 holds
on `[r, K]`, then `η = 0` on `(r, K]`. -/
theorem eta_restrict_eq_zero [IsFiniteMeasure ρ] [IsFiniteMeasure P] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T P) {C : ℝ → ℝ → ℝ}
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K A ρ T P (C θ)) {i j : Fin n} (hij : i ≠ j)
    (hT : T i j ≠ 0) (hTA : TheoremAOn C |T i j| K) :
    (eta ρ T P i).restrict (Ioc |T i j| K) = 0 := by
  have h := restrict_Ioi_eq_of_theoremAOn (hgeo.abs_le i j) hTA
    (fun θ hθ => (hC θ hθ).mono (Icc_subset_Icc_left (abs_nonneg _)))
    ((newLaw_mem hgeo i).mono fun t ht => ht.2) ((etaNeg_mem hgeo i).mono fun t ht => ht.2)
    fun θ hθ => integral_parts_eta hK hA hgeo (hC θ hθ) (hid θ hθ) hij hT
  ext s hs
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, eta_eq_sub,
    Measure.toSignedMeasure_sub_apply (hs.inter measurableSet_Ioc)]
  have hsub : s ∩ Ioc |T i j| K ⊆ Ioi |T i j| := fun t ht => ht.2.1
  have hval : ((n : ℝ≥0) • newLaw P i) (s ∩ Ioc |T i j| K) = etaNeg ρ T i (s ∩ Ioc |T i j| K) := by
    rw [← Measure.restrict_eq_self _ hsub, h, Measure.restrict_eq_self _ hsub]
  simp only [measureReal_def, hval, sub_self]
  rfl

end Eta

end KacSpinGlass.General
