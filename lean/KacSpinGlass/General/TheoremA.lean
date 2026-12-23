-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.A1
public import KacSpinGlass.General.A5
public import KacSpinGlass.General.TheoremAEndSigned

/-!
# Proposition C.2: the scalar functions determine a measure away from time zero

Let `0 < b ≤ K` and let `λ` be a finite signed measure on `[b, K]` with
`∫ C_f(t) λ(dt) = 0` for `f(x) = sinh(θ x)`, for every `θ > 0`. Then `λ = 0`
(`proposition_c_2`).

`C_f(t)` is `scalarC`, that is `E[D(B) u(t, B_t) f(B_K)]` with a Brownian motion `B` and the path
density `D` of (6.9) in the overlap paper of Aronow and Lopatto. `Limit/Diffusion.lean` proves that
this is `E[u(t, X_t) f(X_K)]` for the Parisi diffusion `X`. The hypotheses are a Brownian motion,
which exists by `Limit/Brownian.lean`, and a solution of the Parisi equation (`ParisiSolution`).
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

/-! ### From `ρ` on the real line to `ρ` on `[0, K]` -/

section Bridge

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

theorem integral_eq_subtype (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (f : ℝ → ℝ) :
    ∫ s, f s ∂ρ = ∫ s : Icc (0 : ℝ) K, f s ∂ρ.comap (↑) := by
  rw [integral_subtype_comap measurableSet_Icc, Measure.restrict_eq_self_of_ae_mem hsupp]

theorem isProbabilityMeasure_comap [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) :
    IsProbabilityMeasure (ρ.comap ((↑) : Icc (0 : ℝ) K → ℝ)) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, image_univ,
    Subtype.range_coe]
  exact (prob_compl_eq_zero_iff measurableSet_Icc).1 (mem_ae_iff.1 hsupp)

/-- The solution of the Parisi equation is a `TailPotential` with `C_K = 2 exp (4K)`. -/
theorem ParisiSolution.tailPotential (sol : ParisiSolution K ρ φ u V φ₃) :
    TailPotential K (2 * Real.exp (4 * K)) (fun s x => φ s x) (fun s x => u s x) := by
  have hc : Continuous fun p : Icc (0 : ℝ) K × ℝ => ((p.1 : ℝ), p.2) := by fun_prop
  exact
    { cont_phi := sol.cont_phi.comp_continuous hc fun p => ⟨p.1.2, mem_univ _⟩
      cont_u := sol.cont_u.comp_continuous hc fun p => ⟨p.1.2, mem_univ _⟩
      deriv := fun s x => sol.deriv_phi s s.2 x
      even := fun s x => sol.even_phi s s.2 x
      abs_u_le := fun s x => (sol.abs_u_lt s s.2 x).le
      tail := fun s x => sol.one_sub_u_le s s.2 x }

/-- `scalarC` as an integral over the path space `C([0, K])`. -/
theorem scalarC_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hK : 0 ≤ K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (sol : ParisiSolution K ρ φ u V φ₃) {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {f : ℝ → ℝ} (hf : Continuous f)
    (t : Icc (0 : ℝ) K) :
    scalarC K ρ φ u P B f t = ∫ w, dens (ρ.comap (↑)) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) w
      * u t (w t) * f (w ⟨K, hK, le_rfl⟩) ∂P.map W := by
  have := isProbabilityMeasure_comap hsupp
  have h := sol.tailPotential
  have hut : Continuous (u t) := h.cont_u.comp (continuous_const.prodMk continuous_id)
  have hm : Measurable fun w : PathC K => dens (ρ.comap (↑)) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) w
      * u t (w t) * f (w ⟨K, hK, le_rfl⟩) :=
    ((measurable_dens h.cont_phi.measurable).mul (Continuous.measurable (by fun_prop))).mul
      (Continuous.measurable (by fun_prop))
  rw [integral_map hWm hm.aestronglyMeasurable, scalarC]
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  have hp : ∀ s : Icc (0 : ℝ) K, driftPath B 0 ω s = W ω s := fun s => by
    rw [hω s, driftPath, zero_mul, zero_add]
  have hpK : driftPath B 0 ω K = W ω ⟨K, hK, le_rfl⟩ := hp ⟨K, hK, le_rfl⟩
  have hD : pathDensity K ρ φ (driftPath B 0 ω)
      = dens (ρ.comap (↑)) ⟨K, hK, le_rfl⟩ (fun s x => φ s x) (W ω) := by
    unfold pathDensity dens
    rw [integral_eq_subtype hsupp, hpK]
    simp_rw [hp]
  rw [hD, hp t, hpK]

theorem continuous_cOne [IsFiniteMeasure ρ] : Continuous (cOne K ρ) := by
  have h1 : Continuous fun t => ∫ s in K..t, distFun ρ s :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_distFun _ _) K
  have h2 : tailInt ρ K = fun t => -∫ s in K..t, distFun ρ s := by
    funext t; rw [tailInt, intervalIntegral.integral_symm]
  unfold cOne
  rw [h2]
  fun_prop

theorem continuousOn_minInt {ρ' : Measure (Icc (0 : ℝ) K)} [IsFiniteMeasure ρ'] (ε : ℝ) :
    ContinuousOn (minInt ρ' ε) (Icc 0 K) := by
  refine continuousOn_of_dominated (bound := fun _ => K) (fun t _ => ?_) (fun t ht => ?_)
    (integrable_const _) (Eventually.of_forall fun s => ?_)
  · exact (integrable_ite (f := fun _ => 0) (g := fun s => min (s : ℝ) t) continuous_const
      (by fun_prop) ε).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    have h0 : 0 ≤ min (s : ℝ) t := le_min s.2.1 ht.1
    have h1 : min (s : ℝ) t ≤ K := (min_le_left _ _).trans s.2.2
    split_ifs
    · simpa using s.2.1.trans s.2.2
    · rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  · split_ifs <;> fun_prop

end Bridge

/-! ### Steps 1 to 5 together -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : ℝ} {ρ : Measure ℝ}
  {φ u V φ₃ : ℝ → ℝ → ℝ}

/-- `t ↦ C_f(t)`, `f = sinh(θ ·)`, is continuous on `[0, K]`. -/
theorem continuousOn_scalarC_sinh (hB : IsBrownianReal B P) (hK : 0 ≤ K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) (θ : ℝ) :
    ContinuousOn (scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) (Icc 0 K) := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK hB
  have hμ := wienerLaw_map hK hB.toIsPreBrownianReal hWm hW
  have := isProbabilityMeasure_comap hsupp
  have h := sol.tailPotential
  set e : Icc (0 : ℝ) K := ⟨K, hK, le_rfl⟩ with he
  set D : PathC K → ℝ := dens (ρ.comap (↑)) e (fun s x => φ s x) with hD
  have hG : Integrable (fun w => D w * Real.sinh (θ * w e)) (P.map W) := by
    have h1 := integrable_dens_mul_exp (ρ := ρ.comap (↑)) hμ h e 0 θ
    have h2 := integrable_dens_mul_exp (ρ := ρ.comap (↑)) hμ h e 0 (-θ)
    refine ((h1.sub h2).const_mul (1 / 2)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, add_zero, Real.sinh_eq, neg_mul, hD]
    ring
  have hc := continuous_integral_mul h.cont_u h.abs_u_le hG 0
  rw [continuousOn_iff_continuous_domRestrict]
  refine hc.congr fun t => ?_
  rw [domRestrict_apply, scalarC_eq hK hsupp sol hWm hW (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ContinuousMap.zero_apply, add_zero, hD]
  ring

/-- **Steps 1 to 5, equation (5)** at every left end `b ∈ (0, K]`. -/
theorem expansionBound_scalarC (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {b : ℝ}
    (hb : b ∈ Ioc 0 K) :
    ExpansionBound (fun θ => scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) b K := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK.le hB
  have hμ := wienerLaw_map hK.le hB.toIsPreBrownianReal hWm hW
  have := isProbabilityMeasure_comap hsupp
  have h := sol.tailPotential
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hs1 := step1 hK sol
  intro ε hε
  have hεK : ε ≤ K := hε.2.le.trans hb.2
  obtain ⟨M, c, hc, hexp⟩ := expansion (ρ := ρ.comap (↑)) (ε := ε) hμ h
    (c₁ := fun s => cOne K ρ s) (fun s x => hs1 s s.2 x) (e := e) rfl hεK
  refine ⟨fun t => cOne K ρ t * Real.exp (2 * minInt (ρ.comap ((↑) : Icc (0 : ℝ) K → ℝ)) ε t), max
      M 0, c, ?_, ?_, hc,
    fun θ hθ => ?_⟩
  · have h1 := (continuousOn_minInt (ρ' := ρ.comap ((↑) : Icc (0 : ℝ) K → ℝ)) ε).mono
      (Icc_subset_Icc_left hb.1.le)
    have h2 := (continuous_cOne (K := K) (ρ := ρ)).continuousOn (s := Icc b K)
    fun_prop
  · intro t _
    unfold cOne
    positivity
  obtain ⟨Q, hQ, hm, hbd⟩ := hexp θ hθ
  set D : PathC K → ℝ := fun w => dens (ρ.comap (↑)) e (fun s x => φ s x) (w + linPath K θ) with hD
  have hDi : Integrable D (P.map W) := integrable_dens (ρ := ρ.comap (↑)) hμ h e _
  set J : Icc (0 : ℝ) K → ℝ := fun t =>
    ∫ w, D w * (1 - u t (w t + linPath K θ t)) ∂P.map W with hJ
  have hJc : Continuous J := by
    refine continuous_integral_mul (f := fun t x => 1 - u t x) (M := 2)
      (continuous_const.sub h.cont_u) (fun s x => ?_) hDi (linPath K θ)
    have := abs_le.1 (h.abs_u_le s x)
    rw [abs_le]; constructor <;> linarith
  refine ⟨Real.exp (θ ^ 2 * K / 2), ∫ w, D w ∂P.map W, Q, fun t => J (projIcc 0 K hK.le t),
    Real.exp_pos _, hQ, hm, (hJc.comp continuous_projIcc).continuousOn, fun t ht => ?_⟩
  have htI : t ∈ Icc 0 K := ⟨hb.1.le.trans ht.1, ht.2⟩
  beta_reduce
  rw [projIcc_of_mem hK.le htI]
  constructor
  · have h1 := scalarC_eq hK.le hsupp sol hWm hW (f := fun x => Real.sinh (θ * x)) (by fun_prop)
      ⟨t, htI⟩
    rw [h1, integral_sinh_eq (ρ := ρ.comap (↑)) hμ h (e := e) rfl ⟨t, htI⟩ θ]
    congr 1
    have hcu : Continuous fun w : PathC K => u t (w ⟨t, htI⟩ + linPath K θ ⟨t, htI⟩) :=
      h.cont_u.comp ((continuous_const (y := (⟨t, htI⟩ : Icc (0 : ℝ) K))).prodMk (by fun_prop))
    have hi : Integrable (fun w => D w * (1 - u t (w ⟨t, htI⟩ + linPath K θ ⟨t, htI⟩)))
        (P.map W) := by
      refine (hDi.mul_const 2).mono' (hDi.aestronglyMeasurable.mul
        (continuous_const.sub hcu).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (dens_pos _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (dens_pos _ _ _).le
      have := abs_lt.1 (sol.abs_u_lt t htI (w ⟨t, htI⟩ + linPath K θ ⟨t, htI⟩))
      rw [abs_le]; constructor <;> linarith
    simp only [hJ]
    rw [← integral_sub hDi hi]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hD, linPath, ContinuousMap.coe_mk]
    ring
  · have hE : Real.exp (-2 * θ * (t + ε)) ≤ Real.exp (-2 * θ * (b + ε)) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1])
    refine (hbd ⟨t, htI⟩ (hε.2.le.trans ht.1)).trans ?_
    calc M * Q * Real.exp (-2 * θ * (t + ε)) ≤ max M 0 * Q * Real.exp (-2 * θ * (t + ε)) := by
          gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr

/-- **Steps 1 to 5**: the bound (6) at every left end `b ∈ (0, K]`. -/
theorem step5 (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {b : ℝ}
    (hb : b ∈ Ioc 0 K) : Step5 K ρ φ u P B b :=
  laplaceBound_of_expansion hb.1 (expansionBound_scalarC hB hK hsupp sol hb)

/-- **The input of Proposition C.2, Step 6, for all data.** -/
theorem stepsOneToFive : StepsOneToFive := by
  intro Ω _ P B hB K ρ hK hρ hsupp φ u V φ₃ sol
  exact ⟨fun θ _ => continuousOn_scalarC_sinh hB hK.le hsupp sol θ,
    fun b hb => step5 hB hK hsupp sol hb⟩

/-- **Proposition C.2 for a pair of measures**, the form that Theorem C.1, Step 5 uses. -/
theorem theoremAOn_scalarC (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {b : ℝ} (hb : b ∈ Ioc 0 K) :
    TheoremAOn (fun θ => scalarC K ρ φ u P B fun x => Real.sinh (θ * x)) b K :=
  theoremAOn_of_laplaceBound hb.1
    (fun θ _ => (continuousOn_scalarC_sinh hB hK.le hsupp sol θ).mono
      (Icc_subset_Icc_left hb.1.le))
    fun _ hb' => step5 hB hK hsupp sol ⟨hb.1.trans_le hb'.1, hb'.2⟩

/-- A family with `TheoremAOn` annihilates no nonzero finite signed measure. -/
theorem signedMeasure_eq_zero_of_theoremAOn {C : ℝ → ℝ → ℝ} {b : ℝ} (hA : TheoremAOn C b K)
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc b K)) (lam : SignedMeasure ℝ)
    (hlam : ∀ᵐ t ∂lam.variation, t ∈ Icc b K)
    (hann : ∀ θ : ℝ, 0 < θ → ∫ᵛ t, C θ t ∂<•lam = 0) : lam = 0 := by
  set j := lam.toJordanDecomposition with hj
  have hvar : lam.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  rw [hvar, ae_add_measure_iff] at hlam
  have heq : j.posPart = j.negPart := by
    refine hA _ _ inferInstance inferInstance hlam.1 hlam.2 fun θ hθ => ?_
    have h := hann θ hθ
    rw [signedIntegral_eq_sub lam (integrable_of_continuousOn_Icc hlam.1 (hC θ hθ))
      (integrable_of_continuousOn_Icc hlam.2 (hC θ hθ))] at h
    exact sub_eq_zero.1 h
  rw [← lam.toSignedMeasure_toJordanDecomposition, ← hj, JordanDecomposition.toSignedMeasure]
  simp only [heq, sub_self]

/-- **Proposition C.2.** Let `B` be a Brownian motion, `K > 0`, `ρ` any probability measure on
`[0, K]`, `φ` the solution of the Parisi equation for `ρ` (hypothesis `ParisiSolution`),
`0 < b ≤ K`. If a finite signed measure `lam` on `[b, K]` satisfies `∫ C_f(t) lam(dt) = 0` for
`f(x) = sinh(θ x)` and every `θ > 0`, then `lam = 0`.

The Brownian motion exists by `Limit/Brownian.lean`. -/
theorem proposition_c_2 (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) {b : ℝ} (hb : b ∈ Ioc 0 K)
    (lam : SignedMeasure ℝ) (hlam : ∀ᵐ t ∂lam.variation, t ∈ Icc b K)
    (hann : ∀ θ : ℝ, 0 < θ →
      ∫ᵛ t, scalarC K ρ φ u P B (fun x => Real.sinh (θ * x)) t ∂<•lam = 0) : lam = 0 :=
  signedMeasure_eq_zero_of_theoremAOn (theoremAOn_scalarC hB hK hsupp sol hb)
    (fun θ _ => (continuousOn_scalarC_sinh hB hK.le hsupp sol θ).mono
      (Icc_subset_Icc_left hb.1.le)) lam hlam hann

end Main

end KacSpinGlass.General
