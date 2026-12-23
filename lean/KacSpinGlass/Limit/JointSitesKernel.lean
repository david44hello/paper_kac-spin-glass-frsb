-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitSample
public import KacSpinGlass.Limit.JointSitesWeight

/-!
# The random law with the fields of `m` sites

* `siteKernel G hY m (ω, g)` is `cavityMeasure (G ω) (Y(·, g_1), …, Y(·, g_m))` as a kernel.
* `splitEnv` separates the first field: `(ω, g) ↦ ((ω, (g_2, …, g_{m+1})), g_1)`.
* `tiltKernel_siteKernel`: the cavity step applied to `siteKernel G hY m` is
  `siteKernel G hY (m+1)`, for almost all environments and fields, if the vectors lie on a sphere.
* `integral_splitEnv`: the change of variables in the integrals over the environment, the fields and
  i.i.d. vectors.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

/-! ## The kernel -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The weights are measurable in the environment, the fields and the vector. -/
theorem measurable_siteWeight {Y : E → Γ → ℝ} (hY : Measurable fun p : E × Γ => Y p.1 p.2)
    (m : ℕ) : Measurable (Function.uncurry fun (q : Ω₀ × (Fin m → Γ)) (v : E) =>
      coshWeight (fun r v => Y v (q.2 r)) v) := by
  change Measurable fun p : (Ω₀ × (Fin m → Γ)) × E => ∏ r, Real.cosh (Y p.2 (p.1.2 r))
  refine Finset.measurable_prod _ fun r _ => Real.measurable_cosh.comp ?_
  exact hY.comp (f := fun p : (Ω₀ × (Fin m → Γ)) × E => (p.2, p.1.2 r)) (by fun_prop)

/-- The random law `cavityMeasure (G ω) (Y(·, g_1), …, Y(·, g_m))`. -/
noncomputable def siteKernel (G : Kernel Ω₀ E) [IsMarkovKernel G] {Y : E → Γ → ℝ}
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (m : ℕ) : Kernel (Ω₀ × (Fin m → Γ)) E where
  toFun q := cavityMeasure (G q.1) fun r v => Y v (q.2 r)
  measurable' := by
    classical
    let G' : Kernel (Ω₀ × (Fin m → Γ)) E := G.comap Prod.fst measurable_fst
    let f : Ω₀ × (Fin m → Γ) → E → ℝ := fun q => coshWeight fun r v => Y v (q.2 r)
    have hf : Measurable (Function.uncurry f) := measurable_siteWeight hY m
    have hs : MeasurableSet {q | Integrable (f q) (G' q)} := by
      have h : {q | Integrable (f q) (G' q)} = {q | ∫⁻ v, ‖f q v‖ₑ ∂G' q < ⊤} := by
        ext q
        exact ⟨fun h => h.2, fun h => ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
      rw [h]
      exact measurableSet_lt (Measurable.lintegral_kernel_prod_right hf.enorm) measurable_const
    have hZ : Measurable fun q => ∫ v, f q v ∂G' q :=
      (StronglyMeasurable.integral_kernel_prod_right (κ := G') hf.stronglyMeasurable).measurable
    let D : Ω₀ × (Fin m → Γ) → E → ENNReal := fun q v => ENNReal.ofReal (f q v / ∫ w, f q w ∂G' q)
    have hD : Measurable (Function.uncurry D) :=
      (hf.div (hZ.comp measurable_fst)).ennreal_ofReal
    have key : (fun q : Ω₀ × (Fin m → Γ) => cavityMeasure (G q.1) fun r v => Y v (q.2 r))
        = Kernel.piecewise hs (Kernel.withDensity G' D) G' := by
      funext q
      rw [Kernel.piecewise_apply, Kernel.withDensity_apply _ hD]
      rfl
    rw [key]
    exact Kernel.measurable _

section Kernel

variable (G : Kernel Ω₀ E) [IsMarkovKernel G] {Y : E → Γ → ℝ}
  (hY : Measurable fun p : E × Γ => Y p.1 p.2) (m : ℕ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem siteKernel_apply (q : Ω₀ × (Fin m → Γ)) :
    siteKernel G hY m q = cavityMeasure (G q.1) fun r v => Y v (q.2 r) := rfl

instance isMarkovKernel_siteKernel : IsMarkovKernel (siteKernel G hY m) :=
  ⟨fun _ => isProbabilityMeasure_cavityMeasure _ _⟩

end Kernel

/-! ## Separating the first field -/

/-- `(ω, g) ↦ ((ω, (g_2, …, g_{m+1})), g_1)`. -/
def splitEnv (Ω₀ Γ : Type) [MeasurableSpace Ω₀] [MeasurableSpace Γ] (m : ℕ) :
    Ω₀ × (Fin (m + 1) → Γ) ≃ᵐ (Ω₀ × (Fin m → Γ)) × Γ :=
  ((MeasurableEquiv.refl Ω₀).prodCongr
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Γ) 0).trans
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm

theorem splitEnv_apply (m : ℕ) (q : Ω₀ × (Fin (m + 1) → Γ)) :
    splitEnv Ω₀ Γ m q = ((q.1, fun r => q.2 r.succ), q.2 0) := rfl

theorem measurePreserving_splitEnv (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀] (γ : Measure Γ)
    [IsProbabilityMeasure γ] (m : ℕ) : MeasurePreserving (splitEnv Ω₀ Γ m)
      (Q₀.prod (Measure.pi fun _ : Fin (m + 1) => γ))
      ((Q₀.prod (Measure.pi fun _ : Fin m => γ)).prod γ) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) 0
  have h2 := (MeasurePreserving.id Q₀).prod (Measure.measurePreserving_swap.comp h1)
  exact (measurePreserving_prodAssoc Q₀ (Measure.pi fun _ : Fin m => γ) γ).symm.comp h2

/-! ## The cavity step for `siteKernel` -/

section Step

variable [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} {β Q : ℝ} {Y : E → Γ → ℝ}

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure Q₀] in
theorem siteKernel_ball (hY : Measurable fun p : E × Γ => Y p.1 p.2) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (m : ℕ) :
    ∀ᵐ q ∂Q₀.prod (Measure.pi fun _ : Fin m => γ), ∀ᵐ v ∂siteKernel G hY m q, ‖v‖ ≤ 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hball] with q hq
  exact (sites_cavityMeasure_absolutelyContinuous _ _).ae_le hq

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsMarkovKernel G] [IsProbabilityMeasure Q₀] in
theorem ball_of_sphere (hQ : Q ≤ 1) (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) :
    ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1 := by
  filter_upwards [hsph] with ω hω
  filter_upwards [hω] with v hv
  exact (sq_le_one_iff₀ (norm_nonneg v)).1 (hv.trans_le hQ)

/-- The weight of the cavity step is integrable for almost all environments and fields. -/
theorem siteKernel_weight_ae (hY : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (m : ℕ) : ∀ᵐ q ∂Q₀.prod (Measure.pi fun _ : Fin (m + 1) => γ),
      Integrable (fun v => radial β v * Real.cosh (Y v (q.2 0)))
        (cavityMeasure (G q.1) fun r v => Y v (q.2 (Fin.succ r))) := by
  have := hY.prob
  have h := tilt_ae (Q := Q₀.prod (Measure.pi fun _ : Fin m => γ)) hY
    (siteKernel_ball (G := G) hY.meas hball m) (isTiltWeight_radial β)
  filter_upwards [(measurePreserving_splitEnv Q₀ γ m).quasiMeasurePreserving.ae h] with q hq
  exact hq.1

/-- `∏_r cosh Y_r` is integrable for almost all environments and fields. -/
theorem integrable_coshWeight_ae (hY : IsGaussField β γ Y) (hQ : Q ≤ 1)
    (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) (m : ℕ) :
    ∀ᵐ q ∂Q₀.prod (Measure.pi fun _ : Fin m => γ),
      Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1) := by
  have := hY.prob
  induction m with
  | zero =>
    refine .of_forall fun q => ?_
    rw [sites_coshWeight_zero]
    exact integrable_const _
  | succ m ih =>
    have h1 := (measurePreserving_splitEnv Q₀ γ m).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae ih)
    filter_upwards [h1, siteKernel_weight_ae hY (ball_of_sphere hQ hsph) m,
      Measure.quasiMeasurePreserving_fst.ae hsph] with q h2 h3 h4
    exact integrable_coshWeight_succ (y := fun r v => Y v (q.2 r)) h4
      (fun r => hY.meas.comp measurable_prodMk_right) h2 h3

/-- **The cavity step adds one field.** -/
theorem tiltKernel_siteKernel (hY : IsGaussField β γ Y) (hQ : Q ≤ 1)
    (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) (m : ℕ) :
    ∀ᵐ q ∂Q₀.prod (Measure.pi fun _ : Fin (m + 1) => γ),
      tiltKernel (siteKernel G hY.meas m) (radial β) Y (isTiltWeight_radial β).meas hY.meas
        (splitEnv Ω₀ Γ m q) = siteKernel G hY.meas (m + 1) q := by
  have := hY.prob
  have h1 := (measurePreserving_splitEnv Q₀ γ m).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (integrable_coshWeight_ae hY hQ hsph m))
  filter_upwards [h1, siteKernel_weight_ae hY (ball_of_sphere hQ hsph) m,
    Measure.quasiMeasurePreserving_fst.ae hsph] with q h2 h3 h4
  exact tiltMeasure_cavityMeasure (y := fun r v => Y v (q.2 r)) h4
    (fun r => hY.meas.comp measurable_prodMk_right) h2 h3

/-- The change of variables in the integrals over the environment, the fields and the vectors. -/
theorem integral_splitEnv (hY : IsGaussField β γ Y) (hQ : Q ≤ 1)
    (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) (m : ℕ)
    {F : ((Ω₀ × (Fin m → Γ)) × Γ) × (ℕ → E) → ℝ} :
    haveI := isMarkovKernel_tiltKernel (siteKernel G hY.meas m) (isTiltWeight_radial (E := E) β)
      hY.meas
    Integrable F (sampleLaw ((Q₀.prod (Measure.pi fun _ : Fin m => γ)).prod γ)
      (tiltKernel (siteKernel G hY.meas m) (radial β) Y (isTiltWeight_radial β).meas hY.meas)) →
    ∫ p, F p ∂sampleLaw ((Q₀.prod (Measure.pi fun _ : Fin m => γ)).prod γ)
        (tiltKernel (siteKernel G hY.meas m) (radial β) Y (isTiltWeight_radial β).meas hY.meas) =
      ∫ q, ∫ v, F (((q.1, fun r => q.2 r.succ), q.2 0), v)
          ∂(Measure.infinitePi fun _ : ℕ => siteKernel G hY.meas (m + 1) q)
        ∂(Q₀.prod (Measure.pi fun _ : Fin (m + 1) => γ)) := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel (siteKernel G hY.meas m) (isTiltWeight_radial (E := E) β)
    hY.meas
  intro hF
  rw [sampleLaw_integral hF, ← (measurePreserving_splitEnv Q₀ γ m).integral_comp']
  refine integral_congr_ae ?_
  filter_upwards [tiltKernel_siteKernel hY hQ hsph m] with q hq
  simp only [hq]
  rfl

end Step

end KacSpinGlass.Limit
