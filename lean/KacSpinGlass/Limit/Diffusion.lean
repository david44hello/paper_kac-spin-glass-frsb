-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DiffusionFlow
public import KacSpinGlass.Limit.DensityDefs
public import KacSpinGlass.Defs.Parisi

/-!
# The Parisi diffusion: its law has the explicit density, and it exists

`B` is a Brownian motion, `ρ` a probability measure on `[0, K]`, `a(t) = ρ([0,t])`, and `φ, u`
belong to the solution of the Parisi equation. `SolvesFrom ρ u P B r x t Z` says that almost
surely `Z` is continuous on `[r, t]` and `Z_s = x + ∫_r^s a(q) u(q, Z_q) dq + B_s - B_r` there.

* `map_eq_of_solvesFrom`: the law of `Z_t` is the law of `x + B_t - B_r` with the density
  `startDens`.
* `integral_eq_diffE`: `E g(Z_t) = diffE ρ φ P B r x t g` for every measurable `g`.
* `integral_startDens`: the density has the integral one.
* `measurable_diffE`, `abs_diffE_le`: `x ↦ diffE ρ φ P B r x t g` is measurable and has the bound
  of `g`.
* `exists_isParisiFlow`: the flow of the diffusion exists for every Brownian motion.
* `integral_flow_eq_diffE`: `E g(X r x t) = diffE ρ φ P B r x t g` for every such flow `X`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

section Defs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost surely `Z` is continuous on `[r, t]` and solves the diffusion equation there, started at
the point `x` at the time `r` and driven by `B`. -/
def SolvesFrom (ρ : Measure ℝ) (u : ℝ → ℝ → ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (r x t : ℝ)
    (Z : ℝ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Icc r t) ∧ ∀ s ∈ Icc r t,
    Z s ω = x + (∫ q in r..s, distFun ρ q * u q (Z q ω)) + (B s.toNNReal ω - B r.toNNReal ω)

end Defs

/-! ### From the Brownian motion to the path space -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The path of a Brownian motion as a measurable random element of `C([0, K])`. -/
theorem exists_measurable_pathVar (hK : 0 ≤ K) (hB : IsBrownianReal B P) :
    ∃ W : Ω → PathC K, Measurable W ∧ PathLaw K (P.map W) ∧
      ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω := by
  obtain ⟨W, hWm, hW⟩ := exists_pathVar hK hB
  have h : ∀ᵐ ω ∂P, ∀ s, hWm.mk W ω s = B (s : ℝ).toNNReal ω := by
    filter_upwards [hW, hWm.ae_eq_mk] with ω h1 h2
    rwa [← h2]
  exact ⟨hWm.mk W, hWm.measurable_mk,
    pathLaw_map hK hB.toIsPreBrownianReal hWm.measurable_mk.aemeasurable h, h⟩

variable {W : Ω → PathC K}

omit [MeasurableSpace Ω] in
theorem startPath_eq {ω : Ω} (hω : ∀ s, W ω s = B (s : ℝ).toNNReal ω) {r q : Icc (0 : ℝ) K}
    (h : r ≤ q) (x : ℝ) : startPath B r x ω q = startC r x (W ω) q := by
  rw [startPath, startC_apply, incP_of_ge h, hω, hω]

omit [MeasurableSpace Ω] in
theorem startDens_eq (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {ω : Ω}
    (hω : ∀ s, W ω s = B (s : ℝ).toNNReal ω) {r t : Icc (0 : ℝ) K} (h : r ≤ t) (x : ℝ) :
    startDens ρ φ B r x t ω = pDens ρ φ r x t (W ω) := by
  have h1 : ∫ q in Ioc (r : ℝ) t, φ q (startPath B r x ω q) ∂ρ
      = ∫ q in Ioc r t, φ q (startC r x (W ω) q) ∂rhoT K ρ := by
    rw [← integral_indicator measurableSet_Ioc, integral_eq_subtype hsupp,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ Ioc r t
    · have hq' : (q : ℝ) ∈ Ioc (r : ℝ) t := ⟨hq.1, hq.2⟩
      beta_reduce
      rw [indicator_of_mem hq, indicator_of_mem hq', startPath_eq hω hq.1.le]
    · have hq' : (q : ℝ) ∉ Ioc (r : ℝ) t := fun h' => hq ⟨h'.1, h'.2⟩
      beta_reduce
      rw [indicator_of_notMem hq, indicator_of_notMem hq']
  rw [startDens, pDens, h1, startPath_eq hω h]

/-- An expectation in density form is an integral over the path space. -/
theorem diffE_eq (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (sol : ParisiSolution K ρ φ u V φ₃) (hWm : Measurable W)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {r t : Icc (0 : ℝ) K} (h : r ≤ t) (x : ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    diffE ρ φ P B r x t g = ∫ w, pDens ρ φ r x t w * g (startC r x w t) ∂P.map W := by
  have hsc : Measurable fun w : PathC K => startC r x w t :=
    ((by fun_prop : Continuous fun v : PathC K => v t).comp
      ((continuous_startC r).comp (continuous_const.prodMk continuous_id))).measurable
  have hm : Measurable fun w : PathC K => pDens ρ φ r x t w * g (startC r x w t) :=
    (expGrowth_pDens hK hsupp sol h x).1.mul (hg.comp hsc)
  rw [integral_map hWm.aemeasurable hm.aestronglyMeasurable, diffE]
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  rw [startDens_eq hsupp hω h, startPath_eq hω h]

/-- The path with the density `startDens`, moved to the path space. -/
theorem map_withDensity_startDens (hK : 0 < K) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (sol : ParisiSolution K ρ φ u V φ₃) (hWm : Measurable W)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {r t : Icc (0 : ℝ) K} (h : r ≤ t) (x : ℝ) :
    (P.withDensity fun ω => ENNReal.ofReal (startDens ρ φ B r x t ω)).map
        (fun ω => startPath B r x ω t)
      = ((P.map W).withDensity fun w => ENNReal.ofReal (pDens ρ φ r x t w)).map
        fun w => startC r x w t := by
  have hsc : Measurable fun w : PathC K => startC r x w t :=
    ((by fun_prop : Continuous fun v : PathC K => v t).comp
      ((continuous_startC r).comp (continuous_const.prodMk continuous_id))).measurable
  have hp : Measurable fun w => ENNReal.ofReal (pDens ρ φ r x t w) :=
    (expGrowth_pDens hK hsupp sol h x).1.ennreal_ofReal
  have h1 : P.withDensity (fun ω => ENNReal.ofReal (startDens ρ φ B r x t ω))
      = P.withDensity fun ω => ENNReal.ofReal (pDens ρ φ r x t (W ω)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hW] with ω hω
    rw [startDens_eq hsupp hω h]
  have h2 : (fun ω => startPath B r x ω t)
      =ᵐ[P.withDensity fun ω => ENNReal.ofReal (pDens ρ φ r x t (W ω))]
        fun ω => startC r x (W ω) t := by
    refine (withDensity_absolutelyContinuous P _).ae_le ?_
    filter_upwards [hW] with ω hω
    exact startPath_eq hω h x
  have h3 : (P.map W).withDensity (fun w => ENNReal.ofReal (pDens ρ φ r x t w))
      = (P.withDensity fun ω => ENNReal.ofReal (pDens ρ φ r x t (W ω))).map W := by
    ext A hA
    rw [withDensity_apply _ hA, Measure.map_apply hWm hA, withDensity_apply _ (hWm hA),
      setLIntegral_map hA hp hWm]
  rw [h1, Measure.map_congr h2, h3, Measure.map_map hsc hWm]
  rfl

end Transfer

/-! ### The law of the diffusion -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hB hK hsupp sol

/-- **The law of the Parisi diffusion at the time `t`** is the law of `x + B_t - B_r` with the
density `startDens`. -/
theorem map_eq_of_solvesFrom {r x t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) {Z : ℝ → Ω → ℝ}
    (hZ : SolvesFrom ρ u P B r x t Z) :
    P.map (Z t) = (P.withDensity fun ω => ENNReal.ofReal (startDens ρ φ B r x t ω)).map
      fun ω => startPath B r x ω t := by
  obtain ⟨W, hWm, hμ, hW⟩ := exists_measurable_pathVar hK.le hB
  set r' : Icc (0 : ℝ) K := ⟨r, hr, hrt.trans ht⟩
  set t' : Icc (0 : ℝ) K := ⟨t, hr.trans hrt, ht⟩
  have hrt' : r' ≤ t' := hrt
  have hfl : Measurable fun w => flowC sol r' x w t' :=
    (Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v t')).comp
      (measurable_flowC sol hK.le r' x)
  have h1 : Z t =ᵐ[P] fun ω => flowC sol r' x (W ω) t' := by
    filter_upwards [hZ, hW, ae_of_ae_map hWm.aemeasurable (ae_flowC hK hsupp sol hμ r' x)]
      with ω h1 h2 h3
    have hsub : Icc r t ⊆ Icc r K := Icc_subset_Icc_right ht
    have h4 := eqOn_of_solves sol hr ht h1.1
      (z' := fun q => flowC sol r' x (W ω) (projIcc 0 K hK.le q))
      (((flowC sol r' x (W ω)).continuous.comp continuous_projIcc).continuousOn) h1.2
      (fun s hs => ?_) t ⟨hrt, le_rfl⟩
    · rw [h4, projIcc_of_mem hK.le t'.2]
    · have hs' : s ∈ Icc 0 K := ⟨hr.trans hs.1, hs.2.trans ht⟩
      have h5 := h3 s (hsub hs)
      rw [h2, h2, projIcc_of_mem hK.le hs'] at h5
      rw [projIcc_of_mem hK.le hs']
      exact h5
  have h2 := map_withDensity_startDens hK hsupp sol hWm hW hrt' x
  refine Eq.trans ?_ h2.symm
  rw [Measure.map_congr h1, ← map_flowC_eval hK hsupp sol hμ hrt' x, Measure.map_map hfl hWm]
  rfl

/-- **`E g(Z_t) = diffE ρ φ P B r x t g`** for every measurable `g`. No integrability is needed: the
two sides are the same integral. -/
theorem integral_eq_diffE {r x t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) {Z : ℝ → Ω → ℝ}
    (hZm : AEMeasurable (Z t) P) (hZ : SolvesFrom ρ u P B r x t Z) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (Z t ω) ∂P = diffE ρ φ P B r x t g := by
  obtain ⟨W, hWm, hμ, hW⟩ := exists_measurable_pathVar hK.le hB
  set r' : Icc (0 : ℝ) K := ⟨r, hr, hrt.trans ht⟩
  set t' : Icc (0 : ℝ) K := ⟨t, hr.trans hrt, ht⟩
  have hrt' : r' ≤ t' := hrt
  have hsc : Measurable fun w : PathC K => startC r' x w t' :=
    ((by fun_prop : Continuous fun v : PathC K => v t').comp
      ((continuous_startC r').comp (continuous_const.prodMk continuous_id))).measurable
  have h1 := map_eq_of_solvesFrom hB hK hsupp sol hr hrt ht hZ
  have h2 := map_withDensity_startDens hK hsupp sol hWm hW hrt' x
  have h3 : P.map (Z t) = ((P.map W).withDensity fun w =>
      ENNReal.ofReal (pDens ρ φ r' x t' w)).map fun w => startC r' x w t' := h1.trans h2
  rw [← integral_map hZm hg.aestronglyMeasurable, h3,
    integral_map hsc.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_pDens hK hsupp sol hrt' x]
  exact (diffE_eq hK hsupp sol hWm hW hrt' x hg).symm

/-- The density of the diffusion has the integral one. -/
theorem integral_startDens {r t : ℝ} (x : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) :
    ∫ ω, startDens ρ φ B r x t ω ∂P = 1 := by
  obtain ⟨W, hWm, hμ, hW⟩ := exists_measurable_pathVar hK.le hB
  have hrt' : (⟨r, hr, hrt.trans ht⟩ : Icc (0 : ℝ) K) ≤ ⟨t, hr.trans hrt, ht⟩ := hrt
  have h1 := diffE_eq hK hsupp sol hWm hW hrt' x (g := fun _ => 1) measurable_const
  simp only [diffE, mul_one] at h1
  exact h1.trans (integral_pDens hK hsupp sol hμ hrt' x)

/-- The density is integrable. -/
theorem integrable_startDens {r t : ℝ} (x : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) :
    Integrable (startDens ρ φ B r x t) P := by
  by_contra h
  have h1 := integral_startDens hB hK hsupp sol x hr hrt ht
  rw [integral_undef h] at h1
  exact zero_ne_one h1

/-- **`x ↦ diffE ρ φ P B r x t g` is measurable** for measurable `g`. -/
theorem measurable_diffE {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) {g : ℝ → ℝ}
    (hg : Measurable g) : Measurable fun x => diffE ρ φ P B r x t g := by
  obtain ⟨W, hWm, hμ, hW⟩ := exists_measurable_pathVar hK.le hB
  have := hμ.wiener.prob
  have hρ' := isProbabilityMeasure_comap hsupp
  set r' : Icc (0 : ℝ) K := ⟨r, hr, hrt.trans ht⟩
  set t' : Icc (0 : ℝ) K := ⟨t, hr.trans hrt, ht⟩
  have hrt' : r' ≤ t' := hrt
  have hs : Measurable fun p : ℝ × PathC K => startC r' p.1 p.2 := (continuous_startC r').measurable
  have hst : Measurable fun p : ℝ × PathC K => startC r' p.1 p.2 t' :=
    (Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v t')).comp hs
  have h1 : Measurable fun p : ℝ × PathC K => φ t' (startC r' p.1 p.2 t') :=
    sol.tailPotential.cont_phi.measurable.comp (measurable_const.prodMk hst)
  have h2 : Measurable fun p : ℝ × PathC K => φ r' p.1 :=
    sol.tailPotential.cont_phi.measurable.comp (measurable_const.prodMk measurable_fst)
  have h3 : Measurable fun p : ℝ × PathC K =>
      ∫ q in Ioc r' t', φ q (startC r' p.1 p.2 q) ∂rhoT K ρ :=
    (measurable_pathInt (ρ := (rhoT K ρ).restrict (Ioc r' t'))
      (ψ := fun (q : Icc (0 : ℝ) K) x => φ q x) sol.tailPotential.cont_phi.measurable).comp hs
  have h4 : Measurable fun p : ℝ × PathC K => pDens ρ φ r' p.1 t' p.2 * g (startC r' p.1 p.2 t') :=
    (((h1.const_mul _).sub (h2.const_mul _)).sub h3).exp.mul (hg.comp hst)
  have h5 : (fun x => diffE ρ φ P B r x t g)
      = fun x => ∫ w, pDens ρ φ r' x t' w * g (startC r' x w t') ∂P.map W :=
    funext fun x => diffE_eq hK hsupp sol hWm hW hrt' x hg
  rw [h5]
  exact (h4.stronglyMeasurable.integral_prod_right' (ν := P.map W)).measurable

/-- **`x ↦ diffE ρ φ P B r x t g` has the bound of `g`.** -/
theorem abs_diffE_le {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) {g : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (x : ℝ) : |diffE ρ φ P B r x t g| ≤ M := by
  have h1 := integrable_startDens hB hK hsupp sol x hr hrt ht
  have h2 := norm_integral_le_of_norm_le (h1.mul_const M)
    (f := fun ω => startDens ρ φ B r x t ω * g (startPath B r x ω t))
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, startDens, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le)
  rwa [integral_mul_const, integral_startDens hB hK hsupp sol x hr hrt ht, one_mul] at h2

end Main

/-! ### The flow -/

section Flow

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hB hK hsupp sol

/-- **The flow of the Parisi diffusion exists** for every Brownian motion. -/
theorem exists_isParisiFlow : ∃ X : ℝ → ℝ → ℝ → Ω → ℝ, IsParisiFlow K ρ u P B X := by
  classical
  obtain ⟨W, hWm, hμ, hW⟩ := exists_measurable_pathVar hK.le hB
  refine ⟨fun r x t ω => if hr : r ∈ Icc 0 K then
    flowC sol ⟨r, hr⟩ x (W ω) (projIcc 0 K hK.le t) else 0, fun r hr x => ⟨fun t => ?_, ?_⟩⟩
  · simp only [dite_eq_left hr]
    exact (Continuous.measurable
      (by fun_prop : Continuous fun v : PathC K => v (projIcc 0 K hK.le t))).comp
      ((measurable_flowC sol hK.le ⟨r, hr⟩ x).comp hWm)
  · simp only [dite_eq_left hr]
    filter_upwards [hW, ae_of_ae_map hWm.aemeasurable (ae_flowC hK hsupp sol hμ ⟨r, hr⟩ x)]
      with ω h1 h2
    refine ⟨((flowC sol ⟨r, hr⟩ x (W ω)).continuous.comp continuous_projIcc).continuousOn,
      fun t ht => ?_⟩
    have ht' : t ∈ Icc 0 K := ⟨hr.1.trans ht.1, ht.2⟩
    have h3 := h2 t ht
    rw [h1, h1] at h3
    rw [h3, projIcc_of_mem hK.le ht']

omit hB hK hsupp sol [IsProbabilityMeasure ρ] in
/-- The flow solves the diffusion equation from every start, up to every time. -/
theorem solvesFrom_of_isParisiFlow {X : ℝ → ℝ → ℝ → Ω → ℝ} (hX : IsParisiFlow K ρ u P B X)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) (x : ℝ) :
    SolvesFrom ρ u P B r x t (X r x) := by
  filter_upwards [(hX r ⟨hr, hrt.trans ht⟩ x).2] with ω hω
  exact ⟨hω.1.mono (Icc_subset_Icc_right ht), fun s hs => hω.2 s ⟨hs.1, hs.2.trans ht⟩⟩

/-- **The law of the flow:** `E g(X r x t) = diffE ρ φ P B r x t g` for every measurable `g`. -/
theorem integral_flow_eq_diffE {X : ℝ → ℝ → ℝ → Ω → ℝ} (hX : IsParisiFlow K ρ u P B X) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X r x t ω) ∂P = diffE ρ φ P B r x t g :=
  integral_eq_diffE hB hK hsupp sol hr hrt ht ((hX r ⟨hr, hrt.trans ht⟩ x).1 t).aemeasurable
    (solvesFrom_of_isParisiFlow hX hr hrt ht x) hg

end Flow

end KacSpinGlass.Limit
