-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DensityDefs
public import KacSpinGlass.General.PairLaw

/-!
# `startDens` and `diffE` on the path space

`W` is a path variable of the Brownian motion `B` on `[0, K]` and `μ = P.map W`.
* `diffE_start`: started at `(r, x)` with the end point `K`, `diffE` is the transition `trH`;
* `diffE_zero`: started at `(0, 0)`, `diffE` up to the time `t` is an integral with the density
  `D_t`;
* `diffE_zero_tower`: the same with the density `D`, by the martingale property;
* `diffE_sub_const`: a constant subtracted from `φ` does not change `diffE`, since
  `a(t) - a(r) = ρ((r, t])`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-! ### Integrals over `ρ` as integrals over `[0, K]` -/

theorem setIntegral_rhoT (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) (f : ℝ → ℝ) (r t : Icc (0 : ℝ) K) :
    ∫ q in Ioc (r : ℝ) t, f q ∂ρ = ∫ q in Ioc r t, f q ∂rhoT K ρ := by
  rw [← integral_indicator measurableSet_Ioc, integral_eq_subtype hsupp,
    ← integral_indicator measurableSet_Ioc]
  rfl

theorem rhoT_real_Iic (hK : 0 ≤ K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
    (t : Icc (0 : ℝ) K) : (rhoT K ρ).real (Iic t) = distFun ρ t := by
  have hρ' := isProbabilityMeasure_comap hsupp
  set e : Icc (0 : ℝ) K := ⟨K, hK, le_rfl⟩ with he
  have hle : ∀ q : Icc (0 : ℝ) K, q ≤ e := fun q => q.2.2
  have h1 := rhoT_real_Ioc (ρ := ρ) (hle t)
  have h2 : Ioc t e = (Iic t)ᶜ := by
    ext q
    simp only [mem_Ioc, mem_compl_iff, mem_Iic, not_le]
    exact ⟨fun h => h.1, fun h => ⟨h, hle q⟩⟩
  rw [h2, probReal_compl_eq_one_sub measurableSet_Iic, he, distFun_top hsupp] at h1
  linarith

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### The density along one path -/

omit [MeasurableSpace Ω] in
theorem startPath_eq_density {ω : Ω} {w : PathC K} (hw : ∀ s, w s = B (s : ℝ).toNNReal ω)
    (r q : Icc (0 : ℝ) K) (x : ℝ) : startPath B r x ω q = x - w r + w q := by
  rw [startPath, hw r, hw q]; ring

omit [MeasurableSpace Ω] in
theorem startDens_eq_density (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K) {ω : Ω} {w : PathC K}
    (hw : ∀ s, w s = B (s : ℝ).toNNReal ω) (r t : Icc (0 : ℝ) K) (x : ℝ) :
    startDens ρ φ B r x t ω = Real.exp (distFun ρ t * φ t (x - w r + w t) - distFun ρ r * φ r x
      - ∫ q in Ioc r t, φ q (x - w r + w q) ∂rhoT K ρ) := by
  unfold startDens
  rw [setIntegral_rhoT hsupp (fun q => φ q (startPath B r x ω q)) r t, startPath_eq_density hw]
  simp only [startPath_eq_density hw]

section Sol

variable [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃)
include hsupp sol

omit [MeasurableSpace Ω] in
/-- A constant subtracted from `φ` does not change the density. -/
theorem startDens_sub_const {ω : Ω} {w : PathC K} (hw : ∀ s, w s = B (s : ℝ).toNNReal ω)
    {r t : Icc (0 : ℝ) K} (hrt : r ≤ t) (x c : ℝ) :
    startDens ρ (fun s y => φ s y - c) B r x t ω = startDens ρ φ B r x t ω := by
  have hρ' := isProbabilityMeasure_comap hsupp
  rw [startDens_eq_density hsupp hw, startDens_eq_density hsupp hw,
    integral_sub (integrable_pot sol _ w _ inferInstance) (integrable_const _).integrableOn,
    setIntegral_const, rhoT_real_Ioc hrt, smul_eq_mul]
  congr 1
  ring

/-- A constant subtracted from `φ` does not change the expectation. -/
theorem diffE_sub_const {W : Ω → PathC K} (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ K) (x c : ℝ) (g : ℝ → ℝ) :
    diffE ρ (fun s y => φ s y - c) P B r x t g = diffE ρ φ P B r x t g := by
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  rw [startDens_sub_const hsupp sol hω (r := ⟨r, hr, hrt.trans ht⟩)
    (t := ⟨t, hr.trans hrt, ht⟩) hrt]

/-! ### The start at `(r, x)` and the end point `K` -/

variable (hK : 0 < K)
include hK

/-- **`diffE` with the end point `K` is the transition `trH`.** -/
theorem diffE_start {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (r : Icc (0 : ℝ) K) (x : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) :
    diffE ρ φ P B r x K g = trH K ρ φ (P.map W) r ⟨K, hK.le, le_rfl⟩ g x := by
  set e : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩ with he
  have hm : Measurable fun w : PathC K => futW K ρ φ r e (fun w => x - w r) w
      * g (x - w r + w e) :=
    (expGrowth_futW hK hsupp sol (StartAt.point r x)).1.mul
      (hg.comp (Continuous.measurable (by fun_prop)))
  rw [trH, trN, integral_map hWm hm.aestronglyMeasurable, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  have h1 := startDens_eq_density (φ := φ) hsupp hω r e x
  have h2 := startPath_eq_density hω r e x
  change startDens ρ φ B r x (e : ℝ) ω * g (startPath B r x ω (e : ℝ)) = _
  rw [h1, h2, futW, mul_right_comm, ← Real.exp_add]
  have h3 : distFun ρ (e : ℝ) = 1 := distFun_top hsupp
  rw [h3]
  congr 2
  ring

/-! ### The start at `(0, 0)` -/

omit [MeasurableSpace Ω] in
theorem startDens_zero {ω : Ω} {w : PathC K} (hw : ∀ s, w s = B (s : ℝ).toNNReal ω)
    (h0 : B 0 ω = 0) (t : Icc (0 : ℝ) K) :
    startDens ρ φ B 0 0 t ω = densAt K ρ φ t w ∧ startPath B 0 0 ω t = w t := by
  have hρ' := isProbabilityMeasure_comap hsupp
  set z : Icc (0 : ℝ) K := ⟨0, le_rfl, hK.le⟩ with hz
  have hwz : w z = 0 := by rw [hw z]; simpa [hz] using h0
  have h1 := startDens_eq_density (φ := φ) hsupp hw z t 0
  have h2 := startPath_eq_density hw z t 0
  rw [hwz] at h1 h2
  simp only [sub_zero, zero_add] at h1 h2
  refine ⟨?_, h2⟩
  change startDens ρ φ B (z : ℝ) 0 t ω = _
  rw [h1, densAt]
  have hi : ∀ s, IntegrableOn (fun q : Icc (0 : ℝ) K => φ q (w q)) s (rhoT K ρ) := fun s => by
    simpa only [zero_add] using integrable_pot sol 0 w s inferInstance
  have hzt : z ≤ t := t.2.1
  have h3 : ∫ q in Iic t, φ q (w q) ∂rhoT K ρ
      = distFun ρ z * φ z 0 + ∫ q in Ioc z t, φ q (w q) ∂rhoT K ρ := by
    have hd : Disjoint (Iic z) (Ioc z t) := disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1
    rw [← Iic_union_Ioc_eq_Iic hzt, setIntegral_union hd measurableSet_Ioc (hi _) (hi _)]
    congr 1
    have h4 : ∫ q in Iic z, φ q (w q) ∂rhoT K ρ = ∫ _ in Iic z, φ z 0 ∂rhoT K ρ := by
      refine setIntegral_congr_fun measurableSet_Iic fun q hq => ?_
      have h5 : q = z := le_antisymm hq q.2.1
      simp only [h5, hwz]
    rw [h4, setIntegral_const, rhoT_real_Iic hK.le hsupp, smul_eq_mul]
  rw [h3]
  congr 1
  ring

variable (hB : IsBrownianReal B P)
include hB

/-- **`diffE` from `(0, 0)` to the time `t`** is the integral with the density `D_t`. -/
theorem diffE_zero {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) (t : Icc (0 : ℝ) K) {g : ℝ → ℝ}
    (hg : Measurable fun w : PathC K => g (w t)) :
    diffE ρ φ P B 0 0 t g = ∫ w, densAt K ρ φ t w * g (w t) ∂P.map W := by
  have hm : Measurable fun w => densAt K ρ φ t w * g (w t) :=
    (expGrowth_densAt hK hsupp sol t).1.mul hg
  rw [integral_map hWm hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hW, hB.eval_zero_ae_eq_zero] with ω hω h0
  obtain ⟨h1, h2⟩ := startDens_zero hsupp sol hK hω h0 t
  simp only [h1, h2]

/-- The same with the density `D` of the whole path. -/
theorem diffE_zero_tower {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K)
    {g : ℝ → ℝ} (hg : ExpGrowth fun w : PathC K => g (w t)) :
    diffE ρ φ P B 0 0 t g
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * g (w t) ∂P.map W := by
  rw [diffE_zero hsupp sol hK hB hWm hW t hg.1]
  exact (dens_tower hK hsupp sol (pathLaw_map hK.le hB.toIsPreBrownianReal hWm hW) he hg
    fun w => by simp).symm

/-- For a function of one coordinate with exponential growth. -/
theorem diffE_zero_expBound {W : Ω → PathC K} (hWm : AEMeasurable W P)
    (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = B (s : ℝ).toNNReal ω) {t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K)
    {g : ℝ → ℝ} (hgm : Measurable g) (hgb : ExpBound g) :
    diffE ρ φ P B 0 0 t g
      = ∫ w, dens (rhoT K ρ) e (fun s x => φ s x) w * g (w t) ∂P.map W :=
  diffE_zero_tower hsupp sol hK hB hWm hW he (by
    simpa only [zero_add] using (StartAt.zero t).expGrowth_comp hgm hgb t)

end Sol

end Omega

end KacSpinGlass.Limit
