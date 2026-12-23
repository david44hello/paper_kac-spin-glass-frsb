-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.SpinLaw
public import KacSpinGlass.Limit.Tilt

/-!
# Reweighting by one more field

`cavityMeasure G y` is `∏_r cosh(y_r) G / Z`. On a sphere the radial factor of the cavity step is
constant, so the cavity reweighting of `cavityMeasure G (y_1, …, y_m)` with the field `y_0` is
`cavityMeasure G (y_0, …, y_m)` (`tiltMeasure_cavityMeasure`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## The weights -/

section Weight

variable {E : Type} [MeasurableSpace E] {m : ℕ}

omit [MeasurableSpace E] in
theorem sites_one_le_coshWeight (y : Fin m → E → ℝ) (v : E) : 1 ≤ coshWeight y v := by
  calc (1 : ℝ) = ∏ _r : Fin m, (1 : ℝ) := by simp
    _ ≤ coshWeight y v :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => Real.one_le_cosh _

omit [MeasurableSpace E] in
theorem sites_coshWeight_pos (y : Fin m → E → ℝ) (v : E) : 0 < coshWeight y v :=
  one_pos.trans_le (sites_one_le_coshWeight y v)

omit [MeasurableSpace E] in
theorem sites_coshWeight_succ (y : Fin (m + 1) → E → ℝ) (v : E) :
    coshWeight y v = coshWeight (fun r => y r.succ) v * Real.cosh (y 0 v) := by
  unfold coshWeight
  rw [Fin.prod_univ_succ, mul_comm]

omit [MeasurableSpace E] in
theorem sites_coshWeight_zero (y : Fin 0 → E → ℝ) : coshWeight y = fun _ => 1 := by
  funext v
  simp [coshWeight]

theorem sites_measurable_coshWeight {y : Fin m → E → ℝ} (hy : ∀ r, Measurable (y r)) :
    Measurable (coshWeight y) :=
  Finset.measurable_prod _ fun r _ => Real.measurable_cosh.comp (hy r)

theorem sites_integral_coshWeight_pos {G : Measure E} [IsProbabilityMeasure G]
    {y : Fin m → E → ℝ} (hi : Integrable (coshWeight y) G) : 0 < ∫ w, coshWeight y w ∂G := by
  have h := integral_mono (integrable_const (1 : ℝ)) hi fun v => sites_one_le_coshWeight y v
  rw [integral_const, probReal_univ, one_smul] at h
  exact one_pos.trans_le h

/-! ## The reweighted measure -/

theorem cavityMeasure_of_integrable {G : Measure E} {y : Fin m → E → ℝ}
    (hi : Integrable (coshWeight y) G) : cavityMeasure G y =
      G.withDensity fun v => ENNReal.ofReal (coshWeight y v / ∫ w, coshWeight y w ∂G) := by
  unfold cavityMeasure
  exact ite_eq_left hi

theorem sites_cavityMeasure_absolutelyContinuous (G : Measure E) (y : Fin m → E → ℝ) :
    cavityMeasure G y ≪ G := by
  unfold cavityMeasure
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

theorem cavityMeasure_zero (G : Measure E) [IsProbabilityMeasure G] (y : Fin 0 → E → ℝ) :
    cavityMeasure G y = G := by
  have hi : Integrable (coshWeight y) G := by
    rw [sites_coshWeight_zero]
    exact integrable_const _
  rw [cavityMeasure_of_integrable hi, sites_coshWeight_zero]
  simp

variable {G : Measure E} [IsProbabilityMeasure G] {y : Fin m → E → ℝ}

omit [IsProbabilityMeasure G] in
theorem sites_density_measurable (hy : ∀ r, Measurable (y r)) :
    Measurable fun v => ENNReal.ofReal (coshWeight y v / ∫ w, coshWeight y w ∂G) :=
  ((sites_measurable_coshWeight hy).div_const _).ennreal_ofReal

theorem sites_density_toReal (hi : Integrable (coshWeight y) G) (v : E) :
    (ENNReal.ofReal (coshWeight y v / ∫ w, coshWeight y w ∂G)).toReal =
      (∫ w, coshWeight y w ∂G)⁻¹ * coshWeight y v := by
  rw [ENNReal.toReal_ofReal (div_pos (sites_coshWeight_pos y v)
    (sites_integral_coshWeight_pos hi)).le, div_eq_inv_mul]

theorem integrable_cavityMeasure_iff (hy : ∀ r, Measurable (y r))
    (hi : Integrable (coshWeight y) G) (f : E → ℝ) :
    Integrable f (cavityMeasure G y) ↔ Integrable (fun v => coshWeight y v * f v) G := by
  rw [cavityMeasure_of_integrable hi, integrable_withDensity_iff_integrable_smul'
    (sites_density_measurable hy) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [sites_density_toReal hi, smul_eq_mul, mul_assoc]
  exact integrable_const_mul_iff (inv_ne_zero (sites_integral_coshWeight_pos hi).ne').isUnit _

theorem sites_integral_cavityMeasure (hy : ∀ r, Measurable (y r)) (hi : Integrable (coshWeight y) G)
    (f : E → ℝ) : ∫ v, f v ∂cavityMeasure G y =
      (∫ w, coshWeight y w ∂G)⁻¹ * ∫ v, coshWeight y v * f v ∂G := by
  rw [cavityMeasure_of_integrable hi, integral_withDensity_eq_integral_toReal_smul
    (sites_density_measurable hy) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [sites_density_toReal hi, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

end Weight

/-! ## One more field -/

section Succ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {m : ℕ}
  {G : Measure E} [IsProbabilityMeasure G] {β Q : ℝ} {y : Fin (m + 1) → E → ℝ}

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure G] in
/-- On the sphere the radial factor is constant. -/
theorem sites_radial_ae (hsph : ∀ᵐ v ∂G, ‖v‖ ^ 2 = Q) (z : Fin m → E → ℝ) (f : E → ℝ) :
    (fun v => radial β v * f v) =ᵐ[cavityMeasure G z]
      fun v => Real.exp (β ^ 2 * (1 - Q) / 2) * f v := by
  filter_upwards [(sites_cavityMeasure_absolutelyContinuous G z).ae_le hsph] with v hv
  rw [radial, hv]

omit [InnerProductSpace ℝ E] in
/-- Integrability of the weight with one more field, from the one of the cavity step. -/
theorem integrable_coshWeight_succ (hsph : ∀ᵐ v ∂G, ‖v‖ ^ 2 = Q) (hy : ∀ r, Measurable (y r))
    (hi : Integrable (coshWeight fun r => y r.succ) G)
    (h1 : Integrable (fun v => radial β v * Real.cosh (y 0 v))
      (cavityMeasure G fun r => y r.succ)) : Integrable (coshWeight y) G := by
  have h2 := (integrable_congr (sites_radial_ae (β := β) hsph (fun r => y r.succ)
    fun v => Real.cosh (y 0 v))).1 h1
  have h3 := (integrable_const_mul_iff (Real.exp_pos _).ne'.isUnit _).1 h2
  refine ((integrable_cavityMeasure_iff (fun r => hy r.succ) hi _).1 h3).congr ?_
  exact .of_forall fun v => (sites_coshWeight_succ y v).symm

omit [InnerProductSpace ℝ E] in
theorem tiltZ_cavityMeasure (hsph : ∀ᵐ v ∂G, ‖v‖ ^ 2 = Q) (hy : ∀ r, Measurable (y r))
    (hi : Integrable (coshWeight fun r => y r.succ) G) :
    tiltZ (cavityMeasure G fun r => y r.succ) (radial β) (y 0) =
      Real.exp (β ^ 2 * (1 - Q) / 2) *
        ((∫ w, coshWeight (fun r => y r.succ) w ∂G)⁻¹ * ∫ w, coshWeight y w ∂G) := by
  rw [tiltZ, integral_congr_ae (sites_radial_ae hsph _ _), integral_const_mul,
    sites_integral_cavityMeasure (fun r => hy r.succ) hi]
  simp only [sites_coshWeight_succ y]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
/-- The densities multiply. -/
theorem sites_density_mul {ρ W c Z Z' : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W) (hZ : 0 < Z) (hZ' : 0 < Z') :
    ENNReal.ofReal (W / Z) * ENNReal.ofReal (ρ * c / (ρ * (Z⁻¹ * Z'))) =
      ENNReal.ofReal (W * c / Z') := by
  rw [← ENNReal.ofReal_mul (div_nonneg hW hZ.le)]
  congr 1
  field_simp

/-- **The cavity reweighting on a sphere adds one field to `cavityMeasure`.** -/
theorem tiltMeasure_cavityMeasure [BorelSpace E] (hsph : ∀ᵐ v ∂G, ‖v‖ ^ 2 = Q)
    (hy : ∀ r, Measurable (y r)) (hi : Integrable (coshWeight fun r => y r.succ) G)
    (h1 : Integrable (fun v => radial β v * Real.cosh (y 0 v))
      (cavityMeasure G fun r => y r.succ)) :
    tiltMeasure (cavityMeasure G fun r => y r.succ) (radial β) (y 0) = cavityMeasure G y := by
  have h2 := integrable_coshWeight_succ hsph hy hi h1
  have hm (c : ℝ) : Measurable fun v => ENNReal.ofReal (radial β v * Real.cosh (y 0 v) / c) :=
    (((isTiltWeight_radial (E := E) β).meas.mul
      (Real.measurable_cosh.comp (hy 0))).div_const c).ennreal_ofReal
  have h3 : tiltMeasure (cavityMeasure G fun r => y r.succ) (radial β) (y 0) =
      (cavityMeasure G fun r => y r.succ).withDensity fun v => ENNReal.ofReal
        (radial β v * Real.cosh (y 0 v) /
          tiltZ (cavityMeasure G fun r => y r.succ) (radial β) (y 0)) := by
    unfold tiltMeasure
    exact ite_eq_left h1
  rw [h3, tiltZ_cavityMeasure hsph hy hi, cavityMeasure_of_integrable h2,
    cavityMeasure_of_integrable hi,
    ← withDensity_mul G (sites_density_measurable fun r => hy r.succ) (hm _)]
  refine withDensity_congr_ae ?_
  filter_upwards [hsph] with v hv
  rw [Pi.mul_apply, sites_coshWeight_succ y, radial, hv]
  exact sites_density_mul (Real.exp_pos _) (sites_coshWeight_pos _ v).le
    (sites_integral_coshWeight_pos hi) (sites_integral_coshWeight_pos h2)

end Succ

end KacSpinGlass.Limit
