-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.SpinLaw
public import KacSpinGlass.Limit.CavityLimitGauss
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.WithDensity

/-!
# The quenched spin law and the reweighted law as functions of the environment and the fields

* `integral_signProd_quenchedSpinLaw`: the mean of a product of spins under the quenched spin law is
  the mean of the product of the values `tanh y_r` under the reweighted law.
* `ae_integrable_coshWeight`: the weights are integrable for almost every value of the fields.
* `measurable_cavityMeasure`, `measurable_quenchedSpinLaw`: both laws are random laws.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ## Products of spins -/

section Signs

variable {m : ℕ}

/-- The product of the spins at the sites of `B`. -/
def signProd (B : Finset (Fin m)) (e : Fin m → Bool) : ℝ := ∏ r ∈ B, spin (e r)

theorem spinLaw_spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

/-- Products of spins are closed under multiplication. -/
theorem signProd_mul (B B' : Finset (Fin m)) (e : Fin m → Bool) :
    signProd B e * signProd B' e = signProd (symmDiff B B') e := by
  unfold signProd
  rw [← Fintype.prod_ite_mem B, ← Fintype.prod_ite_mem B', ← Fintype.prod_ite_mem (symmDiff B B'),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases h : r ∈ B <;> by_cases h' : r ∈ B' <;>
    simp [h, h', Finset.mem_symmDiff, spinLaw_spin_mul_self]

theorem continuous_signProd (B : Finset (Fin m)) : Continuous (signProd B) :=
  continuous_of_discreteTopology

/-- The sum over the signs of a product of spins against the weights. -/
theorem sum_signProd_mul_signWeight {E : Type} (y : Fin m → E → ℝ) (B : Finset (Fin m)) (v : E) :
    ∑ e, signProd B e * signWeight y e v =
      (∏ r ∈ B, Real.tanh (y r v)) * coshWeight y v := by
  have h := sum_prod_mul_signWeight y (fun r b => if r ∈ B then spin b else 1) v
  simp only [Fintype.prod_ite_mem] at h
  simp only [signProd]
  rw [h, ← Fintype.prod_ite_mem B, coshWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr : r ∈ B
  · simp only [hr, ite_true, spin, Bool.false_eq_true, ite_false]
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne', Real.sinh_eq]
    ring
  · simp only [hr, ite_false]
    rw [Real.cosh_eq]
    ring

end Signs

/-! ## Means under the quenched spin law -/

section Means

variable {E : Type} [MeasurableSpace E] {m : ℕ} {G : Measure E} [IsProbabilityMeasure G]
  {y : Fin m → E → ℝ}

omit [IsProbabilityMeasure G] in
/-- The integral of a function under the quenched spin law. -/
theorem integral_quenchedSpinLaw (hy : ∀ r, AEMeasurable (y r) G)
    (h : Integrable (coshWeight y) G) (f : (Fin m → Bool) → ℝ) :
    ∫ e, f e ∂quenchedSpinLaw G y = ∑ e, quenchedWeight G y e * f e := by
  rw [quenchedSpinLaw, ite_eq_left ⟨hy, h⟩, integral_finsetSum_measure fun e _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (quenchedWeight_nonneg G y e),
    smul_eq_mul]

omit [IsProbabilityMeasure G] in
/-- The integral of a function under the reweighted law. -/
theorem integral_cavityMeasure (h : Integrable (coshWeight y) G) (f : E → ℝ) :
    ∫ v, f v ∂cavityMeasure G y =
      (∫ v, f v * coshWeight y v ∂G) / ∫ v, coshWeight y v ∂G := by
  rw [cavityMeasure, ite_eq_left h, integral_withDensity_eq_integral_toReal_smul₀
    (h.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun v => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h1 : 0 ≤ coshWeight y v / ∫ w, coshWeight y w ∂G :=
    div_nonneg (coshWeight_pos y v).le (integral_nonneg fun w => (coshWeight_pos y w).le)
  simp only [ENNReal.toReal_ofReal h1, smul_eq_mul]
  ring

omit [IsProbabilityMeasure G] in
/-- **The spin moments of the quenched spin law**: given the vector, the spins are independent with
means `tanh y_r`. -/
theorem integral_signProd_quenchedSpinLaw (hy : ∀ r, AEMeasurable (y r) G)
    (h : Integrable (coshWeight y) G) (B : Finset (Fin m)) :
    ∫ e, signProd B e ∂quenchedSpinLaw G y =
      ∫ v, ∏ r ∈ B, Real.tanh (y r v) ∂cavityMeasure G y := by
  rw [integral_quenchedSpinLaw hy h, integral_cavityMeasure h]
  simp only [← sum_signProd_mul_signWeight]
  rw [integral_finsetSum _ fun e _ => (integrable_signWeight hy h e).const_mul _, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, mul_div_assoc, mul_comm]
  rfl

end Means

/-! ## Integrability of the weights -/

section Integrability

variable {Γ E : Type} [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {β : ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ} {m : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_coshWeight_fields (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun p : E × (Fin m → Γ) => coshWeight (fun r v => Y v (p.2 r)) p.1 := by
  unfold coshWeight
  exact Finset.measurable_fun_prod _ fun r _ => Real.measurable_cosh.comp
    (hY.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd)))

/-- The mean of the weight over the fields. -/
theorem integral_coshWeight_fields (hY : IsGaussField β γ Y) (v : E) :
    Integrable (fun g : Fin m → Γ => coshWeight (fun r w => Y w (g r)) v)
        (Measure.pi fun _ => γ) ∧
      ∫ g : Fin m → Γ, coshWeight (fun r w => Y w (g r)) v ∂(Measure.pi fun _ => γ) =
        Real.exp (β ^ 2 * ‖v‖ ^ 2 / 2) ^ m := by
  have := hY.prob
  obtain ⟨h1, h2⟩ := hY.cosh v 1
  simp only [one_mul, one_pow, mul_one] at h1 h2
  constructor
  · exact Integrable.fintype_prod (f := fun (_ : Fin m) g => Real.cosh (Y v g)) fun _ => h1
  · refine (integral_fintype_prod_eq_prod fun (_ : Fin m) g => Real.cosh (Y v g)).trans ?_
    simp [h2]

variable [BorelSpace E]

/-- For almost every value of the fields the weight is integrable. -/
theorem ae_integrable_coshWeight (hY : IsGaussField β γ Y) {G : Measure E}
    [IsProbabilityMeasure G] (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin m => γ), Integrable (coshWeight fun r v => Y v (g r)) G := by
  have := hY.prob
  have h1 : Integrable (fun p : E × (Fin m → Γ) => coshWeight (fun r v => Y v (p.2 r)) p.1)
      (G.prod (Measure.pi fun _ => γ)) := by
    refine (integrable_prod_iff (measurable_coshWeight_fields hY.meas).aestronglyMeasurable).2
      ⟨ae_of_all _ fun v => (integral_coshWeight_fields hY v).1, ?_⟩
    simp only [Real.norm_of_nonneg (coshWeight_pos _ _).le,
      fun v : E => (integral_coshWeight_fields (m := m) hY v).2]
    refine Integrable.of_bound (C := Real.exp (β ^ 2 / 2) ^ m) (by fun_prop) ?_
    filter_upwards [hG] with v hv
    rw [Real.norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) m
    have h2 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
    linarith
  exact h1.prod_left_ae

end Integrability

/-! ## Measurability -/

section Measurability

variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Y : E → Γ → ℝ} {m : ℕ}

/-- The weight as a function of the environment, the fields and the vector. -/
theorem measurable_coshWeight_env (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable (Function.uncurry fun (q : Ω₀ × (Fin m → Γ)) (v : E) =>
      coshWeight (fun r w => Y w (q.2 r)) v) :=
  (measurable_coshWeight_fields hY).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

theorem measurable_signWeight_env (hY : Measurable fun p : E × Γ => Y p.1 p.2)
    (e : Fin m → Bool) : Measurable (Function.uncurry fun (q : Ω₀ × (Fin m → Γ)) (v : E) =>
      signWeight (fun r w => Y w (q.2 r)) e v) := by
  unfold signWeight
  exact Finset.measurable_fun_prod _ fun r _ => (Real.measurable_exp.comp ((hY.comp
    (measurable_snd.prodMk ((measurable_pi_apply r).comp
      (measurable_snd.comp measurable_fst)))).const_mul _)).const_mul _

/-- The integral of a measurable function of the environment, the fields and the vector. -/
theorem measurable_integral_env {f : Ω₀ × (Fin m → Γ) → E → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable fun q => ∫ v, f q v ∂G q.1 :=
  (StronglyMeasurable.integral_kernel_prod_right (κ := G.comap Prod.fst measurable_fst)
    hf.stronglyMeasurable).measurable

theorem measurableSet_integrable_env (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    MeasurableSet {q : Ω₀ × (Fin m → Γ) |
      Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1)} :=
  measurableSet_kernel_integrable (κ := G.comap Prod.fst measurable_fst)
    (measurable_coshWeight_env hY).stronglyMeasurable

/-- The reweighted law is a random law. -/
theorem measurable_cavityMeasure (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun q : Ω₀ × (Fin m → Γ) => cavityMeasure (G q.1) fun r v => Y v (q.2 r) := by
  classical
  let G' : Kernel (Ω₀ × (Fin m → Γ)) E := G.comap Prod.fst measurable_fst
  let D : Ω₀ × (Fin m → Γ) → E → ENNReal := fun q v => ENNReal.ofReal
    (coshWeight (fun r w => Y w (q.2 r)) v / ∫ u, coshWeight (fun r w => Y w (q.2 r)) u ∂G q.1)
  have hf := measurable_coshWeight_env (Ω₀ := Ω₀) (m := m) hY
  have hD : Measurable (Function.uncurry D) :=
    (hf.div ((measurable_integral_env hf).comp measurable_fst)).ennreal_ofReal
  have key : (fun q : Ω₀ × (Fin m → Γ) => cavityMeasure (G q.1) fun r v => Y v (q.2 r)) =
      Kernel.piecewise (measurableSet_integrable_env (G := G) hY) (Kernel.withDensity G' D) G' := by
    funext q
    rw [Kernel.piecewise_apply, Kernel.withDensity_apply _ hD]
    rfl
  rw [key]
  exact Kernel.measurable _

/-- The quenched spin law is a random law. -/
theorem measurable_quenchedSpinLaw (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    Measurable fun q : Ω₀ × (Fin m → Γ) => quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r) := by
  have h1 (q : Ω₀ × (Fin m → Γ)) (r : Fin m) : AEMeasurable (fun v => Y v (q.2 r)) (G q.1) :=
    (hY.comp measurable_prodMk_right).aemeasurable
  have h2 (e : Fin m → Bool) : Measurable fun q : Ω₀ × (Fin m → Γ) =>
      quenchedWeight (G q.1) (fun r v => Y v (q.2 r)) e :=
    (measurable_integral_env (measurable_signWeight_env hY e)).div
      (measurable_integral_env (measurable_coshWeight_env hY))
  unfold quenchedSpinLaw
  refine Measurable.ite ?_ ?_ measurable_const
  · simpa only [h1, implies_true, true_and] using measurableSet_integrable_env hY
  · refine Measure.measurable_of_measurable_coe _ fun B _ => ?_
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun e _ => (h2 e).ennreal_ofReal.mul_const _

end Measurability

end KacSpinGlass.Limit
