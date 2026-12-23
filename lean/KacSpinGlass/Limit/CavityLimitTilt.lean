-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitGauss
public import KacSpinGlass.Limit.CavityLimitSample
public import KacSpinGlass.Limit.TiltDefs
public import Mathlib.Probability.StrongLaw

/-!
# Many auxiliary replicas: the limit for one environment

For a law `G` on the unit ball and a function `y` with `Z = ∫ a(v) cosh(y(v)) G(dv) < ∞`,
`a = radial β`, draw `n + m` independent pairs of a vector `v ~ G` and a noise. The mean of
`T(v) · cavFun n m A` of the noisy values is at most `sup|T| Z^n` (`auxMean_abs_le`), and for
`m → ∞` it converges to the mean of `T(v) ∏_{a ∈ A} tanh (y (v_a))` for vectors from the reweighted
law `a(v) cosh(y(v)) G(dv) / Z` (`auxMean_tendsto`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## The law of large numbers for the normalization -/

section LLN

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ}

theorem cosh_mean_tendsto (hm : Measurable h) (hi : Integrable (fun x => Real.cosh (h x)) μ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun m : ℕ => cavDen m fun j : Fin m => h (v j)) atTop
        (𝓝 (∫ x, Real.cosh (h x) ∂μ)) := by
  have hc : Measurable fun x => Real.cosh (h x) := Real.measurable_cosh.comp hm
  have he (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have h0 : Integrable (fun v : ℕ → X => Real.cosh (h (v 0))) (Measure.infinitePi fun _ => μ) :=
    (he 0).integrable_comp_of_integrable hi
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => Real.cosh (h x))
    fun _ => hc
  have hid (i : ℕ) : IdentDistrib (fun v : ℕ → X => Real.cosh (h (v i)))
      (fun v => Real.cosh (h (v 0))) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ) := by
    refine ⟨(hc.comp (measurable_pi_apply i)).aemeasurable,
      (hc.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 (l : ℕ) : (Measure.infinitePi fun _ : ℕ => μ).map (fun v => Real.cosh (h (v l))) =
        μ.map fun x => Real.cosh (h x) := by
      have h2 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hc
        (measurable_pi_apply l)
      rw [show (Measure.infinitePi fun _ : ℕ => μ).map (fun v => v l) = μ from (he l).map_eq] at h2
      exact h2.symm
    rw [h1, h1]
  have hs := strong_law_ae_real (fun i (v : ℕ → X) => Real.cosh (h (v i))) h0
    (fun i j hij => hind.indepFun hij) hid
  have hv : ∫ v, Real.cosh (h (v 0)) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫ x, Real.cosh (h x) ∂μ := by
    rw [← integral_map (φ := fun v : ℕ → X => v 0) (measurable_pi_apply 0).aemeasurable
      hc.aestronglyMeasurable]
    exact congrArg (fun ν => ∫ x, Real.cosh (h x) ∂ν) (he 0).map_eq
  filter_upwards [hs] with v hv'
  rw [hv] at hv'
  refine hv'.congr fun m => ?_
  rw [cavDen, ← Fin.sum_univ_eq_sum_range (fun i => Real.cosh (h (v i))) m, one_div,
    div_eq_inv_mul]

theorem inv_cavDen_pow_le (n m : ℕ) (x : Fin m → ℝ) : ‖(cavDen m x ^ n)⁻¹‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [cavDen, hn.ne']
  · have h1 : 1 ≤ cavDen m x ^ n := one_le_pow₀ (cavDen_ge hm x)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
    exact inv_le_one_of_one_le₀ h1

theorem measurable_cavDen (m : ℕ) : Measurable (cavDen m) := by
  unfold cavDen
  fun_prop

/-- The mean of the inverse power of the empirical normalization converges. -/
theorem inv_cavDen_tendsto (hm : Measurable h) (hi : Integrable (fun x => Real.cosh (h x)) μ)
    (n : ℕ) :
    Tendsto (fun m : ℕ => ∫ q : Fin m → X, (cavDen m (fun j => h (q j)) ^ n)⁻¹
        ∂(Measure.pi fun _ : Fin m => μ)) atTop
      (𝓝 (((∫ x, Real.cosh (h x) ∂μ) ^ n)⁻¹)) := by
  have hZ : 1 ≤ ∫ x, Real.cosh (h x) ∂μ := by
    have := integral_mono (integrable_const (1 : ℝ)) hi fun x => Real.one_le_cosh (h x)
    simpa using this
  have hf (m : ℕ) : Measurable fun q : Fin m → X => (cavDen m (fun j => h (q j)) ^ n)⁻¹ :=
    (((measurable_cavDen m).comp (Measurable.of_eval fun j =>
      hm.comp (measurable_pi_apply j))).pow_const n).inv
  have h1 (m : ℕ) := iid_integral_inj μ (e := fun j : Fin m => (j : ℕ)) Fin.val_injective
    (hf m).aestronglyMeasurable
  simp_rw [← h1]
  have h2 : ((∫ x, Real.cosh (h x) ∂μ) ^ n)⁻¹ =
      ∫ _v : ℕ → X, ((∫ x, Real.cosh (h x) ∂μ) ^ n)⁻¹ ∂(Measure.infinitePi fun _ : ℕ => μ) := by
    simp
  rw [h2]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_)
    (integrable_const _) (fun m => ae_of_all _ fun v => inv_cavDen_pow_le n m _) ?_
  · exact ((hf m).comp (measurable_reindex _)).aestronglyMeasurable
  · filter_upwards [cosh_mean_tendsto hm hi] with v hv
    exact (hv.pow n).inv₀ (pow_pos (zero_lt_one.trans_le hZ) n).ne'

end LLN

/-! ## Products of reweighted laws -/

section Density

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι] {φ : X → ℝ} (h0 : ∀ x, 0 ≤ φ x)
    (hi : Integrable φ μ) [IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (φ x))] :
    (Measure.pi fun _ : ι => μ.withDensity fun x => ENNReal.ofReal (φ x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun v => ENNReal.ofReal (∏ i, φ (v i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hP : Integrable (fun v : ι → X => ∏ i, φ (v i)) (Measure.pi fun _ : ι => μ) :=
    Integrable.fintype_prod (f := fun _ => φ) fun _ => hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal
    hP.integrableOn (ae_of_all _ fun v => Finset.prod_nonneg fun i _ => h0 _),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (f := fun _ => φ),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg h0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ h0)]

end Density

/-! ## One noise -/

section Noise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : ℝ} {y : E → ℝ}

omit [InnerProductSpace ℝ E] in
theorem radial_eq_noise {v : E} (hv : ‖v‖ ≤ 1) :
    radial β v = Real.exp (noiseSd β v ^ 2 / 2) := by
  rw [noiseSd_sq hv, radial]

omit [InnerProductSpace ℝ E] in
/-- Averaging the noise: `E cosh (y + s η) = e^{s²/2} cosh y`, and the same for `sinh`. -/
theorem noisy_mean {v : E} (hv : ‖v‖ ≤ 1) :
    (Integrable (fun x : ℝ => Real.cosh (noisy β y (v, x))) (gaussianReal 0 1) ∧
        ∫ x, Real.cosh (noisy β y (v, x)) ∂gaussianReal 0 1 = radial β v * Real.cosh (y v)) ∧
      Integrable (fun x : ℝ => Real.sinh (noisy β y (v, x))) (gaussianReal 0 1) ∧
        ∫ x, Real.sinh (noisy β y (v, x)) ∂gaussianReal 0 1 = radial β v * Real.sinh (y v) := by
  have hl : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  obtain ⟨c1, c2⟩ := hasLaw_cosh hl (noiseSd β v)
  obtain ⟨s1, s2⟩ := hasLaw_sinh hl (noiseSd β v)
  simp only [id, NNReal.coe_one, one_mul] at c1 c2 s1 s2
  unfold noisy
  simp_rw [Real.cosh_add, Real.sinh_add]
  refine ⟨⟨(c1.const_mul _).add (s1.const_mul _), ?_⟩, (c1.const_mul _).add (s1.const_mul _), ?_⟩
  · rw [integral_add (c1.const_mul _) (s1.const_mul _), integral_const_mul, integral_const_mul,
      c2, s2, radial_eq_noise hv]
    ring
  · rw [integral_add (c1.const_mul _) (s1.const_mul _), integral_const_mul, integral_const_mul,
      c2, s2, radial_eq_noise hv]
    ring

end Noise

/-! ## One environment -/

section Env

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {β : ℝ} {G : Measure E} [IsProbabilityMeasure G] {y : E → ℝ}

/-- The law of a vector from `G` and an independent standard Gaussian noise. -/
noncomputable def noiseLaw (G : Measure E) : Measure (E × ℝ) := G.prod (gaussianReal 0 1)

instance : IsProbabilityMeasure (noiseLaw G) :=
  inferInstanceAs (IsProbabilityMeasure (G.prod (gaussianReal 0 1)))

omit [InnerProductSpace ℝ E] in
theorem measurable_noisy_fix (hy : Measurable y) : Measurable (noisy β y) := by
  unfold noisy noiseSd
  fun_prop

omit [InnerProductSpace ℝ E] in
/-- The normalization as a mean over a vector and a noise. -/
theorem noiseLaw_cosh (hy : Measurable y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) :
    Integrable (fun p => Real.cosh (noisy β y p)) (noiseLaw G) ∧
      ∫ p, Real.cosh (noisy β y p) ∂noiseLaw G = tiltZ G (radial β) y := by
  have hm : Measurable fun p => Real.cosh (noisy β y p) :=
    Real.measurable_cosh.comp (measurable_noisy_fix hy)
  have h1 : Integrable (fun p => Real.cosh (noisy β y p)) (noiseLaw G) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, hi.congr ?_⟩
    · filter_upwards [hG] with v hv using (noisy_mean hv).1.1
    · filter_upwards [hG] with v hv
      simp_rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact (noisy_mean hv).1.2.symm
  refine ⟨h1, ?_⟩
  unfold noiseLaw at h1 ⊢
  rw [integral_prod _ h1, tiltZ]
  refine integral_congr_ae ?_
  filter_upwards [hG] with v hv using (noisy_mean hv).1.2

variable {n : ℕ} (A : Finset (Fin n)) {T : (Fin n → E) → ℝ} {B : ℝ}

/-- The displayed factor after averaging the noise. -/
noncomputable def tiltFac (β : ℝ) (y : E → ℝ) (A : Finset (Fin n)) (a : Fin n) (v : E) : ℝ :=
  radial β v * if a ∈ A then Real.sinh (y v) else Real.cosh (y v)

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem ae_pi_ball {ι : Type*} [Fintype ι] (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => G), ∀ i, ‖v i‖ ≤ 1 :=
  ae_all_iff.mpr fun _ => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => G)).eventually hG

omit [InnerProductSpace ℝ E] in
theorem num_integrable (hy : Measurable y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) (hT : Measurable T)
    (hB : ∀ v, |T v| ≤ B) :
    Integrable (fun p : Fin n → E × ℝ => T (fun a => (p a).1) *
      cavNum A fun a => noisy β y (p a)) (Measure.pi fun _ => noiseLaw G) := by
  have hc := (noiseLaw_cosh hy hG hi).1
  have hn := measurable_noisy_fix (β := β) hy
  refine Integrable.bdd_mul (c := B) ?_ (hT.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => hB _)
  refine Integrable.fintype_prod (f := fun a p => if a ∈ A then Real.sinh (noisy β y p) else
    Real.cosh (noisy β y p)) fun a => ?_
  split_ifs
  · refine hc.mono' (Real.measurable_sinh.comp hn).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact abs_sinh_le _
  · exact hc

omit [InnerProductSpace ℝ E] in
/-- Averaging the noises of the displayed replicas. -/
theorem num_mean (hy : Measurable y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) (hT : Measurable T)
    (hB : ∀ v, |T v| ≤ B) :
    ∫ p : Fin n → E × ℝ, T (fun a => (p a).1) * cavNum A (fun a => noisy β y (p a))
        ∂(Measure.pi fun _ => noiseLaw G) =
      ∫ v, T v * ∏ a, tiltFac β y A a (v a) ∂(Measure.pi fun _ => G) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow E ℝ (Fin n) (fun _ => G)
    fun _ => gaussianReal 0 1
  let g : (Fin n → E) × (Fin n → ℝ) → ℝ := fun q =>
    T q.1 * cavNum A fun a => noisy β y (q.1 a, q.2 a)
  have hg : Integrable g ((Measure.pi fun _ => G).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
      (num_integrable A hy hG hi hT hB)
  refine (hmp.integral_comp' g).trans ?_
  rw [integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_ball hG] with v hv
  change ∫ x : Fin n → ℝ, T v * cavNum A (fun a => noisy β y (v a, x a)) ∂_ = _
  rw [integral_const_mul]
  congr 1
  unfold cavNum
  rw [integral_fintype_prod_eq_prod (f := fun a x => if a ∈ A then
    Real.sinh (noisy β y (v a, x)) else Real.cosh (noisy β y (v a, x)))]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold tiltFac
  split_ifs
  · exact (noisy_mean (hv a)).2.2
  · exact (noisy_mean (hv a)).1.2

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure G] in
theorem climit_tiltMeasure_eq (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) :
    tiltMeasure G (radial β) y = G.withDensity fun v =>
      ENNReal.ofReal (radial β v * Real.cosh (y v) / tiltZ G (radial β) y) := by
  unfold tiltMeasure
  exact ite_eq_left hi

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_mul_tanh (Z : ℝ) (v : Fin n → E) :
    (∏ a, radial β (v a) * Real.cosh (y (v a)) / Z) * ∏ a ∈ A, Real.tanh (y (v a)) =
      (Z ^ n)⁻¹ * ∏ a, tiltFac β y A a (v a) := by
  have h1 : ∏ a ∈ A, Real.tanh (y (v a)) =
      ∏ a, if a ∈ A then Real.tanh (y (v a)) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : (Z ^ n)⁻¹ = ∏ _a : Fin n, Z⁻¹ := by simp
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold tiltFac
  split_ifs
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (y (v a))).ne']
  · ring

/-- The mean of a product of hyperbolic tangents under the reweighted law. -/
theorem tilt_mean (hy : Measurable y) (hZ : 0 < tiltZ G (radial β) y)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) (T : (Fin n → E) → ℝ) :
    ∫ v, T v * ∏ a ∈ A, Real.tanh (y (v a))
        ∂(Measure.pi fun _ => tiltMeasure G (radial β) y) =
      (tiltZ G (radial β) y ^ n)⁻¹ *
        ∫ v, T v * ∏ a, tiltFac β y A a (v a) ∂(Measure.pi fun _ => G) := by
  have ha := (isTiltWeight_radial (E := E) β)
  have hp := isProbabilityMeasure_tiltMeasure G (y := y) ha.pos
  rw [climit_tiltMeasure_eq hi] at hp ⊢
  have h0 (v : E) : 0 ≤ radial β v * Real.cosh (y v) / tiltZ G (radial β) y :=
    div_nonneg (mul_nonneg (ha.pos v).le (Real.cosh_pos _).le) hZ.le
  have hr := ha.meas
  have hm : Measurable fun w : Fin n → E =>
      ENNReal.ofReal (∏ a, radial β (w a) * Real.cosh (y (w a)) / tiltZ G (radial β) y) :=
    (Finset.measurable_fun_prod _ fun a _ => ((hr.comp (measurable_pi_apply a)).mul
      (Real.measurable_cosh.comp (hy.comp (measurable_pi_apply a)))).div_const _).ennreal_ofReal
  rw [pi_withDensity_ofReal h0 (hi.div_const _), integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun a _ => h0 _), mul_left_comm,
    density_mul_tanh A, mul_left_comm]

/-- The mean over `n + m` vectors with noises. -/
noncomputable def auxMean (n m : ℕ) (A : Finset (Fin n)) (T : (Fin n → E) → ℝ) (β : ℝ)
    (G : Measure E) (y : E → ℝ) : ℝ :=
  ∫ p : Fin n ⊕ Fin m → E × ℝ, T (fun a => (p (.inl a)).1) *
    cavFun n m A (fun i => noisy β y (p i)) ∂(Measure.pi fun _ => noiseLaw G)

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem auxMean_split (m : ℕ) (T : (Fin n → E) → ℝ) :
    auxMean n m A T β G y =
      (∫ p : Fin n → E × ℝ, T (fun a => (p a).1) * cavNum A (fun a => noisy β y (p a))
        ∂(Measure.pi fun _ => noiseLaw G)) *
      ∫ q : Fin m → E × ℝ, (cavDen m (fun j => noisy β y (q j)) ^ n)⁻¹
        ∂(Measure.pi fun _ => noiseLaw G) := by
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin m => E × ℝ)
    fun _ => noiseLaw G
  rw [← integral_prod_mul, ← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [cavFun_eq, div_eq_mul_inv, ← mul_assoc]
  rfl

theorem tiltZ_ge_one (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) : 1 ≤ tiltZ G (radial β) y := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) hi (by
    filter_upwards [hG] with v hv
    exact one_le_mul_of_one_le_of_one_le ((isTiltWeight_radial (E := E) β).one_le v hv)
      (Real.one_le_cosh _))
  rwa [integral_const, probReal_univ, one_smul] at h

omit [InnerProductSpace ℝ E] in
/-- A bound that does not depend on the number of auxiliary replicas. -/
theorem auxMean_abs_le (hy : Measurable y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    |auxMean n m A T β G y| ≤ B * tiltZ G (radial β) y ^ n := by
  obtain ⟨hc, hZ⟩ := noiseLaw_cosh hy hG hi
  have h1 : |∫ q : Fin m → E × ℝ, (cavDen m (fun j => noisy β y (q j)) ^ n)⁻¹
      ∂(Measure.pi fun _ => noiseLaw G)| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin m => noiseLaw G)
      (ae_of_all _ fun q : Fin m → E × ℝ => inv_cavDen_pow_le n m fun j => noisy β y (q j))
    simpa using this
  have h2 : |∫ p : Fin n → E × ℝ, T (fun a => (p a).1) * cavNum A (fun a => noisy β y (p a))
      ∂(Measure.pi fun _ => noiseLaw G)| ≤ B * tiltZ G (radial β) y ^ n := by
    have hP : Integrable (fun p : Fin n → E × ℝ => ∏ a, Real.cosh (noisy β y (p a)))
        (Measure.pi fun _ => noiseLaw G) :=
      Integrable.fintype_prod (f := fun _ p => Real.cosh (noisy β y p)) fun _ => hc
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hP.const_mul B) (ae_of_all _ fun p => ?_)).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (hB _) (cavNum_abs_le A _) (norm_nonneg _) hB0
    · rw [integral_const_mul, integral_fintype_prod_eq_pow (fun p => Real.cosh (noisy β y p)), hZ,
        Fintype.card_fin]
  rw [auxMean_split, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans h2

/-- **Many auxiliary replicas** give the reweighted law. -/
theorem auxMean_tendsto (hy : Measurable y) (hG : ∀ᵐ v ∂G, ‖v‖ ≤ 1)
    (hi : Integrable (fun v => radial β v * Real.cosh (y v)) G) (hT : Measurable T)
    (hB : ∀ v, |T v| ≤ B) :
    Tendsto (fun m => auxMean n m A T β G y) atTop
      (𝓝 (∫ v, T v * ∏ a ∈ A, Real.tanh (y (v a))
        ∂(Measure.pi fun _ => tiltMeasure G (radial β) y))) := by
  obtain ⟨hc, hZ⟩ := noiseLaw_cosh hy hG hi
  have h1 := inv_cavDen_tendsto (measurable_noisy_fix (β := β) hy) hc n
  rw [hZ] at h1
  simp_rw [auxMean_split]
  rw [tilt_mean A hy (zero_lt_one.trans_le (tiltZ_ge_one hG hi)) hi T,
    num_mean A hy hG hi hT hB, mul_comm]
  exact h1.const_mul _

end Env

end KacSpinGlass.Limit
