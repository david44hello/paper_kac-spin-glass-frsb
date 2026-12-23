-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B2
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Laws on `C([0, K])` are determined by their Laplace transforms

`pathMeasure_ext`: two finite measures on `C([0, K])` agree if `∫ exp (∑ c_i w_{t_i})` agrees for
all finite sets of times and all real coefficients, and is finite for one of them.
`integral_incr_exp`: the Laplace transform of one increment of a Brownian path.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ}

/-- Two random variables with the same finite moment generating function have the same law. -/
theorem map_eq_of_integral_exp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {ν' : Measure Ω'} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {X : Ω → ℝ}
    {Y : Ω' → ℝ} (hX : AEMeasurable X ν) (hY : AEMeasurable Y ν')
    (hi : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) ν)
    (h : ∀ t : ℝ, ∫ ω, Real.exp (t * X ω) ∂ν = ∫ ω, Real.exp (t * Y ω) ∂ν') :
    ν.map X = ν'.map Y := by
  have h1 : mgf X ν = mgf Y ν' := funext h
  have h0 : ν.real univ = ν'.real univ := by simpa using h 0
  have h2 : ν = 0 ↔ ν' = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero (μ := ν'),
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, h0]
  have h3 : integrableExpSet X ν = univ := eq_univ_of_forall hi
  refine Measure.ext_of_complexMGF_eq hX hY (funext fun z => ?_)
  refine eqOn_complexMGF_of_mgf' h1 h2 ?_
  rw [h3, interior_univ]
  exact mem_univ _

/-- A linear combination of values of the path as a sum over a finite set of times. -/
theorem sum_mul_eq_sum_image {ι : Type*} [Fintype ι] (τ : ι → Icc (0 : ℝ) K) (b : ι → ℝ)
    (w : PathC K) : ∑ i, b i * w (τ i)
      = ∑ s ∈ Finset.univ.image τ, (∑ i with τ i = s, b i) * w s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image τ) (g := τ)
    fun i hi => Finset.mem_image_of_mem τ hi]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- **Laplace transforms of the finite-dimensional laws determine a law on `C([0, K])`.** -/
theorem pathMeasure_ext (hK : 0 ≤ K) {ν ν' : Measure (PathC K)} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν']
    (hi : ∀ (I : Finset (Icc (0 : ℝ) K)) (c : Icc (0 : ℝ) K → ℝ),
      Integrable (fun w => Real.exp (∑ i ∈ I, c i * w i)) ν)
    (h : ∀ (I : Finset (Icc (0 : ℝ) K)) (c : Icc (0 : ℝ) K → ℝ),
      ∫ w, Real.exp (∑ i ∈ I, c i * w i) ∂ν = ∫ w, Real.exp (∑ i ∈ I, c i * w i) ∂ν') : ν = ν' := by
  classical
  have : Nonempty (Icc (0 : ℝ) K) := ⟨⟨0, le_rfl, hK⟩⟩
  have he := measurableEmbedding_evalSeq (K := K)
  set d := denseSeq (Icc (0 : ℝ) K)
  set ev : PathC K → ℕ → ℝ := fun w n => w (d n) with hev
  have hevm : Measurable ev := he.measurable
  suffices hmap : ν.map ev = ν'.map ev by
    rw [← he.comap_map ν, ← he.comap_map ν', hmap]
  have hkey : ∀ I : Finset ℕ, (ν'.map ev).map I.restrict = (ν.map ev).map I.restrict := by
    intro I
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    congr 1
    have hL : Measurable fun x : I → ℝ => L x := L.continuous.measurable
    have hr : Measurable (I.restrict : (ℕ → ℝ) → I → ℝ) := Finset.measurable_restrict I
    rw [Measure.map_map hr hevm, Measure.map_map hr hevm, Measure.map_map hL (hr.comp hevm),
      Measure.map_map hL (hr.comp hevm)]
    have hLe : ∀ (t : ℝ) (w : PathC K), t * L (I.restrict (ev w))
        = ∑ s ∈ Finset.univ.image fun i : I => d i,
          (∑ i ∈ Finset.univ.filter fun i : I => d i = s,
            t * L fun j => if i = j then 1 else 0) * w s := by
      intro t w
      rw [← sum_mul_eq_sum_image (fun i : I => d i)
        (fun i => t * L fun j => if i = j then 1 else 0) w]
      have h1 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict (ev w))
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : I.restrict (ev w) i = w (d i) := rfl
      rw [h2]; ring
    refine (map_eq_of_integral_exp (hL.comp (hr.comp hevm)).aemeasurable
      (hL.comp (hr.comp hevm)).aemeasurable (fun t => ?_) fun t => ?_).symm
    · simp only [Function.comp_apply, hLe]
      exact hi _ _
    · simp only [Function.comp_apply, hLe]
      exact h _ _
  exact (IsProjectiveLimit.unique (P := fun I : Finset ℕ => (ν.map ev).map I.restrict)
    (fun _ => rfl) hkey)

/-- `E exp (λ (w_{m'} - w_m)) G = exp (λ² (m' - m) / 2) E G` for `G` a function of the path up to
`m`. -/
theorem integral_incr_exp {μ : Measure (PathC K)} (hμ : PathLaw K μ) {m m' : Icc (0 : ℝ) K}
    (hm : m ≤ m') (d : ℝ) {G : PathC K → ℝ} (hG : Measurable G) (hGm : ∀ w, G (stop m w) = G w)
    (hi : Integrable (fun w => Real.exp (d * (w m' - w m)) * G w) μ) :
    ∫ w, Real.exp (d * (w m' - w m)) * G w ∂μ
      = Real.exp (d ^ 2 * ((m' : ℝ) - m) / 2) * ∫ w, G w ∂μ := by
  have hm' : (0 : ℝ) ≤ m' - m := sub_nonneg.2 hm
  have h1 := (hμ.integral_incr hm (F := fun v δ => Real.exp (d * δ) * G v)
    ((measurable_snd.const_mul d).exp.mul (hG.comp measurable_fst))
    (by simpa only [hGm] using hi)).2
  simp only [hGm] at h1
  have h2 : ∫ g, Real.exp (d * (√((m' : ℝ) - m) * g)) ∂gaussianReal 0 1
      = Real.exp (d ^ 2 * ((m' : ℝ) - m) / 2) := by
    have h3 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (d * √((m' : ℝ) - m))
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, Real.sq_sqrt hm'] at h3
    rw [← h3]
    simp only [mul_assoc]
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [integral_mul_const, h2]

end KacSpinGlass.Limit
