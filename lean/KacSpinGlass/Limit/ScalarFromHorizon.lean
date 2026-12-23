-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.B2

/-!
# The solution of the Parisi equation on a shorter time interval

Let `ρ` be carried by `[0, e]`, `0 < e ≤ K`. On `[e, K]` the coefficient `a(t) = ρ([0,t])` is `1`
and the solution is explicit: `φ(t, x) = log (2 cosh x) + (K - t) / 2`. So `φ - (K - e) / 2` solves
the equation with the end point `e`: this is `horizonSolution`.

The field `one_sub_u_le` asks for the constant `2 exp (4e)`, which is smaller than `2 exp (4K)`.
Its proof is one application of the heat formula: for `y_s = x - ∫_r^s a + √(s - r) g` the function
`1 - u(s, y_s)` has the expected time derivative `a V (1 + u) ≥ 0`. Hence
`1 - u(r, x) ≤ E[1 - tanh y_e] ≤ 2 exp (-2x + 2 ∫_r^e a + 2 (e - r)) ≤ 2 exp (4e - 2x)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ}

/-! ### The explicit solution where `a = 1` -/

theorem integral_two_cosh {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    ∫ g, 2 * Real.cosh (x + √τ * g) ∂gaussianReal 0 1 = 2 * Real.cosh x * Real.exp (τ / 2) := by
  obtain ⟨i1, h1⟩ := gaussian_exp_moment hτ 1 x
  obtain ⟨i2, h2⟩ := gaussian_exp_moment hτ (-1) x
  have h3 : ∀ g, 2 * Real.cosh (x + √τ * g)
      = Real.exp (1 * (x + √τ * g)) + Real.exp (-1 * (x + √τ * g)) := fun g => by
    rw [Real.cosh_eq, one_mul, neg_one_mul]; ring
  simp_rw [h3]
  rw [integral_add i1 i2, h1, h2, Real.cosh_eq, Real.exp_add, Real.exp_add]
  ring_nf

/-- `φ(t, x) = log (2 cosh x) + (K - t) / 2` where `a(t) = a(K) = 1`. -/
theorem phi_flat (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ}
    (ht : t ∈ Icc 0 K) (h1 : distFun ρ t = 1) (h2 : distFun ρ K = 1) (x : ℝ) :
    φ t x = Real.log (2 * Real.cosh x) + (K - t) / 2 := by
  obtain ⟨C, -, hC⟩ := heatStep_one hK sol
  have h := hC t K ht.1 ht.2 le_rfl x
  simp only [h1, h2, sub_self, zero_mul, one_mul, mul_one, sol.terminal] at h
  have h3 : ∀ y, Real.exp (Real.log (2 * Real.cosh y)) = 2 * Real.cosh y := fun y =>
    Real.exp_log (by positivity)
  simp only [h3] at h
  rw [integral_two_cosh (sub_nonneg.2 ht.2)] at h
  have h4 := sub_eq_zero.1 (abs_nonpos_iff.1 h)
  rw [← Real.log_exp (φ t x), ← h4, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

/-! ### The tail of `1 - u` -/

theorem one_sub_tanh_le (y : ℝ) : 1 - Real.tanh y ≤ 2 * Real.exp (-2 * y) := by
  have h1 := Real.cosh_pos y
  have h2 : 1 - Real.tanh y = Real.exp (-y) / Real.cosh y := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.exp_neg, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos y
    field_simp
    ring
  rw [h2, div_le_iff₀ h1, Real.cosh_eq]
  have h3 : Real.exp (-2 * y) * Real.exp y = Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [mul_pos (Real.exp_pos (-2 * y)) (Real.exp_pos (-y))]

/-- `1 - u` is a subsolution for the drift `-a`. -/
theorem one_sub_u_subsolution (hK : 0 < K) [IsProbabilityMeasure ρ]
    (sol : ParisiSolution K ρ φ u V φ₃) {r e : ℝ} (hr : 0 ≤ r) (hre : r ≤ e) (heK : e ≤ K) (x : ℝ) :
    1 - u r x
      ≤ ∫ g, (1 - u e (x + √(e - r) * g - ∫ q in r..e, distFun ρ q)) ∂gaussianReal 0 1 := by
  rcases hre.eq_or_lt with rfl | hlt
  · simp
  set a := distFun ρ with ha
  have ham : Measurable a := distFun_mono.measurable
  set pr : ℝ → ℝ := fun s => projIcc 0 K hK.le s with hpr
  have hprI : ∀ s, pr s ∈ Icc 0 K := fun s => (projIcc 0 K hK.le s).2
  have hclamp : ∀ s ∈ Icc 0 K, pr s = s := fun s hs => by simp only [hpr, projIcc_of_mem hK.le hs]
  have cu : Continuous fun p : ℝ × ℝ => u (pr p.1) p.2 := continuous_clamp hK.le sol.cont_u
  have cV : Continuous fun p : ℝ × ℝ => V (pr p.1) p.2 := continuous_clamp hK.le sol.cont_V
  have cp : Continuous fun p : ℝ × ℝ => φ₃ (pr p.1) p.2 := continuous_clamp hK.le sol.cont_phi₃
  have hub : ∀ v y, |u (pr v) y| ≤ 1 := fun v y => (sol.abs_u_lt _ (hprI v) y).le
  have hVb : ∀ v y, |V (pr v) y| ≤ 1 := fun v y => sol.V_bounds (hprI v) y
  have hpb : ∀ v y, |φ₃ (pr v) y| ≤ 4 := fun v y => sol.abs_phi₃_le _ (hprI v) y
  have hab : ∀ v, |a v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (distFun_nonneg v)]; exact distFun_le_one v
  set A : ℝ → ℝ := fun s => ∫ q in r..s, a q with hA
  have hAc : Continuous A :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_distFun _ _) r
  have hz : Continuous fun p : ℝ × ℝ => (p.1, p.2 - A p.1) := by fun_prop
  have cu' := cu.comp hz
  have cV' := cV.comp hz
  have cp' := cp.comp hz
  simp only [Function.comp_def] at cu' cV' cp'
  have hexp : ∀ {y N : ℝ} (z : ℝ), |y| ≤ N → N ≤ 8 → |y| ≤ 8 * Real.exp |z| := fun z h1 h2 => by
    nlinarith [Real.one_le_exp (abs_nonneg z)]
  have hone : ∀ {p q : ℝ}, |p| ≤ 1 → |q| ≤ 1 → |p * q| ≤ 1 := fun {p q} hp hq => by
    rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have key := heat_formula hlt (H := fun s y => 1 - u (pr s) (y - A s))
    (Hx := fun s y => -V (pr s) (y - A s)) (Hxx := fun s y => -φ₃ (pr s) (y - A s))
    (Ht := fun s y => (φ₃ (pr s) (y - A s)
      + 2 * (a s * (u (pr s) (y - A s) * V (pr s) (y - A s)))) / 2 + a s * V (pr s) (y - A s))
    (S := {s | ¬ContinuousAt (distFun ρ) s} ∪ {s | 0 < ρ {s}}) (M := 8)
    (continuous_const.sub cu') cV'.neg cp'.neg
    ?_ countable_exceptional ?_ ?_ (fun v y => ?_) (fun v y => ?_) (fun v y => ?_)
    (fun v y => ?_) x
  · have h1 := hclamp r ⟨hr, hlt.le.trans heK⟩
    have h2 := hclamp e ⟨hr.trans hre, heK⟩
    have h3 : A r = 0 := intervalIntegral.integral_same
    simp only [h1, h2, h3, sub_zero] at key
    have h4 : 0 ≤ ∫ v in r..e, ∫ g, ((φ₃ (pr v) (x + √(v - r) * g - A v)
        + 2 * (a v * (u (pr v) (x + √(v - r) * g - A v) * V (pr v) (x + √(v - r) * g - A v)))) / 2
        + a v * V (pr v) (x + √(v - r) * g - A v)
        + -φ₃ (pr v) (x + √(v - r) * g - A v) / 2) ∂gaussianReal 0 1 := by
      refine intervalIntegral.integral_nonneg hlt.le fun v _ => integral_nonneg fun g => ?_
      set y := x + √(v - r) * g - A v
      have h5 := sol.V_pos _ (hprI v) y
      have h6 := (abs_lt.1 (sol.abs_u_lt _ (hprI v) y)).1
      have h7 : (φ₃ (pr v) y + 2 * (a v * (u (pr v) y * V (pr v) y))) / 2 + a v * V (pr v) y
          + -φ₃ (pr v) y / 2 = a v * (V (pr v) y * (1 + u (pr v) y)) := by ring
      change 0 ≤ (φ₃ (pr v) y + 2 * (a v * (u (pr v) y * V (pr v) y))) / 2 + a v * V (pr v) y
          + -φ₃ (pr v) y / 2
      rw [h7]
      exact mul_nonneg (distFun_nonneg v) (mul_nonneg h5.le (by linarith))
    rw [← key] at h4
    linarith
  · have h1 : Measurable fun p : ℝ × ℝ => a p.1 := ham.comp measurable_fst
    exact ((cp'.measurable.add ((h1.mul (cu'.measurable.mul cV'.measurable)).const_mul 2)).div_const
      2).add (h1.mul cV'.measurable)
  · intro v hv hvS y y' hy
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt, nonpos_iff_eq_zero] at hvS
    have hv' : v ∈ Ioo 0 K := ⟨hr.trans_lt hv.1, hv.2.trans_le heK⟩
    have h1 : HasDerivAt A (a v) v :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_distFun _ _)
        ham.stronglyMeasurable.stronglyMeasurableAtFilter hvS.1
    have h2 := (sol.hasDerivAt_along hv' hvS.2 (hy.sub h1)).const_sub 1
    have h3 := hclamp v ⟨hv'.1.le, hv'.2.le⟩
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Icc_mem_nhds hv'.1 hv'.2] with s hs
      simp only [hclamp s hs, Pi.sub_apply]
    · simp only [h3, ha, Pi.sub_apply]; ring
  · intro v y
    have h1 : HasDerivAt (fun z : ℝ => z - A v) 1 y := (hasDerivAt_id y).sub_const _
    have h2 := ((sol.deriv_V _ (hprI v) (y - A v)).comp y h1).neg
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  · exact hexp (N := 1) y (by rw [abs_neg]; exact hVb v _) (by norm_num)
  · exact hexp (N := 4) y (by rw [abs_neg]; exact hpb v _) (by norm_num)
  · refine hexp y (N := 4) ?_ (by norm_num)
    have h1 := abs_le.1 (hpb v (y - A v))
    have h2 := abs_le.1 (hone (hab v) (hone (hub v (y - A v)) (hVb v (y - A v))))
    have h3 := abs_le.1 (hone (hab v) (hVb v (y - A v)))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · refine hexp y (N := 2) ?_ (by norm_num)
    have h1 := abs_le.1 (hub v (y - A v))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- The tail bound with the constant of the end point `e`, if `u(e, ·) = tanh`. -/
theorem one_sub_u_le_horizon (hK : 0 < K) [IsProbabilityMeasure ρ]
    (sol : ParisiSolution K ρ φ u V φ₃) {e : ℝ} (heK : e ≤ K) (hu : ∀ x, u e x = Real.tanh x)
    {t : ℝ} (ht : t ∈ Icc 0 e) (x : ℝ) :
    1 - u t x ≤ 2 * Real.exp (4 * e) * Real.exp (-2 * x) := by
  have h1 := one_sub_u_subsolution hK sol ht.1 ht.2 heK x
  set A := ∫ q in t..e, distFun ρ q with hA
  have hA1 : A ≤ e - t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.2
      (intervalIntegrable_distFun (ρ := ρ) t e) (intervalIntegrable_const (c := (1 : ℝ)))
      fun s _ => distFun_le_one s
    simpa using h
  obtain ⟨i2, h2⟩ := gaussian_exp_moment (sub_nonneg.2 ht.2) (-2) (x - A)
  have hr : ∀ g, x + √(e - t) * g - A = x - A + √(e - t) * g := fun g => by ring
  simp only [hr, hu] at h1
  have h3 : ∫ g, (1 - Real.tanh (x - A + √(e - t) * g)) ∂gaussianReal 0 1
      ≤ ∫ g, 2 * Real.exp (-2 * (x - A + √(e - t) * g)) ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun g => sub_nonneg.2 (Real.tanh_lt_one _).le) (i2.const_mul 2)
      (Eventually.of_forall fun g => one_sub_tanh_le _)
  rw [integral_const_mul, h2] at h3
  refine (h1.trans h3).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  linarith [ht.1]

/-! ### The solution with the end point `e` -/

/-- **The change of the end point.** If `ρ` is carried by `[0, e]`, `0 < e ≤ K`, the solution with
the end point `K`, minus the constant `(K - e) / 2`, is the solution with the end point `e`. -/
theorem horizonSolution (hK : 0 < K) [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
    {e : ℝ} (he : e ∈ Ioc 0 K) (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 e) :
    ParisiSolution e ρ (fun t x => φ t x - (K - e) / 2) u V φ₃ := by
  have hsub : Icc 0 e ⊆ Icc 0 K := Icc_subset_Icc_right he.2
  have hsub' : Ioo 0 e ⊆ Ioo 0 K := Ioo_subset_Ioo_right he.2
  have heI : e ∈ Icc 0 K := ⟨he.1.le, he.2⟩
  have h1 : distFun ρ e = 1 := distFun_top hsupp
  have h2 : distFun ρ K = 1 := distFun_top (hsupp.mono fun t ht => hsub ht)
  have hφe : ∀ x, φ e x = Real.log (2 * Real.cosh x) + (K - e) / 2 := phi_flat hK sol heI h1 h2
  have hue : ∀ x, u e x = Real.tanh x := by
    intro x
    have h3 : HasDerivAt (fun y => Real.log (2 * Real.cosh y) + (K - e) / 2)
        (2 * Real.sinh x / (2 * Real.cosh x)) x :=
      (((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)).add_const _
    have h4 := sol.deriv_phi e heI x
    have h5 : φ e = fun y => Real.log (2 * Real.cosh y) + (K - e) / 2 := funext hφe
    rw [h5] at h4
    rw [h4.unique h3, Real.tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ two_ne_zero]
  have hpr : Icc 0 e ×ˢ (univ : Set ℝ) ⊆ Icc 0 K ×ˢ univ := prod_mono hsub Subset.rfl
  exact
    { terminal := fun x => by rw [hφe]; ring
      deriv_phi := fun t ht x => (sol.deriv_phi t (hsub ht) x).sub_const _
      deriv_u := fun t ht x => sol.deriv_u t (hsub ht) x
      deriv_V := fun t ht x => sol.deriv_V t (hsub ht) x
      cont_phi := (sol.cont_phi.mono hpr).sub continuousOn_const
      cont_u := sol.cont_u.mono hpr
      cont_V := sol.cont_V.mono hpr
      cont_phi₃ := sol.cont_phi₃.mono hpr
      pde_phi := fun t ht hat x => (sol.pde_phi t (hsub' ht) hat x).sub_const _
      pde_u := fun t ht hat x => sol.pde_u t (hsub' ht) hat x
      even_phi := fun t ht x => by rw [sol.even_phi t (hsub ht) x]
      abs_u_lt := fun t ht x => sol.abs_u_lt t (hsub ht) x
      V_pos := fun t ht x => sol.V_pos t (hsub ht) x
      V_le := fun t ht x => sol.V_le t (hsub ht) x
      abs_phi₃_le := fun t ht x => sol.abs_phi₃_le t (hsub ht) x
      one_sub_u_le := fun t ht x => one_sub_u_le_horizon hK sol he.2 hue ht x }

end KacSpinGlass.Limit
