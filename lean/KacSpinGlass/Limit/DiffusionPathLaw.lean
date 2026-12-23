-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.DiffusionMartingale
public import KacSpinGlass.Limit.DiffusionLaplace

/-!
# The Parisi diffusion: the change of measure on the path space

`startC r x w` is the path `x + (w_q - w_r)`, constant before the time `r`, and
`solR r x y = y - x - ∫_r^· a(p) u(p, y_p) dp` recovers from a solution of the diffusion equation
the path that drives it. `pDens ρ φ r x t` is the density of the diffusion up to the time `t`.

The main theorem `map_solR_startC` says: under the density `pDens ρ φ r x K` the path
`solR r x (startC r x w)` has the law of the increments `w - stop r w` of the Brownian path after
the time `r`. The proof compares the Laplace transforms of all finite sets of times, one increment
after the other, with `integral_exp_tiltE`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {K : ℝ} {ρ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} {μ : Measure (PathC K)}

/-! ### The paths -/

/-- The increments of the path after the time `r`. -/
def incP (r : Icc (0 : ℝ) K) (w : PathC K) : PathC K := w - stop r w

/-- The path `x + (w_q - w_r)` for `q ≥ r`, equal to `x` before the time `r`. -/
def startC (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) : PathC K :=
  ContinuousMap.const _ x + incP r w

theorem incP_of_ge {r q : Icc (0 : ℝ) K} (h : r ≤ q) (w : PathC K) : incP r w q = w q - w r := by
  simp [incP, min_eq_right h]

theorem incP_of_le {r q : Icc (0 : ℝ) K} (h : q ≤ r) (w : PathC K) : incP r w q = 0 := by
  simp [incP, min_eq_left h]

theorem startC_apply (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) (q : Icc (0 : ℝ) K) :
    startC r x w q = x + incP r w q := rfl

theorem startC_eq_yOf {r q : Icc (0 : ℝ) K} (h : r ≤ q) (x : ℝ) (w : PathC K) :
    startC r x w q = yOf (fun w => x - w r) w q := by
  rw [startC_apply, incP_of_ge h, yOf_apply]; ring

@[fun_prop] theorem continuous_incP (r : Icc (0 : ℝ) K) : Continuous (incP r) := by
  unfold incP; fun_prop

theorem continuous_startC (r : Icc (0 : ℝ) K) :
    Continuous fun p : ℝ × PathC K => startC r p.1 p.2 := by
  have h : Continuous fun a : ℝ => (ContinuousMap.const (Icc (0 : ℝ) K) a : PathC K) :=
    ContinuousMap.continuous_const'
  exact (h.comp continuous_fst).add ((continuous_incP r).comp continuous_snd)

theorem startC_stop (r m : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) :
    startC r x (stop m w) = stop m (startC r x w) := by
  ext q
  simp only [startC_apply, incP, ContinuousMap.sub_apply, stop_apply, min_right_comm q r m]

theorem abs_incP_le (r q : Icc (0 : ℝ) K) (w : PathC K) : |incP r w q| ≤ 2 * ‖w‖ :=
  abs_sub_le_norm w q (min q r)

/-! ### The drift as a path -/

/-- The path `s ↦ ∫_r^s a(p) f(p) dp` for `s ≥ r`, and `0` before `r`. -/
noncomputable def aPath (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (r : Icc (0 : ℝ) K)
    (f : PathC K) : PathC K :=
  ⟨fun s => aInt ρ r f (max r s : Icc (0 : ℝ) K),
    (intervalIntegral.continuous_primitive
      (fun a b => intervalIntegrable_aInt (ρ := ρ) (r.2.1.trans r.2.2) f a b) r).comp
      (continuous_subtype_val.comp (continuous_const.max continuous_id))⟩

theorem continuous_aPath [IsProbabilityMeasure ρ] (r : Icc (0 : ℝ) K) :
    Continuous (aPath ρ r) := by
  have hK : 0 ≤ K := r.2.1.trans r.2.2
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun f f' => ?_).continuous
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm, mul_comm]
  exact (ContinuousMap.norm_le _ (by positivity)).2 fun s => abs_aInt_sub_path_le r f f' (max r s)

theorem driftI_congr {s q : Icc (0 : ℝ) K} (hsq : s ≤ q) {y y' : PathC K}
    (h : ∀ p, s ≤ p → p ≤ q → y p = y' p) : driftI ρ u s y q = driftI ρ u s y' q := by
  have hsq' : (s : ℝ) ≤ q := hsq
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [uIcc_of_le hsq'] at hp
  have hp' : p ∈ Icc 0 K := ⟨s.2.1.trans hp.1, hp.2.trans q.2.2⟩
  simp only [projIcc_of_mem _ hp', h ⟨p, hp'⟩ hp.1 hp.2]

/-- The path that drives the solution `y` started at `(r, x)`:
`y_s - x - ∫_r^s a(p) u(p, y_p) dp`, and `y_s - x` before the time `r`. -/
noncomputable def solR (sol : ParisiSolution K ρ φ u V φ₃) [IsProbabilityMeasure ρ]
    (r : Icc (0 : ℝ) K) (x : ℝ) (y : PathC K) : PathC K :=
  y - ContinuousMap.const _ x - aPath ρ r (uPath sol y)

section Paths

variable [IsProbabilityMeasure ρ] (sol : ParisiSolution K ρ φ u V φ₃)
include sol

theorem solR_apply (r : Icc (0 : ℝ) K) (x : ℝ) (y : PathC K) (s : Icc (0 : ℝ) K) :
    solR sol r x y s = y s - x - driftI ρ u r y (max r s : Icc (0 : ℝ) K) := rfl

theorem continuous_solR (r : Icc (0 : ℝ) K) (x : ℝ) : Continuous (solR sol r x) :=
  (continuous_id.sub continuous_const).sub ((continuous_aPath r).comp (continuous_uPath sol))

/-- The path `solR r x (startC r x w)`: the driving path if `startC r x w` is a solution. -/
noncomputable def drv (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) : PathC K :=
  solR sol r x (startC r x w)

theorem continuous_drv (r : Icc (0 : ℝ) K) (x : ℝ) : Continuous (drv sol r x) :=
  (continuous_solR sol r x).comp
    ((continuous_startC r).comp (continuous_const.prodMk continuous_id))

theorem drv_apply (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) (s : Icc (0 : ℝ) K) :
    drv sol r x w s = incP r w s - driftI ρ u r (startC r x w) (max r s : Icc (0 : ℝ) K) := by
  rw [drv, solR_apply, startC_apply]; ring

theorem drv_max (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) (s : Icc (0 : ℝ) K) :
    drv sol r x w (max r s) = drv sol r x w s := by
  rw [drv_apply, drv_apply, ← max_assoc, max_self]
  rcases le_total r s with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, incP_of_le le_rfl, incP_of_le h]

omit [IsProbabilityMeasure ρ] sol in
theorem incP_max (r : Icc (0 : ℝ) K) (w : PathC K) (s : Icc (0 : ℝ) K) :
    incP r w (max r s) = incP r w s := by
  rcases le_total r s with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, incP_of_le le_rfl, incP_of_le h]

theorem drv_start (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) : drv sol r x w r = 0 := by
  rw [drv_apply, incP_of_le le_rfl, max_self]
  simp [driftI]

/-- An increment of the driving path. -/
theorem drv_sub {r m m' : Icc (0 : ℝ) K} (hr : r ≤ m) (hm : m ≤ m') (x : ℝ) (w : PathC K) :
    drv sol r x w m' - drv sol r x w m = yOf (fun w => x - w r) w m' - yOf (fun w => x - w r) w m
      - driftI ρ u m (yOf (fun w => x - w r) w) m' := by
  have h1 : driftI ρ u r (startC r x w) m' - driftI ρ u r (startC r x w) m
      = driftI ρ u m (startC r x w) m' := by
    have h := aInt_sub (ρ := ρ) r (uPath sol (startC r x w)) m m'
    exact h
  have h2 : driftI ρ u m (startC r x w) m' = driftI ρ u m (yOf (fun w => x - w r) w) m' :=
    driftI_congr hm fun p hp _ => startC_eq_yOf (hr.trans hp) x w
  rw [drv_apply, drv_apply, max_eq_right hr, max_eq_right (hr.trans hm), ← h2, ← h1,
    incP_of_ge hr, incP_of_ge (hr.trans hm)]
  simp only [yOf_apply]
  ring

theorem drv_stop {r m q : Icc (0 : ℝ) K} (hr : r ≤ m) (hq : q ≤ m) (x : ℝ) (w : PathC K) :
    drv sol r x (stop m w) q = drv sol r x w q := by
  have h1 : incP r (stop m w) q = incP r w q := by
    simp only [incP, ContinuousMap.sub_apply, stop_apply, min_eq_left hq,
      min_eq_left ((min_le_right q r).trans hr)]
  rw [drv_apply, drv_apply, h1, startC_stop]
  congr 1
  refine driftI_congr (le_max_left r q) fun p _ hp => ?_
  rw [stop_apply, min_eq_left (hp.trans (max_le hr hq))]

theorem abs_drv_le (r : Icc (0 : ℝ) K) (x : ℝ) (w : PathC K) (s : Icc (0 : ℝ) K) :
    |drv sol r x w s| ≤ K + 2 * ‖w‖ := by
  have h1 := abs_aInt_le (ρ := ρ) r (abs_uPath_le sol (startC r x w)) (max r s)
  rw [one_mul] at h1
  rw [drv_apply]
  exact (abs_sub _ _).trans ((add_le_add (abs_incP_le r s w) h1).trans (le_of_eq (add_comm _ _)))

end Paths

/-- A product of functions of the path up to `t` is a function of the path up to `t`. -/
theorem past_mul {t : Icc (0 : ℝ) K} {F G : PathC K → ℝ} (hF : ∀ w, F (stop t w) = F w)
    (hG : ∀ w, G (stop t w) = G w) (w : PathC K) : F (stop t w) * G (stop t w) = F w * G w := by
  rw [hF, hG]

/-- The exponential of a linear combination of coordinates of a path of linear growth. -/
theorem expGrowth_exp_sum {X : PathC K → PathC K} (hX : Measurable X) {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w s, |X w s| ≤ A + B * ‖w‖) (I : Finset (Icc (0 : ℝ) K)) (c : Icc (0 : ℝ) K → ℝ) :
    ExpGrowth fun w => Real.exp (∑ i ∈ I, c i * X w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using ExpGrowth.const (K := K) 1
  | insert a J ha ih =>
    simp only [Finset.sum_insert ha, Real.exp_add]
    refine ExpGrowth.mul (ExpGrowth.exp_of_le (A := |c a| * A) (c := |c a| * B) ?_ (by positivity)
      fun w => ?_) ih
    · exact ((Continuous.measurable (by fun_prop : Continuous fun v : PathC K => v a)).comp
        hX).const_mul _
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hb w a) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- The same with one more time, which is written separately. -/
theorem expGrowth_exp_sum_add {X : PathC K → PathC K} (hX : Measurable X) {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w s, |X w s| ≤ A + B * ‖w‖) (I : Finset (Icc (0 : ℝ) K)) (c : Icc (0 : ℝ) K → ℝ)
    (d : ℝ) (m : Icc (0 : ℝ) K) :
    ExpGrowth fun w => Real.exp (∑ i ∈ I, c i * X w i + d * X w m) := by
  have h := (expGrowth_exp_sum hX hB hb I c).mul (expGrowth_exp_sum hX hB hb {m} fun _ => d)
  simpa only [Finset.sum_singleton, ← Real.exp_add] using h

/-! ### One increment under the density -/

section Law

variable (hK : 0 < K) [IsProbabilityMeasure ρ] (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc 0 K)
  (sol : ParisiSolution K ρ φ u V φ₃) (hμ : PathLaw K μ)
include hK hsupp sol

omit hK in
theorem intW_split {t s s' : Icc (0 : ℝ) K} (hts : t ≤ s) (hss : s ≤ s') (ξ : PathC K → ℝ)
    (w : PathC K) : intW K ρ φ (Ioc t s') ξ w
      = intW K ρ φ (Ioc t s) ξ w * intW K ρ φ (Ioc s s') ξ w := by
  have hρ' := isProbabilityMeasure_comap hsupp
  have hi := fun s => integrable_pot sol (ξ w) w s inferInstance
  unfold intW
  rw [← Real.exp_add, ← Ioc_union_Ioc_eq_Ioc hts hss, setIntegral_union (disjoint_left.2
    fun x hx hx' => not_lt.2 hx.2 hx'.1) measurableSet_Ioc (hi _) (hi _)]
  congr 1; ring

include hμ

/-- The weight after `r`, for a function of the path up to `m ≥ r`. -/
theorem integral_futW_mul {r m e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hr : r ≤ m)
    {ξ G : PathC K → ℝ} (hξ : StartAt r ξ) (hG : ExpGrowth G) (hGm : ∀ w, G (stop m w) = G w) :
    ∫ w, futW K ρ φ r e ξ w * G w ∂μ = ∫ w, Real.exp (distFun ρ m * φ m (ξ w + w m))
      * (intW K ρ φ (Ioc r m) ξ w * G w) ∂μ := by
  have hme : m ≤ e := by
    have h : (m : ℝ) ≤ e := by rw [he]; exact m.2.2
    exact h
  have hL : ExpGrowth (intW K ρ φ (Ioc r m) ξ) := expGrowth_intW hK hsupp sol hξ _
  have hLm : ∀ w, intW K ρ φ (Ioc r m) ξ (stop m w) = intW K ρ φ (Ioc r m) ξ w :=
    intW_past hr hξ measurableSet_Ioc fun q hq => hq.2
  rw [← tower_one hK hμ hsupp sol he (hξ.mono hr) (hL.mul hG) (past_mul hLm hGm)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [futW_split hsupp sol hr hme]; ring

/-- **One increment of the driving path under the density of the diffusion** has the Laplace
transform of a Brownian increment, and is independent of the past. -/
theorem integral_futW_incr {r m m' e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hr : r ≤ m)
    (hm : m ≤ m') (x d : ℝ) {G : PathC K → ℝ} (hG : ExpGrowth G) (hGm : ∀ w, G (stop m w) = G w) :
    ∫ w, futW K ρ φ r e (fun w => x - w r) w
        * (Real.exp (d * (drv sol r x w m' - drv sol r x w m)) * G w) ∂μ
      = Real.exp (d ^ 2 * ((m' : ℝ) - m) / 2)
        * ∫ w, futW K ρ φ r e (fun w => x - w r) w * G w ∂μ := by
  have hξ := StartAt.point r x
  have hL : ExpGrowth (intW K ρ φ (Ioc r m) fun w => x - w r) := expGrowth_intW hK hsupp sol hξ _
  have hLm := intW_past (ρ := ρ) (φ := φ) hr hξ (measurableSet_Ioc (a := r) (b := m))
    fun q hq => hq.2
  have hH : ExpGrowth fun w => Real.exp (d * (drv sol r x w m' - drv sol r x w m)) := by
    have h := expGrowth_exp_sum_add (continuous_drv sol r x).measurable zero_le_two
      (abs_drv_le sol r x) {m'} (fun _ => d) (-d) m
    refine h.of_abs_le ?_ fun w => le_of_eq ?_
    · have h1 : Continuous fun w => drv sol r x w m' - drv sol r x w m :=
        ((by fun_prop : Continuous fun v : PathC K => v m' - v m)).comp (continuous_drv sol r x)
      exact (h1.measurable.const_mul d).exp
    · rw [Finset.sum_singleton]; congr 2; ring
  have hHm : ∀ w, Real.exp (d * (drv sol r x (stop m' w) m' - drv sol r x (stop m' w) m))
      = Real.exp (d * (drv sol r x w m' - drv sol r x w m)) := fun w => by
    rw [drv_stop sol (hr.trans hm) le_rfl, drv_stop sol (hr.trans hm) hm]
  rw [integral_futW_mul hK hsupp sol hμ he (hr.trans hm) hξ (hH.mul hG)
      (past_mul (F := fun w => Real.exp (d * (drv sol r x w m' - drv sol r x w m))) hHm
        (past_mono hm hGm)),
    integral_futW_mul hK hsupp sol hμ he hr hξ hG hGm]
  have h1 := integral_exp_tiltE hK hsupp sol hμ d hm (hξ.mono hr) (hL.mul hG)
    (past_mul hLm hGm)
  simp only [yOf_apply] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [intW_split hsupp sol hr hm, drv_sub sol hr hm]
  simp only [tiltE, pastE, intW, yOf_apply]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-! ### All finite sets of times -/

omit hK hsupp sol hμ [IsProbabilityMeasure ρ] in
/-- The sum over the times splits off the last increment. -/
theorem sum_insert_split {a m m' : Icc (0 : ℝ) K} {J : Finset (Icc (0 : ℝ) K)} (ha : a ∉ J)
    (c : Icc (0 : ℝ) K → ℝ) (d : ℝ) (y : PathC K) (hy : y m = y a) :
    ∑ i ∈ insert a J, c i * y i + d * y m'
      = d * (y m' - y m) + (∑ i ∈ J, c i * y i + (c a + d) * y m) := by
  rw [Finset.sum_insert ha, hy]; ring

omit hK hsupp sol in
/-- One increment of the Brownian path, in the same form. -/
theorem integral_incP_incr {r m m' : Icc (0 : ℝ) K} (hr : r ≤ m) (hm : m ≤ m')
    (I : Finset (Icc (0 : ℝ) K)) (hI : ∀ i ∈ I, i ≤ m) (c : Icc (0 : ℝ) K → ℝ) (d d' : ℝ) :
    ∫ w, Real.exp (d * (incP r w m' - incP r w m)
        + (∑ i ∈ I, c i * incP r w i + d' * incP r w m)) ∂μ
      = Real.exp (d ^ 2 * ((m' : ℝ) - m) / 2)
        * ∫ w, Real.exp (∑ i ∈ I, c i * incP r w i + d' * incP r w m) ∂μ := by
  have hb : ∀ (w : PathC K) s, |incP r w s| ≤ 0 + 2 * ‖w‖ := fun w s => by
    rw [zero_add]; exact abs_incP_le r s w
  have hG := expGrowth_exp_sum_add (continuous_incP r).measurable zero_le_two hb I c d' m
  have hH := expGrowth_exp_sum_add measurable_id (A := 0) zero_le_one
    (fun w s => by simpa using abs_path_le w s) {m'} (fun _ => d) (-d) m
  have hst : ∀ i ≤ m, ∀ w : PathC K, incP r (stop m w) i = incP r w i := fun i hi w => by
    simp only [incP, ContinuousMap.sub_apply, stop_apply, min_eq_left hi,
      min_eq_left ((min_le_right i r).trans hr)]
  have hsub : ∀ w : PathC K, incP r w m' - incP r w m = w m' - w m := fun w => by
    rw [incP_of_ge hr, incP_of_ge (hr.trans hm)]; ring
  simp only [Real.exp_add (d * _), hsub]
  refine integral_incr_exp hμ hm d hG.1 (fun w => ?_) (((hH.mul hG).integrable hμ).congr
    (Eventually.of_forall fun w => ?_))
  · rw [hst m le_rfl, Finset.sum_congr rfl fun i hi => by rw [hst i (hI i hi)]]
  · beta_reduce
    rw [Finset.sum_singleton]
    congr 2
    simp only [id_eq]; ring

/-- The total weight. -/
theorem integral_futW {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    ∫ w, futW K ρ φ r e (fun w => x - w r) w ∂μ = Real.exp (distFun ρ r * φ r x) := by
  have := hμ.wiener.prob
  have h := tower_one hK hμ hsupp sol he (StartAt.point r x) (ExpGrowth.const 1) fun _ => rfl
  simpa using h

/-- **The Laplace transforms of the driving path** under the density of the diffusion are those of
the increments of the Brownian path. -/
theorem laplace_drv {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ)
    (I : Finset (Icc (0 : ℝ) K)) : ∀ (c : Icc (0 : ℝ) K → ℝ) (d : ℝ) (m' : Icc (0 : ℝ) K),
      (∀ i ∈ I, i ≤ m') → r ≤ m' →
      ∫ w, futW K ρ φ r e (fun w => x - w r) w
          * Real.exp (∑ i ∈ I, c i * drv sol r x w i + d * drv sol r x w m') ∂μ
        = Real.exp (distFun ρ r * φ r x)
          * ∫ w, Real.exp (∑ i ∈ I, c i * incP r w i + d * incP r w m') ∂μ := by
  classical
  have := hμ.wiener.prob
  induction I using Finset.induction_on_max with
  | empty =>
    intro c d m' _ hm
    have h1 := integral_futW_incr hK hsupp sol hμ he le_rfl hm x d (ExpGrowth.const 1) fun _ => rfl
    have h2 := integral_incP_incr hμ le_rfl hm ∅ (by simp) c d 0
    simp only [drv_start, sub_zero, mul_one, integral_futW hK hsupp sol hμ he] at h1
    simp only [incP_of_le (le_refl r), sub_zero, Finset.sum_empty, zero_mul, add_zero,
      Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    simp only [Finset.sum_empty, zero_add]
    rw [h1, h2, mul_comm]
  | insert a J hJ ih =>
    intro c d m' hI hm
    have haJ : a ∉ J := fun h => lt_irrefl _ (hJ a h)
    set m := max r a with hmdef
    have hrm : r ≤ m := le_max_left _ _
    have hmm : m ≤ m' := max_le hm (hI a (Finset.mem_insert_self _ _))
    have hJm : ∀ i ∈ J, i ≤ m := fun i hi => (hJ i hi).le.trans (le_max_right _ _)
    have hG := expGrowth_exp_sum_add (continuous_drv sol r x).measurable zero_le_two
      (abs_drv_le sol r x) J c (c a + d) m
    have hGm : ∀ w, Real.exp (∑ i ∈ J, c i * drv sol r x (stop m w) i
        + (c a + d) * drv sol r x (stop m w) m)
        = Real.exp (∑ i ∈ J, c i * drv sol r x w i + (c a + d) * drv sol r x w m) := fun w => by
      rw [drv_stop sol hrm le_rfl,
        Finset.sum_congr rfl fun i hi => by rw [drv_stop sol hrm (hJm i hi)]]
    have h1 := integral_futW_incr hK hsupp sol hμ he hrm hmm x d hG hGm
    have h2 := integral_incP_incr hμ hrm hmm J hJm c d (c a + d)
    simp only [← Real.exp_add] at h1
    have hs1 := fun w => sum_insert_split (m' := m') haJ c d (drv sol r x w) (drv_max sol r x w a)
    have hs2 := fun w => sum_insert_split (m' := m') haJ c d (incP r w) (incP_max r w a)
    simp only [hs1, hs2, ← hmdef]
    rw [h1, h2, ih c (c a + d) m hJm hrm]
    ring

/-! ### The density and the law of the driving path -/

omit hK hsupp sol hμ [IsProbabilityMeasure ρ] in
/-- The density of the diffusion started at `(r, x)` up to the time `t`, on the path space. -/
noncomputable def pDens (ρ : Measure ℝ) (φ : ℝ → ℝ → ℝ) (r : Icc (0 : ℝ) K) (x : ℝ)
    (t : Icc (0 : ℝ) K) (w : PathC K) : ℝ :=
  Real.exp (distFun ρ t * φ t (startC r x w t) - distFun ρ r * φ r x
    - ∫ q in Ioc r t, φ q (startC r x w q) ∂rhoT K ρ)

omit hK hsupp sol hμ [IsProbabilityMeasure ρ] in
theorem pDens_eq {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ) (w : PathC K) :
    pDens ρ φ r x t w = Real.exp (-(distFun ρ r * φ r x))
      * (Real.exp (distFun ρ t * φ t ((x - w r) + w t))
        * intW K ρ φ (Ioc r t) (fun w => x - w r) w) := by
  have h1 : ∫ q in Ioc r t, φ q (startC r x w q) ∂rhoT K ρ
      = ∫ q in Ioc r t, φ q ((x - w r) + w q) ∂rhoT K ρ :=
    setIntegral_congr_fun measurableSet_Ioc fun q hq => by
      rw [startC_eq_yOf hq.1.le, yOf_apply]
  rw [pDens, intW, h1, startC_eq_yOf hr, yOf_apply, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

omit hK sol hμ in
theorem pDens_top {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) (w : PathC K) :
    pDens ρ φ r x e w
      = Real.exp (-(distFun ρ r * φ r x)) * futW K ρ φ r e (fun w => x - w r) w := by
  have hre : r ≤ e := by
    have h : (r : ℝ) ≤ e := by rw [he]; exact r.2.2
    exact h
  have h1 : distFun ρ e = 1 := by rw [he]; exact distFun_top hsupp
  rw [pDens_eq hre, h1, one_mul, futW, intW]
  simp only [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]

omit hμ in
theorem expGrowth_pDens {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ) :
    ExpGrowth (pDens ρ φ r x t) := by
  have h := (ExpGrowth.const (Real.exp (-(distFun ρ r * φ r x)))).mul
    (expGrowth_weight hK hsupp sol (StartAt.point r x) (distFun_nonneg (ρ := ρ) t)
      (distFun_le_one (ρ := ρ) t) t (Ioc r t))
  have h1 : pDens ρ φ r x t = fun w => Real.exp (-(distFun ρ r * φ r x))
      * Real.exp (distFun ρ t * φ t ((x - w r) + w t)
        - ∫ q in Ioc r t, φ q ((x - w r) + w q) ∂rhoT K ρ) := funext fun w => by
    rw [pDens_eq hr, intW]
    simp only [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  rw [h1]
  exact h

/-- The density at the time `K` may be replaced by the density at the time `t` for functions of the
path up to `t`. -/
theorem integral_pDens_mul {r t e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (hr : r ≤ t) (x : ℝ)
    {G : PathC K → ℝ} (hG : ExpGrowth G) (hGt : ∀ w, G (stop t w) = G w) :
    ∫ w, pDens ρ φ r x e w * G w ∂μ = ∫ w, pDens ρ φ r x t w * G w ∂μ := by
  have h := integral_futW_mul hK hsupp sol hμ he hr (StartAt.point r x) hG hGt
  simp only [pDens_top hsupp he, pDens_eq hr, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h]

theorem integral_pDens {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ) :
    ∫ w, pDens ρ φ r x t w ∂μ = 1 := by
  have he : ((⟨K, hK.le, le_rfl⟩ : Icc (0 : ℝ) K) : ℝ) = K := rfl
  have h := integral_pDens_mul hK hsupp sol hμ he hr x (ExpGrowth.const 1) fun _ => rfl
  simp only [mul_one] at h
  rw [← h]
  simp only [pDens_top hsupp he]
  rw [integral_const_mul, integral_futW hK hsupp sol hμ he, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]

theorem isProbabilityMeasure_pDens {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ) :
    IsProbabilityMeasure (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x t w)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((expGrowth_pDens hK hsupp sol hr x).integrable hμ)
      (Eventually.of_forall fun w => (Real.exp_pos _).le),
    integral_pDens hK hsupp sol hμ hr, ENNReal.ofReal_one]

omit hμ in
/-- An integral for the measure with the density `pDens`. -/
theorem integral_withDensity_pDens {r t : Icc (0 : ℝ) K} (hr : r ≤ t) (x : ℝ)
    (F : PathC K → ℝ) : ∫ w, F w ∂(μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x t w))
      = ∫ w, pDens ρ φ r x t w * F w ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (expGrowth_pDens hK hsupp sol hr x).1.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (show 0 ≤ pDens ρ φ r x t w from (Real.exp_pos _).le), smul_eq_mul]

/-- **The change of measure (Girsanov).** Under the density of the diffusion the driving path of
`startC r x w` has the law of the increments of the Brownian path after the time `r`. -/
theorem map_solR_startC {r e : Icc (0 : ℝ) K} (he : (e : ℝ) = K) (x : ℝ) :
    (μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x e w)).map
        (fun w => solR sol r x (startC r x w)) = μ.map (incP r) := by
  have hle : ∀ q : Icc (0 : ℝ) K, q ≤ e := fun q => by
    have h : (q : ℝ) ≤ e := by rw [he]; exact q.2.2
    exact h
  have := hμ.wiener.prob
  have hQ := isProbabilityMeasure_pDens hK hsupp sol hμ (hle r) x
  have hm1 : Measurable (incP r) := (continuous_incP r).measurable
  have hm2 : Measurable (drv sol r x) := (continuous_drv sol r x).measurable
  have hb : ∀ (w : PathC K) s, |incP r w s| ≤ 0 + 2 * ‖w‖ := fun w s => by
    rw [zero_add]; exact abs_incP_le r s w
  have hsm : ∀ (I : Finset (Icc (0 : ℝ) K)) (c : Icc (0 : ℝ) K → ℝ),
      Continuous fun w : PathC K => Real.exp (∑ i ∈ I, c i * w i) := fun I c => by fun_prop
  refine (pathMeasure_ext hK.le (ν := μ.map (incP r)) (fun I c => ?_) fun I c => ?_).symm
  · rw [integrable_map_measure (hsm I c).aestronglyMeasurable hm1.aemeasurable]
    exact (expGrowth_exp_sum hm1 zero_le_two hb I c).integrable hμ
  · have h1 := laplace_drv hK hsupp sol hμ he x I c 0 e (fun i _ => hle i) (hle r)
    simp only [zero_mul, add_zero] at h1
    have h2 : ∫ w, Real.exp (∑ i ∈ I, c i * w i)
        ∂(μ.withDensity fun w => ENNReal.ofReal (pDens ρ φ r x e w)).map (drv sol r x)
        = ∫ w, pDens ρ φ r x e w * Real.exp (∑ i ∈ I, c i * drv sol r x w i) ∂μ := by
      rw [integral_map hm2.aemeasurable (hsm I c).aestronglyMeasurable,
        integral_withDensity_pDens hK hsupp sol (hle r)]
    refine Eq.trans ?_ h2.symm
    rw [integral_map hm1.aemeasurable (hsm I c).aestronglyMeasurable]
    simp only [pDens_top hsupp he, mul_assoc]
    rw [integral_const_mul, h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Law

end KacSpinGlass.Limit
