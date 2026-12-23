-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.PathSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Proposition C.2, Step 3: the potential is linear up to an exponentially small error

`TailPotential` lists what Steps 2 to 5 use of the solution `φ` and `u = φ_x`, with the time in the
compact interval `[0, K]`. `exists_linearization`: `φ(s, x) = x + ζ(s) + r(s, x)` with
`0 ≤ r ≤ (C/2) exp(-2x)`. `density_compare` is the bound (2), with the supremum of the path replaced
by `pathN` and `pathT`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- What Steps 2 to 5 use of `φ` and `u = φ_x`; `C = C_K` is the constant of (6.8). -/
structure TailPotential (K C : ℝ) (φ u : Icc (0 : ℝ) K → ℝ → ℝ) : Prop where
  cont_phi : Continuous fun p : Icc (0 : ℝ) K × ℝ => φ p.1 p.2
  cont_u : Continuous fun p : Icc (0 : ℝ) K × ℝ => u p.1 p.2
  deriv : ∀ s x, HasDerivAt (φ s) (u s x) x
  even : ∀ s x, φ s (-x) = φ s x
  abs_u_le : ∀ s x, |u s x| ≤ 1
  tail : ∀ s x, 1 - u s x ≤ C * Real.exp (-2 * x)

variable {K C : ℝ} {φ u : Icc (0 : ℝ) K → ℝ → ℝ}

namespace TailPotential

theorem odd (h : TailPotential K C φ u) (s : Icc (0 : ℝ) K) (x : ℝ) : u s (-x) = -u s x := by
  have h1 : HasDerivAt (fun y => φ s (-y)) (u s (-x) * -1) x :=
    (h.deriv s (-x)).comp x (hasDerivAt_neg x)
  have h2 : (fun y => φ s (-y)) = φ s := funext (h.even s)
  rw [h2] at h1
  linarith [h1.unique (h.deriv s x)]

theorem lipschitz (h : TailPotential K C φ u) (s : Icc (0 : ℝ) K) (x y : ℝ) :
    |φ s x - φ s y| ≤ |x - y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun z _ => (h.deriv s z).hasDerivWithinAt) (fun z _ => h.abs_u_le s z) (mem_univ y)
        (mem_univ x)
  simpa using this

theorem one_sub_nonneg (h : TailPotential K C φ u) (s : Icc (0 : ℝ) K) (x : ℝ) : 0 ≤ 1 - u s x := by
  linarith [(abs_le.1 (h.abs_u_le s x)).2]

theorem const_nonneg (h : TailPotential K C φ u) (s : Icc (0 : ℝ) K) : 0 ≤ C := by
  have := (h.one_sub_nonneg s 0).trans (h.tail s 0)
  simpa using this

/-- **Step 3, the decomposition** `φ(s, x) = x + ζ(s) + r(s, x)`. -/
theorem exists_linearization (h : TailPotential K C φ u) : ∃ ζ : Icc (0 : ℝ) K → ℝ, Continuous ζ ∧
    ∀ s x, 0 ≤ φ s x - x - ζ s ∧ φ s x - x - ζ s ≤ C / 2 * Real.exp (-2 * x) ∧
      φ s x - x - ζ s ≤ C / 2 + 2 * max (-x) 0 := by
  have hexp : ∀ x : ℝ, IntegrableOn (fun y : ℝ => C * Real.exp (-2 * y)) (Ioi x) := fun x =>
    (integrableOn_exp_mul_Ioi (by norm_num) x).const_mul C
  have hcs : ∀ s, Continuous (u s) := fun s =>
    h.cont_u.comp (continuous_const.prodMk continuous_id)
  have hint : ∀ s x, IntegrableOn (fun y => 1 - u s y) (Ioi x) := fun s x => by
    refine (hexp x).mono' (Continuous.aestronglyMeasurable (by have := hcs s; fun_prop))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.one_sub_nonneg s y)]
    exact h.tail s y
  have hd : ∀ s x, HasDerivAt (fun y => y - φ s y) (1 - u s x) x := fun s x =>
    (hasDerivAt_id x).sub (h.deriv s x)
  have hlim : ∀ s, ∃ m, Tendsto (fun y => y - φ s y) atTop (𝓝 m) := fun s =>
    ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun y _ => hd s y) (hint s 0)⟩
  choose m hm using hlim
  have hval : ∀ s x, ∫ y in Ioi x, (1 - u s y) = φ s x - x - -m s := fun s x => by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hd s y) (hint s x) (hm s)]; ring
  refine ⟨fun s => -m s, ?_, fun s x => ?_⟩
  · have h1 : (fun s => -m s) = fun s => φ s 0 - ∫ y in Ioi (0 : ℝ), (1 - u s y) := by
      funext s; rw [hval s 0]; ring
    rw [h1]
    refine (h.cont_phi.comp (continuous_id.prodMk continuous_const)).sub ?_
    refine continuous_of_dominated (bound := fun y => C * Real.exp (-2 * y))
      (fun s => (hint s 0).aestronglyMeasurable) (fun s => Eventually.of_forall fun y => ?_)
      (hexp 0) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (h.one_sub_nonneg s y)]
      exact h.tail s y
    · exact continuous_const.sub (h.cont_u.comp (continuous_id.prodMk continuous_const))
  · have hup : ∀ x, φ s x - x - -m s ≤ C / 2 * Real.exp (-2 * x) := fun x => by
      rw [← hval]
      calc ∫ y in Ioi x, (1 - u s y) ≤ ∫ y in Ioi x, C * Real.exp (-2 * y) :=
            integral_mono (hint s x) (hexp x) fun y => h.tail s y
        _ = _ := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; ring
    refine ⟨?_, hup x, ?_⟩
    · rw [← hval]; exact integral_nonneg fun y => h.one_sub_nonneg s y
    · have hC := h.const_nonneg s
      rcases le_total 0 x with hx | hx
      · have h1 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have h2 : 0 ≤ max (-x) 0 := le_max_right _ _
        nlinarith [hup x]
      · have h1 := hup 0
        have h2 := (abs_le.1 (h.lipschitz s x 0)).2
        rw [sub_zero, abs_of_nonpos hx] at h2
        rw [max_eq_left (by linarith)]
        simp only [mul_zero, Real.exp_zero, mul_one] at h1
        linarith

end TailPotential

/-! ### Densities of the form `exp (ψ(e, w_e) - ∫ ψ(s, w_s) ρ(ds))` -/

/-- The path `s ↦ θ s`. -/
noncomputable def linPath (K θ : ℝ) : PathC K := ⟨fun s => θ * s, by fun_prop⟩

/-- `exp (ψ(e, w_e) - ∫ ψ(s, w_s) ρ(ds))`; `e` is the end time `K`. -/
noncomputable def dens (ρ : Measure (Icc (0 : ℝ) K)) (e : Icc (0 : ℝ) K)
    (ψ : Icc (0 : ℝ) K → ℝ → ℝ) (w : PathC K) : ℝ :=
  Real.exp (ψ e (w e) - ∫ s, ψ s (w s) ∂ρ)

/-- The potential made linear on `[ε, K]`. -/
noncomputable def linPot (φ : Icc (0 : ℝ) K → ℝ → ℝ) (ζ : Icc (0 : ℝ) K → ℝ) (ε : ℝ)
    (s : Icc (0 : ℝ) K) (x : ℝ) : ℝ := if (s : ℝ) < ε then φ s x else x + ζ s

variable {ρ : Measure (Icc (0 : ℝ) K)} {ζ : Icc (0 : ℝ) K → ℝ} {ε : ℝ}

theorem measurable_dens [IsFiniteMeasure ρ] {e : Icc (0 : ℝ) K} {ψ : Icc (0 : ℝ) K → ℝ → ℝ}
    (hψ : Measurable fun p : Icc (0 : ℝ) K × ℝ => ψ p.1 p.2) : Measurable (dens ρ e ψ) := by
  have h1 : Measurable fun w : PathC K => ψ e (w e) :=
    hψ.comp (measurable_const.prodMk (Continuous.measurable (by fun_prop)))
  exact (h1.sub (measurable_pathInt hψ)).exp

theorem integrable_ite [IsFiniteMeasure ρ] {f g : Icc (0 : ℝ) K → ℝ} (hf : Continuous f)
    (hg : Continuous g) (ε : ℝ) : Integrable (fun s : Icc (0 : ℝ) K => if (s : ℝ) < ε then f s else
        g s) ρ := by
  refine ((integrable_cont hf).abs.add (integrable_cont hg).abs).mono' ?_
    (Eventually.of_forall fun s => ?_)
  · exact (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) hf.measurable
      hg.measurable).aestronglyMeasurable
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    split_ifs <;> linarith [abs_nonneg (f s), abs_nonneg (g s)]

theorem measurable_linPot (h : TailPotential K C φ u) (hζ : Continuous ζ) (ε : ℝ) :
    Measurable fun p : Icc (0 : ℝ) K × ℝ => linPot φ ζ ε p.1 p.2 :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) h.cont_phi.measurable
    (Continuous.measurable (by fun_prop))

theorem TailPotential.cont_along (h : TailPotential K C φ u) {p : Icc (0 : ℝ) K → ℝ}
    (hp : Continuous p) : Continuous fun s => φ s (p s) :=
  h.cont_phi.comp (continuous_id.prodMk hp)

theorem integrable_linPot [IsFiniteMeasure ρ] (h : TailPotential K C φ u) (hζ : Continuous ζ)
    (ε : ℝ) {p : Icc (0 : ℝ) K → ℝ} (hp : Continuous p) :
    Integrable (fun s => linPot φ ζ ε s (p s)) ρ :=
  integrable_ite (h.cont_along hp) (hp.add hζ) ε

theorem linPot_lipschitz (h : TailPotential K C φ u) (s : Icc (0 : ℝ) K) (x y : ℝ) :
    |linPot φ ζ ε s x - linPot φ ζ ε s y| ≤ |x - y| := by
  unfold linPot
  split_ifs
  · exact h.lipschitz s x y
  · exact le_of_eq (by congr 1; ring)

/-- A potential with increments bounded by `|x - y| + b` changes the density by at most a factor
`exp (±(N + b))`. `N = |w_t| + |w_e| + ∫|w_s| ρ(ds)`. -/
theorem abs_log_dens_sub_le [IsProbabilityMeasure ρ] {ψ ψ' : Icc (0 : ℝ) K → ℝ → ℝ} {b : ℝ}
    (e t : Icc (0 : ℝ) K) (w v : PathC K)
    (h1 : |ψ e (w e + v e) - ψ' e (v e)| ≤ |w e|)
    (h2 : ∀ s, |ψ s (w s + v s) - ψ' s (v s)| ≤ |w s| + b)
    (i1 : Integrable (fun s => ψ s (w s + v s)) ρ) (i2 : Integrable (fun s => ψ' s (v s)) ρ) :
    |(ψ e (w e + v e) - ∫ s, ψ s (w s + v s) ∂ρ) - (ψ' e (v e) - ∫ s, ψ' s (v s) ∂ρ)|
      ≤ pathN ρ e t w + b := by
  have h3 : |∫ s, ψ s (w s + v s) ∂ρ - ∫ s, ψ' s (v s) ∂ρ| ≤ ∫ s, |w s| ∂ρ + b := by
    rw [← integral_sub i1 i2]
    have h := norm_integral_le_of_norm_le (μ := ρ) (f := fun s => ψ s (w s + v s) - ψ' s (v s))
      ((integrable_cont (f := fun s => |w s|) (by fun_prop)).add (integrable_const b))
      (Eventually.of_forall h2)
    refine h.trans (le_of_eq ?_)
    rw [integral_add' (integrable_cont (f := fun s => |w s|) (by fun_prop)) (integrable_const b)]
    simp
  have h4 := abs_nonneg (w t)
  unfold pathN
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- **Step 3, bound (2)** and the lower bound that Step 5 uses. Here `W = θ s + w_s`. -/
theorem density_compare [IsProbabilityMeasure ρ] (h : TailPotential K C φ u) (hζc : Continuous ζ)
    (hζ : ∀ s x, 0 ≤ φ s x - x - ζ s ∧ φ s x - x - ζ s ≤ C / 2 * Real.exp (-2 * x) ∧
      φ s x - x - ζ s ≤ C / 2 + 2 * max (-x) 0)
    {e : Icc (0 : ℝ) K} (hε : ε ≤ e) {θ : ℝ} (hθ : 0 < θ) (t : Icc (0 : ℝ) K) (w : PathC K) :
    ∃ R : ℝ, dens ρ e φ (w + linPath K θ)
        = dens ρ e (linPot φ ζ ε) (w + linPath K θ) * Real.exp R ∧
      |R| ≤ C / 2 + 2 * pathN ρ e t w ∧
      |Real.exp R - 1| ≤ C / 2 * Real.exp (C / 2) * Real.exp (-2 * θ * ε)
        * (pathT ρ e t 2 w * Real.exp (2 * pathN ρ e t w)) := by
  have hC := h.const_nonneg e
  set p : PathC K := w + linPath K θ with hp
  have hpv : ∀ s, p s = w s + θ * s := fun s => rfl
  set r : Icc (0 : ℝ) K → ℝ := fun s => φ s (p s) - p s - ζ s with hr
  have hrc : Continuous r := ((h.cont_along p.continuous).sub p.continuous).sub hζc
  set r' : Icc (0 : ℝ) K → ℝ := fun s => if (s : ℝ) < ε then 0 else r s with hr'
  have hri : Integrable r' ρ := integrable_ite continuous_const hrc ε
  have hr0 : ∀ s, 0 ≤ r s := fun s => (hζ s (p s)).1
  have hr'0 : ∀ s, 0 ≤ r' s := fun s => by simp only [hr']; split_ifs <;> simp [hr0 s]
  have hlin : ∀ s, r s ≤ C / 2 + 2 * |w s| := fun s => by
    refine (hζ s (p s)).2.2.trans ?_
    have h1 : max (-p s) 0 ≤ |w s| := by
      refine max_le ?_ (abs_nonneg _)
      rw [hpv]
      have := neg_abs_le (w s)
      have := mul_nonneg hθ.le s.2.1
      linarith
    linarith
  have hsmall : ∀ s : Icc (0 : ℝ) K, ε ≤ s →
      r s ≤ C / 2 * Real.exp (-2 * θ * ε) * Real.exp (2 * |w s|) := fun s hs => by
    refine (hζ s (p s)).2.1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [hpv]
    have := neg_abs_le (w s)
    have := mul_le_mul_of_nonneg_left hs hθ.le
    linarith
  set I := ∫ s, r' s ∂ρ with hI
  have hI0 : 0 ≤ I := integral_nonneg hr'0
  have iabs : Integrable (fun s => |w s|) ρ := integrable_cont (by fun_prop)
  have iexp : Integrable (fun s => Real.exp (2 * |w s|)) ρ := integrable_cont (by fun_prop)
  have hI1 : I ≤ C / 2 + 2 * ∫ s, |w s| ∂ρ := by
    calc I ≤ ∫ s, (C / 2 + 2 * |w s|) ∂ρ := by
          refine integral_mono hri ((integrable_const _).add (iabs.const_mul 2)) fun s => ?_
          simp only [hr']
          split_ifs
          · positivity
          · exact hlin s
      _ = _ := by rw [integral_add (integrable_const _) (iabs.const_mul 2), integral_const_mul]; simp
  have hI2 : I ≤ C / 2 * Real.exp (-2 * θ * ε) * ∫ s, Real.exp (2 * |w s|) ∂ρ := by
    rw [← integral_const_mul]
    refine integral_mono hri (iexp.const_mul _) fun s => ?_
    simp only [hr']
    split_ifs with hs
    · positivity
    · exact hsmall s (not_lt.1 hs)
  have hNt := abs_nonneg (w t)
  have hNe := abs_nonneg (w e)
  have hNi : 0 ≤ ∫ s, |w s| ∂ρ := integral_nonneg fun _ => abs_nonneg _
  have hR1 : |r e - I| ≤ C / 2 + 2 * pathN ρ e t w := by
    unfold pathN
    have := hlin e
    have := hr0 e
    rw [abs_le]; constructor <;> linarith
  have hR2 : |r e - I| ≤ C / 2 * Real.exp (-2 * θ * ε) * pathT ρ e t 2 w := by
    have h1 := hsmall e hε
    have h2 := hr0 e
    have h3 : 0 ≤ C / 2 * Real.exp (-2 * θ * ε) := by positivity
    have h4 : 0 ≤ C / 2 * Real.exp (-2 * θ * ε) * Real.exp (2 * |w t|) := by positivity
    unfold pathT
    rw [mul_add, mul_add, abs_le]
    constructor <;> linarith
  refine ⟨r e - I, ?_, hR1, ?_⟩
  · unfold dens
    rw [← Real.exp_add]
    congr 1
    have h1 : ∫ s, φ s (p s) ∂ρ = ∫ s, linPot φ ζ ε s (p s) ∂ρ + I := by
      rw [hI, ← integral_add (integrable_linPot h hζc ε p.continuous) hri]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [linPot, hr', hr]
      split_ifs <;> ring
    have h2 : linPot φ ζ ε e (p e) = p e + ζ e := by simp [linPot, not_lt.2 hε]
    rw [h1, h2]
    simp only [hr]
    ring
  · have h1 : |Real.exp (r e - I) - 1| ≤ |r e - I| * Real.exp |r e - I| := by
      set y := r e - I
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
        have h2 := Real.add_one_le_exp (-y)
        have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos y]
      · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hy])]
        have h2 := Real.add_one_le_exp y
        have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
        nlinarith
    refine h1.trans ?_
    calc _ ≤ (C / 2 * Real.exp (-2 * θ * ε) * pathT ρ e t 2 w)
          * Real.exp (C / 2 + 2 * pathN ρ e t w) :=
          mul_le_mul hR2 (Real.exp_le_exp.2 hR1) (Real.exp_pos _).le ((abs_nonneg _).trans hR2)
      _ = _ := by rw [Real.exp_add]; ring

end KacSpinGlass.General
