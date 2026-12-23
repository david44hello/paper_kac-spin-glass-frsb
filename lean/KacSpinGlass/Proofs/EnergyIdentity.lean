-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Proofs.GaussianResponse
public import KacSpinGlass.Proofs.UpperComparison
public import KacSpinGlass.Proofs.Thermodynamic
public import KacSpinGlass.Proofs.Analysis
public import KacSpinGlass.Proofs.TorusPositivity
public import KacSpinGlass.Proofs.Poisson
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The second-moment energy identity

For a coupling profile `J`, the Kac pressure `t ↦ p(t; J)` lies above its tangent line at every
`t`, with slope `(t/2)(1 - E⟨(q, J q)⟩_t)`: pointwise in the disorder, `log ∑_σ exp(t h_σ)` lies
above its tangent line by Jensen's inequality, and Gaussian integration by parts identifies the
expected slope. Since the Kac pressures converge to the SK limit at every inverse temperature,
Griffiths' argument for functions above their tangent lines turns differentiability of the SK
limit at `β` into convergence of the slopes, i.e. of `E⟨(q, J q)⟩`.

By translation invariance `E⟨(q, J q)⟩ = E⟨q_x (J q)_x⟩` for every site `x`, and averaging over
a window `D` gives `E⟨R_D²⟩ - E⟨(q, J q)⟩ = |D|⁻¹ ∑_{x ∈ D} E⟨q_x (R_D - (J q)_x)⟩`, which tends
to zero when the window synchronizes `(J q)_x` with `R_D` in mean square.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff
/-- Pointwise tangent-line inequality for `t ↦ log ∑_σ exp(t h_σ)`. -/
theorem energy_logZ_tangent {Ω : Type} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) (t t' : ℝ) :
    Real.log (∑ σ, Real.exp (t * h σ)) +
        (t' - t) * ∑ σ, (Real.exp (t * h σ) / ∑ τ, Real.exp (t * h τ)) * h σ ≤
      Real.log (∑ σ, Real.exp (t' * h σ)) := by
  set Z := ∑ τ, Real.exp (t * h τ) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  set m := ∑ σ, (Real.exp (t * h σ) / Z) * h σ with hmdef
  set s := t' - t
  have hm : Z * m = ∑ σ, Real.exp (t * h σ) * h σ := by
    rw [hmdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    field_simp
  have key (σ : Ω) : Real.exp (t * h σ) * Real.exp (s * m) * (1 + s * (h σ - m)) ≤
      Real.exp (t' * h σ) := by
    have h1 := Real.add_one_le_exp (s * (h σ - m))
    have e : Real.exp (t' * h σ) =
        Real.exp (t * h σ) * Real.exp (s * m) * Real.exp (s * (h σ - m)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : ∑ σ, Real.exp (t * h σ) * Real.exp (s * m) * (1 + s * (h σ - m)) =
      Z * Real.exp (s * m) := by
    have e (σ : Ω) : Real.exp (t * h σ) * Real.exp (s * m) * (1 + s * (h σ - m)) =
        Real.exp (s * m) * Real.exp (t * h σ) +
          Real.exp (s * m) * s * (Real.exp (t * h σ) * h σ) -
            Real.exp (s * m) * s * m * Real.exp (t * h σ) := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hZdef, ← hm]
    ring
  have hle : Z * Real.exp (s * m) ≤ ∑ σ, Real.exp (t' * h σ) :=
    hsum ▸ Finset.sum_le_sum fun σ _ => key σ
  have hlog := Real.log_le_log (by positivity) hle
  rwa [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog

/-- Integrated tangent inequality for `t ↦ freeEnergy (t c)`, with the slope given by
Gaussian integration by parts. -/
theorem energy_tangent {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (c : (S → Bool) → ι → ℝ) (t t' : ℝ) :
    freeEnergy (fun σ k => t * c σ k) + (t' - t) * ∫ g, gibbsPair
        (gaussHam (fun σ k => t * c σ k) g)
        (fun σ τ => t * (hamCov c σ σ - hamCov c σ τ)) ∂stdGaussian ι ≤
      freeEnergy (fun σ k => t' * c σ k) := by
  have : IsProbabilityMeasure (stdGaussian ι) := upperComparison_isProbabilityMeasure ι
  have hham (s : ℝ) (g : ι → ℝ) (σ : S → Bool) :
      gaussHam (fun σ k => s * c σ k) g σ = s * gaussHam c g σ := by
    unfold gaussHam
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcov : Response.covTest (fun σ k => t * c σ k) c =
      fun σ τ => t * (hamCov c σ σ - hamCov c σ τ) := by
    funext σ τ
    unfold Response.covTest hamCov
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hcov, ← Response.slope_eq]
  have hpt (g : ι → ℝ) : Block.logZ (fun σ k => t * c σ k) g +
      (t' - t) * Response.slope (fun σ k => t * c σ k) c g ≤
        Block.logZ (fun σ k => t' * c σ k) g := by
    unfold Block.logZ Response.slope Response.prob Response.Z
    simp only [hham]
    exact energy_logZ_tangent (fun σ => gaussHam c g σ) t t'
  have hi : Integrable (fun g => Block.logZ (fun σ k => t * c σ k) g +
      (t' - t) * Response.slope (fun σ k => t * c σ k) c g) (stdGaussian ι) :=
    (Block.logZ_integrable (fun σ k => t * c σ k)).add
      ((Response.slope_int (fun σ k => t * c σ k) c).const_mul (t' - t))
  have hmono := integral_mono hi (Block.logZ_integrable (fun σ k => t' * c σ k)) hpt
  rw [integral_add (Block.logZ_integrable _)
    ((Response.slope_int (fun σ k => t * c σ k) c).const_mul (t' - t)),
    integral_const_mul] at hmono
  exact hmono

/-- Griffiths' lemma in tangent-line form: if `f n` lies above its tangent line at `x` with
slope `D n`, `f n → F` pointwise, and `F` is differentiable at `x`, then `D n → F'(x)`. -/
theorem energy_griffiths (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (D : ℕ → ℝ) (x F' : ℝ)
    (hconv : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (htan : ∀ᶠ n in atTop, ∀ t, f n x + (t - x) * D n ≤ f n t)
    (hF : HasDerivAt F F' x) : Tendsto D atTop (𝓝 F') := by
  have hlim (h : ℝ) : Tendsto (fun n => h⁻¹ * (f n (x + h) - f n x)) atTop
      (𝓝 (h⁻¹ * (F (x + h) - F x))) :=
    ((hconv (x + h)).sub (hconv x)).const_mul h⁻¹
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨a', ha1, ha2⟩ := exists_between ha
    have hl := hF.tendsto_slope_zero_left
    obtain ⟨h, hh1, hh2⟩ := ((hl.eventually (lt_mem_nhds ha2)).and
      self_mem_nhdsWithin).exists
    simp only [smul_eq_mul] at hh1
    have hh2' : h < 0 := hh2
    filter_upwards [htan, (hlim h).eventually (lt_mem_nhds hh1)] with n hn hn'
    have h1 := hn (x + h)
    have h2 : h⁻¹ * (f n (x + h) - f n x) ≤ D n := by
      rw [inv_mul_eq_div, div_le_iff_of_neg hh2']
      linarith
    linarith
  · intro b hb
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have hr := hF.tendsto_slope_zero_right
    obtain ⟨h, hh1, hh2⟩ := ((hr.eventually (gt_mem_nhds hb1)).and
      self_mem_nhdsWithin).exists
    simp only [smul_eq_mul] at hh1
    have hh2' : 0 < h := hh2
    filter_upwards [htan, (hlim h).eventually (gt_mem_nhds hh1)] with n hn hn'
    have h1 := hn (x + h)
    have h2 : D n ≤ h⁻¹ * (f n (x + h) - f n x) := by
      rw [inv_mul_eq_div, le_div_iff₀ hh2']
      linarith
    linarith

/-- The averaging estimate behind the window identity: for a probability vector `V`, a
nonempty window `D`, bounded fields `q x`, and `R = |D|⁻¹ ∑_{y ∈ D} q y`, if every
`∑ V (q x G x)` equals `Q` and every `∑ V (G x - R)²` is at most `ε`, then
`|∑ V R² - Q| ≤ δ/2 + ε/(2δ)`. -/
theorem energy_window {Ω X : Type} [Fintype Ω] (V : Ω → ℝ) (hV : ∀ w, 0 ≤ V w)
    (hV1 : ∑ w, V w = 1) (D : Finset X) (hD : D.Nonempty) (q G : X → Ω → ℝ)
    (hq : ∀ x w, |q x w| ≤ 1) (R : Ω → ℝ)
    (hR : ∀ w, R w = (D.card : ℝ)⁻¹ * ∑ y ∈ D, q y w) (Q ε δ : ℝ) (hδ : 0 < δ)
    (hQ : ∀ x ∈ D, ∑ w, V w * (q x w * G x w) = Q)
    (hε : ∀ x ∈ D, ∑ w, V w * (G x w - R w) ^ 2 ≤ ε) :
    |∑ w, V w * R w ^ 2 - Q| ≤ δ / 2 + ε / (2 * δ) := by
  set A : ℝ := (D.card : ℝ)⁻¹
  have hcard : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hA : 0 < A := inv_pos.mpr hcard
  have hAc : A * D.card = 1 := inv_mul_cancel₀ hcard.ne'
  have hsq : ∑ w, V w * R w ^ 2 = A * ∑ x ∈ D, ∑ w, V w * (q x w * R w) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    nth_rewrite 1 [hR w]
    ring
  have hQ' : Q = A * ∑ x ∈ D, ∑ w, V w * (q x w * G x w) := by
    rw [Finset.sum_congr rfl hQ, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hAc, one_mul]
  have hdiff : ∑ w, V w * R w ^ 2 - Q =
      A * ∑ x ∈ D, ∑ w, V w * (q x w * (R w - G x w)) := by
    rw [hsq, hQ', ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hpt (x : X) (w : Ω) : |q x w * (R w - G x w)| ≤ δ / 2 + (G x w - R w) ^ 2 / (2 * δ) := by
    rw [abs_mul]
    have h1 : |q x w| * |R w - G x w| ≤ |R w - G x w| :=
      mul_le_of_le_one_left (abs_nonneg _) (hq x w)
    have h2 : |R w - G x w| ≤ δ / 2 + (G x w - R w) ^ 2 / (2 * δ) := by
      have hs : (G x w - R w) ^ 2 = |R w - G x w| ^ 2 := by rw [sq_abs]; ring
      rw [hs, div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|R w - G x w| - δ)]
    linarith
  have hinner (x : X) (hx : x ∈ D) :
      |∑ w, V w * (q x w * (R w - G x w))| ≤ δ / 2 + ε / (2 * δ) := by
    calc |∑ w, V w * (q x w * (R w - G x w))|
        ≤ ∑ w, |V w * (q x w * (R w - G x w))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w, V w * (δ / 2 + (G x w - R w) ^ 2 / (2 * δ)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, abs_of_nonneg (hV w)]
        exact mul_le_mul_of_nonneg_left (hpt x w) (hV w)
      _ = δ / 2 * ∑ w, V w + (∑ w, V w * (G x w - R w) ^ 2) / (2 * δ) := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ δ / 2 + ε / (2 * δ) := by
        rw [hV1, mul_one]
        have := div_le_div_of_nonneg_right (hε x hx) (by positivity : (0 : ℝ) ≤ 2 * δ)
        linarith
  rw [hdiff, abs_mul, abs_of_pos hA]
  calc A * |∑ x ∈ D, ∑ w, V w * (q x w * (R w - G x w))|
      ≤ A * ∑ x ∈ D, |∑ w, V w * (q x w * (R w - G x w))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hA.le
    _ ≤ A * ∑ _x ∈ D, (δ / 2 + ε / (2 * δ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hA.le
    _ = δ / 2 + ε / (2 * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hAc, one_mul]


/-! ## Replica averages as weighted sums -/

theorem energy_prob_le_one {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (σ : S → Bool) : Response.prob H σ ≤ 1 :=
  (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using Response.prob_bound H σ)

theorem energy_gibbsAvg_eq {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι f = ∑ σ, (∏ a, Response.prob H (σ a)) * f σ := by
  unfold gibbsAvg Response.prob Response.Z
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  ring

theorem energy_prodProb_int {S κ ι : Type} [Fintype S] [DecidableEq S] [Fintype κ] [Fintype ι]
    (a : (S → Bool) → κ → ℝ) (σ : ι → S → Bool) :
    Integrable (fun g => ∏ i, Response.prob (gaussHam a g) (σ i)) (stdGaussian κ) := by
  have : IsProbabilityMeasure (stdGaussian κ) := upperComparison_isProbabilityMeasure κ
  refine (integrable_const (1 : ℝ)).mono'
    (Finset.measurable_prod _ fun i _ => Response.prob_meas a (σ i)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ => Response.prob_pos _ _)]
  exact Finset.prod_le_one₀ (fun i _ => (Response.prob_pos _ _).le)
    (fun i _ => energy_prob_le_one _ _)

/-- The disorder-averaged weight of a replica configuration. -/
noncomputable def energy_wt {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (ι : Type) [Fintype ι] (σ : ι → Λ → Bool) : ℝ :=
  ∫ g, ∏ a, Response.prob (gaussHam (kacCoeff J β) g) (σ a) ∂stdGaussian (Λ × Λ)

section Weights

variable {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
  (ι : Type) [Fintype ι] [DecidableEq ι]

theorem energy_moment_eq (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι f = ∑ σ, energy_wt J β ι σ * f σ := by
  unfold kacMoment energy_wt
  simp_rw [energy_gibbsAvg_eq]
  rw [integral_finsetSum _ fun σ _ => (energy_prodProb_int _ σ).mul_const (f σ)]
  exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _

omit [DecidableEq ι] in
theorem energy_wt_nonneg (σ : ι → Λ → Bool) : 0 ≤ energy_wt J β ι σ :=
  integral_nonneg fun _ => (Finset.prod_pos fun _ _ => Response.prob_pos _ _).le

theorem energy_wt_sum : ∑ σ, energy_wt J β ι σ = 1 := by
  have : IsProbabilityMeasure (stdGaussian (Λ × Λ)) :=
    upperComparison_isProbabilityMeasure (Λ × Λ)
  unfold energy_wt
  rw [← integral_finsetSum _ fun σ _ => energy_prodProb_int _ σ]
  have h1 (g : Λ × Λ → ℝ) :
      ∑ σ : ι → Λ → Bool, ∏ a, Response.prob (gaussHam (kacCoeff J β) g) (σ a) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ι) s => Response.prob (gaussHam (kacCoeff J β) g) s)]
    simp [Response.prob_sum]
  simp [h1]

theorem energy_moment_avg {X : Type} [Fintype X] (k : ℝ) (f : X → (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => k * ∑ x, f x σ) = k * ∑ x, kacMoment J β ι (f x) := by
  simp only [energy_moment_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring

end Weights

theorem energy_pair_eq_avg {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (F : (S → Bool) → (S → Bool) → ℝ) :
    gibbsPair H F = gibbsAvg H (Fin 2) (fun σ => F (σ 0) (σ 1)) := by
  rw [energy_gibbsAvg_eq, Response.pair_eq]
  simp only [Fin.prod_univ_two]
  rw [← Fintype.sum_prod_type' (f := fun σ τ => Response.prob H σ * Response.prob H τ * F σ τ)]
  exact (Fintype.sum_equiv (piFinTwoEquiv fun _ => S → Bool) _ _ (fun σ => rfl)).symm

theorem energy_pair_affine {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (F : (S → Bool) → (S → Bool) → ℝ) (a b : ℝ) :
    gibbsPair H (fun σ τ => a + b * F σ τ) = a + b * gibbsPair H F := by
  rw [Response.pair_eq, Response.pair_eq]
  have hs : ∑ σ, ∑ τ, Response.prob H σ * Response.prob H τ = 1 := by
    rw [← Fintype.sum_mul_sum, Response.prob_sum, one_mul]
  calc ∑ σ, ∑ τ, Response.prob H σ * Response.prob H τ * (a + b * F σ τ)
      = ∑ σ, ∑ τ, (a * (Response.prob H σ * Response.prob H τ) +
          b * (Response.prob H σ * Response.prob H τ * F σ τ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = a * ∑ σ, ∑ τ, Response.prob H σ * Response.prob H τ +
          b * ∑ σ, ∑ τ, Response.prob H σ * Response.prob H τ * F σ τ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hs, mul_one]

/-! ## The Kac energy and the tangent inequality for the Kac pressure -/

/-- The normalized energy `(q, J q) = N⁻¹ ∑_{x,y} J(x-y) q_x q_y` of the overlap field
`q_x = σ_x τ_x`. -/
noncomputable def energy_energy {Λ : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (σ τ : Λ → Bool) : ℝ :=
  (Fintype.card Λ : ℝ)⁻¹ * ∑ x, ∑ y, J (x - y) * (spin (σ x) * spin (τ x)) *
    (spin (σ y) * spin (τ y))

theorem energy_kacCoeff_smul {Λ : Type} [AddGroup Λ] (J : Λ → ℝ) (s : ℝ) :
    kacCoeff J s = fun σ k => s * kacCoeff J 1 σ k := by
  funext σ p
  unfold kacCoeff
  ring

/-- For a coupling profile, the slope of the Kac pressure at `t` is
`(t/2) (1 - E⟨(q, J q)⟩_t)`, and the pressure lies above its tangent line. -/
theorem energy_kac_tangent {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (hJ : IsCouplingProfile J) (t t' : ℝ) :
    kacPressure J t + (t' - t) *
        (t / 2 * (1 - kacMoment J t (Fin 2) (fun σ => energy_energy J (σ 0) (σ 1)))) ≤
      kacPressure J t' := by
  have : IsProbabilityMeasure (stdGaussian (Λ × Λ)) :=
    upperComparison_isProbabilityMeasure (Λ × Λ)
  set N : ℝ := (Fintype.card Λ : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have key := energy_tangent (kacCoeff J 1) t t'
  rw [← energy_kacCoeff_smul, ← energy_kacCoeff_smul] at key
  have hss (σ : Λ → Bool) : hamCov (kacCoeff J 1) σ σ = N / 2 := by
    rw [upperComparison_kacCov J hJ.1]
    simp only [upperComparison_spin_mul_self, mul_one]
    rw [Finset.sum_congr rfl fun x _ => upperComparison_rowSum J x]
    simp [hJ.2.2, hNdef]
    ring
  have hst (σ τ : Λ → Bool) : hamCov (kacCoeff J 1) σ τ = N / 2 * energy_energy J σ τ := by
    rw [upperComparison_kacCov J hJ.1, energy_energy, ← hNdef]
    field_simp
  have hcov : (fun σ τ => t * (hamCov (kacCoeff J 1) σ σ - hamCov (kacCoeff J 1) σ τ)) =
      fun σ τ => t * N / 2 + (-(t * N / 2)) * energy_energy J σ τ := by
    funext σ τ
    rw [hss, hst]
    ring
  have hint : ∫ g, gibbsPair (gaussHam (kacCoeff J t) g)
      (fun σ τ => t * (hamCov (kacCoeff J 1) σ σ - hamCov (kacCoeff J 1) σ τ))
        ∂stdGaussian (Λ × Λ) =
      t * N / 2 * (1 - kacMoment J t (Fin 2) (fun σ => energy_energy J (σ 0) (σ 1))) := by
    rw [hcov]
    simp_rw [energy_pair_affine]
    rw [integral_add (integrable_const _) ((Response.pair_int _ _).const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    unfold kacMoment
    simp_rw [← energy_pair_eq_avg]
    ring
  rw [hint] at key
  unfold kacPressure
  rw [← hNdef]
  have hk := mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hN.le)
  calc N⁻¹ * freeEnergy (kacCoeff J t) +
        (t' - t) * (t / 2 * (1 - kacMoment J t (Fin 2) (fun σ => energy_energy J (σ 0) (σ 1))))
      = N⁻¹ * (freeEnergy (kacCoeff J t) + (t' - t) *
          (t * N / 2 * (1 - kacMoment J t (Fin 2) (fun σ => energy_energy J (σ 0) (σ 1))))) := by
        field_simp
    _ ≤ _ := hk

/-! ## Translation invariance -/

/-- Under translation invariance, `E⟨(q, J q)⟩ = E⟨q_x (J q)_x⟩` for every site `x`. -/
theorem energy_energy_translate
    (hT : ∀ {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
      (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) (v : Λ),
      kacMoment J β ι (fun σ => f (fun a x => σ a (x + v))) = kacMoment J β ι f)
    {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (x : Λ) :
    kacMoment J β (Fin 2) (fun σ => energy_energy J (σ 0) (σ 1)) =
      kacMoment J β (Fin 2) (fun σ => spin (σ 0 x) * spin (σ 1 x) * jOverlap J (σ 0) (σ 1) x) := by
  let f : Λ → (Fin 2 → Λ → Bool) → ℝ :=
    fun y σ => spin (σ 0 y) * spin (σ 1 y) * jOverlap J (σ 0) (σ 1) y
  have hsum (y : Λ) (σ : Fin 2 → Λ → Bool) :
      ∑ z, J (y - z) * (spin (σ 0 z) * spin (σ 1 z)) =
        ∑ z, J (0 - z) * (spin (σ 0 (z + y)) * spin (σ 1 (z + y))) := by
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight]
    rw [show y - (z + y) = 0 - z by abel]
  have hshift (y : Λ) : kacMoment J β (Fin 2) (f y) = kacMoment J β (Fin 2) (f 0) := by
    rw [← hT J β (Fin 2) (f 0) y]
    congr 1
    funext σ
    simp only [f, jOverlap]
    rw [hsum y σ, zero_add]
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have havg : (fun σ : Fin 2 → Λ → Bool => energy_energy J (σ 0) (σ 1)) =
      fun σ => (Fintype.card Λ : ℝ)⁻¹ * ∑ y, f y σ := by
    funext σ
    unfold energy_energy
    simp only [f, jOverlap]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [havg, energy_moment_avg, Finset.sum_congr rfl fun y _ => hshift y, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  exact (hshift x).symm

/-! ## The Kac sequence -/

theorem energy_eventually_le {R : ℕ → ℝ} {L : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) :
    ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n := by
  filter_upwards [hR.eventually_ge_atTop 1, hLR.eventually_ge_atTop 1] with n h1 h2
  refine ⟨h1, ?_⟩
  have hpos : 0 < R n ^ (1 + c) := Real.rpow_pos_of_pos (by linarith) _
  have hpow : R n ^ (1 + c) ≤ L n := by rwa [le_div_iff₀ hpos, one_mul] at h2
  exact (Real.self_le_rpow_of_one_le h1 (by linarith)).trans hpow

theorem energy_coupling {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) {R : ℝ}
    (hR : 0 < R) (L : ℕ) [NeZero L] : IsCouplingProfile (kacProfile K R L) :=
  sec_1_1_kacProfile_coupling_proof hK hR
    ((pow_pos hR d).trans_le
      (lemma_2_1_psd_of_poisson lemma_2_1_poisson_summation_proof hK hR L).1) L

theorem energy_pressure_tendsto {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hRL : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n) (t : ℝ) :
    Tendsto (fun n => kacPressure (kacProfile K (R n) (L n)) t) atTop (𝓝 (skLimit t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₁, -, hR₁⟩ := theorem_1_1_a_convergence_proof hd hK t (ε / 2) (half_pos hε)
  filter_upwards [hR.eventually_ge_atTop R₁, hRL] with n hn hn'
  obtain ⟨h1, h2⟩ := hR₁ (R n) hn (L n) hn'.2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h1]
  linarith

/-- Griffiths' argument: `E⟨(q, J q)⟩` at `β` converges to `q2`. -/
theorem energy_energy_tendsto {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
      (fun σ => energy_energy (kacProfile K (R n) (L n)) (σ 0) (σ 1))) atTop (𝓝 q2) := by
  have hRL := energy_eventually_le hc hR hLR
  have hD := energy_griffiths (fun n t => kacPressure (kacProfile K (R n) (L n)) t) skLimit
    (fun n => β / 2 * (1 - kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
      (fun σ => energy_energy (kacProfile K (R n) (L n)) (σ 0) (σ 1)))) β (β / 2 * (1 - q2))
    (energy_pressure_tendsto hd hK L R hR hRL)
    (by
      filter_upwards [hRL] with n hn
      intro t
      exact energy_kac_tangent _ (energy_coupling hK (by linarith [hn.1]) _) β t)
    hq2
  have hβ0 : β ≠ 0 := by linarith
  have hk : 2 / β * (β / 2) = 1 := by field_simp
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hD.const_mul (2 / β))
  have h2 : (1 : ℝ) - 2 / β * (β / 2 * (1 - q2)) = q2 := by
    linear_combination (-(1 - q2)) * hk
  rw [h2] at hlim
  refine hlim.congr fun n => ?_
  linear_combination (-(1 - kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
      (fun σ => energy_energy (kacProfile K (R n) (L n)) (σ 0) (σ 1)))) * hk

theorem energy_abs_spin_mul (a b : Bool) : |spin a * spin b| ≤ 1 := by
  cases a <;> cases b <;> simp [spin]

/-- **Lemma 4.2** (second-moment energy identity), with translation invariance of the Kac Gibbs
averages and the window synchronization estimate as hypotheses. -/
theorem lemma_4_2_proof
    (hT : ∀ {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
      (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) (v : Λ),
      kacMoment J β ι (fun σ => f (fun a x => σ a (x + v))) = kacMoment J β ι f)
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (hW : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊,
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
          overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2) fun σ =>
      overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2) := by
  have hQ := energy_energy_tendsto hd hK hβ hc q2 hq2 L R hR hLR
  have hW1 : ∀ᶠ n in atTop, 1 ≤ ⌊A₀ * R n ^ (1 + c)⌋₊ := by
    have ht : Tendsto (fun n => A₀ * R n ^ (1 + c)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith)).comp hR).const_mul_atTop hA₀
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    exact (Nat.one_le_floor_iff _).mpr hn
  have hdiff : Tendsto (fun n =>
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
          (fun σ => overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) -
        kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
          (fun σ => energy_energy (kacProfile K (R n) (L n)) (σ 0) (σ 1))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hW (η ^ 2 / 4) (by positivity), hW1] with n hn hn1
    rw [Real.dist_eq, sub_zero]
    have hDne : (cube (0 : Torus d (L n)) ⌊A₀ * R n ^ (1 + c)⌋₊).Nonempty :=
      (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hn1⟩⟩).image _
    have hb := energy_window (energy_wt (kacProfile K (R n) (L n)) β (Fin 2))
      (energy_wt_nonneg _ _ _) (energy_wt_sum _ _ _) _ hDne
      (fun x w => spin (w 0 x) * spin (w 1 x))
      (fun x w => jOverlap (kacProfile K (R n) (L n)) (w 0) (w 1) x)
      (fun x w => energy_abs_spin_mul _ _)
      (fun w => overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (w 0) (w 1)) (fun w => rfl)
      (kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
        (fun σ => energy_energy (kacProfile K (R n) (L n)) (σ 0) (σ 1)))
      (η ^ 2 / 4) (η / 2) (by positivity)
      (fun x _ => by rw [energy_energy_translate hT _ β x, energy_moment_eq])
      (fun x hx => by have h := hn x hx; rwa [energy_moment_eq] at h)
    rw [energy_moment_eq (kacProfile K (R n) (L n)) β (Fin 2)
      (fun σ => overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2)]
    have he : η / 2 / 2 + η ^ 2 / 4 / (2 * (η / 2)) = η / 2 := by
      field_simp
      ring
    linarith
  have hsum := hdiff.add hQ
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

end KacSpinGlass
