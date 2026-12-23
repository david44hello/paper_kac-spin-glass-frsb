-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From the moments of the magnetizations to the fields

`X₁, X₂` are two fields, `φ` is a bounded test, and `m (r ω)` is a law on `ℝ × ℝ`. Suppose that
`E[φ ψ(X₁, X₂)] = E[φ ∫ ψ dm(r)]` for `ψ(x, y) = tanh^k x · tanh^l y`, all `k, l`. If all
exponential moments are finite, then the same holds for `ψ(x, y) = x sinh(θ y)`, `cosh(θ y)` and
`sinh(θ x) tanh y`. The proof uses no density theorem: `x = ∑ tanh^{2j+1} x / (2j+1)`, and `sinh`
and `cosh` are power series, so all steps are dominated limits.
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

/-! ## Series -/

theorem hasSum_artanh {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j : ℕ => z ^ (2 * j + 1) / (2 * j + 1)) (Real.artanh z) := by
  have hz' := abs_lt.1 hz
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hz).mul_left (1 / 2)
  rw [← Real.log_div (by linarith) (by linarith),
    ← Real.artanh_eq_half_log ⟨hz'.1.le, hz'.2.le⟩] at h
  refine h.congr_fun fun j => ?_
  field_simp

theorem hasSum_tanh (x : ℝ) :
    HasSum (fun j : ℕ => Real.tanh x ^ (2 * j + 1) / (2 * j + 1)) x := by
  simpa only [Real.artanh_tanh] using hasSum_artanh (Real.abs_tanh_lt_one x)

/-- A partial sum of a series is bounded by the sum of a dominating series. -/
theorem abs_sum_le_of_hasSum {u w : ℕ → ℝ} {W : ℝ} (hw : HasSum w W) (h : ∀ j, |u j| ≤ w j)
    (N : ℕ) : |∑ j ∈ Finset.range N, u j| ≤ W :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans
    (sum_le_hasSum _ (fun j _ => (abs_nonneg _).trans (h j)) hw))

theorem abs_tanh_eq (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, abs_div, Real.abs_sinh,
    abs_of_pos (Real.cosh_pos x), Real.cosh_abs]

theorem abs_partial_tanh (x : ℝ) (N : ℕ) :
    |∑ j ∈ Finset.range N, Real.tanh x ^ (2 * j + 1) / (2 * j + 1)| ≤ |x| := by
  refine abs_sum_le_of_hasSum (hasSum_tanh |x|) (fun j => ?_) N
  rw [abs_div, abs_pow, abs_tanh_eq, abs_of_pos (by positivity : (0 : ℝ) < 2 * j + 1)]

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

theorem abs_partial_sinh (x : ℝ) (N : ℕ) :
    |∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)| ≤ Real.exp |x| := by
  refine (abs_sum_le_of_hasSum (Real.hasSum_sinh |x|) (fun j => ?_) N).trans
    ((Real.sinh_lt_cosh _).le.trans ((cosh_le_exp_abs _).trans_eq (by rw [abs_abs])))
  rw [abs_div, abs_pow, Nat.abs_cast]

theorem abs_partial_cosh (x : ℝ) (N : ℕ) :
    |∑ j ∈ Finset.range N, x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)| ≤ Real.exp |x| := by
  refine (abs_sum_le_of_hasSum (Real.hasSum_cosh |x|) (fun j => ?_) N).trans
    ((cosh_le_exp_abs _).trans_eq (by rw [abs_abs]))
  rw [abs_div, abs_pow, Nat.abs_cast]

/-! ## The class of functions `ψ` with the identity -/

/-- The weight `exp (c (|x| + |y|))`. -/
noncomputable def expW (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (c * (|p.1| + |p.2|))

theorem expW_pos (c : ℝ) (p : ℝ × ℝ) : 0 < expW c p := Real.exp_pos _

theorem measurable_expW (c : ℝ) : Measurable (expW c) := by
  unfold expW
  fun_prop

theorem expW_mul (c d : ℝ) (p : ℝ × ℝ) : expW c p * expW d p = expW (c + d) p := by
  rw [expW, expW, expW, ← Real.exp_add]
  ring_nf

/-- `ψ` grows at most exponentially. -/
def ExpGrowth (ψ : ℝ × ℝ → ℝ) : Prop := ∃ C c : ℝ, ∀ p, |ψ p| ≤ C * expW c p

theorem ExpGrowth.mul {ψ χ : ℝ × ℝ → ℝ} (h : ExpGrowth ψ) (h' : ExpGrowth χ) :
    ExpGrowth fun p => ψ p * χ p := by
  obtain ⟨C, c, hC⟩ := h
  obtain ⟨D, d, hD⟩ := h'
  refine ⟨C * D, c + d, fun p => ?_⟩
  rw [abs_mul, ← expW_mul, mul_mul_mul_comm]
  exact mul_le_mul (hC p) (hD p) (abs_nonneg _) ((abs_nonneg _).trans (hC p))

theorem expGrowth_of_bound {ψ : ℝ × ℝ → ℝ} {C : ℝ} (h : ∀ p, |ψ p| ≤ C) : ExpGrowth ψ :=
  ⟨C, 0, fun p => by simpa [expW] using h p⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two fields, the test and the family of laws. -/
structure PairSetup (P : Measure Ω) (φ X₁ X₂ r : Ω → ℝ) (m : ℝ → Measure (ℝ × ℝ)) : Prop where
  meas_one : AEMeasurable X₁ P
  meas_two : AEMeasurable X₂ P
  exp : ∀ c : ℝ, Integrable (fun ω => expW c (X₁ ω, X₂ ω)) P
  test_meas : AEStronglyMeasurable φ P
  test_bdd : ∃ B, ∀ᵐ ω ∂P, |φ ω| ≤ B
  law : ∀ c : ℝ, ∃ B, ∀ᵐ ω ∂P, Integrable (expW c) (m (r ω)) ∧ ∫ p, expW c p ∂m (r ω) ≤ B

/-- The identity `E[φ ψ(X₁, X₂)] = E[φ ∫ ψ dm(r)]` for one function `ψ`. -/
structure PairGood (P : Measure Ω) (φ X₁ X₂ r : Ω → ℝ) (m : ℝ → Measure (ℝ × ℝ))
    (ψ : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable ψ
  growth : ExpGrowth ψ
  aesm : AEStronglyMeasurable (fun ω => ∫ p, ψ p ∂m (r ω)) P
  eq : ∫ ω, φ ω * ψ (X₁ ω, X₂ ω) ∂P = ∫ ω, φ ω * ∫ p, ψ p ∂m (r ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {φ X₁ X₂ r : Ω → ℝ} {m : ℝ → Measure (ℝ × ℝ)}

namespace PairSetup

variable (H : PairSetup P φ X₁ X₂ r m)
include H

theorem aesm_comp {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ) :
    AEStronglyMeasurable (fun ω => ψ (X₁ ω, X₂ ω)) P :=
  (hψ.comp_aemeasurable (H.meas_one.prodMk H.meas_two)).aestronglyMeasurable

/-- The bound of the left side, uniform over functions with the same growth constants. -/
theorem left_bound (C c : ℝ) : ∃ g : Ω → ℝ, Integrable g P ∧ ∀ ψ : ℝ × ℝ → ℝ,
    (∀ p, |ψ p| ≤ C * expW c p) → ∀ᵐ ω ∂P, ‖φ ω * ψ (X₁ ω, X₂ ω)‖ ≤ g ω := by
  obtain ⟨B, hB⟩ := H.test_bdd
  refine ⟨fun ω => B * (C * expW c (X₁ ω, X₂ ω)), ((H.exp c).const_mul C).const_mul B, ?_⟩
  intro ψ hψ
  filter_upwards [hB] with ω hω
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul hω (hψ _) (abs_nonneg _) ((abs_nonneg _).trans hω)

theorem integrable_law {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ) (hg : ExpGrowth ψ) :
    ∀ᵐ ω ∂P, Integrable ψ (m (r ω)) := by
  obtain ⟨C, c, hC⟩ := hg
  obtain ⟨B, hB⟩ := H.law c
  filter_upwards [hB] with ω hω
  exact (hω.1.const_mul C).mono' hψ.aestronglyMeasurable (Eventually.of_forall hC)

/-- The bound of the inner integral, uniform over functions with the same growth constants. -/
theorem right_bound (C c : ℝ) : ∃ D : ℝ, ∀ ψ : ℝ × ℝ → ℝ, (∀ p, |ψ p| ≤ C * expW c p) →
    ∀ᵐ ω ∂P, |∫ p, ψ p ∂m (r ω)| ≤ D := by
  obtain ⟨B, hB⟩ := H.law c
  refine ⟨|C| * B, fun ψ hψ => ?_⟩
  filter_upwards [hB] with ω hω
  have hle : ∀ p, ‖ψ p‖ ≤ |C| * expW c p := fun p =>
    (hψ p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (expW_pos c p).le)
  calc |∫ p, ψ p ∂m (r ω)| ≤ ∫ p, |C| * expW c p ∂m (r ω) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hω.1.const_mul _) (Eventually.of_forall hle)
    _ ≤ |C| * B := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hω.2 (abs_nonneg C)

theorem test_mul_bound (C c : ℝ) : ∃ D : ℝ, ∀ ψ : ℝ × ℝ → ℝ, (∀ p, |ψ p| ≤ C * expW c p) →
    ∀ᵐ ω ∂P, ‖φ ω * ∫ p, ψ p ∂m (r ω)‖ ≤ D := by
  obtain ⟨B, hB⟩ := H.test_bdd
  obtain ⟨D, hD⟩ := H.right_bound C c
  refine ⟨B * D, fun ψ hψ => ?_⟩
  filter_upwards [hB, hD ψ hψ] with ω hω hω'
  rw [norm_mul]
  exact mul_le_mul hω hω' (abs_nonneg _) ((abs_nonneg _).trans hω)

theorem integrable_left {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ) (hg : ExpGrowth ψ) :
    Integrable (fun ω => φ ω * ψ (X₁ ω, X₂ ω)) P := by
  obtain ⟨C, c, hC⟩ := hg
  obtain ⟨g, hgi, hgb⟩ := H.left_bound C c
  exact hgi.mono' (H.test_meas.mul (H.aesm_comp hψ)) (hgb ψ hC)

theorem integrable_right {ψ : ℝ × ℝ → ℝ} (hg : PairGood P φ X₁ X₂ r m ψ) :
    Integrable (fun ω => φ ω * ∫ p, ψ p ∂m (r ω)) P := by
  obtain ⟨C, c, hC⟩ := hg.growth
  obtain ⟨D, hD⟩ := H.test_mul_bound C c
  exact Integrable.of_bound (H.test_meas.mul hg.aesm) D (hD ψ hC)

end PairSetup

namespace PairGood

theorem zero : PairGood P φ X₁ X₂ r m fun _ => 0 where
  meas := measurable_const
  growth := expGrowth_of_bound (C := 0) fun _ => by simp
  aesm := by simpa using aestronglyMeasurable_const
  eq := by simp

theorem const_mul {ψ : ℝ × ℝ → ℝ} (h : PairGood P φ X₁ X₂ r m ψ) (a : ℝ) :
    PairGood P φ X₁ X₂ r m fun p => a * ψ p where
  meas := h.meas.const_mul a
  growth := (expGrowth_of_bound (C := |a|) (ψ := fun _ => a) fun _ => le_rfl).mul h.growth
  aesm := by simpa only [integral_const_mul] using h.aesm.const_mul a
  eq := by
    simp only [integral_const_mul, mul_left_comm (φ _) a, h.eq]

theorem ExpGrowth.add {ψ χ : ℝ × ℝ → ℝ} (h : ExpGrowth ψ) (h' : ExpGrowth χ) :
    ExpGrowth fun p => ψ p + χ p := by
  obtain ⟨C, c, hC⟩ := h
  obtain ⟨D, d, hD⟩ := h'
  have hm : ∀ {A a b : ℝ} (p : ℝ × ℝ), 0 ≤ A → a ≤ b → A * expW a p ≤ A * expW b p :=
    fun p hA hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hab (by positivity))) hA
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (expW_pos c 0)
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD 0)) (expW_pos d 0)
  refine ⟨C + D, max c d, fun p => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((hC p).trans (hm p hC0 (le_max_left _ _)))
    ((hD p).trans (hm p hD0 (le_max_right _ _)))

theorem add (H : PairSetup P φ X₁ X₂ r m) {ψ χ : ℝ × ℝ → ℝ} (h : PairGood P φ X₁ X₂ r m ψ)
    (h' : PairGood P φ X₁ X₂ r m χ) : PairGood P φ X₁ X₂ r m fun p => ψ p + χ p := by
  have he : (fun ω => ∫ p, (ψ p + χ p) ∂m (r ω)) =ᵐ[P]
      fun ω => ∫ p, ψ p ∂m (r ω) + ∫ p, χ p ∂m (r ω) := by
    filter_upwards [H.integrable_law h.meas h.growth, H.integrable_law h'.meas h'.growth]
      with ω h1 h2 using integral_add h1 h2
  refine ⟨h.meas.add h'.meas, ExpGrowth.add h.growth h'.growth, (h.aesm.add h'.aesm).congr he.symm,
    ?_⟩
  have he' : (fun ω => φ ω * ∫ p, (ψ p + χ p) ∂m (r ω)) =ᵐ[P]
      fun ω => φ ω * ∫ p, ψ p ∂m (r ω) + φ ω * ∫ p, χ p ∂m (r ω) := by
    filter_upwards [he] with ω hω
    rw [hω, mul_add]
  rw [integral_congr_ae he', integral_add (H.integrable_right h) (H.integrable_right h')]
  simp only [mul_add]
  rw [integral_add (H.integrable_left h.meas h.growth) (H.integrable_left h'.meas h'.growth),
    h.eq, h'.eq]

theorem sum (H : PairSetup P φ X₁ X₂ r m) {ψ : ℕ → ℝ × ℝ → ℝ}
    (h : ∀ j, PairGood P φ X₁ X₂ r m (ψ j)) (N : ℕ) :
    PairGood P φ X₁ X₂ r m fun p => ∑ j ∈ Finset.range N, ψ j p := by
  induction N with
  | zero => simpa using PairGood.zero
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add H (h N)

/-- The class is closed under limits with a common exponential bound. -/
theorem lim (H : PairSetup P φ X₁ X₂ r m) {ψ : ℕ → ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}
    (h : ∀ N, PairGood P φ X₁ X₂ r m (ψ N)) {C c : ℝ} (hC : ∀ N p, |ψ N p| ≤ C * expW c p)
    (hl : ∀ p, Tendsto (fun N => ψ N p) atTop (𝓝 (Ψ p))) : PairGood P φ X₁ X₂ r m Ψ := by
  have hΨm : Measurable Ψ := measurable_of_tendsto_metrizable (fun N => (h N).meas)
    (tendsto_pi_nhds.2 hl)
  have hΨ : ∀ p, |Ψ p| ≤ C * expW c p := fun p =>
    le_of_tendsto (hl p).abs (Eventually.of_forall fun N => hC N p)
  have hin : ∀ᵐ ω ∂P, Tendsto (fun N => ∫ p, ψ N p ∂m (r ω)) atTop (𝓝 (∫ p, Ψ p ∂m (r ω))) := by
    obtain ⟨B, hB⟩ := H.law c
    filter_upwards [hB] with ω hω
    exact tendsto_integral_of_dominated_convergence (fun p => C * expW c p)
      (fun N => (h N).meas.aestronglyMeasurable) (hω.1.const_mul C)
      (fun N => Eventually.of_forall (hC N)) (Eventually.of_forall hl)
  refine ⟨hΨm, ⟨C, c, hΨ⟩, aestronglyMeasurable_of_tendsto_ae _ (fun N => (h N).aesm) hin, ?_⟩
  obtain ⟨g, hgi, hgb⟩ := H.left_bound C c
  obtain ⟨D, hD⟩ := H.test_mul_bound C c
  have h1 : Tendsto (fun N => ∫ ω, φ ω * ψ N (X₁ ω, X₂ ω) ∂P) atTop
      (𝓝 (∫ ω, φ ω * Ψ (X₁ ω, X₂ ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence g
      (fun N => H.test_meas.mul (H.aesm_comp (h N).meas)) hgi (fun N => hgb _ (hC N))
      (Eventually.of_forall fun ω => (hl _).const_mul _)
  have h2 : Tendsto (fun N => ∫ ω, φ ω * ∫ p, ψ N p ∂m (r ω) ∂P) atTop
      (𝓝 (∫ ω, φ ω * ∫ p, Ψ p ∂m (r ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => D)
      (fun N => H.test_meas.mul (h N).aesm) (integrable_const D) (fun N => hD _ (hC N))
      (hin.mono fun ω hω => hω.const_mul _)
  exact tendsto_nhds_unique (h1.congr fun N => (h N).eq) h2

/-- Multiplication by the sum of a series `g = ∑ a j * u j`. -/
theorem series_mul (H : PairSetup P φ X₁ X₂ r m) {ψ g : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ} {a : ℕ → ℝ}
    (hψ : ExpGrowth ψ) (h : ∀ j, PairGood P φ X₁ X₂ r m fun p => u j p * ψ p)
    (hs : ∀ p, HasSum (fun j => a j * u j p) (g p)) {C c : ℝ}
    (hC : ∀ N p, |∑ j ∈ Finset.range N, a j * u j p| ≤ C * expW c p) :
    PairGood P φ X₁ X₂ r m fun p => g p * ψ p := by
  obtain ⟨D, d, hD⟩ := hψ
  refine lim H (ψ := fun N p => ∑ j ∈ Finset.range N, a j * (u j p * ψ p))
    (fun N => sum H (fun j => (h j).const_mul (a j)) N) (C := C * D) (c := c + d) ?_ ?_
  · intro N p
    have he : ∑ j ∈ Finset.range N, a j * (u j p * ψ p)
        = (∑ j ∈ Finset.range N, a j * u j p) * ψ p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rw [he, abs_mul, ← expW_mul, mul_mul_mul_comm]
    exact mul_le_mul (hC N p) (hD p) (abs_nonneg _) ((abs_nonneg _).trans (hC N p))
  · intro p
    simpa only [mul_assoc] using ((hs p).mul_right (ψ p)).tendsto_sum_nat

/-! ## Monomials in the fields and in their magnetizations -/

theorem expGrowth_fst_pow (a : ℕ) : ExpGrowth fun p => p.1 ^ a := by
  refine ⟨Nat.factorial a, 1, fun p => ?_⟩
  have h := Real.pow_div_factorial_le_exp _ (abs_nonneg p.1) a
  rw [div_le_iff₀ (by positivity)] at h
  rw [abs_pow, expW, one_mul]
  refine h.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact Real.exp_le_exp.2 (by linarith [abs_nonneg p.2])

theorem expGrowth_snd_pow (b : ℕ) : ExpGrowth fun p => p.2 ^ b := by
  obtain ⟨C, c, h⟩ := expGrowth_fst_pow b
  refine ⟨C, c, fun p => (h p.swap).trans_eq ?_⟩
  rw [expW, expW, Prod.fst_swap, Prod.snd_swap, add_comm |p.2|]

theorem expGrowth_tanh (k l : ℕ) :
    ExpGrowth fun p => Real.tanh p.1 ^ k * Real.tanh p.2 ^ l := by
  refine expGrowth_of_bound (C := 1) fun p => ?_
  rw [abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

theorem mul_fst (H : PairSetup P φ X₁ X₂ r m) {ψ : ℝ × ℝ → ℝ} (hψ : ExpGrowth ψ)
    (h : ∀ j : ℕ, PairGood P φ X₁ X₂ r m fun p => Real.tanh p.1 ^ (2 * j + 1) * ψ p) :
    PairGood P φ X₁ X₂ r m fun p => p.1 * ψ p := by
  refine series_mul H (g := fun p => p.1) (a := fun j => 1 / (2 * j + 1)) hψ h (C := 1) (c := 1)
    (fun p => (hasSum_tanh p.1).congr_fun fun j => by ring) fun N p => ?_
  have h1 := abs_partial_tanh p.1 N
  have h2 : ∑ j ∈ Finset.range N, 1 / (2 * (j : ℝ) + 1) * Real.tanh p.1 ^ (2 * j + 1)
      = ∑ j ∈ Finset.range N, Real.tanh p.1 ^ (2 * j + 1) / (2 * j + 1) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h2, one_mul, expW, one_mul]
  linarith [Real.add_one_le_exp (|p.1| + |p.2|), abs_nonneg p.2]

theorem mul_snd (H : PairSetup P φ X₁ X₂ r m) {ψ : ℝ × ℝ → ℝ} (hψ : ExpGrowth ψ)
    (h : ∀ j : ℕ, PairGood P φ X₁ X₂ r m fun p => Real.tanh p.2 ^ (2 * j + 1) * ψ p) :
    PairGood P φ X₁ X₂ r m fun p => p.2 * ψ p := by
  refine series_mul H (g := fun p => p.2) (a := fun j => 1 / (2 * j + 1)) hψ h (C := 1) (c := 1)
    (fun p => (hasSum_tanh p.2).congr_fun fun j => by ring) fun N p => ?_
  have h1 := abs_partial_tanh p.2 N
  have h2 : ∑ j ∈ Finset.range N, 1 / (2 * (j : ℝ) + 1) * Real.tanh p.2 ^ (2 * j + 1)
      = ∑ j ∈ Finset.range N, Real.tanh p.2 ^ (2 * j + 1) / (2 * j + 1) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h2, one_mul, expW, one_mul]
  linarith [Real.add_one_le_exp (|p.1| + |p.2|), abs_nonneg p.1]

theorem congr {ψ χ : ℝ × ℝ → ℝ} (h : PairGood P φ X₁ X₂ r m ψ) (he : ∀ p, ψ p = χ p) :
    PairGood P φ X₁ X₂ r m χ := by
  rwa [funext he] at h

theorem congr_test {φ' : Ω → ℝ} {ψ : ℝ × ℝ → ℝ} (h : PairGood P φ X₁ X₂ r m ψ)
    (he : φ =ᵐ[P] φ') : PairGood P φ' X₁ X₂ r m ψ where
  meas := h.meas
  growth := h.growth
  aesm := h.aesm
  eq := by
    rw [← integral_congr_ae (he.mono fun ω hω => congrArg (· * ψ (X₁ ω, X₂ ω)) hω), h.eq]
    exact integral_congr_ae (he.mono fun ω hω => congrArg (· * ∫ p, ψ p ∂m (r ω)) hω)

section Monomials

variable (H : PairSetup P φ X₁ X₂ r m)
  (hb : ∀ k l : ℕ, PairGood P φ X₁ X₂ r m fun p => Real.tanh p.1 ^ k * Real.tanh p.2 ^ l)
include H hb

theorem snd_pow (b : ℕ) : ∀ k l : ℕ,
    PairGood P φ X₁ X₂ r m fun p => p.2 ^ b * (Real.tanh p.1 ^ k * Real.tanh p.2 ^ l) := by
  induction b with
  | zero => exact fun k l => (hb k l).congr fun p => by ring
  | succ b ih =>
    intro k l
    refine (mul_snd H ((expGrowth_snd_pow b).mul (expGrowth_tanh k l)) fun j =>
      (ih k (l + (2 * j + 1))).congr fun p => ?_).congr fun p => ?_ <;> ring

theorem monomial (a : ℕ) : ∀ b k l : ℕ, PairGood P φ X₁ X₂ r m fun p =>
    p.1 ^ a * (p.2 ^ b * (Real.tanh p.1 ^ k * Real.tanh p.2 ^ l)) := by
  induction a with
  | zero => exact fun b k l => (snd_pow H hb b k l).congr fun p => by ring
  | succ a ih =>
    intro b k l
    refine (mul_fst H ((expGrowth_fst_pow a).mul ((expGrowth_snd_pow b).mul (expGrowth_tanh k l)))
      fun j => (ih b (k + (2 * j + 1)) l).congr fun p => ?_).congr fun p => ?_ <;> ring

/-! ## The three functions of the two scalar identities -/

theorem exp_abs_mul_le (θ x y : ℝ) (p : ℝ × ℝ) (h : |x| + |y| = |p.1| + |p.2|) :
    Real.exp |θ * x| ≤ 1 * expW |θ| p := by
  rw [one_mul, expW, abs_mul, ← h]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg y]) (abs_nonneg θ))

theorem sinh_mul_fst (θ : ℝ) : PairGood P φ X₁ X₂ r m fun p => Real.sinh (θ * p.2) * p.1 := by
  refine series_mul H (u := fun j p => p.2 ^ (2 * j + 1))
    (a := fun j => θ ^ (2 * j + 1) / Nat.factorial (2 * j + 1))
    (by simpa using expGrowth_fst_pow 1) (fun j => (monomial H hb 1 (2 * j + 1) 0 0).congr
      fun p => by ring) (fun p => (Real.hasSum_sinh (θ * p.2)).congr_fun fun j => by
        rw [mul_pow]; ring) (C := 1) (c := |θ|) fun N p => ?_
  refine le_trans (le_of_eq ?_) ((abs_partial_sinh (θ * p.2) N).trans
    (exp_abs_mul_le H hb θ p.2 p.1 p (add_comm _ _)))
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)

theorem cosh_snd (θ : ℝ) : PairGood P φ X₁ X₂ r m fun p => Real.cosh (θ * p.2) := by
  refine (series_mul H (g := fun p => Real.cosh (θ * p.2)) (u := fun j p => p.2 ^ (2 * j))
    (a := fun j => θ ^ (2 * j) / Nat.factorial (2 * j)) (ψ := fun _ => 1)
    (by simpa using expGrowth_fst_pow 0) (fun j => (monomial H hb 0 (2 * j) 0 0).congr
      fun p => by ring) (fun p => (Real.hasSum_cosh (θ * p.2)).congr_fun fun j => by
        rw [mul_pow]; ring) (C := 1) (c := |θ|) fun N p => ?_).congr fun p => mul_one _
  refine le_trans (le_of_eq ?_) ((abs_partial_cosh (θ * p.2) N).trans
    (exp_abs_mul_le H hb θ p.2 p.1 p (add_comm _ _)))
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)

theorem sinh_mul_tanh (θ : ℝ) :
    PairGood P φ X₁ X₂ r m fun p => Real.sinh (θ * p.1) * Real.tanh p.2 := by
  refine series_mul H (u := fun j p => p.1 ^ (2 * j + 1))
    (a := fun j => θ ^ (2 * j + 1) / Nat.factorial (2 * j + 1))
    (by simpa using expGrowth_tanh 0 1) (fun j => (monomial H hb (2 * j + 1) 0 0 1).congr
      fun p => by ring) (fun p => (Real.hasSum_sinh (θ * p.1)).congr_fun fun j => by
        rw [mul_pow]; ring) (C := 1) (c := |θ|) fun N p => ?_
  refine le_trans (le_of_eq ?_) ((abs_partial_sinh (θ * p.1) N).trans
    (exp_abs_mul_le H hb θ p.1 p.2 p rfl))
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)

end Monomials

end PairGood

end KacSpinGlass.Limit.Assembly
