-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.CascadeStatements
public import KacSpinGlass.Proofs.IdentificationInputs
public import KacSpinGlass.Limit.OverlapApprox
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

/-!
# Theorem 1.2(b): non-self-averaging of the overlap of two replicas

* `tendsto_variance_overlap`: the variance over the disorder of `⟨ψ(|R¹²|)⟩` tends to a third of
  the variance of `ψ` under `μ`, for bounded Borel `ψ` with `μ`-null discontinuities.
* `no_deterministic_limit`: if `μ` is not a point mass, the quenched law of `|R¹²|` has no
  deterministic limit.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped BoundedContinuousFunction

variable {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)] [∀ n, Fintype (Λ n)] [∀ n, DecidableEq (Λ n)]

/-- Exchangeability preserves integrals of measurable functions of the entire array. -/
private theorem overlapVariance_integral_relabel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Arr} {K : ℝ} (hex : IsExchArray K P T)
    (s : Equiv.Perm ℕ) (F : Arr → ℝ) (hF : Measurable F) :
    (∫ w, F (fun i j => T w (s i) (s j)) ∂P) = ∫ w, F (T w) ∂P := by
  have hrel : Measurable (fun w i j => T w (s i) (s j)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply (s j)).comp
      ((measurable_pi_apply (s i)).comp hex.meas)
  calc
    (∫ w, F (fun i j => T w (s i) (s j)) ∂P) =
        ∫ A, F A ∂(P.map (fun w i j => T w (s i) (s j))) :=
      (integral_map_of_stronglyMeasurable hrel hF.stronglyMeasurable).symm
    _ = ∫ A, F A ∂(P.map T) := by rw [hex.exch s]
    _ = ∫ w, F (T w) ∂P :=
      integral_map_of_stronglyMeasurable hex.meas hF.stronglyMeasurable

/-- The first two moments of functions of the overlaps of two disjoint pairs of labels. -/
theorem cascade_pair_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ)
    (hex : IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1))
    [IsProbabilityMeasure (cascadeInputLaw μ)]
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hb : ∃ B, ∀ x, |ψ x| ≤ B) :
    ∫ w, ψ |cascadeArray 1 w 0 1| ∂cascadeInputLaw μ = ∫ t, ψ t ∂μ ∧
    ∫ w, ψ |cascadeArray 1 w 0 1| * ψ |cascadeArray 1 w 2 3| ∂cascadeInputLaw μ
      = (2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3 := by
  have hfirst :
      ∫ w, ψ |cascadeArray 1 w 0 1| ∂cascadeInputLaw μ = ∫ t, ψ t ∂μ := by
    have hgg := hlaw.gg 1 (by decide)
      (fun _ => (1 : ℝ)) measurable_const
      ⟨1, fun _ => by norm_num⟩ ψ hψ hb
    simpa using hgg
  refine ⟨hfirst, ?_⟩
  obtain ⟨B, hB⟩ := hb
  have hB₀ : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0)
  let P : Measure CascadeInput := cascadeInputLaw μ
  let X : ℕ → ℕ → CascadeInput → ℝ :=
    fun i j w => ψ |cascadeArray 1 w i j|
  let m : ℝ := ∫ t, ψ t ∂μ
  let b : ℝ := ∫ t, ψ t ^ 2 ∂μ
  have hmean : (∫ w, X 0 1 w ∂P) = m := hfirst
  have hXm (i j : ℕ) : Measurable (X i j) := by
    have he : Measurable (fun w => cascadeArray 1 w i j) :=
      (measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp hex.meas)
    exact hψ.comp (continuous_abs.measurable.comp he)
  have hXi (i j : ℕ) : Integrable (X i j) P := by
    refine Integrable.of_bound (hXm i j).aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using hB |cascadeArray 1 w i j|
  have hXX (i j k l : ℕ) :
      Integrable (fun w => X i j w * X k l w) P := by
    refine Integrable.of_bound
      ((hXm i j).mul (hXm k l)).aestronglyMeasurable (B * B) ?_
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB₀
  have hXs (i j : ℕ) : X i j = X j i := by
    funext w
    change ψ |cascadeArray 1 w i j| = ψ |cascadeArray 1 w j i|
    rw [hex.symm w i j]
  have hsingle (s : Equiv.Perm ℕ) (i j : ℕ) :
      (∫ w, X (s i) (s j) w ∂P) = ∫ w, X i j w ∂P := by
    exact overlapVariance_integral_relabel hex s
      (fun A => ψ |A i j|) (by fun_prop)
  have hproduct (s : Equiv.Perm ℕ) (i j k l : ℕ) :
      (∫ w, X (s i) (s j) w * X (s k) (s l) w ∂P) =
        ∫ w, X i j w * X k l w ∂P := by
    exact overlapVariance_integral_relabel hex s
      (fun A => ψ |A i j| * ψ |A k l|) (by fun_prop)
  have hb₂ : ∃ C : ℝ, ∀ t, |ψ t ^ 2| ≤ C := by
    refine ⟨B * B, fun t => ?_⟩
    rw [pow_two, abs_mul]
    exact mul_le_mul (hB t) (hB t) (abs_nonneg _) hB₀
  have hsquare : (∫ w, X 0 1 w * X 0 1 w ∂P) = b := by
    have hgg := hlaw.gg 1 (by decide)
      (fun _ => (1 : ℝ)) measurable_const
      ⟨1, fun _ => by norm_num⟩
      (fun t => ψ t ^ 2) (by fun_prop) hb₂
    simpa [P, X, b, pow_two] using hgg
  have hI₂ : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  have hgg₂ :
      (2 : ℝ) * (∫ w, X 0 1 w * X 0 2 w ∂P) =
        ∫ w, X 0 1 w * (m + X 0 1 w) ∂P := by
    have hgg := hlaw.gg 2 (by decide)
      (fun A => ψ |A 0 1|) (by fun_prop)
      ⟨B, fun A => hB _⟩ ψ hψ ⟨B, hB⟩
    simpa [P, X, block, m, hI₂] using hgg
  have hlin₂ :
      (∫ w, X 0 1 w * (m + X 0 1 w) ∂P) = m ^ 2 + b := by
    simp_rw [mul_add]
    rw [integral_add ((hXi 0 1).mul_const m) (hXX 0 1 0 1),
      integral_mul_const, hmean, hsquare]
    ring
  have hshared :
      (∫ w, X 0 1 w * X 0 2 w ∂P) = (m ^ 2 + b) / 2 := by
    rw [hlin₂] at hgg₂
    linarith
  have hmean12 : (∫ w, X 1 2 w ∂P) = m := by
    calc
      (∫ w, X 1 2 w ∂P) = ∫ w, X 1 0 w ∂P := by
        simpa [Equiv.swap_apply_def] using
          hsingle (Equiv.swap (0 : ℕ) 2) 1 0
      _ = m := by
        rw [hXs 1 0]
        exact hmean
  have hcross₁ :
      (∫ w, X 1 2 w * X 0 1 w ∂P) = (m ^ 2 + b) / 2 := by
    calc
      (∫ w, X 1 2 w * X 0 1 w ∂P) =
          ∫ w, X 1 0 w * X 1 2 w ∂P := by
        rw [hXs 1 0]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => mul_comm _ _
      _ = ∫ w, X 0 1 w * X 0 2 w ∂P := by
        simpa [Equiv.swap_apply_def] using
          hproduct (Equiv.swap (0 : ℕ) 1) 0 1 0 2
      _ = (m ^ 2 + b) / 2 := hshared
  have hcross₂ :
      (∫ w, X 1 2 w * X 0 2 w ∂P) = (m ^ 2 + b) / 2 := by
    calc
      (∫ w, X 1 2 w * X 0 2 w ∂P) =
          ∫ w, X 2 1 w * X 2 0 w ∂P := by
        rw [hXs 2 1, hXs 2 0]
      _ = ∫ w, X 0 1 w * X 0 2 w ∂P := by
        simpa [Equiv.swap_apply_def] using
          hproduct (Equiv.swap (0 : ℕ) 2) 0 1 0 2
      _ = (m ^ 2 + b) / 2 := hshared
  have hI₃ : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
  have hgg₃ :
      (3 : ℝ) * (∫ w, X 1 2 w * X 0 3 w ∂P) =
        ∫ w, X 1 2 w * (m + X 0 1 w + X 0 2 w) ∂P := by
    have hgg := hlaw.gg 3 (by decide)
      (fun A => ψ |A 1 2|) (by fun_prop)
      ⟨B, fun A => hB _⟩ ψ hψ ⟨B, hB⟩
    simpa [P, X, block, m, hI₃, add_assoc] using hgg
  have hlin₃ :
      (∫ w, X 1 2 w * (m + X 0 1 w + X 0 2 w) ∂P) =
        2 * m ^ 2 + b := by
    simp_rw [mul_add]
    have hsum : Integrable
        (fun w => X 1 2 w * m + X 1 2 w * X 0 1 w) P :=
      ((hXi 1 2).mul_const m).add (hXX 1 2 0 1)
    calc
      (∫ w, X 1 2 w * m + X 1 2 w * X 0 1 w + X 1 2 w * X 0 2 w ∂P) =
          (∫ w, X 1 2 w * m + X 1 2 w * X 0 1 w ∂P) +
            ∫ w, X 1 2 w * X 0 2 w ∂P :=
        integral_add hsum (hXX 1 2 0 2)
      _ = 2 * m ^ 2 + b := by
        rw [integral_add ((hXi 1 2).mul_const m) (hXX 1 2 0 1),
          integral_mul_const, hmean12, hcross₁, hcross₂]
        ring
  have hdisjoint :
      (∫ w, X 1 2 w * X 0 3 w ∂P) = (2 * m ^ 2 + b) / 3 := by
    rw [hlin₃] at hgg₃
    linarith
  change (∫ w, X 0 1 w * X 2 3 w ∂P) = (2 * m ^ 2 + b) / 3
  calc
    (∫ w, X 0 1 w * X 2 3 w ∂P) =
        ∫ w, X 1 2 w * X 0 3 w ∂P := by
      symm
      simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
        hproduct ((Equiv.swap (0 : ℕ) 1).trans (Equiv.swap (0 : ℕ) 2)) 0 1 2 3
    _ = (2 * m ^ 2 + b) / 3 := hdisjoint

/-- A uniform bound on a test function also bounds its Gibbs average. -/
private theorem overlapVariance_abs_gibbsAvg_le {S : Type} [Fintype S] [DecidableEq S]
    (H : (S → Bool) → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → S → Bool) → ℝ) (B : ℝ) (hB : ∀ σ, |f σ| ≤ B) :
    |gibbsAvg H ι f| ≤ B := by
  calc
    |gibbsAvg H ι f| ≤ gibbsAvg H ι (fun σ => |f σ|) :=
      ident_abs_gibbsAvg_le H ι f
    _ ≤ gibbsAvg H ι (fun _ => B) :=
      ident_gibbsAvg_mono H ι hB
    _ = B := ident_gibbsAvg_const H ι B

/-- Split a finite family into its first entry and its remaining entries. -/
private theorem overlapVariance_sum_fin_succ {α : Type} [Fintype α] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ) :
    (∑ v, f v) = ∑ a : α, ∑ v : Fin n → α, f (Fin.cons a v) := by
  classical
  let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, fun i => v i.succ)
      left_inv := by
        intro p
        rcases p with ⟨a, v⟩
        rfl
      right_inv := by
        intro v
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
  calc
    (∑ v, f v) = ∑ p : α × (Fin n → α), f (e p) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ a : α, ∑ v : Fin n → α, f (Fin.cons a v) := by
      exact Fintype.sum_prod_type _

/-- Pointwise factorization of the square into four replicas. -/
private theorem overlapVariance_gibbsAvg_sq {S : Type} [Fintype S] [DecidableEq S]
    (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) :
    gibbsAvg H (Fin 2) (fun σ => f (σ 0) (σ 1)) ^ 2 =
      gibbsAvg H (Fin 4) (fun σ => f (σ 0) (σ 1) * f (σ 2) (σ 3)) := by
  classical
  have h₂ :
      (∑ σ : Fin 2 → S → Bool,
        (∏ a, Real.exp (H (σ a))) * f (σ 0) (σ 1)) =
      ∑ a : S → Bool, ∑ b : S → Bool,
        (Real.exp (H a) * Real.exp (H b)) * f a b := by
    simp [overlapVariance_sum_fin_succ, Fin.prod_univ_succ, mul_assoc]
  have h₄ :
      (∑ σ : Fin 4 → S → Bool,
        (∏ a, Real.exp (H (σ a))) * (f (σ 0) (σ 1) * f (σ 2) (σ 3))) =
      ∑ a : S → Bool, ∑ b : S → Bool, ∑ c : S → Bool, ∑ d : S → Bool,
        (Real.exp (H a) * (Real.exp (H b) * (Real.exp (H c) * Real.exp (H d)))) *
          (f a b * f c d) := by
    simp [overlapVariance_sum_fin_succ, Fin.prod_univ_succ, mul_assoc] <;> rfl
  simp only [gibbsAvg, Fintype.card_fin]
  rw [h₂, h₄, div_pow]
  congr 1
  · rw [pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro d hd
    ring
  · ring

/-- The disorder average of the square of a two-replica average is a four-replica average. -/
theorem integral_gibbsAvg_sq {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (D : Finset Λ) (ψ : ℝ → ℝ) :
    ∫ g, gibbsAvg (gaussHam (kacCoeff J β) g) (Fin 2) (fun σ => ψ |overlap D (σ 0) (σ 1)|) ^ 2
        ∂stdGaussian (Λ × Λ)
      = kacMoment J β (Fin 4) fun σ =>
          ψ |overlap D (σ 0) (σ 1)| * ψ |overlap D (σ 2) (σ 3)| := by
  unfold kacMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g =>
    overlapVariance_gibbsAvg_sq (gaussHam (kacCoeff J β) g)
      (fun σ τ => ψ |overlap D σ τ|)

/-- For bounded continuous tests, the two required moment limits follow directly from
array convergence and the cascade pair identities. -/
private theorem overlapVariance_tendsto_continuous_pair_moments
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ)
    (hex : IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1))
    {J : ∀ n, Λ n → ℝ} {β : ℝ} {D : ∀ n, Finset (Λ n)}
    (h : ConvergesToCascade (p := 1) μ J β fun n _ => D n)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hb : ∃ B, ∀ x, |ψ x| ≤ B) :
    Tendsto (fun n => kacMoment (J n) β (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)) atTop
      (𝓝 (∫ t, ψ t ∂μ)) ∧
    Tendsto (fun n => kacMoment (J n) β (Fin 4)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)| *
        ψ |overlap (D n) (σ 2) (σ 3)|)) atTop
      (𝓝 ((2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3)) := by
  letI : IsProbabilityMeasure (cascadeInputLaw μ) := by
    unfold cascadeInputLaw
    infer_instance
  have hmom := cascade_pair_moments hlaw hex hψ.measurable hb
  have hF₁ : Measurable (fun U : Arr => ψ |U 0 1|) := by
    fun_prop
  have hF₂ : Measurable (fun U : Arr => ψ |U 0 1| * ψ |U 2 3|) := by
    fun_prop
  have hmap₁ :
      (∫ U, ψ |U 0 1| ∂cascadeLaw 1 μ) =
        ∫ w, ψ |cascadeArray 1 w 0 1| ∂cascadeInputLaw μ :=
    integral_map_of_stronglyMeasurable hex.meas hF₁.stronglyMeasurable
  have hmap₂ :
      (∫ U, ψ |U 0 1| * ψ |U 2 3| ∂cascadeLaw 1 μ) =
        ∫ w, ψ |cascadeArray 1 w 0 1| * ψ |cascadeArray 1 w 2 3|
          ∂cascadeInputLaw μ :=
    integral_map_of_stronglyMeasurable hex.meas hF₂.stronglyMeasurable
  constructor
  · have hlim := h 2 (fun A => ψ |A 0 0 1|) (by fun_prop)
    change Tendsto (fun n => kacMoment (J n) β (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)) atTop
      (𝓝 (∫ U, ψ |U 0 1| ∂cascadeLaw 1 μ)) at hlim
    rw [hmap₁, hmom.1] at hlim
    exact hlim
  · have hlim := h 4 (fun A => ψ |A 0 0 1| * ψ |A 0 2 3|) (by fun_prop)
    change Tendsto (fun n => kacMoment (J n) β (Fin 4)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)| *
        ψ |overlap (D n) (σ 2) (σ 3)|)) atTop
      (𝓝 (∫ U, ψ |U 0 1| * ψ |U 2 3| ∂cascadeLaw 1 μ)) at hlim
    rw [hmap₂, hmom.2] at hlim
    exact hlim

/-- Extension of the continuous pair-moment limits to bounded measurable tests that
are almost everywhere continuous within the overlap interval. -/
private theorem overlapVariance_tendsto_bounded_pair_moments
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    {J : ∀ n, Λ n → ℝ} {β : ℝ} {D : ∀ n, Finset (Λ n)}
    (hc : ∀ (φ : ℝ → ℝ), Continuous φ → (∃ B, ∀ x, |φ x| ≤ B) →
      Tendsto (fun n => kacMoment (J n) β (Fin 2)
        (fun σ => φ |overlap (D n) (σ 0) (σ 1)|)) atTop
        (𝓝 (∫ t, φ t ∂μ)) ∧
      Tendsto (fun n => kacMoment (J n) β (Fin 4)
        (fun σ => φ |overlap (D n) (σ 0) (σ 1)| *
          φ |overlap (D n) (σ 2) (σ 3)|)) atTop
        (𝓝 ((2 * (∫ t, φ t ∂μ) ^ 2 + ∫ t, φ t ^ 2 ∂μ) / 3)))
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hb : ∃ B, ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun n => kacMoment (J n) β (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)) atTop
      (𝓝 (∫ t, ψ t ∂μ)) ∧
    Tendsto (fun n => kacMoment (J n) β (Fin 4)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)| *
        ψ |overlap (D n) (σ 2) (σ 3)|)) atTop
      (𝓝 ((2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3)) :=
  tendsto_bounded_pair_moments hμ hc hψ hb hd

/-- **Theorem 1.2(b)**, (8): non-self-averaging. For every bounded Borel function `ψ` on `[0,1]`
whose discontinuity set is a null set for `μ`, the variance over the disorder of `⟨ψ(|R¹²|)⟩` tends
to a third of the variance of `ψ` under `μ`. -/
theorem tendsto_variance_overlap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hlaw : HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ)
    (hex : IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1)) {J : ∀ n, Λ n → ℝ} {β : ℝ}
    {D : ∀ n, Finset (Λ n)} (h : ConvergesToCascade (p := 1) μ J β fun n _ => D n) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hb : ∃ B, ∀ x, |ψ x| ≤ B)
    (hd : ∀ᵐ x ∂μ, ContinuousWithinAt ψ (Icc 0 1) x) :
    Tendsto (fun n => variance (fun g => gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2) fun σ =>
        ψ |overlap (D n) (σ 0) (σ 1)|) (stdGaussian (Λ n × Λ n))) atTop
      (𝓝 (1 / 3 * variance ψ μ)) := by
  have hbound : ∃ B : ℝ, ∀ n (g : Λ n × Λ n → ℝ),
      |gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2)
        (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)| ≤ B := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, fun n g => ?_⟩
    exact overlapVariance_abs_gibbsAvg_le
      (gaussHam (kacCoeff (J n) β) g) (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|) B (fun σ => hB _)
  have hmem (n : ℕ) :
      MemLp (fun g => gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2)
        (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|))
        2 (stdGaussian (Λ n × Λ n)) := by
    obtain ⟨B, hB⟩ := hbound
    refine MemLp.of_bound
      (ident_measurable_gibbsAvg (J n) β (Fin 2)
        (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)).aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall fun g => by
      simpa only [Real.norm_eq_abs] using hB n g
  have hψmem : MemLp ψ 2 μ := by
    obtain ⟨B, hB⟩ := hb
    refine MemLp.of_bound hψ.aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hB x
  have hmom := overlapVariance_tendsto_bounded_pair_moments
    (J := J) (β := β) (D := D) hμ
    (fun φ hφ hφb =>
      overlapVariance_tendsto_continuous_pair_moments hlaw hex h hφ hφb)
    hψ hb hd
  have hlim := hmom.2.sub (hmom.1.pow 2)
  have halg :
      (2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3 -
          (∫ t, ψ t ∂μ) ^ 2 =
        1 / 3 * variance ψ μ := by
    rw [variance_eq_sub hψmem]
    change
      (2 * (∫ t, ψ t ∂μ) ^ 2 + ∫ t, ψ t ^ 2 ∂μ) / 3 -
          (∫ t, ψ t ∂μ) ^ 2 =
        1 / 3 * ((∫ t, ψ t ^ 2 ∂μ) - (∫ t, ψ t ∂μ) ^ 2)
    ring
  rw [halg] at hlim
  convert hlim using 1
  funext n
  rw [variance_eq_sub (hmem n)]
  change
    (∫ g, gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2)
        (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|) ^ 2
        ∂stdGaussian (Λ n × Λ n)) -
      (kacMoment (J n) β (Fin 2)
        (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)) ^ 2 = _
  rw [integral_gibbsAvg_sq]

/-- **Theorem 1.2(b)**, last sentence: if `μ` is not a point mass, the quenched law of `|R¹²|` does
not converge weakly in probability to a deterministic measure `ν`. -/
theorem no_deterministic_limit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hlaw : HasCascadeLaw (cascadeInputLaw μ) (cascadeArray 1) μ)
    (hex : IsExchArray 1 (cascadeInputLaw μ) (cascadeArray 1)) (hnd : ∀ a, μ ≠ Measure.dirac a)
    {J : ∀ n, Λ n → ℝ} {β : ℝ} {D : ∀ n, Finset (Λ n)}
    (h : ConvergesToCascade (p := 1) μ J β fun n _ => D n) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (stdGaussian (Λ n × Λ n)).real {g | ε ≤
        |gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2) (fun σ =>
          f |overlap (D n) (σ 0) (σ 1)|) - ∫ x, f x ∂ν|}) atTop (𝓝 0) := by
  rintro ⟨ν, hν, hconv⟩
  letI : IsProbabilityMeasure ν := hν
  let ψ : ℝ → ℝ := fun x => min (max x 0) 1
  have hψc : Continuous ψ := by
    dsimp only [ψ]
    fun_prop
  have hψnonneg (x : ℝ) : 0 ≤ ψ x := by
    change 0 ≤ min (max x 0) 1
    exact le_min (le_max_right x 0) (by norm_num)
  have hψb (x : ℝ) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (hψnonneg x)]
    exact min_le_right _ _
  have hψfix (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ψ x = x := by
    change min (max x 0) 1 = x
    rw [max_eq_left hx.1, min_eq_left hx.2]
  have hψmem : MemLp ψ 2 μ := by
    refine MemLp.of_bound hψc.measurable.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hψb x
  have hvarpos : 0 < variance ψ μ := by
    by_contra hnot
    have hzero : variance ψ μ = 0 :=
      le_antisymm (le_of_not_gt hnot) (variance_nonneg ψ μ)
    have hae := ae_eq_integral_of_variance_eq_zero hψmem hzero
    let a : ℝ := ∫ x, ψ x ∂μ
    have hid : (fun x : ℝ => x) =ᵐ[μ] (fun _ => a) := by
      filter_upwards [hμ, hae] with x hx heq
      exact (hψfix x hx).symm.trans heq
    apply hnd a
    simpa using (Measure.map_congr hid)
  have hvarlim := tendsto_variance_overlap hμ hlaw hex h
    hψc.measurable ⟨1, hψb⟩
    (Filter.Eventually.of_forall fun x => hψc.continuousWithinAt)
  let f : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ψ, hψc⟩ 2 (by
      intro x y
      change dist (ψ x) (ψ y) ≤ 2
      rw [Real.dist_eq, abs_le]
      have hx := abs_le.mp (hψb x)
      have hy := abs_le.mp (hψb y)
      constructor <;> linarith)
  let X : (n : ℕ) → (Λ n × Λ n → ℝ) → ℝ :=
    fun n g => gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)
  let c : ℝ := ∫ x, ψ x ∂ν
  have hψiν : Integrable ψ ν := by
    refine Integrable.of_bound hψc.measurable.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hψb x
  have hc₀ : 0 ≤ c := by
    exact integral_nonneg hψnonneg
  have hc₁ : c ≤ 1 := by
    calc
      c ≤ ∫ _x : ℝ, (1 : ℝ) ∂ν :=
        integral_mono hψiν (integrable_const 1)
          (fun x => (abs_le.mp (hψb x)).2)
      _ = 1 := by simp
  have hXm (n : ℕ) : Measurable (X n) :=
    ident_measurable_gibbsAvg (J n) β (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|)
  have hXb (n : ℕ) (g : Λ n × Λ n → ℝ) : |X n g| ≤ 1 :=
    overlapVariance_abs_gibbsAvg_le
      (gaussHam (kacCoeff (J n) β) g) (Fin 2)
      (fun σ => ψ |overlap (D n) (σ 0) (σ 1)|) 1 (fun σ => hψb _)
  have hX₀ (n : ℕ) (g : Λ n × Λ n → ℝ) : 0 ≤ X n g := by
    calc
      0 = gibbsAvg (gaussHam (kacCoeff (J n) β) g) (Fin 2)
          (fun _ => (0 : ℝ)) :=
        (ident_gibbsAvg_const (gaussHam (kacCoeff (J n) β) g) (Fin 2) 0).symm
      _ ≤ X n g :=
        ident_gibbsAvg_mono (gaussHam (kacCoeff (J n) β) g) (Fin 2)
          (fun σ => hψnonneg _)
  have hX₁ (n : ℕ) (g : Λ n × Λ n → ℝ) : X n g ≤ 1 :=
    (le_abs_self _).trans (hXb n g)
  have hXdiff (n : ℕ) (g : Λ n × Λ n → ℝ) : |X n g - c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hX₀ n g, hX₁ n g]
  have hsqbound (x : ℝ) (hx : |x| ≤ 1) : ‖x ^ 2‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, pow_two, abs_mul, mul_one] using
      (mul_le_mul hx hx (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1))
  have hXmem (n : ℕ) : MemLp (X n) 2 (stdGaussian (Λ n × Λ n)) := by
    refine MemLp.of_bound (hXm n).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun g => by
      simpa only [Real.norm_eq_abs] using hXb n g
  let v : ℝ := 1 / 3 * variance ψ μ
  have hv : 0 < v := by
    dsimp only [v]
    positivity
  have hvlim :
      Tendsto (fun n => variance (X n) (stdGaussian (Λ n × Λ n))) atTop (𝓝 v) :=
    hvarlim
  let ε : ℝ := min 1 (v / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεv : ε ≤ v / 2 := min_le_right _ _
  have htail := hconv f ε hε
  change Tendsto
    (fun n => (stdGaussian (Λ n × Λ n)).real {g | ε ≤ |X n g - c|})
    atTop (𝓝 0) at htail
  have hvbound (n : ℕ) :
      variance (X n) (stdGaussian (Λ n × Λ n)) ≤
        ε ^ 2 + (stdGaussian (Λ n × Λ n)).real {g | ε ≤ |X n g - c|} := by
    have hXi : Integrable (X n) (stdGaussian (Λ n × Λ n)) := by
      refine Integrable.of_bound (hXm n).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun g => by
        simpa only [Real.norm_eq_abs] using hXb n g
    have hXsqmeas : Measurable (fun g => X n g ^ 2) := by
      exact (continuous_pow 2).measurable.comp (hXm n)
    have hXi₂ : Integrable (fun g => X n g ^ 2) (stdGaussian (Λ n × Λ n)) := by
      refine Integrable.of_bound hXsqmeas.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun g => hsqbound _ (hXb n g)
    have hdiffmeas : Measurable (fun g => X n g - c) :=
      (hXm n).sub measurable_const
    have hdiffsqmeas : Measurable (fun g => (X n g - c) ^ 2) := by
      exact (continuous_pow 2).measurable.comp hdiffmeas
    have hdiffi : Integrable (fun g => (X n g - c) ^ 2)
        (stdGaussian (Λ n × Λ n)) := by
      refine Integrable.of_bound hdiffsqmeas.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun g => hsqbound _ (hXdiff n g)
    have hexpand :
        (∫ g, (X n g - c) ^ 2 ∂stdGaussian (Λ n × Λ n)) =
          (∫ g, X n g ^ 2 ∂stdGaussian (Λ n × Λ n)) -
            2 * c * (∫ g, X n g ∂stdGaussian (Λ n × Λ n)) + c ^ 2 := by
      have hlinear : Integrable
          (fun g => X n g ^ 2 - (2 * c) * X n g)
          (stdGaussian (Λ n × Λ n)) := by
        convert hXi₂.sub (hXi.const_mul (2 * c)) using 1 <;>
          ext g <;> simp only [Pi.sub_apply]
      calc
        (∫ g, (X n g - c) ^ 2 ∂stdGaussian (Λ n × Λ n)) =
            ∫ g, (X n g ^ 2 - (2 * c) * X n g) + c ^ 2
              ∂stdGaussian (Λ n × Λ n) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun g => by ring
        _ = _ := by
          rw [integral_add hlinear (integrable_const _),
            integral_sub hXi₂ (hXi.const_mul (2 * c)), integral_const_mul]
          simp
    have hvcenter :
        variance (X n) (stdGaussian (Λ n × Λ n)) ≤
          ∫ g, (X n g - c) ^ 2 ∂stdGaussian (Λ n × Λ n) := by
      rw [variance_eq_sub (hXmem n), hexpand]
      change
        (∫ g, X n g ^ 2 ∂stdGaussian (Λ n × Λ n)) -
            (∫ g, X n g ∂stdGaussian (Λ n × Λ n)) ^ 2 ≤
          (∫ g, X n g ^ 2 ∂stdGaussian (Λ n × Λ n)) -
            2 * c * (∫ g, X n g ∂stdGaussian (Λ n × Λ n)) + c ^ 2
      nlinarith [sq_nonneg ((∫ g, X n g ∂stdGaussian (Λ n × Λ n)) - c)]
    let A : Set (Λ n × Λ n → ℝ) := {g | ε ≤ |X n g - c|}
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hdiffmeas)
    have hAind : Integrable (A.indicator (fun _ => (1 : ℝ)))
        (stdGaussian (Λ n × Λ n)) :=
      (integrable_const 1).indicator hA
    have hpoint (g : Λ n × Λ n → ℝ) :
        (X n g - c) ^ 2 ≤ ε ^ 2 + A.indicator (fun _ => (1 : ℝ)) g := by
      by_cases hg : g ∈ A
      · rw [Set.indicator_of_mem hg]
        have hs := hsqbound (X n g - c) (hXdiff n g)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hs
        nlinarith [sq_nonneg ε]
      · rw [Set.indicator_of_notMem hg, add_zero]
        have hlt : |X n g - c| < ε := lt_of_not_ge hg
        have hmul := mul_le_mul hlt.le hlt.le (abs_nonneg (X n g - c)) hε.le
        simpa only [← pow_two, sq_abs] using hmul
    calc
      variance (X n) (stdGaussian (Λ n × Λ n)) ≤
          ∫ g, (X n g - c) ^ 2 ∂stdGaussian (Λ n × Λ n) := hvcenter
      _ ≤ ∫ g, ε ^ 2 + A.indicator (fun _ => (1 : ℝ)) g
          ∂stdGaussian (Λ n × Λ n) :=
        integral_mono hdiffi ((integrable_const (ε ^ 2)).add hAind) hpoint
      _ = ε ^ 2 + (stdGaussian (Λ n × Λ n)).real {g | ε ≤ |X n g - c|} := by
        rw [integral_add (integrable_const (ε ^ 2)) hAind,
          integral_indicator_const 1 hA]
        simp [A]
  have hupper :
      Tendsto
        (fun n => ε ^ 2 +
          (stdGaussian (Λ n × Λ n)).real {g | ε ≤ |X n g - c|})
        atTop (𝓝 (ε ^ 2)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ε ^ 2) atTop (𝓝 (ε ^ 2))).add htail
  have hle : v ≤ ε ^ 2 :=
    le_of_tendsto_of_tendsto hvlim hupper (Filter.Eventually.of_forall hvbound)
  have hsmall : ε ^ 2 ≤ ε := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  linarith

end KacSpinGlass
