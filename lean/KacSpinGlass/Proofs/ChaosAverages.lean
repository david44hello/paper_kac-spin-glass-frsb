-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Averages for the temperature-chaos argument

* Disorder averages `E⟨f⟩` (one temperature, `ι` replicas) and cross-temperature averages are
  integrals of probability-weighted finite sums; hence they are linear and monotone in the
  observable and fix constants.
* Cubic windows of side `s ≤ L` on the torus are injective images of `{0, …, s-1}^d`.
* The tiling bound: the squared overlap on a cube of side `s` is at most twice the average of the
  squared overlaps on the `⌊s/t⌋^d` disjoint tiles of side `t`, up to `8 (d t / s)²`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Disorder averages of probability-weighted sums -/

section Weighted

variable {Ω X : Type} [Fintype X]

/-- The disorder average `∫ ∑_x P_g(x) f(x) dμ(g)`. -/
noncomputable def chaos_wE [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → X → ℝ) (f : X → ℝ) : ℝ :=
  ∫ g, ∑ x, P g x * f x ∂μ

/-- Probability weights depending continuously on the disorder. -/
def chaos_IsWeights [TopologicalSpace Ω] (P : Ω → X → ℝ) : Prop :=
  (∀ g x, 0 ≤ P g x) ∧ (∀ g, ∑ x, P g x = 1) ∧ ∀ x, Continuous fun g => P g x

theorem chaos_weight_le_one [TopologicalSpace Ω] {P : Ω → X → ℝ} (hP : chaos_IsWeights P) (g : Ω)
    (x : X) : P g x ≤ 1 := by
  rw [← hP.2.1 g]
  exact Finset.single_le_sum (fun y _ => hP.1 g y) (Finset.mem_univ x)

theorem chaos_wE_const_mul [MeasurableSpace Ω] (μ : Measure Ω) {P : Ω → X → ℝ} (c : ℝ)
    (f : X → ℝ) : chaos_wE μ P (fun x => c * f x) = c * chaos_wE μ P f := by
  unfold chaos_wE
  rw [← integral_const_mul]
  congr 1
  funext g
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem chaos_wE_const [MeasurableSpace Ω] [TopologicalSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → X → ℝ} (hP : chaos_IsWeights P) (c : ℝ) :
    chaos_wE μ P (fun _ => c) = c := by
  unfold chaos_wE
  have h : ∀ g, ∑ x, P g x * c = c := fun g => by rw [← Finset.sum_mul, hP.2.1 g, one_mul]
  simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]

variable [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {P : Ω → X → ℝ}

theorem chaos_wE_integrable (hP : chaos_IsWeights P) (f : X → ℝ) :
    Integrable (fun g => ∑ x, P g x * f x) μ := by
  refine integrable_finsetSum _ fun x _ => ?_
  refine Integrable.mul_const ?_ _
  refine Integrable.of_bound (hP.2.2 x).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hP.1 g x)]
  exact chaos_weight_le_one hP g x

theorem chaos_wE_mono (hP : chaos_IsWeights P) {f f' : X → ℝ} (h : ∀ x, f x ≤ f' x) :
    chaos_wE μ P f ≤ chaos_wE μ P f' := by
  refine integral_mono (chaos_wE_integrable μ hP f) (chaos_wE_integrable μ hP f') fun g => ?_
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hP.1 g x)

theorem chaos_wE_add (hP : chaos_IsWeights P) (f f' : X → ℝ) :
    chaos_wE μ P (fun x => f x + f' x) = chaos_wE μ P f + chaos_wE μ P f' := by
  unfold chaos_wE
  rw [← integral_add (chaos_wE_integrable μ hP f) (chaos_wE_integrable μ hP f')]
  congr 1
  funext g
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem chaos_wE_sum (hP : chaos_IsWeights P) {ι : Type} (s : Finset ι) (f : ι → X → ℝ) :
    chaos_wE μ P (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, chaos_wE μ P (f j) := by
  unfold chaos_wE
  rw [← integral_finsetSum s fun j _ => chaos_wE_integrable μ hP (f j)]
  congr 1
  funext g
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end Weighted

/-! ## Gibbs weights -/

section Gibbs

variable {S κ : Type} [Fintype S] [DecidableEq S] [Fintype κ]

theorem chaos_partition_pos (H : (S → Bool) → ℝ) : 0 < ∑ σ, Real.exp (H σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The weight of a configuration of `ι` independent replicas. -/
noncomputable def chaos_replicaWeight (H : (S → Bool) → ℝ) (ι : Type) [Fintype ι]
    (σ : ι → S → Bool) : ℝ :=
  (∏ a, Real.exp (H (σ a))) / (∑ τ, Real.exp (H τ)) ^ Fintype.card ι

theorem chaos_gibbsAvg_eq (H : (S → Bool) → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι f = ∑ σ, chaos_replicaWeight H ι σ * f σ := by
  unfold gibbsAvg chaos_replicaWeight
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem chaos_replicaWeight_isWeights (a : (S → Bool) → κ → ℝ) (ι : Type) [Fintype ι]
    [DecidableEq ι] :
    chaos_IsWeights fun (g : κ → ℝ) σ => chaos_replicaWeight (gaussHam a g) ι σ := by
  refine ⟨fun g σ => ?_, fun g => ?_, fun σ => ?_⟩
  · exact div_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (pow_nonneg (chaos_partition_pos _).le _)
  · unfold chaos_replicaWeight
    rw [← Finset.sum_div]
    have h : ∑ σ : ι → S → Bool, ∏ a', Real.exp (gaussHam a g (σ a')) =
        (∑ τ, Real.exp (gaussHam a g τ)) ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [h, div_self (pow_pos (chaos_partition_pos _) _).ne']
  · unfold chaos_replicaWeight
    refine Continuous.div (by unfold gaussHam; fun_prop) (by unfold gaussHam; fun_prop)
      fun g => (pow_pos (chaos_partition_pos _) _).ne'

/-- The weight of a pair of configurations drawn from two Gibbs measures. -/
noncomputable def chaos_crossWeight (H₁ H₂ : (S → Bool) → ℝ) (p : (S → Bool) × (S → Bool)) : ℝ :=
  Real.exp (H₁ p.1) * Real.exp (H₂ p.2) /
    ((∑ σ, Real.exp (H₁ σ)) * ∑ τ, Real.exp (H₂ τ))

theorem chaos_crossWeight_isWeights (a b : (S → Bool) → κ → ℝ) :
    chaos_IsWeights fun (g : κ → ℝ) p => chaos_crossWeight (gaussHam a g) (gaussHam b g) p := by
  refine ⟨fun g p => ?_, fun g => ?_, fun p => ?_⟩
  · exact div_nonneg (by positivity) (mul_pos (chaos_partition_pos _) (chaos_partition_pos _)).le
  · unfold chaos_crossWeight
    simp only [← Finset.sum_div, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum,
      div_self (mul_pos (chaos_partition_pos _) (chaos_partition_pos _)).ne']
  · unfold chaos_crossWeight
    refine Continuous.div (by unfold gaussHam; fun_prop) (by unfold gaussHam; fun_prop)
      fun g => (mul_pos (chaos_partition_pos _) (chaos_partition_pos _)).ne'

end Gibbs

/-! ## Moments of one temperature -/

section KacMoment

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
  (ι : Type) [Fintype ι] [DecidableEq ι]

instance chaos_stdGaussian_isProb (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdGaussian κ) :=
    by
  unfold stdGaussian; infer_instance

theorem chaos_kacMoment_eq (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι f = chaos_wE (stdGaussian (Λ × Λ))
      (fun g σ => chaos_replicaWeight (gaussHam (kacCoeff J β) g) ι σ) f := by
  unfold kacMoment chaos_wE
  simp_rw [chaos_gibbsAvg_eq]

theorem chaos_km_mono {f f' : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    kacMoment J β ι f ≤ kacMoment J β ι f' := by
  rw [chaos_kacMoment_eq, chaos_kacMoment_eq]
  exact chaos_wE_mono _ (chaos_replicaWeight_isWeights _ ι) h

theorem chaos_km_add (f f' : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => f σ + f' σ) = kacMoment J β ι f + kacMoment J β ι f' := by
  simp only [chaos_kacMoment_eq]
  exact chaos_wE_add _ (chaos_replicaWeight_isWeights _ ι) f f'

theorem chaos_km_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => c * f σ) = c * kacMoment J β ι f := by
  simp only [chaos_kacMoment_eq]
  exact chaos_wE_const_mul _ c f

theorem chaos_km_const (c : ℝ) : kacMoment J β ι (fun _ => c) = c := by
  rw [chaos_kacMoment_eq]
  exact chaos_wE_const _ (chaos_replicaWeight_isWeights _ ι) c

theorem chaos_km_sum {α : Type} (s : Finset α) (f : α → (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => ∑ j ∈ s, f j σ) = ∑ j ∈ s, kacMoment J β ι (f j) := by
  simp only [chaos_kacMoment_eq]
  exact chaos_wE_sum _ (chaos_replicaWeight_isWeights _ ι) s f

theorem chaos_km_nonneg {f : (ι → Λ → Bool) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ kacMoment J β ι f := by
  have := chaos_km_mono J β ι (f := fun _ => 0) h
  rwa [chaos_km_const] at this

/-- Bounded observables with close squares: `|E⟨a²⟩ - E⟨b²⟩| ≤ ε + E⟨(a-b)²⟩/ε`. -/
theorem chaos_km_sq_sub_le (a b : (ι → Λ → Bool) → ℝ) (ha : ∀ σ, |a σ| ≤ 1)
    (hb : ∀ σ, |b σ| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    |kacMoment J β ι (fun σ => a σ ^ 2) - kacMoment J β ι (fun σ => b σ ^ 2)| ≤
      ε + kacMoment J β ι (fun σ => (a σ - b σ) ^ 2) / ε := by
  have hpt : ∀ σ, |a σ ^ 2 - b σ ^ 2| ≤ ε + ε⁻¹ * (a σ - b σ) ^ 2 := by
    intro σ
    have h1 : |a σ ^ 2 - b σ ^ 2| ≤ 2 * |a σ - b σ| := by
      rw [show a σ ^ 2 - b σ ^ 2 = (a σ - b σ) * (a σ + b σ) by ring, abs_mul, mul_comm]
      have := abs_add_le (a σ) (b σ)
      have := ha σ
      have := hb σ
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : 2 * |a σ - b σ| ≤ ε + ε⁻¹ * (a σ - b σ) ^ 2 := by
      have hsq : 0 ≤ (|a σ - b σ| - ε) ^ 2 := sq_nonneg _
      have hab : (a σ - b σ) ^ 2 = |a σ - b σ| ^ 2 := (sq_abs _).symm
      rw [hab, ← sub_nonneg]
      have : ε + ε⁻¹ * |a σ - b σ| ^ 2 - 2 * |a σ - b σ| = ε⁻¹ * (|a σ - b σ| - ε) ^ 2 := by
        field_simp
        ring
      rw [this]
      positivity
    exact h1.trans h2
  have hup : kacMoment J β ι (fun σ => a σ ^ 2) ≤
      kacMoment J β ι (fun σ => b σ ^ 2 + (ε + ε⁻¹ * (a σ - b σ) ^ 2)) :=
    chaos_km_mono J β ι fun σ => by linarith [(abs_le.mp (hpt σ)).2]
  have hlo : kacMoment J β ι (fun σ => b σ ^ 2) ≤
      kacMoment J β ι (fun σ => a σ ^ 2 + (ε + ε⁻¹ * (a σ - b σ) ^ 2)) :=
    chaos_km_mono J β ι fun σ => by linarith [(abs_le.mp (hpt σ)).1]
  rw [chaos_km_add, chaos_km_add J β ι (fun _ => ε), chaos_km_const, chaos_km_const_mul] at hup hlo
  rw [abs_le, div_eq_inv_mul]
  constructor <;> linarith

end KacMoment

/-! ## Moments of two temperatures -/

section Cross

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β₁ β₂ : ℝ)

theorem chaos_kacCrossMoment_eq (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacCrossMoment J β₁ β₂ f = chaos_wE (stdGaussian (Λ × Λ))
      (fun g p => chaos_crossWeight (gaussHam (kacCoeff J β₁) g) (gaussHam (kacCoeff J β₂) g) p)
      (fun p => f p.1 p.2) := by
  unfold kacCrossMoment chaos_wE chaos_crossWeight
  congr 1
  funext g
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun τ _ => by ring

theorem chaos_kc_mono {f f' : (Λ → Bool) → (Λ → Bool) → ℝ} (h : ∀ σ τ, f σ τ ≤ f' σ τ) :
    kacCrossMoment J β₁ β₂ f ≤ kacCrossMoment J β₁ β₂ f' := by
  rw [chaos_kacCrossMoment_eq, chaos_kacCrossMoment_eq]
  exact chaos_wE_mono _ (chaos_crossWeight_isWeights _ _) fun p => h p.1 p.2

theorem chaos_kc_add (f f' : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacCrossMoment J β₁ β₂ (fun σ τ => f σ τ + f' σ τ) =
      kacCrossMoment J β₁ β₂ f + kacCrossMoment J β₁ β₂ f' := by
  simp only [chaos_kacCrossMoment_eq]
  exact chaos_wE_add _ (chaos_crossWeight_isWeights _ _)
      (fun p : (Λ → Bool) × (Λ → Bool) => f p.1 p.2)
    (fun p => f' p.1 p.2)

theorem chaos_kc_const_mul (c : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacCrossMoment J β₁ β₂ (fun σ τ => c * f σ τ) = c * kacCrossMoment J β₁ β₂ f := by
  simp only [chaos_kacCrossMoment_eq]
  exact chaos_wE_const_mul _ c (fun p : (Λ → Bool) × (Λ → Bool) => f p.1 p.2)

theorem chaos_kc_const (c : ℝ) : kacCrossMoment J β₁ β₂ (fun _ _ => c) = c := by
  rw [chaos_kacCrossMoment_eq]
  exact chaos_wE_const _ (chaos_crossWeight_isWeights _ _) c

theorem chaos_kc_sum {α : Type} (s : Finset α) (f : α → (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacCrossMoment J β₁ β₂ (fun σ τ => ∑ j ∈ s, f j σ τ) =
      ∑ j ∈ s, kacCrossMoment J β₁ β₂ (f j) := by
  simp only [chaos_kacCrossMoment_eq]
  exact chaos_wE_sum _ (chaos_crossWeight_isWeights _ _) s
    fun j (p : (Λ → Bool) × (Λ → Bool)) => f j p.1 p.2

theorem chaos_kc_nonneg {f : (Λ → Bool) → (Λ → Bool) → ℝ} (h : ∀ σ τ, 0 ≤ f σ τ) :
    0 ≤ kacCrossMoment J β₁ β₂ f := by
  have := chaos_kc_mono J β₁ β₂ (f := fun _ _ => 0) h
  rwa [chaos_kc_const] at this

end Cross

/-! ## Spins and window averages -/

theorem chaos_abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

theorem chaos_abs_spin_mul_le (a b : Bool) : |spin a * spin b| ≤ 1 := by
  rw [abs_mul, chaos_abs_spin, chaos_abs_spin, one_mul]

/-- The average `|D|⁻¹ ∑_{x ∈ D} q(x)` of a function over a finite window. -/
noncomputable def chaos_avg {S : Type} (D : Finset S) (q : S → ℝ) : ℝ :=
  ((D.card : ℝ))⁻¹ * ∑ x ∈ D, q x

theorem chaos_overlap_eq_avg {S : Type} (D : Finset S) (σ τ : S → Bool) :
    overlap D σ τ = chaos_avg D (fun x => spin (σ x) * spin (τ x)) := rfl

theorem chaos_abs_avg_le {S : Type} (D : Finset S) (q : S → ℝ) (hq : ∀ x, |q x| ≤ 1) :
    |chaos_avg D q| ≤ 1 := by
  unfold chaos_avg
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have h1 : |∑ x ∈ D, q x| ≤ D.card := by
    calc |∑ x ∈ D, q x| ≤ ∑ x ∈ D, |q x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ D, (1 : ℝ) := Finset.sum_le_sum fun y _ => hq y
      _ = D.card := by simp
  rcases Nat.eq_zero_or_pos D.card with h | h
  · simp [h]
  · rw [inv_mul_le_iff₀ (by exact_mod_cast h)]
    linarith

theorem chaos_abs_overlap_le {S : Type} (D : Finset S) (σ τ : S → Bool) : |overlap D σ τ| ≤ 1 :=
  chaos_abs_avg_le D _ fun _ => chaos_abs_spin_mul_le _ _

end KacSpinGlass
