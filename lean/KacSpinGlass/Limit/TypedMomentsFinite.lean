-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitSystem
public import KacSpinGlass.Limit.TypedDefs

/-!
# Two temperatures: moments of one group of replicas in finite volume

* `tmom_moment_add`, `tmom_moment_const_mul`, …: `typedMoment` is linear and monotone.
* `tmom_moment_marginal`: a function of replicas of one inverse temperature `β` has the moment
  `kacMoment J β`.
* `tmom_finite_bound`: the finite-volume inequality for a construction `κ`, for replicas with
  labels `t i` of one type and signs `s i`, tested with a function of all replicas of both types.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Averages of replicas with different Hamiltonians -/

section Avg

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  (H : ι → (S → Bool) → ℝ)

/-- The average is the integral with respect to the product of the Gibbs measures. -/
theorem tmom_avg_eq (f : (ι → S → Bool) → ℝ) :
    typedAvg H f = ∫ σ, f σ ∂(Measure.pi fun i => gibbsLaw (H i)) := by
  have h (i : ι) := chaos_partition_pos (H i)
  rw [integral_fintype (Integrable.of_finite), typedAvg, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.real, Measure.pi_singleton, smul_eq_mul, mul_div_right_comm]
  congr 1
  simp_rw [gibbsLaw_singleton]
  rw [ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (h i).le)).symm

theorem tmom_avg_add (f g : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => f σ + g σ) = typedAvg H f + typedAvg H g := by
  simp_rw [tmom_avg_eq]
  exact integral_add Integrable.of_finite Integrable.of_finite

theorem tmom_avg_const_mul (c : ℝ) (f : (ι → S → Bool) → ℝ) :
    typedAvg H (fun σ => c * f σ) = c * typedAvg H f := by
  simp_rw [tmom_avg_eq]
  exact integral_const_mul c f

theorem tmom_avg_mono {f g : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    typedAvg H f ≤ typedAvg H g := by
  simp_rw [tmom_avg_eq]
  exact integral_mono Integrable.of_finite Integrable.of_finite h

theorem tmom_avg_const (c : ℝ) : typedAvg H (fun _ => c) = c := by
  rw [tmom_avg_eq]
  simp

theorem tmom_abs_avg_le (f : (ι → S → Bool) → ℝ) : |typedAvg H f| ≤ ∑ σ, |f σ| := by
  have h1 (σ : ι → S → Bool) : |f σ| ≤ ∑ σ, |f σ| :=
    Finset.single_le_sum (f := fun σ => |f σ|) (fun σ _ => abs_nonneg _) (Finset.mem_univ σ)
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← tmom_avg_const H (-∑ σ, |f σ|)]
    exact tmom_avg_mono H fun σ => neg_le_of_abs_le (h1 σ)
  · rw [← tmom_avg_const H (∑ σ, |f σ|)]
    exact tmom_avg_mono H fun σ => le_of_abs_le (h1 σ)

/-- A function of the replicas `σ (e b)`, which have all the Hamiltonian `H'`. -/
theorem tmom_avg_marginal {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) {H' : (S → Bool) → ℝ} (hH : ∀ b, H (e b) = H')
    (f : (κ → S → Bool) → ℝ) :
    typedAvg H (fun σ => f fun b => σ (e b)) = gibbsAvg H' κ f := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun i => gibbsLaw (H i)) he
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at h
  simp_rw [hH] at h
  have hm : Measurable fun (σ : ι → S → Bool) (b : κ) => σ (e b) := by fun_prop
  rw [tmom_avg_eq, ← integral_gibbsLaw_pi, ← h, integral_map hm.aemeasurable]
  exact (Measurable.of_discrete (f := f)).aestronglyMeasurable

end Avg

/-! ## Disorder averages -/

section Moment

variable {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι]
  (W : Λ → Λ → ℝ) (b : ι → ℝ)

theorem tmom_measurable_avg (f : (ι → Λ → Bool) → ℝ) :
    Measurable fun g : Λ × Λ → ℝ => typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f := by
  unfold typedAvg gaussHam
  fun_prop

theorem tmom_integrable_avg (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g : Λ × Λ → ℝ => typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f)
      (stdGaussian (Λ × Λ)) :=
  Integrable.of_bound (tmom_measurable_avg W b f).aestronglyMeasurable (∑ σ, |f σ|)
    (ae_of_all _ fun _ => tmom_abs_avg_le _ f)

theorem tmom_moment_add (f g : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f σ + g σ) = typedMoment W b f + typedMoment W b g := by
  unfold typedMoment
  simp_rw [tmom_avg_add]
  exact integral_add (tmom_integrable_avg W b f) (tmom_integrable_avg W b g)

theorem tmom_moment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => c * f σ) = c * typedMoment W b f := by
  unfold typedMoment
  simp_rw [tmom_avg_const_mul]
  exact integral_const_mul c _

theorem tmom_moment_sub (f g : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f σ - g σ) = typedMoment W b f - typedMoment W b g := by
  have h := tmom_moment_add W b f fun σ => (-1) * g σ
  rw [tmom_moment_const_mul] at h
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at h
  exact h

theorem tmom_moment_const (c : ℝ) : typedMoment W b (fun _ => c) = c := by
  unfold typedMoment
  simp_rw [tmom_avg_const]
  simp

theorem tmom_moment_sum {κ : Type} (s : Finset κ) (f : κ → (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, typedMoment W b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tmom_moment_const W b 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tmom_moment_add, ih]

theorem tmom_moment_mono {f g : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    typedMoment W b f ≤ typedMoment W b g :=
  integral_mono (tmom_integrable_avg W b f) (tmom_integrable_avg W b g) fun _ =>
    tmom_avg_mono _ h

end Moment

/-- A function of replicas with the inverse temperature `β`. -/
theorem tmom_moment_marginal {Λ ι κ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (J : Λ → ℝ) {b : ι → ℝ} {β : ℝ} {e : κ → ι}
    (he : Function.Injective e) (hb : ∀ i, b (e i) = β) (f : (κ → Λ → Bool) → ℝ) :
    typedMoment (fun y y' => J (y - y')) b (fun σ => f fun i => σ (e i)) = kacMoment J β κ f := by
  unfold typedMoment kacMoment
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact tmom_avg_marginal _ he (fun i => by rw [hb]; rfl) f

/-! ## One construction -/

section Bound

variable {Λ ι : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι]

/-- The overlaps of the replicas `t i`, with signs `s i`. -/
noncomputable def signedOverlap (D : Finset Λ) {ℓ : ℕ} (t : Fin ℓ → ι) (s : Fin ℓ → Bool)
    (σ : ι → Λ → Bool) : Fin ℓ → Fin ℓ → ℝ :=
  fun i j => spin (s i) * spin (s j) * overlapMatrix D σ (t i) (t j)

omit [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] in
theorem signedOverlap_eq (D : Finset Λ) {ℓ : ℕ} (t : Fin ℓ → ι) (s : Fin ℓ → Bool)
    (σ : ι → Λ → Bool) :
    signedOverlap D t s σ = overlapMatrix D (flipRep s fun i => σ (t i)) := by
  funext i j
  rw [overlapMatrix_flipRep]
  rfl

/-- The window average of the monomial `∏_{i ∈ B} spin (s i) σ^{t i}`. -/
noncomputable def signedAvg (D : Finset Λ) {ℓ : ℕ} (B : Finset (Fin ℓ)) (t : Fin ℓ → ι)
    (s : Fin ℓ → Bool) (σ : ι → Λ → Bool) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ w ∈ D, ∏ i ∈ B, spin (s i) * spin (σ (t i) w)

omit [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι] in
theorem signedAvg_eq (D : Finset Λ) (κ : Construction) {B : Finset (Fin κ.ℓ)}
    (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (t : Fin κ.ℓ → ι) (s : Fin κ.ℓ → Bool)
    (σ : ι → Λ → Bool) :
    signedAvg D B t s σ = monomialAvg D κ (flipRep s fun i => σ (t i)) := by
  unfold signedAvg monomialAvg
  simp_rw [hP, spin_flipRep]

/-- **The finite-volume inequality** for a test `T` of all replicas. -/
theorem tmom_finite_bound (J : Λ → ℝ) {b : ι → ℝ} {β : ℝ} (D : Finset Λ) (κ : Construction)
    {B : Finset (Fin κ.ℓ)} (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε C : ℝ} (hδ : 0 < δ)
    (hε : |ε| = 1) {t : Fin κ.ℓ → ι} (ht : Function.Injective t) (hb : ∀ i, b (t i) = β)
    (s : Fin κ.ℓ → Bool) {T : (ι → Λ → Bool) → ℝ} (hT0 : ∀ σ, 0 ≤ T σ) (hTC : ∀ σ, T σ ≤ C) :
    ε * typedMoment (fun y y' => J (y - y')) b (fun σ => T σ *
          cutM η κ.M (signedOverlap D t s σ) * signedAvg D B t s σ) -
        (ε * κ.c + δ) * typedMoment (fun y y' => J (y - y')) b (fun σ => T σ *
          cutM η κ.M (signedOverlap D t s σ)) ≤
      C * (1 + |κ.c|) * kacMoment J β (Fin κ.ℓ) (deviation D κ η δ) := by
  rw [← kacMoment_flipRep J β s, ← tmom_moment_marginal J ht hb, ← tmom_moment_const_mul,
    ← tmom_moment_const_mul, ← tmom_moment_const_mul, ← tmom_moment_sub]
  refine tmom_moment_mono _ _ fun σ => ?_
  rw [signedAvg_eq D κ hP, signedOverlap_eq]
  refine le_trans (le_of_eq ?_) (finite_group_bound D κ hP (η := η) hδ hε (hT0 σ) (hTC σ)
    (flipRep s fun i => σ (t i)))
  ring

end Bound

/-! ## The window moments -/

section Window

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {β : Bool → ℝ} {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}

/-- The window moment of a monomial, with the average over the sites inside. -/
theorem tmom_window_eq {n : ℕ} (A : Finset (Bool × Fin n))
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ) (k : ℕ) :
    typedWindow β J D x n A T k =
      typedMoment (fun y y' => J k (y - y')) (fun l : Bool × Fin n => β l.1) fun σ =>
        T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) *
          (((D k).card : ℝ)⁻¹ * ∑ w ∈ D k, ∏ l ∈ A, spin (σ l w)) := by
  unfold typedWindow
  rw [← tmom_moment_sum, ← tmom_moment_const_mul]
  congr 1
  funext σ
  rw [← Finset.mul_sum]
  ring

theorem tmom_window_empty {k : ℕ} (hD : (D k).Nonempty) {n : ℕ}
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ) :
    typedWindow β J D x n ∅ T k =
      typedMoment (fun y y' => J k (y - y')) (fun l : Bool × Fin n => β l.1) fun σ =>
        T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) := by
  have h : ((D k).card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  rw [tmom_window_eq]
  simp [h]

/-- The window moment of the monomial of the labels `t i`, `i ∈ B`, with signs. -/
theorem tmom_window_map {n ℓ : ℕ} (B : Finset (Fin ℓ)) (t : Fin ℓ ↪ Bool × Fin n)
    (s : Fin ℓ → Bool)
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ) (k : ℕ) :
    (∏ i ∈ B, spin (s i)) * typedWindow β J D x n (B.map t) T k =
      typedMoment (fun y y' => J k (y - y')) (fun l : Bool × Fin n => β l.1) fun σ =>
        T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) * signedAvg (D k) B t s σ := by
  rw [tmom_window_eq, ← tmom_moment_const_mul]
  congr 1
  funext σ
  unfold signedAvg
  simp_rw [Finset.prod_map, Finset.prod_mul_distrib, ← Finset.mul_sum]
  ring

end Window

end KacSpinGlass.Limit
