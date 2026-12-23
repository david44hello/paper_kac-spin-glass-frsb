-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import KacSpinGlass.Limit.CavityLimit

/-!
# Finite systems in the cavity step for joint limits

* `jstep_bondMoment_reindex`: relabelling the replicas does not change a moment.
* `jstep_bondMoment_sub_le`: observables that differ by at most `c` have moments that differ by at
  most `c`.
* `jstep_overlap_erase`: removing one site from the window changes the overlap by at most `2 / |D|`.
* `jstep_window_erase`: so the moments of a continuous function of the overlaps, times a bounded
  factor, in the windows with and without one site have the same limit.
* `jstepMark`: the product of the marks of the displayed replicas.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## Moments of one system -/

section Moment

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ) {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem jstep_bondMoment_reindex (e : ι ≃ κ) (f : (ι → Λ → Bool) → ℝ) :
    bondMoment W β ι f = bondMoment W β κ fun σ => f fun i => σ (e i) := by
  unfold bondMoment
  simp_rw [ident_gibbsAvg_reindex _ ι e f]

theorem jstep_integrable_gibbsAvg (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g => gibbsAvg (gaussHam (bondCoeff W β) g) ι f) (stdGaussian (Λ × Λ)) := by
  have hm : ∀ σ, Measurable fun g : Λ × Λ → ℝ => gaussHam (bondCoeff W β) g σ := fun σ =>
    Finset.measurable_fun_sum _ fun p _ => (measurable_pi_apply p).const_mul _
  exact Integrable.of_bound (measurable_gibbsAvg hm f).aestronglyMeasurable (∑ σ, |f σ|)
    (ae_of_all _ fun g => ident_abs_gibbsAvg_le_sum _ ι f)

theorem jstep_gibbsAvg_sub_le (H : (Λ → Bool) → ℝ) {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, |f σ - f' σ| ≤ c) : |gibbsAvg H ι f - gibbsAvg H ι f'| ≤ c := by
  have h1 : gibbsAvg H ι f = gibbsAvg H ι (fun σ => f σ - f' σ) + gibbsAvg H ι f' := by
    rw [← ident_gibbsAvg_add]
    simp
  rw [h1, add_sub_cancel_right]
  exact gibbsAvg_abs_le H h

theorem jstep_bondMoment_sub_le {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, |f σ - f' σ| ≤ c) : |bondMoment W β ι f - bondMoment W β ι f'| ≤ c := by
  unfold bondMoment
  rw [← integral_sub (jstep_integrable_gibbsAvg W β f) (jstep_integrable_gibbsAvg W β f'),
    ← Real.norm_eq_abs]
  have h1 := norm_integral_le_of_norm_le_const (μ := stdGaussian (Λ × Λ)) (C := c)
    (f := fun g => gibbsAvg (gaussHam (bondCoeff W β) g) ι f -
      gibbsAvg (gaussHam (bondCoeff W β) g) ι f')
    (ae_of_all _ fun g => jstep_gibbsAvg_sub_le _ h)
  simpa using h1

end Moment

/-! ## A window without one site -/

section Erase

variable {S : Type} [DecidableEq S]

theorem jstep_overlap_erase_eq {D : Finset S} {x : S} (hx : x ∈ D) (σ τ : S → Bool) :
    overlap D σ τ - overlap (D.erase x) σ τ =
      (D.card : ℝ)⁻¹ * (spin (σ x) * spin (τ x) - overlap (D.erase x) σ τ) := by
  have hD : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have h1 : ((D.erase x).card : ℝ) = D.card - 1 := by
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
  have h2 : ∑ y ∈ D.erase x, spin (σ y) * spin (τ y) =
      (D.card - 1) * overlap (D.erase x) σ τ := by
    rw [overlap, h1]
    rcases eq_or_ne ((D.card : ℝ) - 1) 0 with h0 | h0
    · have h3 : D.erase x = ∅ := by
        rw [← Finset.card_eq_zero]
        exact_mod_cast h1.trans h0
      simp [h3]
    · rw [mul_inv_cancel_left₀ h0]
  have h4 : overlap D σ τ = (D.card : ℝ)⁻¹ *
      (spin (σ x) * spin (τ x) + (D.card - 1) * overlap (D.erase x) σ τ) := by
    rw [← h2, Finset.add_sum_erase D (fun y => spin (σ y) * spin (τ y)) hx, overlap]
  rw [h4]
  field_simp
  ring

/-- Removing one site from the window changes the overlap by at most `2 / |D|`. -/
theorem jstep_overlap_erase {D : Finset S} {x : S} (hx : x ∈ D) (σ τ : S → Bool) :
    |overlap D σ τ - overlap (D.erase x) σ τ| ≤ 2 / D.card := by
  rw [jstep_overlap_erase_eq hx, abs_mul, abs_inv, Nat.abs_cast, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  have h1 := ident_abs_spin_mul (σ x) (τ x)
  have h2 := ident_abs_overlap_le (D.erase x) σ τ
  linarith

theorem jstep_overlapMatrix_erase {ι : Type} [Fintype ι] {D : Finset S} {x : S} (hx : x ∈ D)
    (σ : ι → S → Bool) :
    dist (overlapMatrix D σ) (overlapMatrix (D.erase x) σ) ≤ 2 / D.card := by
  have h0 : (0 : ℝ) ≤ 2 / D.card := by positivity
  refine (dist_pi_le_iff h0).mpr fun a => (dist_pi_le_iff h0).mpr fun b => ?_
  rw [Real.dist_eq]
  exact jstep_overlap_erase hx (σ a) (σ b)

omit [DecidableEq S] in
theorem jstep_overlapMatrix_mem {ι : Type} [Fintype ι] (D : Finset S) (σ : ι → S → Bool) :
    overlapMatrix D σ ∈ Metric.closedBall (0 : ι → ι → ℝ) 1 :=
  mem_closedBall_zero_iff.mpr (ident_norm_le2 _ fun a b => ident_abs_overlap_le D (σ a) (σ b))

/-- A continuous function of the overlaps changes little when one site of a large window is
removed. -/
theorem jstep_test_erase {ι : Type} [Fintype ι] {F : (ι → ι → ℝ) → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ (S : Type) [DecidableEq S] (D : Finset S), N ≤ D.card → ∀ x ∈ D,
      ∀ σ : ι → S → Bool, |F (overlapMatrix D σ) - F (overlapMatrix (D.erase x) σ)| ≤ ε := by
  have hu := (isCompact_closedBall (0 : ι → ι → ℝ) 1).uniformContinuousOn_of_continuous
    hF.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨2 / δ + 1, fun S _ D hD x hx σ => ?_⟩
  have hc : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have h1 : 2 / (D.card : ℝ) < δ := by
    rw [div_lt_iff₀ hc, mul_comm, ← div_lt_iff₀ hδ]
    linarith
  exact (h _ (jstep_overlapMatrix_mem D σ) _ (jstep_overlapMatrix_mem _ σ)
    ((jstep_overlapMatrix_erase hx σ).trans_lt h1)).le

end Erase

/-! ## Sequences of windows -/

section Window

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- Moments in the windows without the site `U k` and in the full windows have the same limit. -/
theorem jstep_window_erase {D : ∀ k, Finset (Λ k)}
    (hD : Tendsto (fun k => ((D k).card : ℝ)) atTop atTop) {U : ∀ k, Λ k}
    (hU : ∀ᶠ k in atTop, U k ∈ D k) (W : ∀ k, Λ k → Λ k → ℝ) (β : ℝ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {F : (ι → ι → ℝ) → ℝ} (hF : Continuous F) {f : ∀ k, (ι → Λ k → Bool) → ℝ}
    (hf : ∀ k σ, |f k σ| ≤ 1) {I : ℝ}
    (h : Tendsto (fun k => bondMoment (W k) β ι fun σ =>
      F (overlapMatrix ((D k).erase (U k)) σ) * f k σ) atTop (𝓝 I)) :
    Tendsto (fun k => bondMoment (W k) β ι fun σ => F (overlapMatrix (D k) σ) * f k σ) atTop
      (𝓝 I) := by
  refine h.congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := jstep_test_erase hF (half_pos hε)
  filter_upwards [hU, hD.eventually_ge_atTop N] with k hk hk'
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  refine (jstep_bondMoment_sub_le (W k) β (c := ε / 2) fun σ => ?_).trans_lt (half_lt_self hε)
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf k σ)).trans (hN (Λ k) (D k) hk' (U k) hk σ)

end Window

/-! ## Products of marks -/

section Marks

variable {M : Type} [Fintype M]

/-- The product of the numbers `x r a` over the replicas `a ∈ A r` with the mark `r`. -/
def jstepMark {n : ℕ} (A : M → Finset (Fin n)) (x : M → Fin n → ℝ) : ℝ :=
  ∏ r, ∏ a ∈ A r, x r a

theorem jstepMark_abs_le {n : ℕ} (A : M → Finset (Fin n)) {x : M → Fin n → ℝ}
    (h : ∀ r a, |x r a| ≤ 1) : |jstepMark A x| ≤ 1 := by
  unfold jstepMark
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun r _ => ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => h r a

/-- The marks of the displayed replicas among `n + m` replicas. -/
theorem jstepMark_castAdd {n : ℕ} (m : ℕ) (A : M → Finset (Fin n)) (x : M → Fin (n + m) → ℝ) :
    jstepMark (fun r => (A r).map (Fin.castAddEmb m)) x =
      jstepMark A fun r a => x r (Fin.castAdd m a) := by
  unfold jstepMark
  simp only [Finset.prod_map, Fin.coe_castAddEmb]

theorem jstepMark_option {n : ℕ} (A : Option M → Finset (Fin n)) (x : Option M → Fin n → ℝ) :
    ∏ r, ∏ a ∈ A r, x r a =
      jstepMark (fun r => A (some r)) (fun r => x (some r)) * ∏ a ∈ A none, x none a := by
  rw [Fintype.prod_option, mul_comm]
  rfl

theorem jstepMark_siteFree {Λ : Type} {n : ℕ} (A : M → Finset (Fin n)) {U : Λ}
    {X : M → (Λ → Bool) → ℝ}
    (hX : ∀ r (σ τ : Λ → Bool), (∀ x, x ≠ U → σ x = τ x) → X r σ = X r τ) :
    SiteFree U fun σ : Fin n → Λ → Bool => jstepMark A fun r a => X r (σ a) := by
  intro σ τ h
  unfold jstepMark
  exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun a _ => hX r _ _ (h a)

theorem jstepMark_measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    (A : M → Finset (Fin n)) {Z : M → Ω → E → ℝ}
    (hZ : ∀ r, Measurable fun p : Ω × E => Z r p.1 p.2) :
    Measurable fun p : Ω × (Fin n → E) => jstepMark A fun r a => Z r p.1 (p.2 a) := by
  unfold jstepMark
  refine Finset.measurable_fun_prod _ fun r _ => Finset.measurable_fun_prod _ fun a _ => ?_
  exact (hZ r).comp (g := fun p : Ω × E => Z r p.1 p.2)
    (f := fun p : Ω × (Fin n → E) => (p.1, p.2 a)) (by fun_prop)

end Marks

end KacSpinGlass.Limit
