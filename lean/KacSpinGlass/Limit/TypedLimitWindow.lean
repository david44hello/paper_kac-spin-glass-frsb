-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimit
public import KacSpinGlass.Limit.TypedLimitStep

/-!
# The typed cavity step for the window averages

`tlim_window_approx`: up to `C/√m + o(1)` the finite-volume moment `typedWindow` is the window
average of the reduced moments of the test function of `n` displayed replicas of each type and of
`m` auxiliary replicas for each displayed one.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## Labels of the displayed and auxiliary replicas -/

section Labels

/-- The displayed replica `(a, i)` has the label `(a, i)`, `i < n`; its auxiliary replicas have
labels of the same type with numbers from `n` on. -/
def tlimIdx (n m : ℕ) : (Bool × Fin n) ⊕ (Bool × Fin n) × Fin m → TLabel :=
  Sum.elim (fun l => (l.1, (l.2 : ℕ))) fun p => (p.1.1, n + ((p.1.2 : ℕ) + n * (p.2 : ℕ)))

theorem tlimIdx_injective (n m : ℕ) : Function.Injective (tlimIdx n m) := by
  rintro (⟨a, i⟩ | ⟨⟨a, i⟩, j⟩) (⟨a', i'⟩ | ⟨⟨a', i'⟩, j'⟩) h <;>
    simp only [tlimIdx, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · obtain ⟨rfl, h2⟩ := h
    rw [Fin.ext h2]
  · exact absurd h.2 (by omega)
  · exact absurd h.2 (by omega)
  · obtain ⟨rfl, h2⟩ := h
    have h3 : (i : ℕ) + n * j = i' + n * j' := by omega
    have h4 := congrArg (· % n) h3
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at h4
    have hn : 0 < n := i.pos
    have h5 : (j : ℕ) = j' := Nat.eq_of_mul_eq_mul_left hn (by omega)
    rw [Fin.ext h4, Fin.ext h5]

theorem tlim_auxBeta (β : Bool → ℝ) (n m : ℕ) :
    auxBeta (fun l : Bool × Fin n => β l.1) m = fun i => β (tlimIdx n m i).1 := by
  funext i
  rcases i with i | i <;> rfl

end Labels

/-! ## One system -/

section System

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] {J : Λ → ℝ} {D : Finset Λ}
  {w x : Λ} {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {B : ℝ} {m : ℕ} (A : Finset ι)
  {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ}

/-- First step: the spins at `w` are taken out of the arrays. -/
theorem tlim_step_one {ε : ℝ} (hT : ∀ σ : ι → Λ → Bool,
      |T (fieldMatrix J x (fixAt w σ), overlapMatrix D (fixAt w σ)) -
        T (fieldMatrix J x σ, overlapMatrix D σ)| ≤ ε) (W : Λ → Λ → ℝ) :
    |typedMoment W b (fun σ => T (fieldMatrix J x σ, overlapMatrix D σ) * ∏ l ∈ A, spin (σ l w)) -
      typedMoment W b (fun σ => T (fieldMatrix J x (fixAt w σ), overlapMatrix D (fixAt w σ)) *
        ∏ l ∈ A, spin (σ l w))| ≤ ε := by
  refine tlim_moment_sub_le W b fun σ => ?_
  have hs : |∏ l ∈ A, spin (σ l w)| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun l _ => chaos_abs_spin _
  rw [← sub_mul, abs_mul, hs, mul_one, abs_sub_comm]
  exact hT σ

omit [AddCommGroup Λ] in
/-- Second step: the cavity step for a bounded function `f` that does not depend on the spins
at `w`. -/
theorem tlim_step_two {C : ℝ} {W : Λ → Λ → ℝ}
    (hC : ∀ f : (ι → Λ → Bool) → ℝ, (∀ σ, |f σ| ≤ 1) → SiteFree w f →
      |typedMoment W b (fun σ => f σ * ∏ a ∈ A, spin (σ a w)) -
        typedMoment (cutSite W w) (auxBeta b m) (fun τ =>
          f (fun a => τ (.inl a)) * typedGauss m A (cutCov W w (auxBeta b m) τ))| ≤
        C / Real.sqrt m)
    {f : (ι → Λ → Bool) → ℝ} {K : ℝ} (hK : 0 < K) (hf : ∀ σ, |f σ| ≤ K) (hfw : SiteFree w f) :
    |typedMoment W b (fun σ => f σ * ∏ a ∈ A, spin (σ a w)) -
      typedMoment (cutSite W w) (auxBeta b m) (fun τ =>
        f (fun a => τ (.inl a)) * typedGauss m A (cutCov W w (auxBeta b m) τ))| ≤
      K * C / Real.sqrt m := by
  have h1 := hC (fun σ => K⁻¹ * f σ) (fun σ => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK, mul_one]
    exact hf σ) fun σ τ h => by beta_reduce; rw [hfw σ τ h]
  simp_rw [mul_assoc, tlim_moment_const_mul] at h1
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK] at h1
  exact h1.trans_eq (by ring)

omit [Fintype ι] in
/-- The two points of the domain that are compared in the third step. -/
theorem tlim_step_points [Fintype ι] (hJ : IsCouplingProfile J) {η : ℝ} (hη : ∀ z, J z ≤ η)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (hv : ∑ y, |J (w - y) - J (x - y)| ≤ η) (hb : ∀ i, |b i| ≤ B)
    (τ : ι ⊕ ι × Fin m → Λ → Bool) :
    (((fieldMatrix J x (fixAt w fun l => τ (.inl l)),
          overlapMatrix D (fixAt w fun l => τ (.inl l))),
        Matrix.of.symm (cutCov (fun y y' => J (y - y')) w (auxBeta b m) τ)) ∈
          tlimDom ι (ι ⊕ ι × Fin m) B ∧
      ((fieldMatrix J x fun l => τ (.inl l), overlapMatrix D fun l => τ (.inl l)),
        Matrix.of.symm (tlimScale (auxBeta b m) (fieldMatrix J x τ))) ∈
          tlimDom ι (ι ⊕ ι × Fin m) B) ∧
      dist ((fieldMatrix J x (fixAt w fun l => τ (.inl l)),
          overlapMatrix D (fixAt w fun l => τ (.inl l))),
        Matrix.of.symm (cutCov (fun y y' => J (y - y')) w (auxBeta b m) τ))
        ((fieldMatrix J x fun l => τ (.inl l), overlapMatrix D fun l => τ (.inl l)),
          Matrix.of.symm (tlimScale (auxBeta b m) (fieldMatrix J x τ))) ≤
        (1 + B ^ 2) * (2 * η) := by
  have hη0 : 0 ≤ η := (hJ.1 0).trans (hη 0)
  have hb' := tlim_auxBeta_le hb m
  refine ⟨⟨⟨tlim_arrays_norm hJ _, tlim_cutCov_mem hJ hb' τ⟩, tlim_arrays_norm hJ _,
    tlim_scale_mem hb' (tlim_field_mem hJ τ)⟩, ?_⟩
  rw [Prod.dist_eq]
  refine max_le ((tlim_fix_dist hJ hη hD _).trans ?_) ((tlim_cutCov_error hJ hη hv hb' τ).trans ?_)
  · nlinarith [mul_nonneg (sq_nonneg B) hη0]
  · nlinarith

/-- The cavity step for one system, with the error terms of the three steps. -/
theorem tlim_step_bound (hJ : IsCouplingProfile J) (hw : w ∈ D) {η : ℝ} (hη : ∀ z, J z ≤ η)
    (hD : (D.card : ℝ)⁻¹ ≤ η) (hv : ∑ y, |J (w - y) - J (x - y)| ≤ η) (hb : ∀ i, |b i| ≤ B)
    {C K : ℝ} (hC : ∀ f : (ι → Λ → Bool) → ℝ, (∀ σ, |f σ| ≤ 1) → SiteFree w f →
      |typedMoment (fun y y' => J (y - y')) b (fun σ => f σ * ∏ a ∈ A, spin (σ a w)) -
        typedMoment (cutSite (fun y y' => J (y - y')) w) (auxBeta b m) (fun τ =>
          f (fun a => τ (.inl a)) *
            typedGauss m A (cutCov (fun y y' => J (y - y')) w (auxBeta b m) τ))| ≤
        C / Real.sqrt m)
    (hK : 0 < K) (hT : ∀ P ∈ Metric.closedBall 0 1, |T P| ≤ K) {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h₁ : ∀ P ∈ Metric.closedBall 0 1, ∀ P' ∈ Metric.closedBall 0 1, dist P P' < δ₁ →
      |T P - T P'| < ε₁)
    (h₂ : ∀ p ∈ tlimDom ι (ι ⊕ ι × Fin m) B, ∀ p' ∈ tlimDom ι (ι ⊕ ι × Fin m) B,
      dist p p' < δ₂ →
        |T p.1 * typedGauss m A (Matrix.of p.2) - T p'.1 * typedGauss m A (Matrix.of p'.2)| < ε₂)
    (hη₁ : 2 * η < δ₁) (hη₂ : (1 + B ^ 2) * (2 * η) < δ₂)
    {F : (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ) × (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ) → ℝ}
    (hF : ∀ P, P.1 ∈ corrSet (ι ⊕ ι × Fin m) → P.2 ∈ corrSet (ι ⊕ ι × Fin m) →
      F P = tlimTest b m A T P) :
    |typedMoment (fun y y' => J (y - y')) b
        (fun σ => T (fieldMatrix J x σ, overlapMatrix D σ) * ∏ l ∈ A, spin (σ l w)) -
      typedMoment (cutSite (fun y y' => J (y - y')) w) (auxBeta b m)
        (fun τ => F (fieldMatrix J x τ, overlapMatrix D τ))| ≤
      K * C / Real.sqrt m + (ε₁ + ε₂) := by
  have s0 (σ : ι → Λ → Bool) : |T (fieldMatrix J x (fixAt w σ), overlapMatrix D (fixAt w σ)) -
      T (fieldMatrix J x σ, overlapMatrix D σ)| ≤ ε₁ :=
    (h₁ _ (tlim_arrays_norm hJ (fixAt w σ)) _ (tlim_arrays_norm hJ σ)
      ((tlim_fix_dist hJ hη hD σ).trans_lt hη₁)).le
  have s1 := tlim_step_one (b := b) A s0 fun y y' => J (y - y')
  have s2 := tlim_step_two A hC
    (f := fun σ => T (fieldMatrix J x (fixAt w σ), overlapMatrix D (fixAt w σ))) hK
    (fun σ => hT _ (tlim_arrays_norm hJ _)) fun σ τ h => by
      beta_reduce
      rw [fixAt_eq w h]
  have s3 := tlim_moment_sub_le (cutSite (fun y y' => J (y - y')) w) (auxBeta b m)
    (f := fun τ => T (fieldMatrix J x (fixAt w fun l => τ (.inl l)),
        overlapMatrix D (fixAt w fun l => τ (.inl l))) *
      typedGauss m A (cutCov (fun y y' => J (y - y')) w (auxBeta b m) τ))
    (f' := fun τ => F (fieldMatrix J x τ, overlapMatrix D τ)) (c := ε₂) fun τ => by
      obtain ⟨⟨p1, p2⟩, p3⟩ := tlim_step_points (B := B) hJ hη hD hv hb τ
      rw [hF _ (tlim_field_mem hJ τ) (tlim_overlap_mem hw τ)]
      exact (h₂ _ p1 _ p2 (p3.trans_lt hη₂)).le
  refine ((abs_sub_le _ _ _).trans (add_le_add s1
    ((abs_sub_le _ _ _).trans (add_le_add s2 s3)))).trans_eq ?_
  ring

end System

/-! ## The window averages -/

section Window

variable {β q2 : Bool → ℝ} {Cons : Bool → Set Construction} {Λ : ℕ → Type}
  [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {J : ∀ k, Λ k → ℝ}
  {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}

theorem ChaosInputs.tlim_nonempty (h : ChaosInputs β q2 Cons J D x) :
    ∀ᶠ k in atTop, IsCouplingProfile (J k) ∧ (D k).Nonempty := by
  filter_upwards [(h.inputs false).profile, LocalInputs.nonempty (h.inputs false)] with k h1 h2
    using ⟨h1.1, h2⟩

theorem tlim_exists_bound {ι : Type} [Fintype ι] {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ}
    (hT : Continuous T) : ∃ K, 0 < K ∧ ∀ P ∈ Metric.closedBall 0 1, |T P| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall
    (0 : (ι → ι → ℝ) × (ι → ι → ℝ)) 1).exists_bound_of_continuousOn hT.continuousOn
  exact ⟨max K 1, by positivity, fun P hP => (hK P hP).trans (le_max_left _ _)⟩

theorem tlim_unif {ι : Type} [Fintype ι] {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ}
    (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ Metric.closedBall 0 1,
      ∀ P' ∈ Metric.closedBall 0 1, dist P P' < δ → |T P - T P'| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : (ι → ι → ℝ) × (ι → ι → ℝ)) 1).uniformContinuousOn_of_continuous
      hT.continuousOn) ε hε
  exact ⟨δ, hδ, fun P hP P' hP' hd => by simpa [Real.dist_eq] using h P hP P' hP' hd⟩

/-- **The typed cavity step for the window averages.** -/
theorem tlim_window_approx (h : ChaosInputs β q2 Cons J D x) {n : ℕ} (A : Finset (Bool × Fin n))
    {T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT : Continuous T)
    (F : ∀ m, TwoArr ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →ᵇ ℝ)
    (hF : ∀ m P, P.1 ∈ corrSet ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →
      P.2 ∈ corrSet ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →
        F m P = tlimTest (fun l => β l.1) m A T P) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      |typedWindow β J D x n A T k - tlimRed β J D x (fun i => (tlimIdx n m i).1) (F m) k| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun a => |β a|).bddAbove
  have hb : ∀ l : Bool × Fin n, |β l.1| ≤ B := fun l => hB ⟨l.1, rfl⟩
  obtain ⟨C, hC⟩ := typed_cavity_approx A B
  obtain ⟨K, hK, hTK⟩ := tlim_exists_bound hT
  refine ⟨K * C, fun m hm ε hε => ?_⟩
  obtain ⟨δ₁, hδ₁, u₁⟩ := tlim_unif hT (half_pos hε)
  obtain ⟨δ₂, hδ₂, u₂⟩ := tlim_prod_unif hT m A B (half_pos hε)
  have hη : ∃ η : ℝ, 0 < η ∧ 2 * η < δ₁ ∧ (1 + B ^ 2) * (2 * η) < δ₂ := by
    have hB1 : (0 : ℝ) < 1 + B ^ 2 := by positivity
    refine ⟨min (δ₁ / 4) (δ₂ / (4 * (1 + B ^ 2))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ₁ / 4) (δ₂ / (4 * (1 + B ^ 2)))]
    · have h1 := mul_le_mul_of_nonneg_left (min_le_right (δ₁ / 4) (δ₂ / (4 * (1 + B ^ 2)))) hB1.le
      have h2 : (1 + B ^ 2) * (δ₂ / (4 * (1 + B ^ 2))) = δ₂ / 4 := by field_simp
      rw [h2] at h1
      linarith
  obtain ⟨η, hη0, hη₁, hη₂⟩ := hη
  filter_upwards [(h.inputs false).profile, (h.inputs false).range η hη0,
    (h.inputs false).window.eventually_ge_atTop η⁻¹, h.vary η hη0, h.site,
    LocalInputs.nonempty (h.inputs false)] with k hJ hr hw hv hx ⟨w₀, hw₀⟩
  have hcard : ((D k).card : ℝ)⁻¹ ≤ η := inv_le_of_inv_le₀ hη0 hw
  have key (w : Λ k) (hwD : w ∈ D k) := tlim_step_bound
    (b := fun l : Bool × Fin n => β l.1) (m := m) A hJ.1 hwD hr hcard (hv w hwD _ hx) hb
    (hC _ hb m hm (Λ k) _ (bondCut_isBondMatrix_profile hJ.1) w) hK hTK u₁ u₂ hη₁ hη₂ (hF m)
  rw [add_halves, tlim_auxBeta] at key
  exact window_avg_le (D k) ((abs_nonneg _).trans (key w₀ hw₀)) key

end Window

end KacSpinGlass.Limit
