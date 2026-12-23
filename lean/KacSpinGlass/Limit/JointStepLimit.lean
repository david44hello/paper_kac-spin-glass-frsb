-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.JointStepMean
public import KacSpinGlass.Limit.JointStepWindow

/-!
# The three limits in the cavity step for joint limits

* `jstep_approx`: the moments of the full systems are close to moments of the systems without the
  bonds at the site `U k`, with `m` auxiliary replicas.
* `jstep_reduced_tendsto`: for fixed `m` these moments converge for `k → ∞`.
* `jstep_limit`: the two statements with `m → ∞`, for bounded continuous test functions.
* `jstep_clamp_integral`: under the cavity law a test function of the overlaps may be cut off
  outside `[-1, 1]`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

section Finite

variable {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
  [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {U : ∀ k, Λ k}

/-- The full systems are close to the reduced ones with `m` auxiliary replicas. -/
theorem jstep_approx (h : BondInputs β Cons W D) (hU : ∀ᶠ k in atTop, U k ∈ D k) {n : ℕ}
    (A : Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (F : ∀ m, (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ)
    (hF : ∀ m, ∀ M ∈ corrSet (Fin n ⊕ Fin m), F m M = T (fun a b => M (.inl a) (.inl b)) *
      cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j))
    {f : ∀ k, (Fin n → Λ k → Bool) → ℝ} (hf : ∀ k σ, |f k σ| ≤ 1)
    (hfU : ∀ᶠ k in atTop, SiteFree (U k) (f k)) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      |bondMoment (W k) β (Fin n)
          (fun σ => T (overlapMatrix (D k) σ) * f k σ * ∏ a ∈ A, spin (σ a (U k))) -
        bondMoment (cutSite (W k) (U k)) β (Fin n ⊕ Fin m)
          (fun τ => F m (overlapMatrix (D k) τ) * f k fun a => τ (.inl a))| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨C, hC⟩ := bond_cavity_approx h n A T hT
  refine ⟨C, fun m hm ε hε => ?_⟩
  filter_upwards [hC m hm ε hε, hU, hfU] with k hk hUk hfk
  have h1 (τ : Fin n ⊕ Fin m → Λ k → Bool) :
      F m (overlapMatrix (D k) τ) * f k (fun a => τ (.inl a)) =
        T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) * f k (fun a => τ (.inl a)) *
          cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j) := by
    rw [hF m _ ⟨overlapMatrix_posSemidef _ τ, fun i => overlap_self (D k) hUk (τ i)⟩,
      mul_right_comm]
    rfl
  simp_rw [h1]
  exact hk (U k) hUk (f k) (hf k) hfk

variable {M : Type} [Fintype M] {X : ∀ k, M → (Λ k → Bool) → ℝ} {Ω₀ E : Type*}
  [MeasurableSpace Ω₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {P : Measure Ω₀} {G : Kernel Ω₀ E} [IsMarkovKernel G] {Z : M → Ω₀ → E → ℝ}

/-- For a fixed number of auxiliary replicas the reduced moments converge. -/
theorem jstep_reduced_tendsto (hD : Tendsto (fun k => ((D k).card : ℝ)) atTop atTop)
    (hU : ∀ᶠ k in atTop, U k ∈ D k) (hX : ∀ k r σ, |X k r σ| ≤ 1)
    (hlim : HasJointLimit β (fun k => cutSite (W k) (U k)) (fun k => (D k).erase (U k)) X P G Z)
    {n : ℕ} (A : M → Finset (Fin n)) (m : ℕ) (F : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => bondMoment (cutSite (W k) (U k)) β (Fin n ⊕ Fin m) fun τ =>
        F (overlapMatrix (D k) τ) * jstepMark A fun r a => X k r (τ (.inl a))) atTop
      (𝓝 (∫ p, F (fun i j => gram p.2 (idx n m i) (idx n m j)) *
        jstepMark A (fun r a => Z r p.1 (p.2 a)) ∂sampleLaw P G)) := by
  refine jstep_window_erase hD hU (fun k => cutSite (W k) (U k)) β F.continuous
    (f := fun k (τ : Fin n ⊕ Fin m → Λ k → Bool) => jstepMark A fun r a => X k r (τ (.inl a)))
    (fun k τ => jstepMark_abs_le A fun r a => hX k r _) ?_
  have hT : Continuous fun M : Fin (n + m) → Fin (n + m) → ℝ =>
      F fun i j => M (finSumFinEquiv i) (finSumFinEquiv j) := F.continuous.comp (by fun_prop)
  have h1 := hlim (n + m) (fun r => (A r).map (Fin.castAddEmb m)) _ hT
  have h2 (p : Ω₀ × (ℕ → E)) := jstepMark_castAdd m A fun r a => Z r p.1 (p.2 a)
  have h3 (k : ℕ) (σ : Fin (n + m) → Λ k → Bool) := jstepMark_castAdd m A fun r a => X k r (σ a)
  unfold jstepMark at h2 h3 ⊢
  simp_rw [h2, h3] at h1
  have h4 : (fun p : Ω₀ × (ℕ → E) => F (fun i j => gram p.2 (idx n m i) (idx n m j)) *
      ∏ r, ∏ a ∈ A r, Z r p.1 (p.2 a)) = fun p => F (fun i j =>
        block (n + m) (gram p.2) (finSumFinEquiv i) (finSumFinEquiv j)) *
          ∏ r, ∏ a ∈ A r, Z r p.1 (p.2 (Fin.castAdd m a)) := by
    funext p
    congr 2
    funext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [h4]
  refine h1.congr fun k => ?_
  rw [jstep_bondMoment_reindex _ β (finSumFinEquiv (m := n) (n := m))]
  rfl

end Finite

/-! ## The limit in the number of auxiliary replicas -/

section Double

variable {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
  [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {U : ∀ k, Λ k}
  {M : Type} [Fintype M] {X : ∀ k, M → (Λ k → Bool) → ℝ}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω₀} [IsProbabilityMeasure P] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {Z : M → Ω₀ → E → ℝ} {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- The cavity step for a bounded continuous test function of the overlaps. -/
theorem jstep_limit [SecondCountableTopology E] (h : BondInputs β Cons W D)
    (hU : ∀ᶠ k in atTop, U k ∈ D k) (hX : ∀ k r σ, |X k r σ| ≤ 1)
    (hXU : ∀ᶠ k in atTop, ∀ (r : M) (σ τ : Λ k → Bool), (∀ x, x ≠ U k → σ x = τ x) →
      X k r σ = X k r τ)
    (hG : ∀ᵐ ω ∂P, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hZm : ∀ r, Measurable fun p : Ω₀ × E => Z r p.1 p.2) (hZ : ∀ r ω v, |Z r ω v| ≤ 1)
    (hlim : HasJointLimit β (fun k => cutSite (W k) (U k)) (fun k => (D k).erase (U k)) X P G Z)
    (hY : IsGaussField β γ Y) {n : ℕ} (A : M → Finset (Fin n)) (A₀ : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {B : ℝ} (hB : ∀ M, |T M| ≤ B) :
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ => T (overlapMatrix (D k) σ) *
        jstepMark A (fun r a => X k r (σ a)) * ∏ a ∈ A₀, spin (σ a (U k))) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * jstepMark A (fun r a => Z r p.1.1 (p.2 a)) *
          ∏ a ∈ A₀, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G P γ (isTiltWeight_radial β) hY.meas)) := by
  choose F hF using fun m => exists_cavTest β n m A₀ hT
  obtain ⟨C, hC⟩ := jstep_approx h hU A₀ hT F hF
    (f := fun k (σ : Fin n → Λ k → Bool) => jstepMark A fun r a => X k r (σ a))
    (fun k σ => jstepMark_abs_le A fun r a => hX k r _)
    (hXU.mono fun k hk => jstepMark_siteFree A hk)
  exact tendsto_of_double (fun m => jstep_reduced_tendsto h.window hU hX hlim A m (F m))
    (jstep_gram_tendsto G P hY hG A₀ hT hB
      (H := fun ω v => jstepMark A fun r a => Z r ω (v a)) (jstepMark_measurable A hZm)
      (fun ω v => jstepMark_abs_le A fun r a => hZ r ω _) F hF) hC

/-- Under the cavity law a test function may be cut off outside `[-1, 1]`. -/
theorem jstep_clamp_integral [IsProbabilityMeasure γ] (hG : ∀ᵐ ω ∂P, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) {n : ℕ} (T : (Fin n → Fin n → ℝ) → ℝ)
    (K : (Ω₀ × Γ) × (ℕ → E) → ℝ) :
    ∫ p, T (clampM (block n (gram p.2))) * K p ∂cavityLaw G P γ (isTiltWeight_radial β) hY =
      ∫ p, T (block n (gram p.2)) * K p ∂cavityLaw G P γ (isTiltWeight_radial β) hY := by
  refine integral_congr_ae ?_
  filter_upwards [cavityLaw_ball (isTiltWeight_radial β) hY hG] with p hp
  have h1 : clampM (block n (gram p.2)) = block n (gram p.2) :=
    clampM_eq fun i j => gram_abs_le hp i j
  rw [h1]

end Double

end KacSpinGlass.Limit
