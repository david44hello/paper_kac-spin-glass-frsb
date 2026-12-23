-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.BondLimitArray
public import KacSpinGlass.Limit.CavityLimit

/-!
# The limit of systems with a general matrix of bonds is a cavity system on a Hilbert space

`IsBondCavityLimit W D β ψ G Q γ hY`: along `k = ψ l` the joint moments of the overlaps of `n`
replicas in the window `D k` and of their spins at a uniformly chosen site of the window converge to
`∫ T(gram v) ∏_{a ∈ A} tanh Y(v_a)` under the cavity law of the random law `G`.

`bondLim_exists_cavityLimit`: for systems with the finite-volume inputs `BondInputs` this holds
along a subsequence, for some random law `G` on the unit ball. The proof takes a weak limit of the
overlap arrays of the systems without the bonds at a site, represents it by the Dovbysh–Sudakov
theorem, and uses the one-site cavity step with `m` auxiliary replicas, first for the systems and
then for `m → ∞`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## The definition -/

section Definition

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- The joint moment of the overlaps of `n` replicas in the window and of the spins of the replicas
`a ∈ A` at a site `U`, averaged over `U` in the window. -/
noncomputable def bondWindow (W : ∀ k, Λ k → Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ) (n : ℕ)
    (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ U ∈ D k, bondMoment (W k) β (Fin n)
    fun σ => T (overlapMatrix (D k) σ) * ∏ a ∈ A, spin (σ a U)

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Along `k = ψ l` the joint moments of overlaps and spins converge to those of the cavity system
with the random law `G` of the vectors, the field `Y` and the spin means `tanh Y`. -/
def IsBondCavityLimit (W : ∀ k, Λ k → Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ) (ψ : ℕ → ℕ)
    (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) (γ : Measure Γ) {Y : E → Γ → ℝ}
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
    Tendsto (fun l => bondWindow W D β n A T (ψ l)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY))

end Definition

/-! ## The main theorem -/

section Main

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ} {Cons : Set Construction}

theorem bondLim_nonempty (h : BondInputs β Cons W D) : ∀ᶠ k in atTop, (D k).Nonempty := by
  filter_upwards [h.window.eventually_ge_atTop 1] with k hk
  refine Finset.card_pos.mp ?_
  have : (0 : ℝ) < (D k).card := zero_lt_one.trans_le hk
  exact_mod_cast this

/-- The one-site cavity step without a further observable. -/
theorem bondLim_cavity_step (h : BondInputs β Cons W D) (n : ℕ) (A : Finset (Fin n))
    (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ U ∈ D k,
      |bondMoment (W k) β (Fin n) (fun σ => T (overlapMatrix (D k) σ) * ∏ a ∈ A, spin (σ a U)) -
        bondMoment (cutSite (W k) U) β (Fin n ⊕ Fin m) (fun τ =>
          T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) *
            cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j))| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨C, hC⟩ := bond_cavity_approx h n A T hT
  refine ⟨C, fun m hm ε hε => (hC m hm ε hε).mono fun k hk U hU => ?_⟩
  have h1 := hk U hU (fun _ => 1) (fun _ => by simp) fun _ _ _ => rfl
  simpa only [mul_one] using h1

/-- The window average is close to the reduced one with `m` auxiliary replicas. -/
theorem bondLim_window_approx (h : BondInputs β Cons W D) {n : ℕ} (A : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (F : ∀ m, (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ)
    (hF : ∀ m, ∀ M ∈ corrSet (Fin n ⊕ Fin m), F m M = T (fun a b => M (.inl a) (.inl b)) *
      cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j)) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      |bondWindow W D β n A T k - bondWindowRed W D β (Fin n ⊕ Fin m) (F m) k| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨C, hC⟩ := bondLim_cavity_step h n A T hT
  refine ⟨C, fun m hm ε hε => ?_⟩
  filter_upwards [hC m hm ε hε, bondLim_nonempty h] with k hk hD
  obtain ⟨U₀, hU₀⟩ := hD
  refine window_avg_le (D k) ((abs_nonneg _).trans (hk U₀ hU₀)) fun U hU => ?_
  have h1 (τ : Fin n ⊕ Fin m → Λ k → Bool) : F m (overlapMatrix (D k) τ) =
      T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) *
        cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j) :=
    hF m _ ⟨overlapMatrix_posSemidef _ τ, fun i => overlap_self (D k) hU₀ (τ i)⟩
  simp_rw [h1]
  exact hk U hU

/-- Cutting off the test function outside `[-1, 1]` does not change the finite systems. -/
theorem bondWindow_clamp {n : ℕ} (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    bondWindow W D β n A (fun M => T (clampM M)) k = bondWindow W D β n A T k := by
  have h (σ : Fin n → Λ k → Bool) : clampM (overlapMatrix (D k) σ) = overlapMatrix (D k) σ :=
    clampM_eq fun a b => ident_abs_overlap_le (D k) (σ a) (σ b)
  unfold bondWindow
  simp_rw [h]

variable {Γ : Type*} [MeasurableSpace Γ] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- **The limit of the finite systems is a cavity system.** There is a subsequence along which the
joint moments of overlaps and spins converge to those of the cavity system of a random law `G` on
the unit ball of `E`. -/
theorem bondLim_exists_cavityLimit (hDS : DovbyshSudakov E) (h : BondInputs β Cons W D)
    (hY : IsGaussField β γ Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
        (G : Kernel Ω₀ E) (_ : IsMarkovKernel G),
        (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧ IsBondCavityLimit W D β φ G Q γ hY.meas := by
  have := hY.prob
  obtain ⟨φ, hφ, L, hL, hlim⟩ := bondLim_exists_cutArray (bondLim_nonempty h) W β
  obtain ⟨Ω₀, mΩ, Q, hQ, G, hGm, hG, rfl⟩ := hDS L hL
  refine ⟨φ, hφ, Ω₀, mΩ, Q, hQ, G, hGm, hG, fun n A T hT => ?_⟩
  obtain ⟨B, -, hB⟩ := exists_clamp_bound hT
  have hT' : Continuous fun M => T (clampM M) := hT.comp continuous_clampM
  choose F hF using fun m => exists_cavTest β n m A hT'
  obtain ⟨C, hC⟩ := bondLim_window_approx h A hT' F hF
  have h1 := tendsto_of_double
    (fun m => hlim (Fin n ⊕ Fin m) (idx n m) (idx_injective n m) (F m))
    (gramMean_tendsto G Q hY hG A hT' hB F hF)
    fun m hm ε hε => hφ.tendsto_atTop.eventually (hC m hm ε hε)
  have h2 : ∫ p, T (clampM (block n (gram p.2))) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
      ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas =
      ∫ p, T (block n (gram p.2)) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas := by
    refine integral_congr_ae ?_
    filter_upwards [cavityLaw_ball (isTiltWeight_radial β) hY.meas (ae_of_all Q hG)] with p hp
    have h3 : clampM (block n (gram p.2)) = block n (gram p.2) :=
      clampM_eq fun i j => gram_abs_le hp i j
    rw [h3]
  rw [h2] at h1
  exact h1.congr fun l => bondWindow_clamp A T _

end Main

end KacSpinGlass.Limit
