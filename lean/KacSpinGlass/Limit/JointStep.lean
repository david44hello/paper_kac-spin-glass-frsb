-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondApprox
public import KacSpinGlass.Limit.CavityLimitGram
public import KacSpinGlass.Limit.JointStepLimit

/-!
# Restoring one site: from the joint limit of the reduced systems to the one of the full systems
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-- **The cavity step for joint limits.** Let the systems without the bonds at the site `U k` have a
joint limit of the overlaps in the windows without `U k` and of finitely many marks that do not
depend on the spin at `U k`. Then the full systems have a joint limit: the random law is
reweighted, `Ĝ(dv) = a₀(v) cosh(Y(v)) G(dv) / Z`, the old marks keep their conditional means, and
the new mark, the spin at `U k`, has the conditional mean `tanh Y(v)`. -/
theorem HasJointLimit.step {β : ℝ} {Cons : Set Construction} {Λ : ℕ → Type} [∀ k, Fintype (Λ k)]
    [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)}
    (h : BondInputs β Cons W D) {U : ∀ k, Λ k} (hU : ∀ᶠ k in atTop, U k ∈ D k)
    {M : Type} [Fintype M] {X : ∀ k, M → (Λ k → Bool) → ℝ} (hX : ∀ k r σ, |X k r σ| ≤ 1)
    (hXU : ∀ᶠ k in atTop, ∀ (r : M) (σ τ : Λ k → Bool), (∀ x, x ≠ U k → σ x = τ x) →
      X k r σ = X k r τ)
    {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : ∀ᵐ ω ∂P, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {Z : M → Ω₀ → E → ℝ}
    (hZm : ∀ r, Measurable fun p : Ω₀ × E => Z r p.1 p.2) (hZ : ∀ r ω v, |Z r ω v| ≤ 1)
    (hlim : HasJointLimit β (fun k => cutSite (W k) (U k)) (fun k => (D k).erase (U k)) X P G Z)
    {γ : Measure Γ} {Y : E → Γ → ℝ} (hY : IsGaussField β γ Y) :
    haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY.meas
    HasJointLimit (M := Option M) β W D
      (fun k r σ => r.elim (spin (σ (U k))) fun r => X k r σ) (P.prod γ)
      (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY.meas)
      (fun r q v => r.elim (Real.tanh (Y v q.2)) fun r => Z r q.1 v) := by
  have := hY.prob
  intro n A T hT
  obtain ⟨B, -, hB⟩ := exists_clamp_bound hT
  have h1 := jstep_limit h hU hX hXU hG hZm hZ hlim hY (fun r => A (some r)) (A none)
    (T := fun N => T (clampM N)) (hT.comp continuous_clampM) hB
  simp_rw [mul_assoc] at h1
  rw [jstep_clamp_integral hG hY.meas T fun p =>
    jstepMark (fun r => A (some r)) (fun r a => Z r p.1.1 (p.2 a)) *
      ∏ a ∈ A none, Real.tanh (Y (p.2 a) p.1.2)] at h1
  simp_rw [jstepMark_option]
  refine h1.congr fun k => ?_
  have h2 (σ : Fin n → Λ k → Bool) : clampM (overlapMatrix (D k) σ) = overlapMatrix (D k) σ :=
    clampM_eq fun a b => ident_abs_overlap_le (D k) (σ a) (σ b)
  simp_rw [h2]
  rfl

end KacSpinGlass.Limit
