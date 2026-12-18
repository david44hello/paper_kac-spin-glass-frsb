-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Local
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Translation invariance of disorder-averaged Kac statistics

The Kac coefficient `kacCoeff J β σ (x, y)` depends on the pair `(x, y)` only through `x - y`
(inside `J`) and the spins at `x` and `y`. Hence translating the configuration by `v` and the
disorder by the diagonal shift `(x, y) ↦ (x + v, y + v)` leaves the Hamiltonian unchanged. The
i.i.d. Gaussian disorder law is invariant under any permutation of the coordinates, and the
configuration sums in the Gibbs averages are invariant under the translation of configurations.
Together these give translation invariance of `kacMoment`, `kacQuenchedMoment` and
`kacCrossMoment`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-- Integrals against i.i.d. standard Gaussian disorder are invariant under a permutation of the
coordinates. -/
theorem kacShift_integral_stdGaussian_comp_equiv {κ : Type} [Fintype κ] (e : κ ≃ κ)
    (F : (κ → ℝ) → ℝ) :
    ∫ g, F (fun k => g (e k)) ∂(stdGaussian κ) = ∫ g, F g ∂(stdGaussian κ) := by
  have h := measurePreserving_arrowCongr' (fun _ : κ => gaussianReal 0 1)
    (fun _ : κ => gaussianReal 0 1) e.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  exact h.integral_comp' F

/-- The diagonal translation `(x, y) ↦ (x + v, y + v)` of ordered pairs of sites. -/
def kacShift_pairShift {Λ : Type} [AddCommGroup Λ] (v : Λ) : Λ × Λ ≃ Λ × Λ :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.addRight v)

/-- The translation `σ ↦ σ(· + v)` of spin configurations. -/
def kacShift_configShift {Λ : Type} [AddCommGroup Λ] (v : Λ) : (Λ → Bool) ≃ (Λ → Bool) where
  toFun σ x := σ (x + v)
  invFun σ x := σ (x - v)
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp

/-- The Kac Hamiltonian of the translated configuration with the diagonally shifted disorder is
the original Hamiltonian. -/
theorem kacShift_gaussHam_shift {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ) (β : ℝ)
    (v : Λ) (g : Λ × Λ → ℝ) (σ : Λ → Bool) :
    gaussHam (kacCoeff J β) (fun p => g (kacShift_pairShift v p)) (kacShift_configShift v σ) =
      gaussHam (kacCoeff J β) g σ := by
  unfold gaussHam
  refine Fintype.sum_equiv (kacShift_pairShift v) _ _ fun p => ?_
  simp [kacShift_pairShift, kacShift_configShift, kacCoeff, add_sub_add_right_eq_sub]

/-- Replica Gibbs averages transport along a bijection `π` of configurations intertwining the
Hamiltonians. -/
theorem kacShift_gibbsAvg_comp_equiv {S : Type} [Fintype S] [DecidableEq S]
    (π : (S → Bool) ≃ (S → Bool)) (H H' : (S → Bool) → ℝ) (hH : ∀ σ, H' (π σ) = H σ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => f (fun a => π (σ a))) = gibbsAvg H' ι f := by
  unfold gibbsAvg
  congr 1
  · exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => π) _ _ fun σ => by
      change _ = (∏ a, Real.exp (H' (π (σ a)))) * f (fun a => π (σ a))
      simp only [hH]
  · congr 1
    exact Fintype.sum_equiv π _ _ fun σ => by simp [hH]

/-- Two-temperature Gibbs averages transport along a bijection `π` of configurations
intertwining both Hamiltonians. -/
theorem kacShift_crossAvg_comp_equiv {S : Type} [Fintype S] [DecidableEq S]
    (π : (S → Bool) ≃ (S → Bool)) (H₁ H₁' H₂ H₂' : (S → Bool) → ℝ)
    (h₁ : ∀ σ, H₁' (π σ) = H₁ σ) (h₂ : ∀ σ, H₂' (π σ) = H₂ σ)
    (f : (S → Bool) → (S → Bool) → ℝ) :
    (∑ σ, ∑ τ, Real.exp (H₁ σ) * Real.exp (H₂ τ) * f (π σ) (π τ)) /
        ((∑ σ, Real.exp (H₁ σ)) * ∑ τ, Real.exp (H₂ τ)) =
      (∑ σ, ∑ τ, Real.exp (H₁' σ) * Real.exp (H₂' τ) * f σ τ) /
        ((∑ σ, Real.exp (H₁' σ)) * ∑ τ, Real.exp (H₂' τ)) := by
  congr 1
  · refine Fintype.sum_equiv π _ _ fun σ => ?_
    exact Fintype.sum_equiv π _ _ fun τ => by simp [h₁, h₂]
  · congr 1
    · exact Fintype.sum_equiv π _ _ fun σ => by simp [h₁]
    · exact Fintype.sum_equiv π _ _ fun σ => by simp [h₂]

/-- The Gibbs average of a translated observable is the Gibbs average of the observable for the
diagonally shifted disorder. -/
theorem kacShift_gibbsAvg_translate {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ)
    (v : Λ) (g : Λ × Λ → ℝ) :
    gibbsAvg (gaussHam (kacCoeff J β) g) ι (fun σ => f (fun a x => σ a (x + v))) =
      gibbsAvg (gaussHam (kacCoeff J β) (fun p => g (kacShift_pairShift v p))) ι f :=
  kacShift_gibbsAvg_comp_equiv (kacShift_configShift v) _ _ (kacShift_gaussHam_shift J β v g) ι f

theorem kacMoment_translate {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) (v : Λ) :
    kacMoment J β ι (fun σ => f (fun a x => σ a (x + v))) = kacMoment J β ι f := by
  unfold kacMoment
  refine Eq.trans ?_ (kacShift_integral_stdGaussian_comp_equiv (kacShift_pairShift v)
    (fun g => gibbsAvg (gaussHam (kacCoeff J β) g) ι f))
  congr 1
  funext g
  exact kacShift_gibbsAvg_translate J β ι f v g

theorem kacQuenchedMoment_translate {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Λ → Bool) → ℝ) (v : Λ) :
    kacQuenchedMoment J β r ι (fun j σ => f j (fun a x => σ a (x + v))) =
      kacQuenchedMoment J β r ι f := by
  unfold kacQuenchedMoment
  refine Eq.trans ?_ (kacShift_integral_stdGaussian_comp_equiv (kacShift_pairShift v)
    (fun g => ∏ j, gibbsAvg (gaussHam (kacCoeff J β) g) ι (f j)))
  congr 1
  funext g
  exact Finset.prod_congr rfl fun j _ => kacShift_gibbsAvg_translate J β ι (f j) v g

theorem kacCrossMoment_translate {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β₁ β₂ : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) (v : Λ) :
    kacCrossMoment J β₁ β₂ (fun σ τ => f (fun x => σ (x + v)) (fun x => τ (x + v))) =
      kacCrossMoment J β₁ β₂ f := by
  unfold kacCrossMoment
  refine Eq.trans ?_ (kacShift_integral_stdGaussian_comp_equiv (kacShift_pairShift v)
    (fun g => (∑ σ, ∑ τ, Real.exp (gaussHam (kacCoeff J β₁) g σ) *
        Real.exp (gaussHam (kacCoeff J β₂) g τ) * f σ τ) /
      ((∑ σ, Real.exp (gaussHam (kacCoeff J β₁) g σ)) *
        ∑ τ, Real.exp (gaussHam (kacCoeff J β₂) g τ))))
  congr 1
  funext g
  exact kacShift_crossAvg_comp_equiv (kacShift_configShift v) _ _ _ _
    (kacShift_gaussHam_shift J β₁ v g) (kacShift_gaussHam_shift J β₂ v g) f

end KacSpinGlass
