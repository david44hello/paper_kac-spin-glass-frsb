-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Independent block Hamiltonians

Partitioning the sites by an equivalence makes the factorization of the partition
function exact even when the blocks have different cardinalities. The disorder of a
block is a coordinate projection of a single product Gaussian.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Block

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]

theorem disorder_map (j : κ → ι) (hj : Function.Injective j) :
    MeasurePreserving (fun g : ι → ℝ => fun k => g (j k)) (stdGaussian ι) (stdGaussian κ) := by
  unfold stdGaussian
  refine ⟨by fun_prop, ?_⟩
  have hi : iIndepFun (fun i (g : ι → ℝ) => g i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply
      (j k)).aemeasurable)).mp
    (hi.precomp hj)
  refine hm.trans ?_
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) (j k)).map_eq

noncomputable def logZ (a : (S → Bool) → ι → ℝ) (g : ι → ℝ) :=
  Real.log (∑ σ, Real.exp (gaussHam a g σ))

theorem logZ_integrable (a : (S → Bool) → ι → ℝ) :
    Integrable (logZ a) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have hcoord (i : ι) : Integrable (fun g : ι → ℝ => g i) (stdGaussian ι) := by
    exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp
      measurable_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable (by simp))
  have hham (σ : S → Bool) : Integrable (fun g => |gaussHam a g σ|) (stdGaussian ι) := by
    unfold gaussHam
    exact (integrable_finsetSum _ (fun i _ => (hcoord i).const_mul (a σ i))).abs
  let N : ℝ := Fintype.card (S → Bool)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := S → Bool)
  have hsum := integrable_finsetSum Finset.univ (fun σ _ => hham σ)
  refine (hsum.add (integrable_const (Real.log N))).mono' ?_ (ae_of_all _ fun g => ?_)
  · unfold logZ gaussHam
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  let M := ∑ σ, |gaussHam a g σ|
  have hM (σ : S → Bool) : |gaussHam a g σ| ≤ M :=
    Finset.single_le_sum (f := fun τ => |gaussHam a g τ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)
  have hZ : 0 < ∑ σ, Real.exp (gaussHam a g σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.norm_eq_abs]
  change |Real.log _| ≤ M + Real.log N
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Real.exp_le_exp, Real.exp_log hZ]
    let τ : S → Bool := fun _ => false
    exact le_trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hM τ)).1, Real.log_nonneg hN] :
        -(M + Real.log N) ≤ gaussHam a g τ))
      (Finset.single_le_sum (f := fun σ => Real.exp (gaussHam a g σ))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ τ))
  · rw [Real.log_le_iff_le_exp hZ, Real.exp_add, Real.exp_log (by linarith : 0 < N)]
    calc
      _ ≤ ∑ _σ : S → Bool, Real.exp M :=
        Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (hM σ)).2
      _ = Real.exp M * N := by simp [N, mul_comm]

variable {B : Type} [Fintype B] [DecidableEq B] (n : B → ℕ)
    (e : (Σ b, Fin (n b)) ≃ S) (β : ℝ)

/-- The block SK system uses one independent disorder coordinate per unordered
pair of distinct sites in a common block. -/
noncomputable def coeff (σ : S → Bool) (p : Σ b, SKPairs (n b)) : ℝ :=
  skCoeff (n p.1) β (fun i => σ (e ⟨p.1, i⟩)) p.2

theorem logZ_eq (g : (Σ b, SKPairs (n b)) → ℝ) :
    logZ (coeff n e β) g =
      ∑ b, logZ (skCoeff (n b) β) (fun p => g ⟨b, p⟩) := by
  let F := fun b (σ : Fin (n b) → Bool) =>
    Real.exp (gaussHam (skCoeff (n b) β) (fun p => g ⟨b, p⟩) σ)
  have hpos (b : B) : 0 < ∑ σ, F b σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hfactor : ∑ σ, Real.exp (gaussHam (coeff n e β) g σ) =
      ∏ b, ∑ σ, F b σ := by
    rw [Fintype.prod_sum F]
    let tabs : (S → Bool) ≃ ((b : B) → Fin (n b) → Bool) :=
      (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.piCurry fun _ _ => Bool)
    apply Fintype.sum_equiv tabs
    intro σ
    unfold gaussHam
    rw [Fintype.sum_sigma, Real.exp_sum]
    rfl
  unfold logZ
  rw [hfactor, Real.log_prod (fun b _ => (hpos b).ne')]

theorem energy_eq :
    freeEnergy (coeff n e β) = ∑ b, freeEnergy (skCoeff (n b) β) := by
  let proj := fun b (g : (Σ b, SKPairs (n b)) → ℝ) (p : SKPairs (n b)) => g ⟨b, p⟩
  have hproj (b : B) : MeasurePreserving (proj b)
      (stdGaussian (Σ b, SKPairs (n b))) (stdGaussian (SKPairs (n b))) :=
    disorder_map (Sigma.mk b) (by intro x y h; simpa using h)
  have hZ (b : B) := logZ_integrable (skCoeff (n b) β)
  change (∫ g, logZ (coeff n e β) g ∂(stdGaussian _)) = _
  simp_rw [logZ_eq]
  refine (integral_finsetSum Finset.univ (fun b _ =>
    ((hproj b).integrable_comp (hZ b).aestronglyMeasurable).mpr (hZ b))).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∫ g, logZ (skCoeff (n b) β) (proj b g) ∂(stdGaussian _)) =
    ∫ g, logZ (skCoeff (n b) β) g ∂(stdGaussian _)
  have hm := (hZ b).aestronglyMeasurable
  rw [← (hproj b).map_eq] at hm ⊢
  exact (integral_map (hproj b).measurable.aemeasurable hm).symm

end Block
end KacSpinGlass
