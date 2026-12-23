-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapMass

/-!
# Differentiation of replica weights
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory Response Filter Topology

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}

noncomputable def changeWeight (H V : (S → Bool) → ℝ) (s : Tuple S k) : ℝ :=
  ∑ i, ∑ τ, weight H (Fin.cons τ s : Tuple S (k+1)) * (V (s i) - V τ)

theorem weight_deriv {x : ℝ} {H : ℝ → (S → Bool) → ℝ} {V : (S → Bool) → ℝ}
    (s : Tuple S k) (hd : ∀ σ, HasDerivAt (fun t => H t σ) (V σ) x) :
    HasDerivAt (fun t => weight (H t) s) (changeWeight (H x) V s) x := by
  let p := prob (H x)
  have hσ (σ) : HasDerivAt (fun t => prob (H t) σ)
      (∑ τ, p σ * p τ * (V σ - V τ)) x := by
    have hu := (hd σ).exp.div (HasDerivAt.fun_sum (u := Finset.univ)
      fun τ _ => (hd τ).exp) (Z_pos (H x)).ne'
    convert hu using 1
    · rfl
    change _ = (_ * Z (H x) - _ * _) / Z (H x) ^ 2
    conv_rhs => lhs; lhs; rhs; unfold Z
    simp only [p, prob, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hσ (s i)
  convert h using 1
  · rfl
  unfold changeWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he := Finset.mul_prod_erase Finset.univ (fun j => p (s j)) (Finset.mem_univ i)
  rw [weight_cons]
  change (p τ * (∏ j, p (s j))) * _ = _
  rw [← he]
  unfold p
  ring

theorem weight_cont {a : ℝ → (S → Bool) → ι → ℝ}
    (ha : ∀ σ i, Continuous (fun t => a t σ i)) (s : Tuple S k) :
    Continuous (fun t => mass (a t) s) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine continuousAt_of_dominated (F := fun t g => weight (gaussHam (a t) g) s)
    (Eventually.of_forall fun _ => (weight_int _ _).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun g => ?_)
    (integrable_const (1 : ℝ)) (ae_of_all _ fun g => ?_)
  · rw [Real.norm_of_nonneg (weight_pos _ _).le]
    exact weight_le _ _
  · have hh (σ) : Continuous (fun t => gaussHam (a t) g σ) :=
      continuous_finsetSum _ fun i _ => (ha σ i).mul continuous_const
    refine (continuous_finsetProd _ fun i _ => ?_).continuousAt
    exact (Real.continuous_exp.comp (hh (s i))).div (continuous_finsetSum _ fun σ _ =>
        Real.continuous_exp.comp (hh σ))
      (fun _ => (Z_pos _).ne')

theorem change_bound (H V : (S → Bool) → ℝ) (s : Tuple S k) (M : ℝ)
    (h : ∀ σ, |V σ| ≤ M) :
    ‖changeWeight H V s‖ ≤ ∑ _i : Fin k, ∑ _τ : S → Bool, (M + M) := by
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [abs_mul, abs_of_pos (weight_pos _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le _ _)).trans
    ((abs_sub _ _).trans (add_le_add (h _) (h _)))

private theorem envelope {v : ℝ → (S → Bool) → ι → ℝ} {t : ℝ}
    (hv : ∀ σ i, ContinuousAt (fun x => v x σ i) t) :
    ∃ M : (ι → ℝ) → ℝ, Integrable M (stdGaussian ι) ∧
      ∀ᶠ x in 𝓝 t, ∀ g σ, |gaussHam (v x) g σ| ≤ M g := by
  let B := fun σ i => |v t σ i| + 1
  let M := fun g : ι → ℝ => ∑ σ, ∑ i, B σ i * |g i|
  refine ⟨M, integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun i _ =>
    (coord i).abs.const_mul (B σ i), ?_⟩
  have hb : ∀ᶠ x in 𝓝 t, ∀ σ i, |v x σ i| < B σ i :=
    eventually_all.mpr fun σ => eventually_all.mpr fun i =>
      (hv σ i).abs.eventually (gt_mem_nhds (by unfold B; linarith))
  filter_upwards [hb] with x hx
  intro g σ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx σ i).le (abs_nonneg (g i)))).trans
      (Finset.single_le_sum (f := fun τ => ∑ i, B τ i * |g i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold B; positivity) (Finset.mem_univ σ))

theorem change_int (a b : (S → Bool) → ι → ℝ) (s : Tuple S k) :
    Integrable (fun g => changeWeight (gaussHam a g) (gaussHam b g) s) (stdGaussian ι) := by
  have h (σ : S → Bool) : Integrable (fun g => gaussHam b g σ) (stdGaussian ι) :=
    integrable_finsetSum _ fun i _ => (coord i).const_mul _
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun τ _ =>
    ((h (s i)).sub (h τ)).bdd_mul (weight_int _ _).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le _ _)

theorem mass_deriv {a v : ℝ → (S → Bool) → ι → ℝ} {t : ℝ} (s : Tuple S k)
    (hv : ∀ σ i, ContinuousAt (fun x => v x σ i) t)
    (hd : ∀ᶠ x in 𝓝 t, ∀ σ i, HasDerivAt (fun y => a y σ i) (v x σ i) x) :
    HasDerivAt (fun x => mass (a x) s)
      (∫ g, changeWeight (gaussHam (a t) g) (gaussHam (v t) g) s ∂stdGaussian ι) t := by
  obtain ⟨M, hM, hb⟩ := envelope hv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x g => weight (gaussHam (a x) g) s)
    (F' := fun x g => changeWeight (gaussHam (a x) g) (gaussHam (v x) g) s)
    (hd.and hb : {x | _} ∈ 𝓝 t)
    (Eventually.of_forall fun _ => (weight_int _ _).aestronglyMeasurable)
    (weight_int _ _) (change_int _ _ _).aestronglyMeasurable
    (ae_of_all _ fun g _ hx => change_bound _ _ _ _ (hx.2 g))
    (integrable_finsetSum Finset.univ fun (_ : Fin k) _ => integrable_finsetSum Finset.univ fun
        (_ : S → Bool) _ => hM.add hM) ?_).2
  exact ae_of_all _ fun g _ hx => weight_deriv s fun σ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hx.1 σ i).mul_const (g i)

end KacSpinGlass.Spatial
