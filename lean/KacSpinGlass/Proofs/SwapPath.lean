-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapBounds

/-!
# Changing the covariance along the Gaussian interpolation
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory Response Interpolation Filter Topology

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] {k : ℕ}
  (a b : (S → Bool) → ι → ℝ)

/-- Half the covariance change from `b` to `a`. -/
noncomputable def delta (σ τ : S → Bool) := (hamCov a σ τ - hamCov b σ τ) / 2

omit [Fintype S] [DecidableEq S] in
private theorem dot_path {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    dot (path a b t) (velocity a b t) = delta a b := by
  have ht₁ := (Real.sqrt_pos.mpr ht.1).ne'
  have ht₂ := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  funext σ τ
  unfold dot delta hamCov
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [path, velocity, Sum.elim_inl, Sum.elim_inr]
  field_simp
  ring

theorem path_cont (s : Tuple S k) : Continuous (fun t => mass (path a b t) s) := by
  refine weight_cont ?_ s
  intro σ i
  cases i <;> simp only [path, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem path_deriv (s : Tuple S k) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => mass (path a b x) s) (response (path a b t) (delta a b) s) t := by
  have hc (σ : S → Bool) (i) : ContinuousAt (fun x => velocity a b x σ i) t := by
    cases i with
    | inl i =>
      exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht.1).ne')).mul continuousAt_const
    | inr i =>
      exact (continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id).sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')).mul continuousAt_const
  have hd : ∀ᶠ x in 𝓝 t, ∀ σ i,
      HasDerivAt (fun y => path a b y σ i) (velocity a b x σ i) x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    intro σ i
    cases i with
    | inl i => exact (Real.hasDerivAt_sqrt hx.1.ne').mul_const (a σ i)
    | inr i => exact (((hasDerivAt_id' x).const_sub 1).sqrt
        (sub_pos.mpr hx.2).ne').mul_const (b σ i)
  rw [← dot_path a b ht, ← change_integral]
  exact mass_deriv s hc hd

private theorem restrict_mass {κ : Type} [Fintype κ] (c : (S → Bool) → κ → ℝ)
    (j : ι → κ) (hj : Function.Injective j)
    (he : ∀ g, gaussHam c g = gaussHam a (fun i => g (j i))) (s : Tuple S k) :
    mass c s = mass a s := by
  have hm := Block.disorder_map j hj
  have hi := (weight_int a s).aestronglyMeasurable
  rw [← hm.map_eq] at hi
  unfold mass
  simp_rw [he]
  exact (integral_map hm.measurable.aemeasurable hi).symm.trans (by rw [hm.map_eq])

theorem path_zero (s : Tuple S k) : mass (path a b 0) s = mass b s := by
  refine restrict_mass b _ Sum.inr Sum.inr_injective ?_ s
  intro g
  funext σ
  simp [gaussHam, path, Fintype.sum_sum_type]

theorem path_one (s : Tuple S k) : mass (path a b 1) s = mass a s := by
  refine restrict_mass a _ Sum.inl Sum.inl_injective ?_ s
  intro g
  funext σ
  simp [gaussHam, path, Fintype.sum_sum_type]

/-- Exponential comparison of individual nonnegative weights. -/
private theorem growth {p q : ℝ → ℝ} {C : ℝ} (hc : Continuous p) (hn : 0 ≤ p 0)
    (hC : 0 ≤ C) (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p (q t) t)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q t ≤ C * p t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p t ≤ Real.exp C * p 0 := by
  let f := fun x => p x / Real.exp (C*x)
  have hf : Continuous f := hc.div (Real.continuous_exp.comp
    (continuous_const.mul continuous_id')) (fun _ => (Real.exp_pos _).ne')
  have hd' (x) (hx : x ∈ Set.Ioo (0 : ℝ) 1) := (hd x hx).div
    (((hasDerivAt_id' x).const_mul C).exp) (Real.exp_pos _).ne'
  have h := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    hf.continuousOn (fun x hx =>
        ((hd' x (by rwa [interior_Icc] at hx)).differentiableAt).differentiableWithinAt)
    (C := 0) (fun x hx => by
      rw [interior_Icc] at hx
      rw [show deriv f x = _ from (hd' x hx).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply sub_nonpos.mpr
      simpa only [mul_one, mul_comm, mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_right (hu x hx) (Real.exp_pos (C*x)).le)
    0 (Set.left_mem_Icc.mpr zero_le_one) t ht ht.1
  simp only [f, mul_zero, Real.exp_zero, div_one, zero_mul, sub_nonpos] at h
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ht.2)) hn)

theorem pair_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, |delta a b x y| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pair (path a b t) (fun x y => |delta a b x y|) ≤
      Real.exp (24 * C) * pair b (fun x y => |delta a b x y|) := by
  have hp (s : Tuple S 2) : mass (path a b t) s ≤ Real.exp (24*C) * mass b s := by
    rw [← path_zero a b s]
    refine growth (path_cont a b s) (mass_nn _ _) (by positivity)
      (fun _ h => path_deriv a b s h) (fun x hx => ?_) ht
    refine (le_abs_self _).trans ((response_bound _ _ hb s).trans_eq ?_)
    push_cast
    ring
  rw [← mass_pair _ _ (show (0 : Fin 2) ≠ 1 by decide),
    ← mass_pair b _ (show (0 : Fin 2) ≠ 1 by decide), Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => (mul_le_mul_of_nonneg_right (hp s)
    (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

end KacSpinGlass.Spatial
