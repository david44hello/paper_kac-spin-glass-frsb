-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferDerivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transfer by cancelling the diagonal covariance

Tilt the joint replica partition function by the desired statistic minus
half the diagonal covariance change. The interpolation derivative then
depends only on the cross covariance. The tangent inequality at the Kac
endpoint recovers the cost of the diagonal under the original measure.
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open MeasureTheory Filter Topology

variable {X ι κ : Type} [Fintype X] [Nonempty X] [Fintype ι] [Fintype κ]

noncomputable def cov (a : X → ι → ℝ) (x y : X) := ∑ i, a x i * a y i

private theorem restrict (a : X → ι → ℝ) (c : X → κ → ℝ) (u : X → ℝ)
    (j : ι → κ) (hj : Function.Injective j) (he : ∀ g, ham c u g = ham a u (fun i => g (j i))) :
    energy c u = energy a u := by
  have hm := Block.disorder_map j hj
  have hi := (log_int a u).aestronglyMeasurable
  rw [← hm.map_eq] at hi
  have h (g) : logPart c u g = logPart a u (fun i => g (j i)) := by unfold logPart; rw [he]
  unfold energy
  simp_rw [h]
  exact (integral_map hm.measurable.aemeasurable hi).symm.trans (by rw [hm.map_eq])

variable (a : X → ι → ℝ) (b : X → κ → ℝ)

private noncomputable def path (t : ℝ) (x : X) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => Real.sqrt t * a x i) (fun j => Real.sqrt (1-t) * b x j)

private noncomputable def vel (t : ℝ) (x : X) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => 1 / (2 * Real.sqrt t) * a x i)
    (fun j => -1 / (2 * Real.sqrt (1-t)) * b x j)

omit [Fintype X] [Nonempty X] in
private theorem mixed {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x y : X) :
    ∑ j, vel a b t x j * path a b t y j = (cov a x y - cov b x y) / 2 := by
  have ht₁ := (Real.sqrt_pos.mpr ht.1).ne'
  have ht₂ := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  rw [Fintype.sum_sum_type, cov, cov, sub_div, Finset.sum_div, Finset.sum_div, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [path, vel, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by field_simp
  · exact Finset.sum_congr rfl fun _ _ => by field_simp

theorem compare (F : X → ℝ) {D : ℝ} (hD : ∀ x y, -(cov a x y - cov b x y) / 2 ≤ D) :
    energy a (fun x => F x - (cov a x x - cov b x x) / 2) ≤ energy b F + D := by
  let u := fun t (x : X) => F x - t * ((cov a x x - cov b x x) / 2)
  let v := fun x => -((cov a x x - cov b x x) / 2)
  let p := fun t => energy (path a b t) (u t)
  let q := fun t => ∫ g, slope (path a b t) (vel a b t) (u t) v g ∂stdGaussian (ι ⊕ κ)
  have hc : Continuous p := by
    apply energy_cont
    · intro x i; cases i <;> simp only [path, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    · intro x; unfold u; fun_prop
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt p (q t) t := by
    apply energy_deriv (a := path a b) (b := vel a b) (u := u) (v := fun _ => v)
    · intro x i
      cases i with
      | inl i =>
        exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt)
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht.1).ne')).mul continuousAt_const
      | inr j =>
        exact (continuousAt_const.div (continuousAt_const.mul
          (continuousAt_const.sub continuousAt_id).sqrt)
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')).mul
              continuousAt_const
    · intro; exact continuousAt_const
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      intro x i
      cases i with
      | inl i => exact (Real.hasDerivAt_sqrt hs.1.ne').mul_const (a x i)
      | inr j => exact (((hasDerivAt_id' s).const_sub 1).sqrt
          (sub_pos.mpr hs.2).ne').mul_const (b x j)
    · exact Eventually.of_forall fun s x => by
        simpa only [u, v, one_mul] using (((hasDerivAt_id' s).mul_const
          ((cov a x x - cov b x x) / 2)).const_sub (F x))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope p q zero_lt_one hc.continuousOn hd
  have hq : q t ≤ D := by
    apply slope_le
    intro x y
    unfold response
    simp only [mul_sub, Finset.sum_sub_distrib, mixed a b ht, v]
    linarith only [hD x y]
  have hz : p 0 = energy b F := by
    simp only [p, u, zero_mul, sub_zero]
    refine restrict b _ F Sum.inr Sum.inr_injective ?_
    intro g; funext x
    simp [ham, path, Fintype.sum_sum_type]
  have ho : p 1 = energy a (fun x => F x - (cov a x x - cov b x x) / 2) := by
    simp only [p, u, one_mul]
    refine restrict a _ _ Sum.inl Sum.inl_injective ?_
    intro g; funext x
    simp [ham, path, Fintype.sum_sum_type]
  rw [ho, hz, sub_zero, div_one] at he
  linarith only [he, hq]

theorem energy_lower (V : X → ℝ) :
    energy a 0 + (∑ x, (∫ g, prob (ham a 0 g) x ∂stdGaussian ι) * V x) ≤ energy a V := by
  have h (x) := (prob_int a 0 x).mul_const (V x)
  unfold energy
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => h x),
    ← integral_add (log_int a 0) (integrable_finsetSum _ (fun x _ => h x))]
  refine integral_mono ((log_int a 0).add (integrable_finsetSum _ (fun x _ => h x)))
    (log_int a V) fun g => ?_
  have he : ham a 0 g + V = ham a V g := by ext; simp [ham, add_comm]
  exact (tangent (ham a 0 g) V).trans_eq (by rw [he]; rfl)

theorem energy_upper (F : X → ℝ) :
    energy a F ≤ energy a 0 +
      (∑ x, (∫ g, prob (ham a 0 g) x ∂stdGaussian ι) * (Real.exp (F x) - 1)) := by
  have h (x) := (prob_int a 0 x).mul_const (Real.exp (F x) - 1)
  unfold energy
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => h x),
    ← integral_add (log_int a 0) (integrable_finsetSum _ (fun x _ => h x))]
  refine integral_mono (log_int a F) ((log_int a 0).add (integrable_finsetSum _ (fun x _ => h x)))
    fun g => ?_
  have he : Z (ham a F g) / Z (ham a 0 g) =
      ∑ x, prob (ham a 0 g) x * Real.exp (F x) := by
    unfold prob Z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_mul_eq_mul_div]
    simp [ham, Real.exp_add, mul_comm]
  have hh := Real.log_le_sub_one_of_pos (div_pos (Zpos (ham a F g)) (Zpos (ham a 0 g)))
  rw [Real.log_div (Zpos _).ne' (Zpos _).ne', he] at hh
  simp only [logPart, mul_sub, mul_one, Finset.sum_sub_distrib, prob_sum]
  linarith

end KacSpinGlass.Transfer
