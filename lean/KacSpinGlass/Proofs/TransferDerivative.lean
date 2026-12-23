-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferPartition

/-!
# Derivative of a tilted log partition function
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open MeasureTheory Filter Topology

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι]

theorem energy_cont {a : ℝ → X → ι → ℝ} {u : ℝ → X → ℝ}
    (ha : ∀ x i, Continuous (fun t => a t x i)) (hu : ∀ x, Continuous (fun t => u t x)) :
    Continuous (fun t => energy (a t) (u t)) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨M, hM, hb⟩ := envelope (a := a) (u := u) (t := t)
    (fun x i => (ha x i).continuousAt) (fun x => (hu x).continuousAt)
  refine continuousAt_of_dominated (F := fun s => logPart (a s) (u s))
    (Eventually.of_forall fun s => (log_int _ _).aestronglyMeasurable)
    ?_ (hM.add (integrable_const (Real.log (Fintype.card X)))) ?_
  · filter_upwards [hb] with s hs
    exact ae_of_all _ fun g => log_bound _ (hs g)
  · exact ae_of_all _ fun g => (show Continuous (fun s => Z (ham (a s) (u s) g)) by
      unfold Z ham; fun_prop).continuousAt.log (Zpos _).ne'

variable (a b : X → ι → ℝ) (u v : X → ℝ)

private theorem coord_deriv [DecidableEq ι] (x : X) (j : ι) (g : ι → ℝ) (z : ℝ) :
    HasDerivAt (fun y => prob (ham a u (Function.update g j y)) x)
      (∑ w, prob (ham a u (Function.update g j z)) x *
        prob (ham a u (Function.update g j z)) w * (a x j - a w j)) z := by
  have hd (y : X) : HasDerivAt (fun s => ham a u (Function.update g j s) y) (a y j) z := by
    have he (s : ℝ) : ham a u (Function.update g j s) y =
        u y + ((∑ i ∈ Finset.univ.erase j, a y i * g i) + a y j * s) := by
      unfold ham
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
      congr 2
      exact Finset.sum_congr rfl fun i hi =>
          by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp_rw [he]
    simpa using (((hasDerivAt_id' z).const_mul (a y j)).const_add
      (∑ i ∈ Finset.univ.erase j, a y i * g i)).const_add (u y)
  have h := (hd x).exp.div (HasDerivAt.fun_sum (u := Finset.univ)
    fun y _ => (hd y).exp) (Zpos (ham a u (Function.update g j z))).ne'
  convert h using 1
  · rfl
  simp only [prob, Z, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coord_int (x : X) (j : ι) :
    Integrable (fun g => g j * prob (ham a u g) x) (stdGaussian ι) :=
  (Response.coord j).mul_bdd (prob_int a u x).aestronglyMeasurable
    (ae_of_all _ fun _ => prob_bound _ _)

private theorem parts (x : X) (j : ι) :
    (∫ g, g j * prob (ham a u g) x ∂stdGaussian ι) =
      ∑ y, (∫ g, prob (ham a u g) x * prob (ham a u g) y ∂stdGaussian ι) * (a x j - a y j) := by
  classical
  have h (y : X) := (pair_int a u x y).mul_const (a x j - a y j)
  rw [GaussianParts.product j _ _ (coord_deriv a u x j) (prob_int _ _ _)
    (integrable_finsetSum _ fun y _ => h y) (coord_int a u x j)]
  rw [integral_finsetSum _ (fun y _ => h y)]
  simp only [integral_mul_const]

noncomputable def response (x y : X) :=
  v x + ∑ j, b x j * (a x j - a y j)

private theorem weighted (x : X) :
    (∫ g, prob (ham a u g) x * ham b v g x ∂stdGaussian ι) =
      ∑ y, (∫ g, prob (ham a u g) x * prob (ham a u g) y ∂stdGaussian ι) *
        response a b v x y := by
  have he (g : ι → ℝ) :
      prob (ham a u g) x * ham b v g x =
        prob (ham a u g) x * v x + ∑ j, b x j * (g j * prob (ham a u g) x) := by
    unfold ham
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hh (j) := (coord_int a u x j).const_mul (b x j)
  have hp : ∑ y, (∫ g, prob (ham a u g) x * prob (ham a u g) y ∂stdGaussian ι) =
      ∫ g, prob (ham a u g) x ∂stdGaussian ι := by
    rw [← integral_finsetSum _ fun y _ => pair_int a u x y]
    simp only [← Finset.mul_sum, prob_sum, mul_one]
  simp_rw [he]
  rw [integral_add ((prob_int _ _ _).mul_const _) (integrable_finsetSum _ fun j _ => hh j),
    integral_mul_const, integral_finsetSum _ (fun j _ => hh j)]
  simp only [response, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp,
    integral_const_mul, parts, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def slope (g : ι → ℝ) := ∑ x, prob (ham a u g) x * ham b v g x

theorem slope_le {D : ℝ} (h : ∀ x y, response a b v x y ≤ D) :
    ∫ g, slope a b u v g ∂stdGaussian ι ≤ D := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have h1 : ∑ x, ∑ y, (∫ g, prob (ham a u g) x * prob (ham a u g) y ∂stdGaussian ι) = 1 := by
    simp_rw [← integral_finsetSum _ (fun y _ => pair_int a u _ y)]
    simp only [← Finset.mul_sum, prob_sum, mul_one]
    rw [← integral_finsetSum _ (fun x _ => prob_int a u x)]
    simp only [prob_sum, integral_const, probReal_univ, one_smul]
  unfold slope
  rw [integral_finsetSum _ (fun x _ => (ham_int b v x).bdd_mul
    (prob_int a u x).aestronglyMeasurable (ae_of_all _ fun _ => prob_bound _ _))]
  simp_rw [weighted]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (integral_nonneg fun _ =>
      mul_nonneg (prob_pos _ _).le (prob_pos _ _).le)).trans_eq ?_
  rw [← Finset.sum_congr rfl (fun _ _ => Finset.sum_mul _ _ D), ← Finset.sum_mul, h1, one_mul]

theorem energy_deriv {a b : ℝ → X → ι → ℝ} {u v : ℝ → X → ℝ} {t : ℝ}
    (hb : ∀ x i, ContinuousAt (fun s => b s x i) t)
    (hv : ∀ x, ContinuousAt (fun s => v s x) t)
    (ha : ∀ᶠ s in 𝓝 t, ∀ x i, HasDerivAt (fun r => a r x i) (b s x i) s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) :
    HasDerivAt (fun s => energy (a s) (u s))
      (∫ g, slope (a t) (b t) (u t) (v t) g ∂stdGaussian ι) t := by
  obtain ⟨M, hM, hM'⟩ := envelope (a := b) (u := v) hb hv
  have hi : Integrable (slope (a t) (b t) (u t) (v t)) (stdGaussian ι) :=
    integrable_finsetSum _ fun x _ => (ham_int _ _ _).bdd_mul
      (prob_int _ _ _).aestronglyMeasurable (ae_of_all _ fun _ => prob_bound _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => logPart (a r) (u r)) (F' := fun r => slope (a r) (b r) (u r) (v r))
    ((ha.and hu).and hM' : {s | _} ∈ 𝓝 t)
    (Eventually.of_forall fun s => (log_int _ _).aestronglyMeasurable)
    (log_int _ _) hi.aestronglyMeasurable ?_ hM ?_).2
  · refine ae_of_all _ fun g s hs => ?_
    rw [Real.norm_eq_abs]
    unfold slope
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (g := fun x => prob (ham (a s) (u s) g) x * M g) fun x _ => by
      rw [abs_mul, abs_of_pos (prob_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hs.2 g x) (prob_pos _ _).le).trans_eq
      (by rw [← Finset.sum_mul, prob_sum, one_mul])
  · refine ae_of_all _ fun g s hs => ?_
    have hh := ham_deriv (a := a) (u := u) hs.1.1 hs.1.2 g
    have hz := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hh x).exp
    have hlog := hz.log (Zpos (ham (a s) (u s) g)).ne'
    convert hlog using 1
    · rfl
    change _ = _ / Z (ham (a s) (u s) g)
    simp only [slope, prob, Finset.sum_div, div_mul_eq_mul_div]

end KacSpinGlass.Transfer
