-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SwapMass
public import KacSpinGlass.Defs.Identification

/-!
# Log partition function with a deterministic potential
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open MeasureTheory Filter Topology

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι]

noncomputable def ham (a : X → ι → ℝ) (u : X → ℝ) (g : ι → ℝ) (x : X) :=
  u x + ∑ i, a x i * g i

noncomputable def Z (H : X → ℝ) := ∑ x, Real.exp (H x)
noncomputable def prob (H : X → ℝ) (x : X) := Real.exp (H x) / Z H

theorem Zpos (H : X → ℝ) :
    0 < Z H := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem prob_pos (H : X → ℝ) (x : X) : 0 < prob H x :=
  div_pos (Real.exp_pos _) (Zpos H)

theorem prob_sum (H : X → ℝ) : ∑ x, prob H x = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (Zpos H).ne'

theorem prob_bound (H : X → ℝ) (x : X) : ‖prob H x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (prob_pos H x)]
  exact (Finset.single_le_sum (f := prob H) (fun _ _ => (prob_pos H _).le)
    (Finset.mem_univ x)).trans_eq (prob_sum H)

noncomputable def logPart (a : X → ι → ℝ) (u : X → ℝ) (g : ι → ℝ) :=
  Real.log (Z (ham a u g))

noncomputable def energy (a : X → ι → ℝ) (u : X → ℝ) :=
  ∫ g, logPart a u g ∂stdGaussian ι

theorem prob_int (a : X → ι → ℝ) (u : X → ℝ) (x : X) :
    Integrable (fun g => prob (ham a u g) x) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => prob_bound _ _)
  exact (show Measurable _ by unfold prob Z ham; fun_prop).aestronglyMeasurable

theorem pair_int (a : X → ι → ℝ) (u : X → ℝ) (x y : X) :
    Integrable (fun g => prob (ham a u g) x * prob (ham a u g) y) (stdGaussian ι) :=
  (prob_int a u x).mul_bdd (prob_int a u y).aestronglyMeasurable
    (ae_of_all _ fun _ => prob_bound _ _)

omit [Fintype X] [Nonempty X] in
theorem ham_int (a : X → ι → ℝ) (u : X → ℝ) (x : X) :
    Integrable (fun g => ham a u g x) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  exact (integrable_const _).add (integrable_finsetSum _ fun i _ =>
    (Response.coord i).const_mul (a x i))

theorem log_bound (H : X → ℝ) {M : ℝ} (h : ∀ x, |H x| ≤ M) :
    ‖Real.log (Z H)‖ ≤ M + Real.log (Fintype.card X) := by
  let N : ℝ := Fintype.card X
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := X)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log (Zpos H)]
    obtain ⟨x⟩ := ‹Nonempty X›
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => Real.exp (H y))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ x))
    exact Real.exp_le_exp.mpr (by change -(M + Real.log N) ≤ H x
                                  linarith [(abs_le.mp (h x)).1, Real.log_nonneg hN])
  · rw [Real.log_le_iff_le_exp (Zpos H), Real.exp_add, Real.exp_log (by positivity)]
    exact (Finset.sum_le_sum fun x _ => Real.exp_le_exp.mpr (abs_le.mp (h x)).2).trans_eq
      (by simp [mul_comm])

theorem log_int (a : X → ι → ℝ) (u : X → ℝ) :
    Integrable (logPart a u) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have h := integrable_finsetSum Finset.univ fun x _ => (ham_int a u x).abs
  refine (h.add (integrable_const (Real.log (Fintype.card X)))).mono' ?_ (ae_of_all _ fun g => ?_)
  · exact (show Measurable _ by unfold logPart Z ham; fun_prop).aestronglyMeasurable
  exact log_bound _ fun x => Finset.single_le_sum (f := fun y => |ham a u g y|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem tangent (H V : X → ℝ) :
    Real.log (Z H) + ∑ x, prob H x * V x ≤ Real.log (Z (H + V)) := by
  have hp (x : X) : prob H x * V x ≤ prob (H+V) x - prob H x +
      prob H x * (Real.log (Z (H+V)) - Real.log (Z H)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (prob_pos (H+V) x) (prob_pos H x))
    rw [Real.log_div (prob_pos _ _).ne' (prob_pos _ _).ne'] at h
    have hl (A : X → ℝ) : Real.log (prob A x) = A x - Real.log (Z A) := by
      rw [prob, Real.log_div (Real.exp_pos _).ne' (Zpos A).ne', Real.log_exp]
    rw [hl, hl, Pi.add_apply, le_sub_iff_add_le, le_div_iff₀ (prob_pos H x)] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, prob_sum,
    sub_self, zero_add, one_mul] at hs
  linarith

omit [Fintype X] [Nonempty X] in
theorem ham_deriv {a : ℝ → X → ι → ℝ} {u : ℝ → X → ℝ} {b : X → ι → ℝ} {v : X → ℝ}
    {t : ℝ} (ha : ∀ x i, HasDerivAt (fun s => a s x i) (b x i) t)
    (hu : ∀ x, HasDerivAt (fun s => u s x) (v x) t) (g : ι → ℝ) (x : X) :
    HasDerivAt (fun s => ham (a s) (u s) g x) (ham b v g x) t :=
  (hu x).add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ha x i).mul_const (g i))

omit [Nonempty X] in
theorem envelope {a : ℝ → X → ι → ℝ} {u : ℝ → X → ℝ} {t : ℝ}
    (ha : ∀ x i, ContinuousAt (fun s => a s x i) t)
    (hu : ∀ x, ContinuousAt (fun s => u s x) t) :
    ∃ M : (ι → ℝ) → ℝ, Integrable M (stdGaussian ι) ∧
      ∀ᶠ s in 𝓝 t, ∀ g x, |ham (a s) (u s) g x| ≤ M g := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  let B := fun x i => |a t x i| + 1
  let C := fun x => |u t x| + 1
  let F := fun (g : ι → ℝ) x => C x + ∑ i, B x i * |g i|
  refine ⟨fun g => ∑ x, F g x, integrable_finsetSum _ fun x _ =>
    (integrable_const (C x)).add (integrable_finsetSum _ fun i _ =>
      (Response.coord i).abs.const_mul (B x i)), ?_⟩
  have hb : ∀ᶠ s in 𝓝 t, ∀ x i, |a s x i| < B x i :=
    eventually_all.mpr fun x => eventually_all.mpr fun i =>
      (ha x i).abs.eventually (gt_mem_nhds (by unfold B; linarith))
  have hc : ∀ᶠ s in 𝓝 t, ∀ x, |u s x| < C x :=
    eventually_all.mpr fun x => (hu x).abs.eventually (gt_mem_nhds (by unfold C; linarith))
  filter_upwards [hb, hc] with s h h'
  intro g x
  refine (abs_add_le _ _).trans ((add_le_add (h' x).le ?_).trans
    (Finset.single_le_sum (f := F g) (fun _ _ => by unfold F C B; positivity)
      (Finset.mem_univ x)))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h x i).le (abs_nonneg _))

end KacSpinGlass.Transfer
