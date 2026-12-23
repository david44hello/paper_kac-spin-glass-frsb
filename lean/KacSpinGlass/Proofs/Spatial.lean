-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.SpatialRoot
public import KacSpinGlass.Proofs.SpatialEnergy
public import KacSpinGlass.Proofs.SpatialTorus
public import KacSpinGlass.Proofs.Thermodynamic

/-!
# The spatial gradient bound

Apply the supporting-plane comparison separately in each coordinate.
For a scaled displacement `t = k/R`, the perturbation has effective time
`t²/4`. The Hellinger cost and the Taylor remainder together are at most
a constant times `δ t²`, where `δ = R^(-a/6)`. Since `R^(-a) ≤ 4 δ t²`,
the pressure rate gives the same order. The SK upper bound follows
from the existence proof for the thermodynamic limit.
-/

@[expose] public section

namespace KacSpinGlass
namespace Spatial

private theorem balance {β t δ C D E p r q : ℝ} (hβ : 1 < β) (ht : 0 < t)
    (hδ : 0 < δ) (hp : p ≤ C * r) (hr : 0 ≤ r) (hr' : r ≤ 4 * δ * t ^ 2)
    (hq : q ≤ D * (δ * t ^ 2))
    (he : β ^ 2 / 4 * (t ^ 2 / 4) * E ≤ p + β ^ 2 / 2 * q) :
    E ≤ (64 * |C| + 8 * D) * δ := by
  have hβ' : 1 ≤ β ^ 2 := by nlinarith
  have hp' : p ≤ |C| * (4 * δ * t ^ 2) :=
    hp.trans (mul_le_mul (le_abs_self C) hr' hr (abs_nonneg C))
  have hp'' := hp'.trans (le_mul_of_one_le_left (by positivity) hβ')
  have hE := he.trans (add_le_add hp'' (mul_le_mul_of_nonneg_left hq (by positivity)))
  exact le_of_mul_le_mul_left (hE.trans_eq (by ring))
    (show 0 < β ^ 2 / 4 * (t ^ 2 / 4) by positivity)

variable {d L : ℕ} [NeZero L] {K : (Fin d → ℝ) → ℝ} {rK β R : ℝ}

private theorem form_sum (J : Torus d L → ℝ) :
    gradForm J (scaledLap R J) β =
      ∑ j : Fin d, gradForm J (dir J R (torusStep j)) β := by
  simp only [gradForm, scaledLap, dir, Finset.sum_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem form_bound (hK : Admissible d K rK) {a C : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 1 ≤ R) (hβ : 1 < β)
    (hZ : R ^ d ≤ latticeMass K R)
    (hJ : IsCouplingProfile (kacProfile K R L)) (hp : IsPosSemidefKernel (kacProfile K R L))
    (hrate : skLimit β - kacPressure (kacProfile K R L) β ≤ C * R ^ (-a))
    (M : Fin d → ℝ) (hm : ∀ j, ∀ x : Fin d → ℝ,
      Line (fun t : ℝ => K (x + t • axis j)) (M j)) :
    gradForm (kacProfile K R L) (scaledLap R (kacProfile K R L)) β ≤
      (∑ j : Fin d, (64 * |C| + 8 * ((2 * rK + 3) ^ d * (M j + 10 * M j ^ 2 + 1)))) *
        R ^ (-(a/6)) := by
  obtain ⟨k, hk, hkR, hs, hh⟩ := mesh_exists ha ha' hR
  rw [form_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  let J := kacProfile K R L
  let e := reduceMod d L (step j k)
  have hcomp := theorem_1_1_b_comparison_proof J (mix J e) (dir J R (torusStep j))
    hJ (mix_coupling hJ e) (mix_psd hp e) β (skLimit β) ((k / R) ^ 2 / 4)
    (sec_1_1_sk_limit_proof β).2
  exact balance hβ hs.step hs.pos hrate (by positivity) hh
    (torus_bound hK j (hm j) hR hZ hk hkR hs L) hcomp

end Spatial

/-- Theorem 1.1(b): the spatial gradient energy, including its representation
by increments at the origin and the pressure response form. -/
theorem theorem_1_1_b_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        let J := kacProfile K R L
        ∃ B : Torus d L → ℝ, IsSpatialRoot J B ∧
          spatialEnergy J B R β = originEnergy J B R β ∧
          spatialEnergy J B R β = gradForm J (scaledLap R J) β ∧
          spatialEnergy J B R β ≤ C * R ^ (-(rateExponent d / 6)) := by
  obtain ⟨R₁, h₁, hrate⟩ := theorem_1_1_a_proof hd hK
  choose M hm using fun j : Fin d => Spatial.lines hK (Spatial.axis j) (Spatial.axis_norm j)
  refine ⟨R₁, h₁, fun β Cβ hβ hAL => ?_⟩
  obtain ⟨C, hC⟩ := hrate β Cβ hβ hAL
  refine ⟨∑ j : Fin d, (64 * |C| + 8 * ((2 * rK + 3) ^ d * (M j + 10 * M j ^ 2 + 1))), ?_⟩
  intro R hR L _ hL
  have hR0 := zero_lt_one.trans_le (h₁.trans hR)
  obtain ⟨hZ, hp, _⟩ := lemma_2_1_psd_of_poisson lemma_2_1_poisson_summation_proof hK hR0 L
  have hJ := sec_1_1_kacProfile_coupling_proof hK hR0 ((pow_pos hR0 d).trans_le hZ) L
  obtain ⟨B, hb⟩ := Spatial.root_exists _ hJ.2.1 hp
  refine ⟨B, hb, Spatial.energy_origin _ _ _ _, Spatial.energy_form hb R β, ?_⟩
  have ha : 0 < rateExponent d :=
    lt_of_lt_of_le (by norm_num) (theorem_1_1_rate_exponent_ge_proof hd)
  have ha' : rateExponent d ≤ 1 := by
    unfold rateExponent
    rw [div_le_one (by positivity)]
    linarith
  exact (Spatial.energy_form hb R β).trans_le
    (Spatial.form_bound hK ha ha' (h₁.trans hR) hβ hZ hJ hp (hC R hR L hL).2 M hm)

end KacSpinGlass
