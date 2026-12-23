-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Spatial
public import KacSpinGlass.Proofs.Gradient

/-!
# Translation invariance and the two spatial energy identities
-/

@[expose] public section

namespace KacSpinGlass.Spatial

open MeasureTheory

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

private theorem mean_mul (J : Λ → ℝ) (β c : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacPairMean J β (fun σ τ => c * f σ τ) = c * kacPairMean J β f := by
  have h (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => c * f σ τ) = c * gibbsPair H f := by
    simp only [Response.pair_eq, Finset.mul_sum, mul_left_comm]
  simp only [kacPairMean, h, integral_const_mul]

private theorem mean_sum {ι : Type} [Fintype ι] (J : Λ → ℝ) (β : ℝ)
    (f : ι → (Λ → Bool) → (Λ → Bool) → ℝ) :
    kacPairMean J β (fun σ τ => ∑ i, f i σ τ) = ∑ i, kacPairMean J β (f i) := by
  have h (H : (Λ → Bool) → ℝ) :
      gibbsPair H (fun σ τ => ∑ i, f i σ τ) = ∑ i, gibbsPair H (f i) := by
    simp only [Response.pair_eq, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [kacPairMean, h]
  exact integral_finsetSum _ fun i _ => Response.pair_int _ _

/-- Moving all the sites permutes both configuration sums and the disorder coordinates. -/
theorem mean_translate (J : Λ → ℝ) (β : ℝ) (f : (Λ → Bool) → (Λ → Bool) → ℝ) (a : Λ) :
    kacPairMean J β (fun σ τ => f (fun x => σ (x+a)) (fun x => τ (x+a))) =
      kacPairMean J β f := by
  let e : (Λ → Bool) ≃ (Λ → Bool) :=
    (Equiv.addRight a).symm.arrowCongr (Equiv.refl Bool)
  let p := Equiv.prodCongr (Equiv.addRight a) (Equiv.addRight a)
  let H := gaussHam (kacCoeff J β)
  have hH (g : Λ × Λ → ℝ) (σ : Λ → Bool) :
      H (fun k => g (p k)) (e σ) = H g σ := by
    refine Fintype.sum_equiv p _ _ ?_
    rintro ⟨x,y⟩
    simp [kacCoeff, p, e]
  have he (g : Λ × Λ → ℝ) : gibbsPair (H g) (fun σ τ => f (e σ) (e τ)) =
      gibbsPair (H (fun k => g (p k))) f := by
    unfold gibbsPair
    congr 1
    · refine Fintype.sum_equiv e _ _ fun σ => Fintype.sum_equiv e _ _ fun τ => ?_
      rw [hH, hH]
    · congr 1
      exact Fintype.sum_equiv e _ _ fun σ => by rw [hH]
  have hm := Block.disorder_map p p.injective
  have hi := (Response.pair_int (kacCoeff J β) f).aestronglyMeasurable
  change (∫ g, gibbsPair (H g) (fun σ τ => f (e σ) (e τ)) ∂stdGaussian (Λ × Λ)) = _
  simp_rw [he]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun g => gibbsPair (H g) f) _ by
      rw [hm.map_eq]; exact hi)).symm.trans (by rw [hm.map_eq]; rfl)

omit [DecidableEq Λ] in
private theorem field_translate (B : Λ → ℝ) (σ τ : Λ → Bool) (x a : Λ) :
    smoothOverlap B (fun y => σ (y+a)) (fun y => τ (y+a)) x =
      smoothOverlap B σ τ (x+a) := by
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => ?_
  simp

omit [DecidableEq Λ] in
private theorem parts (F : Λ → ℝ) (a : Λ) :
    ∑ x, F x * (-(F (x+a) + F (x-a) - 2 * F x)) = ∑ x, (F (x+a) - F x) ^ 2 := by
  have h₁ := Equiv.sum_comp (Equiv.addRight a) (fun x => F x * F (x-a))
  have h₂ := Equiv.sum_comp (Equiv.addRight a) (fun x => F x ^ 2)
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h₁ h₂
  simp only [mul_neg, mul_sub, mul_add, sub_sq, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_left_comm (F _) 2, ← Finset.mul_sum, ← sq]
  simp only [mul_comm (F _) (F (_ + a)), mul_assoc (2 : ℝ), ← Finset.mul_sum]
  linarith

variable {d L : ℕ} [NeZero L]

theorem energy_origin (J B : Torus d L → ℝ) (R β : ℝ) :
    spatialEnergy J B R β = originEnergy J B R β := by
  have h (F : Torus d L → ℝ) :
      ∑ x, F x * (-scaledLap R F x) =
        R ^ 2 * ∑ j : Fin d, ∑ x, (F (x + torusStep j) - F x) ^ 2 := by
    simp only [scaledLap, ← Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← parts F (torusStep j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let E := fun (j : Fin d) (x : Torus d L) (σ τ : Torus d L → Bool) =>
    (smoothOverlap B σ τ (x + torusStep j) - smoothOverlap B σ τ x) ^ 2
  have ht (j : Fin d) (x : Torus d L) :
      kacPairMean J β (E j x) = kacPairMean J β (E j 0) := by
    refine Eq.trans ?_ (mean_translate J β (E j 0) x)
    simp only [E, zero_add, field_translate]
    rw [add_comm x]
  have hc : (0 : ℝ) < Fintype.card (Torus d L) := by positivity
  unfold spatialEnergy
  simp only [h]
  rw [mean_mul, mean_mul, mean_sum J β (fun j σ τ => ∑ x, E j x σ τ)]
  simp_rw [mean_sum J β (E _), ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_left_comm, inv_mul_cancel_left₀ hc.ne']
  simp only [originEnergy, E, zero_add]

omit [DecidableEq Λ] in
private theorem field_cov {J B : Λ → ℝ} (hb : IsSpatialRoot J B) (σ τ : Λ → Bool) (a : Λ) :
    ∑ x, smoothOverlap B σ τ x * smoothOverlap B σ τ (x+a) =
      ∑ y, ∑ z, J (y-z+a) * ((spin (σ y) * spin (τ y)) * (spin (σ z) * spin (τ z))) := by
  have hs (y z : Λ) : ∑ x, B (x-y) * B (x+a-z) = J (y-z+a) := by
    rw [show y-z+a = y-(z-a) by abel, ← hb.2.2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hb.1 (x-y), neg_sub, show x+a-z = x-(z-a) by abel]
  unfold smoothOverlap
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem lap_mass (J : Torus d L → ℝ) (R : ℝ) :
    ∑ x, scaledLap R J x = 0 := by
  unfold scaledLap
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ x, J (x + torusStep j) = ∑ x, J x from Equiv.sum_comp (Equiv.addRight _) J,
    show ∑ x, J (x - torusStep j) = ∑ x, J x from Equiv.sum_comp (Equiv.subRight _) J]
  ring

private theorem energy_point {J B : Torus d L → ℝ} (hb : IsSpatialRoot J B) (R : ℝ)
    (σ τ : Torus d L → Bool) :
    ∑ x, smoothOverlap B σ τ x * (-scaledLap R (smoothOverlap B σ τ) x) =
      ∑ y, ∑ z, scaledLap R J (y-z) * Response.test y z σ τ := by
  let F := smoothOverlap B σ τ
  let q := fun x => spin (σ x) * spin (τ x)
  have h (a : Torus d L) : ∑ x, F x * F (x+a) = ∑ y, ∑ z, J (y-z+a) * (q y * q z) :=
    field_cov hb σ τ a
  have hzero := h 0
  simp only [add_zero] at hzero
  have hmass : ∑ y, ∑ z, scaledLap R J (y-z) = 0 := by
    simp only [upperComparison_rowSum, lap_mass, Finset.sum_const_zero]
  change ∑ x, F x * (-scaledLap R F x) =
      ∑ y, ∑ z, scaledLap R J (y-z) * (1 - q y * q z)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hmass, zero_sub, mul_neg,
    Finset.sum_neg_distrib, neg_inj]
  unfold scaledLap
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Torus d L)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e : Torus d L := torusStep j
  calc
    _ = R ^ 2 * ((∑ x, F x * F (x+e)) + (∑ x, F x * F (x + -e)) -
        2 * ∑ x, F x * F x) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by unfold e; rw [sub_eq_add_neg _ (torusStep j)]; ring
    _ = _ := by
      rw [h, h, hzero]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        unfold e; rw [sub_eq_add_neg _ (torusStep j)]; ring

theorem energy_form {J B : Torus d L → ℝ} (hb : IsSpatialRoot J B) (R β : ℝ) :
    spatialEnergy J B R β = gradForm J (scaledLap R J) β := by
  unfold spatialEnergy
  simp only [energy_point hb]
  rw [mean_mul]
  exact congrArg ((Fintype.card (Torus d L) : ℝ)⁻¹ * ·)
    (Response.linear_pair (kacCoeff J β) (fun y z => scaledLap R J (y-z)))

end KacSpinGlass.Spatial
