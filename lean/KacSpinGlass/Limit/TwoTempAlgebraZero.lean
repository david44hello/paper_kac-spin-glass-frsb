-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebraId

/-!
# Two temperatures: an observable that vanishes for one type vanishes for the other type
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

open Classical in
/-- The observable `H`, cut off to the cube and to `r ∈ D`. -/
noncomputable def cutObs (D : Set ℝ) (H : ℝ × ℝ × ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if v.1 ∈ D ∧ v ∈ obsCube then H v else 0

theorem measurable_cutObs {D : Set ℝ} (hD : MeasurableSet D) {H : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hH : Measurable H) : Measurable (cutObs D H) :=
  Measurable.ite ((measurable_fst hD).inter measurableSet_obsCube) hH measurable_const

theorem cutObs_of_mem {D : Set ℝ} {H : ℝ × ℝ × ℝ × ℝ → ℝ} {v : ℝ × ℝ × ℝ × ℝ} (h1 : v.1 ∈ D)
    (h2 : v ∈ obsCube) : cutObs D H v = H v := by
  unfold cutObs
  exact ite_eq_left ⟨h1, h2⟩

theorem cutObs_of_notMem {D : Set ℝ} {H : ℝ × ℝ × ℝ × ℝ → ℝ} {v : ℝ × ℝ × ℝ × ℝ} (h1 : v.1 ∉ D) :
    cutObs D H v = 0 := by
  unfold cutObs
  exact ite_eq_right fun h => h1 h.1

theorem abs_cutObs_le {D : Set ℝ} {H : ℝ × ℝ × ℝ × ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v ∈ obsCube, v.1 ∈ D → |H v| ≤ C * (|v.2.1| + |v.2.2.1|)) (v : ℝ × ℝ × ℝ × ℝ) :
    |cutObs D H v| ≤ C * (|v.2.1| + |v.2.2.1|) := by
  unfold cutObs
  split_ifs with h
  · exact hC v h.2 h.1
  · rw [abs_zero]
    positivity

theorem abs_cutObs_le_two {D : Set ℝ} {H : ℝ × ℝ × ℝ × ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v ∈ obsCube, v.1 ∈ D → |H v| ≤ C * (|v.2.1| + |v.2.2.1|)) (v : ℝ × ℝ × ℝ × ℝ) :
    |cutObs D H v| ≤ C * 2 := by
  by_cases h : v ∈ obsCube
  · exact (abs_cutObs_le hC0 hC v).trans (mul_le_mul_of_nonneg_left (by linarith [h.1, h.2.1]) hC0)
  · unfold cutObs
    rw [ite_eq_right fun h' => h h'.2, abs_zero]
    positivity

/-- The vector of a label of the other type depends only on the block with this label. -/
theorem refObs_onBlock (a : Bool) (G : ℝ × ℝ × ℝ × ℝ → ℝ) :
    OnBlock {(a, 0), (a, 1), (!a, 0)} fun R => G (refVec Q a R (!a, 0)) := fun R R' hR => by
  have h0 : ((a, 0) : TLabel) ≠ (!a, 0) := by simp
  have h1 : ((a, 1) : TLabel) ≠ (!a, 0) := by simp
  simp only [refVec, diagQ, ite_eq_right h0, ite_eq_right h1]
  rw [(hR (a, 0) (by simp) (a, 1) (by simp)).1, (hR (a, 0) (by simp) (!a, 0) (by simp)).1,
    (hR (a, 1) (by simp) (!a, 0) (by simp)).1, (hR (a, 0) (by simp) (!a, 0) (by simp)).2]

/-- Permutations of the other type. -/
theorem refObs_relabel (a : Bool) (τ : Equiv.Perm ℕ) (R : TArr × TArr) (j : ℕ) :
    refVec Q a (relabelT (fun b => if b = a then Equiv.refl ℕ else τ) R) (!a, j)
      = refVec Q a R (!a, τ j) := by
  have hne := not_ne_type a
  have h0 : ∀ i k : ℕ, ((a, i) : TLabel) ≠ (!a, k) := fun i k hik =>
    hne (congrArg Prod.fst hik).symm
  simp only [refVec, relabelT, diagQ, tperm, ite_eq_right (h0 _ _), ite_true, ite_eq_right hne,
    Equiv.refl_apply]

/-- The integrals of `H_j` for two labels of the other type agree. -/
theorem TwoTemp.integral_cut_eq (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool} {D : Set ℝ} (hD : MeasurableSet D)
    {H : ℝ × ℝ × ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v ∈ obsCube, v.1 ∈ D → |H v| ≤ C * (|v.2.1| + |v.2.2.1|))
    (happ : ∀ δ : ℝ, 0 < δ → ∃ G, IsRefObs β Q P X U a G ∧
      ∀ v ∈ obsCube, v.1 ∈ D → |H v - G v| ≤ δ)
    (hv : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), H (refVec Q a (X s, U s) l) = 0)
    {F : TArr × TArr → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ R, |F R| ≤ B)
    (hFI : OnBlock {(a, 0), (a, 1), (!a, 0)} F) (hFD : ∀ R, R.1 (a, 0) (a, 1) ∉ D → F R = 0) :
    ∫ s, F (X s, U s) * cutObs D H (refVec Q a (X s, U s) (!a, 1)) ∂P
      = ∫ s, F (X s, U s) * cutObs D H (refVec Q a (X s, U s) (!a, 0)) ∂P := by
  have := h.prob
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hb := hβ (!a)
  have hq : 0 ≤ β a / β (!a) := (div_pos (hβ a) hb).le
  -- the difference is at most a constant times `δ`
  have key : ∀ δ : ℝ, 0 < δ →
      |∫ s, F (X s, U s) * cutObs D H (refVec Q a (X s, U s) (!a, 1)) ∂P
        - ∫ s, F (X s, U s) * cutObs D H (refVec Q a (X s, U s) (!a, 0)) ∂P|
        ≤ (2 * B + β a / β (!a) * (8 * B)) * δ := by
    intro δ hδ
    obtain ⟨G, hG, hHG⟩ := happ δ hδ
    have hvG : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
        ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel),
          |G (refVec Q a (X s, U s) l)| ≤ δ := by
      filter_upwards [hv, h.refObs_mem hQ a] with s hs hcu hr l hl
      have h1 := hHG _ (hcu l) hr
      rwa [hs hr l hl, zero_sub, abs_neg] at h1
    have hcl := hG.close h hβ hD hδ.le hvG hF hB hFI hFD
    have hcl' : |∫ s, F (X s, U s) * G (refVec Q a (X s, U s) (!a, 1)) ∂P
        - ∫ s, F (X s, U s) * G (refVec Q a (X s, U s) (!a, 0)) ∂P|
        ≤ β a / β (!a) * (8 * (B * δ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]
      exact hcl
    have hd : ∀ l, |∫ s, F (X s, U s) * cutObs D H (refVec Q a (X s, U s) l) ∂P
        - ∫ s, F (X s, U s) * G (refVec Q a (X s, U s) l) ∂P| ≤ B * δ := by
      intro l
      rw [← integral_sub (h.integrable_refVec hQ hF ⟨B, hB⟩ (measurable_cutObs hD hH)
        ⟨_, fun v _ => abs_cutObs_le_two hC0 hC v⟩ l) (h.integrable_refVec hQ hF ⟨B, hB⟩ hG.meas
        hG.bound l)]
      simp only [← mul_sub]
      refine abs_integral_le_of_small hδ.le (fun s => hB _) ?_
      filter_upwards [h.refObs_mem hQ a] with s hs hF0
      have hr : X s (a, 0) (a, 1) ∈ D := not_not.1 fun hr => hF0 (hFD _ hr)
      rw [cutObs_of_mem hr (hs l)]
      exact hHG _ (hs l) hr
    have h1 := abs_le.1 (hd (!a, 1))
    have h0 := abs_le.1 (hd (!a, 0))
    have h2 := abs_le.1 hcl'
    have e1 : (2 * B + β a / β (!a) * (8 * B)) * δ
        = 2 * (B * δ) + β a / β (!a) * (8 * (B * δ)) := by ring
    rw [e1]
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h1.1, h1.2, h0.1, h0.2, h2.1, h2.2]
  set K := 2 * B + β a / β (!a) * (8 * B) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := key (ε / (K + 1)) (by positivity)
  refine h1.trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The observables of two labels of the other type agree. -/
theorem TwoTemp.cut_eq (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool} {D : Set ℝ} (hD : MeasurableSet D)
    {H : ℝ × ℝ × ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v ∈ obsCube, v.1 ∈ D → |H v| ≤ C * (|v.2.1| + |v.2.2.1|))
    (happ : ∀ δ : ℝ, 0 < δ → ∃ G, IsRefObs β Q P X U a G ∧
      ∀ v ∈ obsCube, v.1 ∈ D → |H v - G v| ≤ δ)
    (hv : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), H (refVec Q a (X s, U s) l) = 0) :
    ∀ᵐ s ∂P, cutObs D H (refVec Q a (X s, U s) (!a, 1))
      = cutObs D H (refVec Q a (X s, U s) (!a, 0)) := by
  have hcm := measurable_cutObs hD hH
  have hcb := abs_cutObs_le_two hC0 hC
  let F : ℕ → TArr × TArr → ℝ := fun j R => cutObs D H (refVec Q a R (!a, j))
  have hFm : ∀ j, Measurable (F j) := fun j => hcm.comp (measurable_refObs a _)
  have e1 : ∫ s, F 0 (X s, U s) * F 1 (X s, U s) ∂P = ∫ s, F 0 (X s, U s) * F 0 (X s, U s) ∂P :=
    h.integral_cut_eq hβ hQ hD hH hC0 hC happ hv (hFm 0) (fun R => hcb _)
      (refObs_onBlock a (cutObs D H)) fun R hR => cutObs_of_notMem hR
  -- exchangeability of the labels of the other type
  have e2 : ∫ s, F 1 (X s, U s) * F 1 (X s, U s) ∂P
      = ∫ s, F 0 (X s, U s) * F 0 (X s, U s) ∂P := by
    have h1 := h.integral_relabel (fun b => if b = a then Equiv.refl ℕ else Equiv.swap 0 1)
      (F := fun R => F 0 R * F 0 R) ((hFm 0).mul (hFm 0))
    simpa only [F, refObs_relabel, Equiv.swap_apply_left] using h1
  have hint : ∀ i j, Integrable (fun s => F i (X s, U s) * F j (X s, U s)) P := fun i j =>
    h.integrable_refVec hQ (hFm i) ⟨_, fun R => hcb _⟩ hcm ⟨_, fun v _ => hcb v⟩ _
  have e3 : ∫ s, (F 1 (X s, U s) - F 0 (X s, U s)) ^ 2 ∂P = 0 := by
    have h1 : ∀ s, (F 1 (X s, U s) - F 0 (X s, U s)) ^ 2 = F 1 (X s, U s) * F 1 (X s, U s)
        - 2 * (F 0 (X s, U s) * F 1 (X s, U s)) + F 0 (X s, U s) * F 0 (X s, U s) := fun s => by
      ring
    simp only [h1]
    have h2 := integral_add ((hint 1 1).sub ((hint 0 1).const_mul 2)) (hint 0 0)
    have h3 := integral_sub (hint 1 1) ((hint 0 1).const_mul 2)
    simp only [Pi.sub_apply] at h2 h3
    rw [h2, h3, integral_const_mul, e1, e2]
    ring
  have hsq : Integrable (fun s => (F 1 (X s, U s) - F 0 (X s, U s)) ^ 2) P := by
    have h1 := ((hint 1 1).sub ((hint 0 1).const_mul 2)).add (hint 0 0)
    refine h1.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _) hsq).1 e3] with s hs
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hs)

/-- **An observable that vanishes for the labels of type `a` vanishes for the other type.** -/
theorem TwoTemp.obs_vanish (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool} [IsProbabilityMeasure (μ (!a))]
    (hμ : ∀ᵐ t ∂μ (!a), t ∈ Icc (0 : ℝ) 1) (h0 : ∀ ε : ℝ, 0 < ε → 0 < μ (!a) (Ico 0 ε))
    {D : Set ℝ} (hD : MeasurableSet D)
    {H : ℝ × ℝ × ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v ∈ obsCube, v.1 ∈ D → |H v| ≤ C * (|v.2.1| + |v.2.2.1|))
    (happ : ∀ δ : ℝ, 0 < δ → ∃ G, IsRefObs β Q P X U a G ∧
      ∀ v ∈ obsCube, v.1 ∈ D → |H v - G v| ≤ δ)
    (hv : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), H (refVec Q a (X s, U s) l) = 0) :
    ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D → H (refVec Q a (X s, U s) (!a, 0)) = 0 := by
  have hcm := measurable_cutObs hD hH
  have h1 := h.cut_eq hβ hQ hD hH hC0 hC happ hv
  -- all labels of the other type have the same value
  have h2 : ∀ᵐ s ∂P, ∀ j : ℕ, cutObs D H (refVec Q a (X s, U s) (!a, j))
      = cutObs D H (refVec Q a (X s, U s) (!a, 0)) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = 0
    · exact ae_of_all _ fun s => by rw [hj]
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_two (Ne.symm hj)
    have hp : MeasurableSet {R : TArr × TArr | cutObs D H (refVec Q a R (!a, 1))
        = cutObs D H (refVec Q a R (!a, 0))} :=
      measurableSet_eq_fun (hcm.comp (measurable_refObs a _)) (hcm.comp (measurable_refObs a _))
    filter_upwards [h.ae_relabel (fun b => if b = a then Equiv.refl ℕ else σ) hp h1] with s hs
    simpa only [refObs_relabel, hσ0, hσ1] using hs
  filter_upwards [h2, h.exists_small (!a) hμ h0 (a, 0) (a, 1), h.refObs_mem hQ a]
    with s hs hsm hcu hr
  rw [← cutObs_of_mem (D := D) (H := H) hr (hcu _), ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, hj0, hj1, hx, hy⟩ := hsm (ε / (2 * C + 1)) (by positivity)
  rw [← hs j]
  refine (abs_cutObs_le hC0 hC _).trans ?_
  simp only [refVec, diagQ, ite_eq_right (Ne.symm hj0), ite_eq_right (Ne.symm hj1)]
  have h3 : C * (|X s (a, 0) (!a, j)| + |X s (a, 1) (!a, j)|)
      ≤ C * (2 * (ε / (2 * C + 1))) := mul_le_mul_of_nonneg_left (by linarith) hC0
  refine h3.trans ?_
  rw [zero_add, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end KacSpinGlass.Limit
