-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.CavityMacro

/-!
# Super-range synchronization

Displacements are arbitrary lattice vectors, including negative increments.
The floor in the side length of the macroblock makes no difference to the limit.
-/

@[expose] public section

namespace KacSpinGlass

open Filter Topology

namespace Spatial

variable {d L : ℕ} [NeZero L] {J : Torus d L → ℝ} {β A : ℝ}

private theorem int_axis_path (hs : Steps J β A) (x : Torus d L) (j : Fin d) (z : ℤ) :
    gap J β (x + z • torusStep j) x ≤ |(z : ℝ)| ^ 2 * A := by
  cases z with
  | ofNat n => simpa using axis_path hs x j n
  | negSucc n =>
    let y := x - (n+1) • (torusStep j : Torus d L)
    have h := axis_path hs y j (n+1)
    rw [show y + (n+1) • torusStep j = x by simp [y]] at h
    have he : gap J β x y = gap J β y x := by
      unfold gap
      congr 1
      funext σ τ
      exact sub_sq_comm _ _
    rw [he] at h
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, neg_smul, natCast_zsmul,
      Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), ← sub_eq_add_neg]
    exact h

theorem gap_vector (hs : Steps J β A) (ha : 0 ≤ A)
    (x : Torus d L) (z : Fin d → ℤ) :
    gap J β (x + reduceMod d L z) x ≤ (d : ℝ) ^ 2 * ((∑ i, |(z i : ℝ)|) ^ 2 * A) := by
  let shift := fun i : ℕ =>
    if h : i < d then z ⟨i,h⟩ • (torusStep ⟨i,h⟩ : Torus d L) else 0
  let p := fun n => x + ∑ i ∈ Finset.range n, shift i
  have h0 : p 0 = x := by simp [p]
  have hd : p d = x + reduceMod d L z := by
    unfold p
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j.val (Finset.mem_range.mpr j.isLt)]
    · simp [shift, j.isLt, torusStep, reduceMod]
    · intro i hi hij
      have h := Finset.mem_range.mp hi
      have hne : j ≠ ⟨i,h⟩ := fun he => hij (congrArg Fin.val he.symm)
      simp [shift, h, torusStep, hne]
  rw [← hd, ← h0]
  refine gap_path J β p d _ fun i hi => ?_
  have he : p (i+1) = p i + (z ⟨i,hi⟩) • torusStep ⟨i,hi⟩ := by
    simp [p, Finset.sum_range_succ, shift, hi, add_assoc]
  rw [he]
  exact (int_axis_path hs _ _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (Finset.single_le_sum (f := fun j => |(z j : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ⟨i,hi⟩)) 2) ha)

theorem macro_scale {R : ℕ → ℝ} {N : ℕ → ℕ} {c B : ℝ}
    (hc : 0 < c) (hb : 0 < B) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (N n : ℝ) / R n ^ (1 + c)) atTop atTop) :
    Tendsto (fun n => (⌊B * R n ^ (1+c)⌋₊ : ℝ) / R n) atTop atTop ∧
    (∀ᶠ n in atTop, ⌊B * R n ^ (1+c)⌋₊ ≤ N n) ∧
    (∀ᶠ n in atTop, (⌊B * R n ^ (1+c)⌋₊ : ℝ) ≤ B * R n ^ (1+c)) := by
  have hu : ∀ᶠ n in atTop, (⌊B * R n ^ (1+c)⌋₊ : ℝ) ≤ B * R n ^ (1+c) := by
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn
    exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, hu⟩
  · rw [tendsto_atTop]
    intro b
    have h := (tendsto_rpow_atTop hc).comp hR
    filter_upwards [h.eventually (eventually_ge_atTop ((b+1)/B)),
      hR.eventually (eventually_ge_atTop 1)] with n h₁ h₂
    have hn := zero_lt_one.trans_le h₂
    have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h₁) hn.le
    rw [le_div_iff₀ hn]
    have hlt := Nat.lt_floor_add_one (B * R n ^ (1+c))
    rw [Real.rpow_add hn, Real.rpow_one] at hlt
    rw [Real.rpow_add hn, Real.rpow_one]
    simp only [Function.comp_apply] at he
    linarith
  · filter_upwards [hu, hLR.eventually (eventually_ge_atTop B),
      hR.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃
    exact_mod_cast h₁.trans ((le_div_iff₀ (by positivity : 0 < R n ^ (1+c))).mp h₂)

end Spatial

/-- Proposition 3.2, mean-square displacement estimate. -/
theorem prop_3_2_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        ∀ (x : Torus d L) (z : Fin d → ℤ),
          kacMoment (kacProfile K R L) β (Fin 2) (fun σ =>
            (jOverlap (kacProfile K R L) (σ 0) (σ 1) (x + reduceMod d L z) -
              jOverlap (kacProfile K R L) (σ 0) (σ 1) x) ^ 2) ≤
          C * ((∑ i, |(z i : ℝ)|) / R) ^ 2 * R ^ (-(rateExponent d / 6)) := by
  obtain ⟨R₁, h₁, hrate⟩ := theorem_1_1_b_proof hd hK
  refine ⟨R₁, h₁, fun β Cβ hβ hAL => ?_⟩
  obtain ⟨C, hC⟩ := hrate β Cβ hβ hAL
  refine ⟨(d : ℝ) ^ 2 * |C|, fun R hR L _ hL x z => ?_⟩
  obtain ⟨B, hb, he, _, hE⟩ := hC R hR L hL
  have h₀ := zero_lt_one.trans_le (h₁.trans hR)
  have hz := (pow_pos h₀ d).trans_le
    (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK h₀)
  have hj := sec_1_1_kacProfile_coupling_proof hK h₀ hz L
  have hval := he.symm.trans_le (hE.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have hs := Spatial.steps_of_energy h₀ hj hb hval
  let J := kacProfile K R L
  rw [Spatial.moment_pair J β (fun σ τ =>
    (jOverlap J σ τ (x + reduceMod d L z) - jOverlap J σ τ x) ^ 2)]
  exact (Spatial.gap_vector hs (by positivity) x z).trans_eq (by ring)

/-- Proposition 3.2 for cubic windows. -/
theorem prop_3_2_window_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (x₀ : ∀ n, Torus d (L n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊,
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
          overlap (cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε := by
  obtain ⟨hWR, hw, hb⟩ := Spatial.macro_scale hc hA₀ hR hLR
  intro ε hε
  filter_upwards [Spatial.macro_cavity hd hK hβ hAL hca hR hWR hw hb ε hε] with n hn
  exact hn (x₀ n)

end KacSpinGlass
