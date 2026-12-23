-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityPairFun

/-!
# Two temperatures: from an approximate identity to `RefIdentity`

`TwoTemp.refIdentity_of_approx`: if the identity holds for all blocks and all bounded functions `F`,
with functions `A n (r)` in place of `c (r)` and up to errors `ε n · sup |F|` with `ε n → 0`, then
it holds with one bounded function `c`. On the block of the two references alone the identity says
that `A n (r)` is close in `L¹` to the conditional mean, given `r`, of a bounded observable; this
is `c`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [mS : MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## Sums over a block and the additional labels -/

section BlockSum

/-- `∑_{l ∈ I} β_l G_l - ∑_b n_b β_b G_{(b, N b)}`, where `n_b` labels of `I` have the type `b`. -/
noncomputable def blockSum (β : Bool → ℝ) (I : Finset TLabel) (N : Bool → ℕ) (G : TLabel → ℝ) :
    ℝ :=
  ∑ l ∈ I, β l.1 * G l - ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * G (b, N b)

theorem ibpDrift_eq (I : Finset TLabel) (N : Bool → ℕ) (R : TArr) (m : TLabel → ℝ) (l₀ : TLabel) :
    ibpDrift β Q I N R m l₀ = blockSum β I N fun l => diagQ Q R l₀ l * m l := rfl

theorem blockSum_mul (I : Finset TLabel) (N : Bool → ℕ) (c : ℝ) (G : TLabel → ℝ) :
    blockSum β I N (fun l => c * G l) = c * blockSum β I N G := by
  simp only [blockSum, mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem blockSum_add (I : Finset TLabel) (N : Bool → ℕ) (G G' : TLabel → ℝ) :
    blockSum β I N (fun l => G l + G' l) = blockSum β I N G + blockSum β I N G' := by
  simp only [blockSum, mul_add, Finset.sum_add_distrib]
  ring

theorem blockSum_sub (I : Finset TLabel) (N : Bool → ℕ) (G G' : TLabel → ℝ) :
    blockSum β I N (fun l => G l - G' l) = blockSum β I N G - blockSum β I N G' := by
  simp only [blockSum, mul_sub, Finset.sum_sub_distrib]
  ring

theorem abs_blockSum_le (hβ : ∀ a, 0 < β a) (I : Finset TLabel) (N : Bool → ℕ) {G G' : TLabel → ℝ}
    (h : ∀ l, |G l| ≤ G' l) : |blockSum β I N G| ≤ ∑ l ∈ I, β l.1 * G' l
      + ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b * G' (b, N b) := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_pos (hβ _)]
    exact mul_le_mul_of_nonneg_left (h l) (hβ _).le
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have h1 : 0 ≤ ((I.filter fun l => l.1 = b).card : ℝ) * β b :=
      mul_nonneg (Nat.cast_nonneg _) (hβ _).le
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left (h _) h1

theorem integrable_blockSum {G : TLabel → S → ℝ} (hG : ∀ l, Integrable (G l) P)
    (I : Finset TLabel) (N : Bool → ℕ) :
    Integrable (fun s => blockSum β I N fun l => G l s) P :=
  (integrable_finsetSum _ fun l _ => (hG l).const_mul _).sub
    (integrable_finsetSum _ fun b _ => (hG (b, N b)).const_mul _)

theorem integral_blockSum {G : TLabel → S → ℝ} (hG : ∀ l, Integrable (G l) P)
    (I : Finset TLabel) (N : Bool → ℕ) :
    ∫ s, blockSum β I N (fun l => G l s) ∂P = blockSum β I N fun l => ∫ s, G l s ∂P := by
  simp only [blockSum]
  rw [integral_sub (integrable_finsetSum _ fun l _ => (hG l).const_mul _)
    (integrable_finsetSum _ fun b _ => (hG (b, N b)).const_mul _),
    integral_finsetSum _ fun l _ => (hG l).const_mul _,
    integral_finsetSum _ fun b _ => (hG (b, N b)).const_mul _]
  simp only [integral_const_mul]

theorem blockSum_refs (a : Bool) (G : TLabel → ℝ) :
    blockSum β {(a, 0), (a, 1)} (fun _ => 2) G = β a * (G (a, 0) + G (a, 1) - 2 * G (a, 2)) := by
  rw [blockSum, Finset.sum_pair (by simp), Fintype.sum_bool]
  cases a <;> simp [Finset.filter_insert, Finset.filter_singleton] <;> ring

theorem TwoTemp.dom_drift (h : TwoTemp β μ Q c₁ P X U M)
    (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (I : Finset TLabel)
    (N : Bool → ℕ) (l₀ : TLabel) : FieldDom P M fun s => ibpDrift β Q I N (X s) (M s) l₀ := by
  have h1 : ∀ l, FieldDom P M fun s => diagQ Q (X s) l₀ l * M s l := fun l =>
    (h.dom_test (h.test_diagX hQ l₀ l)).mul (h.dom_M l)
  exact (FieldDom.sum I fun l _ => (h1 l).const_mul _).sub
    (FieldDom.sum Finset.univ fun b _ => (h1 (b, N b)).const_mul _)

end BlockSum

/-! ## The error of an approximate identity -/

section Error

/-- The error in the identity with the function `A` of the overlap of the two references. -/
noncomputable def refError (β : Bool → ℝ) (P : Measure S) (X U : S → TArr) (a : Bool)
    (obs : S → TLabel → ℝ) (A : ℝ → ℝ) (I : Finset TLabel) (N : Bool → ℕ)
    (F : TArr × TArr → ℝ) : ℝ :=
  β a * ∫ s, F (X s, U s) * A (refOverlap X a s) ∂P
    - blockSum β I N fun l => ∫ s, F (X s, U s) * obs s l ∂P

theorem refIdentity_of_refError {a : Bool} {obs : S → TLabel → ℝ} {c : ℝ → ℝ}
    (h : ∀ I : Finset TLabel, (a, 0) ∈ I → (a, 1) ∈ I → ∀ N : Bool → ℕ, (∀ b, (b, N b) ∉ I) →
      ∀ F : TArr × TArr → ℝ, Measurable F → (∃ B, ∀ R, |F R| ≤ B) → OnBlock I F →
        refError β P X U a obs c I N F = 0) : RefIdentity β P X U a obs c := by
  intro I h0 h1 N hN F hF hb hI
  have h2 := h I h0 h1 N hN F hF hb hI
  rw [refError, blockSum] at h2
  simp only [refOverlap] at h2
  linarith

/-- The observable whose conditional mean is the function `c`. -/
noncomputable def refObs (a : Bool) (obs : S → TLabel → ℝ) (s : S) : ℝ :=
  obs s (a, 0) + obs s (a, 1) - 2 * obs s (a, 2)

variable (h : TwoTemp β μ Q c₁ P X U M) {a : Bool} {obs : S → TLabel → ℝ} {B₀ : ℝ}
  (hom : ∀ l, Measurable fun s => obs s l) (hob : ∀ l, ∀ᵐ s ∂P, |obs s l| ≤ B₀)
include h

theorem TwoTemp.integrable_ref_mul {A : ℝ → ℝ} (hAi : Integrable (fun s => A (refOverlap X a s)) P)
    {F : TArr × TArr → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ R, |F R| ≤ B) :
    Integrable (fun s => F (X s, U s) * A (refOverlap X a s)) P := by
  have := h.prob
  exact integrable_arr_mul h.meas_pair hF hB hAi

/-- Two functions of the overlap that are close in `L¹` give close errors. -/
theorem TwoTemp.abs_refError_sub_le (hβ : ∀ a, 0 < β a) {A A' : ℝ → ℝ}
    (hA : Integrable (fun s => A (refOverlap X a s)) P)
    (hA' : Integrable (fun s => A' (refOverlap X a s)) P) (I : Finset TLabel) (N : Bool → ℕ)
    {F : TArr × TArr → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ R, |F R| ≤ B) :
    |refError β P X U a obs A I N F - refError β P X U a obs A' I N F|
      ≤ β a * (B * ∫ s, |A (refOverlap X a s) - A' (refOverlap X a s)| ∂P) := by
  have := h.prob
  rw [refError, refError, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (hβ a)]
  exact mul_le_mul_of_nonneg_left (abs_integral_test_sub_le h.meas_pair hF hB hA hA') (hβ a).le

include hom hob

theorem TwoTemp.integrable_obs (l : TLabel) : Integrable (fun s => obs s l) P := by
  have := h.prob
  exact Integrable.of_bound (hom l).aestronglyMeasurable B₀ (hob l)

theorem TwoTemp.integrable_refObs : Integrable (refObs a obs) P :=
  ((h.integrable_obs hom hob _).add (h.integrable_obs hom hob _)).sub
    ((h.integrable_obs hom hob _).const_mul 2)

omit h hom in
theorem ae_abs_refObs_le : ∀ᵐ s ∂P, |refObs a obs s| ≤ 4 * B₀ := by
  filter_upwards [hob (a, 0), hob (a, 1), hob (a, 2)] with s h0 h1 h2
  rw [abs_le] at *
  unfold refObs
  exact ⟨by linarith [h0.1, h1.1, h2.2], by linarith [h0.2, h1.2, h2.1]⟩

/-- The error on the block of the two references. -/
theorem TwoTemp.refError_refs {A : ℝ → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) :
    refError β P X U a obs A {(a, 0), (a, 1)} (fun _ => 2) (fun R => φ (R.1 (a, 0) (a, 1)))
      = β a * (∫ s, φ (refOverlap X a s) * A (refOverlap X a s) ∂P
        - ∫ s, φ (refOverlap X a s) * refObs a obs s ∂P) := by
  have := h.prob
  have hF : Measurable fun R : TArr × TArr => φ (R.1 (a, 0) (a, 1)) :=
    hφ.comp ((measurable_tentry _ _).comp measurable_fst)
  have hi : ∀ l, Integrable (fun s => φ (refOverlap X a s) * obs s l) P := fun l =>
    integrable_arr_mul h.meas_pair hF (fun _ => hB _) (h.integrable_obs hom hob l)
  have h1 : ∫ s, φ (refOverlap X a s) * refObs a obs s ∂P
      = ∫ s, φ (refOverlap X a s) * obs s (a, 0) ∂P + ∫ s, φ (refOverlap X a s) * obs s (a, 1) ∂P
        - 2 * ∫ s, φ (refOverlap X a s) * obs s (a, 2) ∂P := by
    have hi2 : Integrable (fun s => φ (refOverlap X a s) * obs s (a, 0)
        + φ (refOverlap X a s) * obs s (a, 1)) P := (hi _).add (hi _)
    rw [← integral_const_mul, ← integral_add (hi _) (hi _),
      ← integral_sub hi2 ((hi _).const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [refObs]; ring)
  rw [refError, blockSum_refs, h1, ← mul_sub]
  rfl

/-- The bounded function `c`: the conditional mean of `refObs`. -/
theorem TwoTemp.exists_ref_fun : ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧
    ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      ∫ s, φ (refOverlap X a s) * c (refOverlap X a s) ∂P
        = ∫ s, φ (refOverlap X a s) * refObs a obs s ∂P := by
  have := h.prob
  obtain ⟨k, hk, he⟩ := exists_condMean_fun (P := P) (refOverlap X a) (refObs a obs)
  have hb := ae_bdd_abs_condExp_of_ae_bdd_abs
    (m := (inferInstance : MeasurableSpace ℝ).comap (refOverlap X a))
    (ae_abs_refObs_le (a := a) hob)
  refine ⟨fun x => clipAt (max (4 * B₀) 0) (k x), (continuous_clipAt _).measurable.comp hk,
    ⟨_, fun x => abs_clipAt_le (le_max_right _ _) _⟩, fun φ hφ hB => ?_⟩
  obtain ⟨B, hB⟩ := hB
  rw [← integral_mul_condMean (h.meas_ref a) (h.integrable_refObs hom hob) hφ hB]
  rw [he] at hb ⊢
  exact integral_congr_ae (hb.mono fun s hs => by
    simp only [clipAt_of_abs_le (hs.trans (le_max_left _ 0))])

/-- A small error on the block of the two references means closeness in `L¹`. -/
theorem TwoTemp.integral_abs_sub_le_of_refError {A c : ℝ → ℝ} (hA : Measurable A)
    (hc : Measurable c) (hAi : Integrable (fun s => A (refOverlap X a s)) P)
    (hci : Integrable (fun s => c (refOverlap X a s)) P)
    (he : ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      ∫ s, φ (refOverlap X a s) * c (refOverlap X a s) ∂P
        = ∫ s, φ (refOverlap X a s) * refObs a obs s ∂P) {ε : ℝ}
    (hε : ∀ F : TArr × TArr → ℝ, Measurable F → (∀ R, |F R| ≤ 1) → OnBlock {(a, 0), (a, 1)} F →
      |refError β P X U a obs A {(a, 0), (a, 1)} (fun _ => 2) F| ≤ ε) :
    β a * ∫ s, |A (refOverlap X a s) - c (refOverlap X a s)| ∂P ≤ ε := by
  let φ : ℝ → ℝ := fun x => if 0 ≤ A x - c x then 1 else -1
  have hφ : Measurable φ := Measurable.ite (measurableSet_le measurable_const (hA.sub hc))
    measurable_const measurable_const
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by simp only [φ]; split_ifs <;> simp
  have hF : Measurable fun R : TArr × TArr => φ (R.1 (a, 0) (a, 1)) :=
    hφ.comp ((measurable_tentry _ _).comp measurable_fst)
  have h1 := hε (fun R => φ (R.1 (a, 0) (a, 1))) hF (fun _ => hφ1 _) fun R R' hR => by
    simp only [(hR (a, 0) (by simp) (a, 1) (by simp)).1]
  have i1 : Integrable (fun s => φ (refOverlap X a s) * A (refOverlap X a s)) P :=
    h.integrable_ref_mul hAi hF fun _ => hφ1 _
  have i2 : Integrable (fun s => φ (refOverlap X a s) * c (refOverlap X a s)) P :=
    h.integrable_ref_mul hci hF fun _ => hφ1 _
  rw [h.refError_refs hom hob hφ hφ1, ← he φ hφ ⟨1, hφ1⟩, ← integral_sub i1 i2] at h1
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [φ]
  split_ifs with h2
  · rw [abs_of_nonneg h2]; ring
  · rw [abs_of_neg (not_le.1 h2)]; ring

/-- **From approximate identities to the identity.** -/
theorem TwoTemp.refIdentity_of_approx (hβ : ∀ a, 0 < β a) {A : ℕ → ℝ → ℝ}
    (hA : ∀ n, Measurable (A n)) (hAi : ∀ n, Integrable (fun s => A n (refOverlap X a s)) P)
    (H : ∀ I : Finset TLabel, (a, 0) ∈ I → (a, 1) ∈ I → ∀ N : Bool → ℕ, (∀ b, (b, N b) ∉ I) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ F : TArr × TArr → ℝ, Measurable F →
        ∀ B, (∀ R, |F R| ≤ B) → OnBlock I F → |refError β P X U a obs (A n) I N F| ≤ ε n * B) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧ RefIdentity β P X U a obs c := by
  have := h.prob
  obtain ⟨c, hc, ⟨Bc, hBc⟩, he⟩ := h.exists_ref_fun (a := a) hom hob
  have hci : Integrable (fun s => c (refOverlap X a s)) P := Integrable.of_bound
    (hc.comp (h.meas_ref a)).aestronglyMeasurable Bc (Eventually.of_forall fun s => hBc _)
  refine ⟨c, hc, ⟨Bc, hBc⟩, refIdentity_of_refError fun I h0 h1 N hN F hF hb hI => ?_⟩
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ _ => 0, fun _ _ => 0))
  obtain ⟨ε, hε, h2⟩ := H I h0 h1 N hN
  obtain ⟨ε', hε', h3⟩ := H {(a, 0), (a, 1)} (by simp) (by simp) (fun _ => 2) fun b => by simp
  have h4 : ∀ n, |refError β P X U a obs c I N F| ≤ ε n * B + B * ε' n := fun n => by
    have h5 := h.integral_abs_sub_le_of_refError hom hob (hA n) hc (hAi n) hci he
      (ε := ε' n) fun F' hF' hB' hI' => by simpa using h3 n F' hF' 1 hB' hI'
    have h6 := h.abs_refError_sub_le (obs := obs) hβ (hAi n) hci I N hF hB
    have h7 := h2 n F hF B hB hI
    have h8 := mul_le_mul_of_nonneg_left h5 hB0
    rw [abs_sub_comm] at h6
    have h9 := abs_add_le (refError β P X U a obs c I N F - refError β P X U a obs (A n) I N F)
      (refError β P X U a obs (A n) I N F)
    rw [sub_add_cancel] at h9
    linarith
  have h5 : Tendsto (fun n => ε n * B + B * ε' n) atTop (𝓝 0) := by
    simpa using (hε.mul_const B).add (hε'.const_mul B)
  exact abs_nonpos_iff.1 (ge_of_tendsto' h5 h4)

end Error

end KacSpinGlass.Limit
