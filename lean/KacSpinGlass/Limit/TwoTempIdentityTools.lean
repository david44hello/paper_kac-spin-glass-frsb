-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempIdentityBasic

/-!
# Two temperatures: the fields of `TwoTemp` for test functions, and domination by the fields

`site_test`, `ibp_test`: the correlation of two spins and the integration by parts for functions of
the arrays that are only almost surely bounded. `FieldDom`: functions bounded by an exponential of
finitely many fields.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-! ## The fields of the structure for test functions -/

section Fields

/-- The correlation of two spins, with the entry `Q` on the diagonal. -/
theorem TwoTemp.site_test (h : TwoTemp β μ Q c₁ P X U M) {Φ : TArr × TArr → ℝ}
    (hΦ : ArrTest P X U Φ) (l l' : TLabel) :
    ∫ s, Φ (X s, U s) * (M s l * M s l') ∂P = ∫ s, Φ (X s, U s) * diagQ Q (U s) l l' ∂P := by
  obtain ⟨Ψ, hm, hb, he, -⟩ := hΦ.exists_bdd
  have h1 : ∫ s, Φ (X s, U s) * (M s l * M s l') ∂P = ∫ s, Ψ (X s, U s) * (M s l * M s l') ∂P :=
    integral_congr_ae (he.mono fun s hs => by simp only [hs])
  have h2 : ∫ s, Φ (X s, U s) * diagQ Q (U s) l l' ∂P
      = ∫ s, Ψ (X s, U s) * diagQ Q (U s) l l' ∂P :=
    integral_congr_ae (he.mono fun s hs => by simp only [hs])
  rw [h1, h2]
  by_cases hl : l = l'
  · subst hl
    simp only [diagQ_self, ← pow_two]
    exact h.square Ψ hm hb l
  · simp only [diagQ_of_ne hl]
    exact h.site Ψ hm hb l l' hl

/-- The sum on the right side of the integration by parts, without the derivative. -/
noncomputable def ibpDrift (β : Bool → ℝ) (Q : Bool → ℝ) (I : Finset TLabel) (N : Bool → ℕ)
    (R : TArr) (m : TLabel → ℝ) (l₀ : TLabel) : ℝ :=
  ∑ l ∈ I, β l.1 * (diagQ Q R l₀ l * m l)
    - ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b *
        (diagQ Q R l₀ (b, N b) * m (b, N b))

/-- The right side of the integration by parts. -/
theorem ibp_right_eq {I : Finset TLabel} {l₀ : TLabel} (hl₀ : l₀ ∈ I) {N : Bool → ℕ}
    (hN : ∀ b, (b, N b) ∉ I) (R : TArr) (m : TLabel → ℝ) (g : ℝ) (d : I → ℝ) :
    (∑ l : I, β l₀.1 * β l.1.1 * diagQ Q R l₀ l * (d l + g * m l))
        - g * ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) *
          (β l₀.1 * β b * R l₀ (b, N b) * m (b, N b))
      = β l₀.1 * (∑ l : I, β l.1.1 * diagQ Q R l₀ l * d l + g * ibpDrift β Q I N R m l₀) := by
  have h1 : ∀ b, R l₀ (b, N b) = diagQ Q R l₀ (b, N b) := fun b =>
    (diagQ_of_ne fun e : l₀ = (b, N b) => hN b (by rwa [← e])).symm
  have h2 : ∑ l ∈ I, β l.1 * (diagQ Q R l₀ l * m l)
      = ∑ l : I, β l.1.1 * (diagQ Q R l₀ l * m l) :=
    (Finset.sum_coe_sort I fun l => β l.1 * (diagQ Q R l₀ l * m l)).symm
  rw [ibpDrift, h2]
  simp only [h1, mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [add_sub_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring

/-- Integration by parts for a test function of the arrays. -/
theorem TwoTemp.ibp_test (h : TwoTemp β μ Q c₁ P X U M) {I : Finset TLabel} {l₀ : TLabel}
    (hl₀ : l₀ ∈ I) {N : Bool → ℕ} (hN : ∀ b, (b, N b) ∉ I) {Φ : TArr × TArr → ℝ}
    (hΦ : ArrTest P X U Φ) (hI : OnBlock I Φ) {g : (I → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hb : ∃ C c : ℝ, ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) :
    ∫ s, Φ (X s, U s) * (Real.artanh (M s l₀) * g fun l => Real.artanh (M s l)) ∂P
      = β l₀.1 * ∫ s, Φ (X s, U s) *
        (∑ l : I, β l.1.1 * diagQ Q (X s) l₀ l *
            fderiv ℝ g (fun l => Real.artanh (M s l)) (Pi.single l 1)
          + g (fun l => Real.artanh (M s l)) * ibpDrift β Q I N (X s) (M s) l₀) ∂P := by
  obtain ⟨Ψ, hm, hbd, he, hblock⟩ := hΦ.exists_bdd
  have h1 := h.ibp I l₀ hl₀ N hN Ψ hm hbd (hblock I hI) g hg hb
  rw [← integral_const_mul]
  refine (integral_congr_ae (he.mono fun s hs => ?_)).trans (h1.trans
    (integral_congr_ae (he.mono fun s hs => ?_)))
  · simp only [hs]
  · simp only [hs]
    rw [ibp_right_eq hl₀ hN]
    ring

end Fields

/-! ## Domination by the fields -/

section Dom

/-- `H` is bounded by an exponential of the fields of finitely many labels. -/
structure FieldDom (P : Measure S) (M : S → TLabel → ℝ) (H : S → ℝ) : Prop where
  meas : AEStronglyMeasurable H P
  bdd : ∃ C c : ℝ, ∃ I : Finset TLabel, 0 ≤ C ∧ 0 ≤ c ∧
    ∀ᵐ s ∂P, |H s| ≤ C * Real.exp (c * ∑ l ∈ I, |Real.artanh (M s l)|)

theorem fieldExp_mono {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') {I I' : Finset TLabel} (hI : I ⊆ I')
    (y : TLabel → ℝ) : Real.exp (c * ∑ l ∈ I, |y l|) ≤ Real.exp (c' * ∑ l ∈ I', |y l|) := by
  refine Real.exp_le_exp.2 (mul_le_mul hcc ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (hc.trans hcc))
  exact Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => abs_nonneg _

theorem FieldDom.integrable (h : TwoTemp β μ Q c₁ P X U M) {H : S → ℝ} (hH : FieldDom P M H) :
    Integrable H P := by
  obtain ⟨C, c, I, -, -, hb⟩ := hH.bdd
  exact ((h.expY c I).const_mul C).mono' hH.meas (hb.mono fun s hs => hs)

theorem FieldDom.of_bdd {H : S → ℝ} (hm : AEStronglyMeasurable H P) {B : ℝ}
    (hB : ∀ᵐ s ∂P, |H s| ≤ B) : FieldDom P M H :=
  ⟨hm, max B 0, 0, ∅, le_max_right _ _, le_rfl, hB.mono fun s hs => by
    simpa using Or.inl hs⟩

theorem FieldDom.const (c : ℝ) : FieldDom P M fun _ => c :=
  .of_bdd aestronglyMeasurable_const (Eventually.of_forall fun _ => le_rfl)

theorem FieldDom.add {H H' : S → ℝ} (h : FieldDom P M H) (h' : FieldDom P M H') :
    FieldDom P M fun s => H s + H' s := by
  classical
  obtain ⟨C, c, I, hC, hc, hb⟩ := h.bdd
  obtain ⟨C', c', I', hC', hc', hb'⟩ := h'.bdd
  refine ⟨h.meas.add h'.meas, C + C', c + c', I ∪ I', add_nonneg hC hC', add_nonneg hc hc', ?_⟩
  filter_upwards [hb, hb'] with s h1 h2
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
  · exact mul_le_mul_of_nonneg_left (fieldExp_mono hc (by linarith) Finset.subset_union_left _) hC
  · exact mul_le_mul_of_nonneg_left
      (fieldExp_mono hc' (by linarith) Finset.subset_union_right _) hC'

theorem FieldDom.mul {H H' : S → ℝ} (h : FieldDom P M H) (h' : FieldDom P M H') :
    FieldDom P M fun s => H s * H' s := by
  classical
  obtain ⟨C, c, I, hC, hc, hb⟩ := h.bdd
  obtain ⟨C', c', I', hC', hc', hb'⟩ := h'.bdd
  refine ⟨h.meas.mul h'.meas, C * C', c + c', I ∪ I', mul_nonneg hC hC', add_nonneg hc hc', ?_⟩
  filter_upwards [hb, hb'] with s h1 h2
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (abs_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (fieldExp_mono hc le_rfl Finset.subset_union_left _) hC
  · exact mul_le_mul_of_nonneg_left (fieldExp_mono hc' le_rfl Finset.subset_union_right _) hC'

theorem FieldDom.const_mul (c : ℝ) {H : S → ℝ} (h : FieldDom P M H) :
    FieldDom P M fun s => c * H s := (FieldDom.const c).mul h

theorem FieldDom.neg {H : S → ℝ} (h : FieldDom P M H) : FieldDom P M fun s => -H s := by
  simpa using h.const_mul (-1)

theorem FieldDom.sub {H H' : S → ℝ} (h : FieldDom P M H) (h' : FieldDom P M H') :
    FieldDom P M fun s => H s - H' s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem FieldDom.sum {ι : Type*} (T : Finset ι) {H : ι → S → ℝ}
    (h : ∀ i ∈ T, FieldDom P M (H i)) : FieldDom P M fun s => ∑ i ∈ T, H i s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using FieldDom.const 0
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (h : TwoTemp β μ Q c₁ P X U M)
include h

theorem TwoTemp.dom_test {Φ : TArr × TArr → ℝ} (hΦ : ArrTest P X U Φ) :
    FieldDom P M fun s => Φ (X s, U s) := by
  obtain ⟨B, hB⟩ := hΦ.bdd
  exact .of_bdd (hΦ.meas.comp h.meas_pair).aestronglyMeasurable hB

theorem TwoTemp.dom_M (l : TLabel) : FieldDom P M fun s => M s l :=
  .of_bdd (h.meas_M l).aestronglyMeasurable (Eventually.of_forall fun s => (h.bound s l).le)

theorem TwoTemp.dom_exp_field (c : ℝ) (l : TLabel) :
    FieldDom P M fun s => Real.exp (c * Real.artanh (M s l)) := by
  refine ⟨(Real.measurable_exp.comp ((h.meas_field l).const_mul c)).aestronglyMeasurable,
    1, |c|, {l}, zero_le_one, abs_nonneg _, Eventually.of_forall fun s => ?_⟩
  rw [Real.abs_exp, one_mul, Finset.sum_singleton, ← abs_mul]
  exact Real.exp_le_exp.2 (le_abs_self _)

theorem TwoTemp.dom_field (l : TLabel) : FieldDom P M fun s => Real.artanh (M s l) := by
  refine ⟨(h.meas_field l).aestronglyMeasurable, 1, 1, {l}, zero_le_one, zero_le_one,
    Eventually.of_forall fun s => ?_⟩
  rw [one_mul, one_mul, Finset.sum_singleton]
  linarith [Real.add_one_le_exp |Real.artanh (M s l)|]

end Dom

end KacSpinGlass.Limit
