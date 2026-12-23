-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedDefs

/-!
# Two temperatures: tools for the identities with two references

* `RefIdentity`: the form of the identities.
* `ArrTest`: measurable functions of both arrays that are almost surely bounded. The fields `site`,
  `square` and `ibp` of `TwoTemp` hold for them.
* `FieldDom`: functions bounded by an exponential of finitely many fields. They are integrable, and
  sums and products of them are of this form.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- The identity for an observable `h j` of the overlaps of the label `j` with the references. -/
def RefIdentity (β : Bool → ℝ) (P : Measure S) (X U : S → TArr) (a : Bool)
    (obs : S → TLabel → ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ (I : Finset TLabel), (a, 0) ∈ I → (a, 1) ∈ I → ∀ N : Bool → ℕ, (∀ b, (b, N b) ∉ I) →
    ∀ F : TArr × TArr → ℝ, Measurable F → (∃ B, ∀ R, |F R| ≤ B) → OnBlock I F →
      ∑ b : Bool, ((I.filter fun l => l.1 = b).card : ℝ) * β b *
          ∫ s, F (X s, U s) * obs s (b, N b) ∂P
        = ∑ l ∈ I, β l.1 * ∫ s, F (X s, U s) * obs s l ∂P
          - β a * ∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P

/-! ## Truncation -/

section Clip

/-- `x` truncated to `[-B, B]`. -/
noncomputable def clipAt (B x : ℝ) : ℝ := max (-B) (min x B)

theorem abs_clipAt_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clipAt B x| ≤ B :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clipAt_of_abs_le {B x : ℝ} (h : |x| ≤ B) : clipAt B x = x := by
  rw [clipAt, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem continuous_clipAt (B : ℝ) : Continuous (clipAt B) := by
  unfold clipAt; fun_prop

theorem abs_clipAt_le_abs {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clipAt B x| ≤ |x| := by
  by_cases h : |x| ≤ B
  · rw [clipAt_of_abs_le h]
  · exact (abs_clipAt_le hB x).trans (not_le.1 h).le

end Clip

/-! ## Measurability -/

section Measurability

theorem tt_measurable_artanh : Measurable Real.artanh := by
  unfold Real.artanh; fun_prop

theorem artanh_neg_of_abs_lt {m : ℝ} (hm : |m| < 1) : Real.artanh (-m) = -Real.artanh m := by
  apply Real.tanh_injective
  rw [Real.tanh_neg, Real.tanh_artanh (abs_lt.1 hm), Real.tanh_artanh]
  exact abs_lt.1 (by rwa [abs_neg])

theorem measurable_tentry (l l' : TLabel) : Measurable fun R : TArr => R l l' :=
  (measurable_pi_apply l').comp (measurable_pi_apply l)

theorem measurable_diagQ_entry (Q : Bool → ℝ) (l l' : TLabel) :
    Measurable fun R : TArr => diagQ Q R l l' := by
  unfold diagQ
  by_cases h : l = l'
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact measurable_tentry l l'

theorem TwoTemp.meas_pair (h : TwoTemp β μ Q c₁ P X U M) : Measurable fun s => (X s, U s) :=
  h.measX.prodMk h.measU

theorem TwoTemp.meas_M (h : TwoTemp β μ Q c₁ P X U M) (l : TLabel) : Measurable fun s => M s l :=
  (measurable_pi_apply l).comp h.measM

theorem TwoTemp.meas_field (h : TwoTemp β μ Q c₁ P X U M) (l : TLabel) :
    Measurable fun s => Real.artanh (M s l) :=
  tt_measurable_artanh.comp (h.meas_M l)

theorem TwoTemp.tanh_field (h : TwoTemp β μ Q c₁ P X U M) (s : S) (l : TLabel) :
    Real.tanh (Real.artanh (M s l)) = M s l :=
  Real.tanh_artanh (abs_lt.1 (h.bound s l))

end Measurability

/-! ## Entries are at most one -/

section Entries

theorem IsTKer.abs_le_one {R : TArr} (h : IsTKer R) (hs : ∀ l l', R l l' = R l' l)
    (hd : ∀ l, R l l = 1) (l l' : TLabel) : |R l l'| ≤ 1 := by
  by_cases hl : l = l'
  · rw [hl, hd, abs_one]
  have key : ∀ e : ℝ, 0 ≤ 1 + e ^ 2 + 2 * e * R l l' := fun e => by
    have h1 := h {l, l'} fun j => if j = l then 1 else e
    rw [Finset.sum_pair hl, Finset.sum_pair hl, Finset.sum_pair hl, hd, hd, hs l' l] at h1
    simp only [ite_true, Ne.symm hl, ite_false] at h1
    linarith
  exact abs_le.2 ⟨by linarith [key 1], by linarith [key (-1)]⟩

theorem TwoTemp.ae_abs_X_le (h : TwoTemp β μ Q c₁ P X U M) :
    ∀ᵐ s ∂P, ∀ l l', |X s l l'| ≤ 1 := by
  filter_upwards [h.kerX] with s hs l l'
  exact hs.abs_le_one (h.symmX s) (h.diagX s) l l'

theorem TwoTemp.ae_abs_U_le (h : TwoTemp β μ Q c₁ P X U M) :
    ∀ᵐ s ∂P, ∀ l l', |U s l l'| ≤ 1 := by
  filter_upwards [h.kerU] with s hs l l'
  exact hs.abs_le_one (h.symmU s) (h.diagU s) l l'

theorem abs_diagQ_le {R : TArr} (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) (hR : ∀ l l', |R l l'| ≤ 1)
    (l l' : TLabel) : |diagQ Q R l l'| ≤ 1 := by
  unfold diagQ
  split_ifs
  · rw [abs_of_pos (hQ _).1]; exact (hQ _).2.le
  · exact hR l l'

theorem diagQ_self (Q : Bool → ℝ) (R : TArr) (l : TLabel) : diagQ Q R l l = Q l.1 := ite_eq_left rfl

theorem diagQ_of_ne {R : TArr} {l l' : TLabel} (h : l ≠ l') : diagQ Q R l l' = R l l' :=
  ite_eq_right h

theorem diagQ_symm {R : TArr} (hR : ∀ l l', R l l' = R l' l) (l l' : TLabel) :
    diagQ Q R l l' = diagQ Q R l' l := by
  by_cases h : l = l'
  · rw [h]
  · rw [diagQ_of_ne h, diagQ_of_ne (Ne.symm h), hR]

end Entries

/-! ## Test functions of the arrays -/

section Tests

/-- A measurable function of both arrays that is almost surely bounded. -/
structure ArrTest (P : Measure S) (X U : S → TArr) (Φ : TArr × TArr → ℝ) : Prop where
  meas : Measurable Φ
  bdd : ∃ B, ∀ᵐ s ∂P, |Φ (X s, U s)| ≤ B

theorem ArrTest.of_bdd {Φ : TArr × TArr → ℝ} (hm : Measurable Φ) (hb : ∃ B, ∀ R, |Φ R| ≤ B) :
    ArrTest P X U Φ :=
  ⟨hm, hb.imp fun _ h => Eventually.of_forall fun _ => h _⟩

theorem ArrTest.const (c : ℝ) : ArrTest P X U fun _ => c :=
  .of_bdd measurable_const ⟨|c|, fun _ => le_rfl⟩

theorem ArrTest.mul {Φ Ψ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) (h' : ArrTest P X U Ψ) :
    ArrTest P X U fun R => Φ R * Ψ R := by
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨B', hB'⟩ := h'.bdd
  refine ⟨h.meas.mul h'.meas, B * B', ?_⟩
  filter_upwards [hB, hB'] with s h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem ArrTest.add {Φ Ψ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) (h' : ArrTest P X U Ψ) :
    ArrTest P X U fun R => Φ R + Ψ R := by
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨B', hB'⟩ := h'.bdd
  refine ⟨h.meas.add h'.meas, B + B', ?_⟩
  filter_upwards [hB, hB'] with s h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem ArrTest.congr_fun {Φ Ψ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) (he : ∀ R, Φ R = Ψ R) :
    ArrTest P X U Ψ := (funext he : Φ = Ψ) ▸ h

theorem ArrTest.const_mul (c : ℝ) {Φ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) :
    ArrTest P X U fun R => c * Φ R := (ArrTest.const c).mul h

theorem ArrTest.sub {Φ Ψ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) (h' : ArrTest P X U Ψ) :
    ArrTest P X U fun R => Φ R - Ψ R :=
  (h.add (h'.const_mul (-1))).congr_fun fun R => by ring

/-- A test function agrees almost surely with a bounded function that depends on the same labels. -/
theorem ArrTest.exists_bdd {Φ : TArr × TArr → ℝ} (h : ArrTest P X U Φ) :
    ∃ Ψ : TArr × TArr → ℝ, Measurable Ψ ∧ (∃ B, ∀ R, |Ψ R| ≤ B) ∧
      (∀ᵐ s ∂P, Ψ (X s, U s) = Φ (X s, U s)) ∧ ∀ I, OnBlock I Φ → OnBlock I Ψ := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨fun R => clipAt (max B 0) (Φ R), (continuous_clipAt _).measurable.comp h.meas,
    ⟨max B 0, fun R => abs_clipAt_le (le_max_right _ _) _⟩, ?_, fun I hI R R' hR => ?_⟩
  · filter_upwards [hB] with s hs
    exact clipAt_of_abs_le (hs.trans (le_max_left _ _))
  · simp only [hI R R' hR]

variable (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
include h

theorem TwoTemp.test_X (l l' : TLabel) : ArrTest P X U fun R => R.1 l l' :=
  ⟨(measurable_tentry l l').comp measurable_fst, 1, h.ae_abs_X_le.mono fun _ hs => hs l l'⟩

include hQ

theorem TwoTemp.test_diagX (l l' : TLabel) : ArrTest P X U fun R => diagQ Q R.1 l l' :=
  ⟨(measurable_diagQ_entry Q l l').comp measurable_fst, 1,
    h.ae_abs_X_le.mono fun _ hs => abs_diagQ_le hQ hs l l'⟩

theorem TwoTemp.test_diagU (l l' : TLabel) : ArrTest P X U fun R => diagQ Q R.2 l l' :=
  ⟨(measurable_diagQ_entry Q l l').comp measurable_snd, 1,
    h.ae_abs_U_le.mono fun _ hs => abs_diagQ_le hQ hs l l'⟩

end Tests

end KacSpinGlass.Limit
