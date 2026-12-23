-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TwoTempAlgebraBasic

/-!
# Two temperatures: observables that vanish for the labels of one type

`refVec Q a R l` is the vector `(r, x, y, x')`: the overlap `r` of the references `(a, 0), (a, 1)`,
the overlaps `x, y` of the label `l` with them, and the entry `x'` of the second array for `l` and
the first reference. An observable `G (r, x, y, x')` with the identity `RefIdentity` is called
admissible (`IsRefObs`). The admissible observables are a module over the functions of `r`.

If an observable `H` is a uniform limit of admissible ones for `r ∈ D`, if `|H| ≤ C (|x| + |y|)`,
and if `H` vanishes for the labels of type `a`, then it vanishes for those of the other type, too:
by the identity `E (H_j - H_j')² = 0` for two labels of the other type, so all `H_j` agree, and
there are labels with arbitrarily small `x, y`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {β : Bool → ℝ} {μ : Bool → Measure ℝ} {Q : Bool → ℝ} {c₁ : Bool → ℕ → ℝ → ℝ}
  {S : Type*} [MeasurableSpace S] {P : Measure S}
  {X U : S → TArr} {M : S → TLabel → ℝ}

/-- The vector `(r, x, y, x')` of the label `l`. -/
noncomputable def refVec (Q : Bool → ℝ) (a : Bool) (R : TArr × TArr) (l : TLabel) :
    ℝ × ℝ × ℝ × ℝ :=
  (R.1 (a, 0) (a, 1), diagQ Q R.1 (a, 0) l, diagQ Q R.1 (a, 1) l, diagQ Q R.2 (a, 0) l)

/-- The set of the vectors `(r, x, y, x')` with `x, y, x'` in `[-1, 1]`. -/
def obsCube : Set (ℝ × ℝ × ℝ × ℝ) := {v | |v.2.1| ≤ 1 ∧ |v.2.2.1| ≤ 1 ∧ |v.2.2.2| ≤ 1}

theorem measurable_diagQ₁ (l l' : TLabel) :
    Measurable fun R : TArr × TArr => diagQ Q R.1 l l' := by
  unfold diagQ
  split_ifs
  · exact measurable_const
  · exact measurable_tentry₁ _ _

theorem measurable_diagQ₂ (l l' : TLabel) :
    Measurable fun R : TArr × TArr => diagQ Q R.2 l l' := by
  unfold diagQ
  split_ifs
  · exact measurable_const
  · exact measurable_tentry₂ _ _

theorem measurable_refObs (a : Bool) (l : TLabel) :
    Measurable fun R : TArr × TArr => refVec Q a R l :=
  (measurable_tentry₁ _ _).prodMk ((measurable_diagQ₁ _ _).prodMk
    ((measurable_diagQ₁ _ _).prodMk (measurable_diagQ₂ _ _)))

theorem measurableSet_obsCube : MeasurableSet obsCube := by
  have h1 : Measurable fun v : ℝ × ℝ × ℝ × ℝ => |v.2.1| := by fun_prop
  have h2 : Measurable fun v : ℝ × ℝ × ℝ × ℝ => |v.2.2.1| := by fun_prop
  have h3 : Measurable fun v : ℝ × ℝ × ℝ × ℝ => |v.2.2.2| := by fun_prop
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le h2 measurable_const).inter (measurableSet_le h3 measurable_const))

theorem TwoTemp.refObs_mem (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    (a : Bool) : ∀ᵐ s ∂P, ∀ l, refVec Q a (X s, U s) l ∈ obsCube := by
  filter_upwards [h.entry_le] with s hs l
  exact ⟨abs_diagQ_entry_le hQ (hs _ _).1, abs_diagQ_entry_le hQ (hs _ _).1, abs_diagQ_entry_le hQ
      (hs _ _).2⟩

/-- Admissible observables: measurable, bounded on the cube, with the identity. -/
structure IsRefObs (β : Bool → ℝ) (Q : Bool → ℝ) (P : Measure S) (X U : S → TArr) (a : Bool)
    (G : ℝ × ℝ × ℝ × ℝ → ℝ) : Prop where
  meas : Measurable G
  bound : ∃ B, ∀ v ∈ obsCube, |G v| ≤ B
  ident : ∃ c : ℝ → ℝ, Measurable c ∧ (∃ B, ∀ r, |c r| ≤ B) ∧
    RefIdentity β P X U a (fun s l => G (refVec Q a (X s, U s) l)) c

/-! ## Integrability -/

theorem TwoTemp.integrable_refVec (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1)
    {a : Bool} {F : TArr × TArr → ℝ} (hF : Measurable F) (hFb : ∃ B, ∀ R, |F R| ≤ B)
    {G : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : Measurable G) (hGb : ∃ B, ∀ v ∈ obsCube, |G v| ≤ B)
    (l : TLabel) : Integrable (fun s => F (X s, U s) * G (refVec Q a (X s, U s) l)) P := by
  have := h.prob
  obtain ⟨B, hB⟩ := hFb
  obtain ⟨B', hB'⟩ := hGb
  refine Integrable.of_bound (C := B * B') ?_ ?_
  · exact ((hF.comp h.measXU).mul
      (hG.comp ((measurable_refObs a l).comp h.measXU))).aestronglyMeasurable
  · filter_upwards [h.refObs_mem hQ a] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (hB' _ (hs l)) (abs_nonneg _) ((abs_nonneg _).trans (hB (X s, U s)))

theorem TwoTemp.integrable_ref (h : TwoTemp β μ Q c₁ P X U M) {l l' : TLabel}
    {F : TArr × TArr → ℝ} (hF : Measurable F) (hFb : ∃ B, ∀ R, |F R| ≤ B)
    {c : ℝ → ℝ} (hc : Measurable c) (hcb : ∃ B, ∀ r, |c r| ≤ B) :
    Integrable (fun s => F (X s, U s) * c (X s l l')) P := by
  have := h.prob
  obtain ⟨B, hB⟩ := hFb
  obtain ⟨B', hB'⟩ := hcb
  refine Integrable.of_bound (C := B * B') ?_ (ae_of_all _ fun s => ?_)
  · exact ((hF.comp h.measXU).mul
      (hc.comp ((measurable_tentry₁ l l').comp h.measXU))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (hB' _) (abs_nonneg _) ((abs_nonneg _).trans (hB (X s, U s)))

/-! ## Admissible observables are a module over the functions of `r` -/

theorem IsRefObs.zero (a : Bool) : IsRefObs β Q P X U a fun _ => 0 where
  meas := measurable_const
  bound := ⟨0, fun _ _ => by simp⟩
  ident := ⟨fun _ => 0, measurable_const, ⟨0, fun _ => by simp⟩,
    fun I _ _ N _ F _ _ _ => by simp⟩

theorem IsRefObs.add (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool}
    {G G' : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : IsRefObs β Q P X U a G) (hG' : IsRefObs β Q P X U a G') :
    IsRefObs β Q P X U a fun v => G v + G' v where
  meas := hG.meas.add hG'.meas
  bound := by
    obtain ⟨B, hB⟩ := hG.bound
    obtain ⟨B', hB'⟩ := hG'.bound
    exact ⟨B + B', fun v hv => (abs_add_le _ _).trans (add_le_add (hB v hv) (hB' v hv))⟩
  ident := by
    obtain ⟨c, hc, ⟨B, hB⟩, hi⟩ := hG.ident
    obtain ⟨c', hc', ⟨B', hB'⟩, hi'⟩ := hG'.ident
    refine ⟨fun r => c r + c' r, hc.add hc',
      ⟨B + B', fun r => (abs_add_le _ _).trans (add_le_add (hB r) (hB' r))⟩, ?_⟩
    intro I h0 h1 N hN F hF hFb hFI
    have e1 := hi I h0 h1 N hN F hF hFb hFI
    have e2 := hi' I h0 h1 N hN F hF hFb hFI
    have hsum : ∀ l, ∫ s, F (X s, U s) *
        (G (refVec Q a (X s, U s) l) + G' (refVec Q a (X s, U s) l)) ∂P
        = ∫ s, F (X s, U s) * G (refVec Q a (X s, U s) l) ∂P
          + ∫ s, F (X s, U s) * G' (refVec Q a (X s, U s) l) ∂P := fun l => by
      simp only [mul_add]
      exact integral_add (h.integrable_refVec hQ hF hFb hG.meas hG.bound l)
        (h.integrable_refVec hQ hF hFb hG'.meas hG'.bound l)
    have hsc : ∫ s, F (X s, U s) * (c (X s (a, 0) (a, 1)) + c' (X s (a, 0) (a, 1))) ∂P
        = ∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P
          + ∫ s, F (X s, U s) * c' (X s (a, 0) (a, 1)) ∂P := by
      simp only [mul_add]
      exact integral_add (h.integrable_ref hF hFb hc ⟨B, hB⟩)
        (h.integrable_ref hF hFb hc' ⟨B', hB'⟩)
    simp only [hsum, hsc]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith

theorem IsRefObs.smul {a : Bool} {G : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : IsRefObs β Q P X U a G)
    {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∃ B, ∀ r, |w r| ≤ B) :
    IsRefObs β Q P X U a fun v => w v.1 * G v where
  meas := (hw.comp measurable_fst).mul hG.meas
  bound := by
    obtain ⟨B, hB⟩ := hG.bound
    obtain ⟨B', hB'⟩ := hwb
    refine ⟨B' * B, fun v hv => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hB' _) (hB v hv) (abs_nonneg _) ((abs_nonneg _).trans (hB' v.1))
  ident := by
    obtain ⟨c, hc, ⟨B, hB⟩, hi⟩ := hG.ident
    obtain ⟨B', hB'⟩ := hwb
    have hbd : ∀ {f g : ℝ} {C D : ℝ}, |f| ≤ C → |g| ≤ D → |f * g| ≤ C * D := by
      intro f g C D hf hg
      rw [abs_mul]
      exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)
    refine ⟨fun r => w r * c r, hw.mul hc, ⟨B' * B, fun r => hbd (hB' r) (hB r)⟩, ?_⟩
    intro I h0 h1 N hN F hF ⟨C, hC⟩ hFI
    have key := hi I h0 h1 N hN (fun R => F R * w (R.1 (a, 0) (a, 1)))
      (hF.mul (hw.comp (measurable_tentry₁ _ _))) ⟨C * B', fun R => hbd (hC R) (hB' _)⟩
      (fun R R' hR => by
        simp only []
        rw [hFI R R' hR, (hR _ h0 _ h1).1])
    simp only [mul_assoc] at key
    simpa only [refVec, mul_assoc] using key

theorem IsRefObs.sum (h : TwoTemp β μ Q c₁ P X U M) (hQ : ∀ a, Q a ∈ Ioo (0 : ℝ) 1) {a : Bool}
    {ι : Type*} (t : Finset ι) {G : ι → ℝ × ℝ × ℝ × ℝ → ℝ}
    (hG : ∀ i ∈ t, IsRefObs β Q P X U a (G i)) :
    IsRefObs β Q P X U a fun v => ∑ i ∈ t, G i v := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsRefObs.zero a
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact IsRefObs.add h hQ (hG i (Finset.mem_insert_self _ _))
      (ih fun j hj => hG j (Finset.mem_insert_of_mem hj))

/-! ## The identity for three labels -/

theorem sum_bool_type (a : Bool) (f : Bool → ℝ) : ∑ b, f b = f a + f (!a) := by
  cases a <;> simp [add_comm]

theorem card_two_ref (a b : Bool) :
    ((({(a, 0), (a, 1)} : Finset TLabel).filter fun l => l.1 = b).card)
      = if b = a then 2 else 0 := by
  cases a <;> cases b <;> decide

theorem card_three_ref (a b : Bool) :
    ((({(a, 0), (a, 1), (!a, 0)} : Finset TLabel).filter fun l => l.1 = b).card)
      = if b = a then 2 else 1 := by
  cases a <;> cases b <;> decide

/-- The identity without a label of the other type. -/
theorem RefIdentity.two (hβ : ∀ a, 0 < β a) {a : Bool} {obs : S → TLabel → ℝ} {c : ℝ → ℝ}
    (hi : RefIdentity β P X U a obs c) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hFb : ∃ B, ∀ R, |F R| ≤ B) (hFI : OnBlock {(a, 0), (a, 1)} F) :
    ∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P
      = ∫ s, F (X s, U s) * obs s (a, 0) ∂P + ∫ s, F (X s, U s) * obs s (a, 1) ∂P
        - 2 * ∫ s, F (X s, U s) * obs s (a, 2) ∂P := by
  have key := hi {(a, 0), (a, 1)} (by simp) (by simp) (fun _ => 2) (fun b => by simp) F hF hFb hFI
  have h01 : ((a, 0) : TLabel) ≠ (a, 1) := by simp
  rw [sum_bool_type a, Finset.sum_pair h01] at key
  simp only [card_two_ref, ite_true, ite_eq_right (not_ne_type a), Nat.cast_ofNat, Nat.cast_zero,
    zero_mul, add_zero] at key
  have h2 := (hβ a).ne'
  apply mul_left_cancel₀ h2
  linarith

/-- The identity with one label of the other type. -/
theorem RefIdentity.three {a : Bool} {obs : S → TLabel → ℝ} {c : ℝ → ℝ}
    (hi : RefIdentity β P X U a obs c) {F : TArr × TArr → ℝ} (hF : Measurable F)
    (hFb : ∃ B, ∀ R, |F R| ≤ B) (hFI : OnBlock {(a, 0), (a, 1), (!a, 0)} F) :
    β (!a) * (∫ s, F (X s, U s) * obs s (!a, 1) ∂P - ∫ s, F (X s, U s) * obs s (!a, 0) ∂P)
      = β a * (∫ s, F (X s, U s) * obs s (a, 0) ∂P + ∫ s, F (X s, U s) * obs s (a, 1) ∂P
        - 2 * ∫ s, F (X s, U s) * obs s (a, 2) ∂P
        - ∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P) := by
  have hne := not_ne_type a
  have key := hi {(a, 0), (a, 1), (!a, 0)} (by simp) (by simp) (fun b => if b = a then 2 else 1)
    (fun b => by by_cases hb : b = a <;> simp [hb]) F hF hFb hFI
  have h01 : ((a, 0) : TLabel) ∉ ({(a, 1), (!a, 0)} : Finset TLabel) := by simp
  have h12 : ((a, 1) : TLabel) ≠ (!a, 0) := by simp
  rw [sum_bool_type a, Finset.sum_insert h01, Finset.sum_pair h12] at key
  simp only [card_three_ref, ite_true, ite_eq_right hne, Nat.cast_ofNat, Nat.cast_one,
    one_mul] at key
  linarith

/-! ## Almost vanishing observables -/

/-- An integral of a bounded function against an observable that is small where the function does
not vanish. -/
theorem abs_integral_le_of_small [IsProbabilityMeasure P] {f g : S → ℝ} {B δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ s, |f s| ≤ B) (hg : ∀ᵐ s ∂P, f s ≠ 0 → |g s| ≤ δ) :
    |∫ s, f s * g s ∂P| ≤ B * δ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun s => f s * g s) (C := B * δ) (by
    filter_upwards [hg] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h0 : f s = 0
    · rw [h0, abs_zero, zero_mul]
      exact mul_nonneg ((abs_nonneg _).trans (hf s)) hδ
    · exact mul_le_mul (hf s) (hs h0) (abs_nonneg _) ((abs_nonneg _).trans (hf s)))
  simpa using h1

/-- The constant `c(r)` of an admissible observable is small if the observable is small for the
labels of type `a`. -/
theorem IsRefObs.const_le (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a) {a : Bool}
    {obs : S → TLabel → ℝ} {c : ℝ → ℝ} (hc : Measurable c)
    (hi : RefIdentity β P X U a obs c) {D : Set ℝ} (hD : MeasurableSet D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), |obs s l| ≤ δ) :
    ∫ s, D.indicator (fun r => |c r|) (X s (a, 0) (a, 1)) ∂P ≤ 4 * δ := by
  have := h.prob
  let φ : ℝ → ℝ := D.indicator fun r => if 0 ≤ c r then 1 else -1
  have hφ : Measurable φ :=
    (Measurable.ite (measurableSet_le measurable_const hc) measurable_const
      measurable_const).indicator hD
  have hφb : ∀ r, |φ r| ≤ 1 := fun r => by
    by_cases hr : r ∈ D
    · by_cases h0 : 0 ≤ c r <;> simp [φ, hr, h0]
    · simp [φ, hr]
  let F : TArr × TArr → ℝ := fun R => φ (R.1 (a, 0) (a, 1))
  have hFI : OnBlock {(a, 0), (a, 1)} F := fun R R' hR => by
    simp only [F]
    rw [(hR (a, 0) (by simp) (a, 1) (by simp)).1]
  have key := hi.two hβ (hφ.comp (measurable_tentry₁ _ _)) ⟨1, fun R => hφb _⟩ hFI
  have hl : (fun s => F (X s, U s) * c (X s (a, 0) (a, 1)))
      = fun s => D.indicator (fun r => |c r|) (X s (a, 0) (a, 1)) := by
    funext s
    by_cases hr : X s (a, 0) (a, 1) ∈ D
    · by_cases h0 : 0 ≤ c (X s (a, 0) (a, 1))
      · simp [F, φ, hr, h0, abs_of_nonneg h0]
      · simp [F, φ, hr, h0, abs_of_neg (not_le.1 h0)]
    · simp [F, φ, hr]
  have hb : ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel),
      |∫ s, F (X s, U s) * obs s l ∂P| ≤ 1 * δ := fun l hl => by
    refine abs_integral_le_of_small hδ (fun s => hφb _) ?_
    filter_upwards [hv] with s hs hF0
    refine hs ?_ l hl
    by_contra hr
    exact hF0 (by simp [F, φ, hr])
  have b0 := abs_le.1 (hb (a, 0) (by simp))
  have b1 := abs_le.1 (hb (a, 1) (by simp))
  have b2 := abs_le.1 (hb (a, 2) (by simp))
  change ∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P = _ at key
  rw [hl] at key
  rw [key]
  change ∫ s, F (X s, U s) * obs s (a, 0) ∂P + ∫ s, F (X s, U s) * obs s (a, 1) ∂P
    - 2 * ∫ s, F (X s, U s) * obs s (a, 2) ∂P ≤ _
  linarith [b0.2, b1.2, b2.1]

/-- If an admissible observable is small for the labels of type `a`, then its integrals for two
labels of the other type are close to each other. -/
theorem IsRefObs.close (h : TwoTemp β μ Q c₁ P X U M) (hβ : ∀ a, 0 < β a) {a : Bool}
    {G : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : IsRefObs β Q P X U a G) {D : Set ℝ} (hD : MeasurableSet D)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ᵐ s ∂P, X s (a, 0) (a, 1) ∈ D →
      ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel), |G (refVec Q a (X s, U s) l)| ≤ δ)
    {F : TArr × TArr → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ R, |F R| ≤ B)
    (hFI : OnBlock {(a, 0), (a, 1), (!a, 0)} F) (hFD : ∀ R, R.1 (a, 0) (a, 1) ∉ D → F R = 0) :
    β (!a) * |∫ s, F (X s, U s) * G (refVec Q a (X s, U s) (!a, 1)) ∂P
        - ∫ s, F (X s, U s) * G (refVec Q a (X s, U s) (!a, 0)) ∂P| ≤ β a * (8 * (B * δ)) := by
  have := h.prob
  obtain ⟨c, hc, ⟨C, hC⟩, hi⟩ := hG.ident
  have h3 := hi.three hF ⟨B, hB⟩ hFI
  have hcl := IsRefObs.const_le h hβ hc hi hD hδ hv
  have hb : ∀ l ∈ ({(a, 0), (a, 1), (a, 2)} : Finset TLabel),
      |∫ s, F (X s, U s) * G (refVec Q a (X s, U s) l) ∂P| ≤ B * δ := fun l hl => by
    refine abs_integral_le_of_small hδ (fun s => hB _) ?_
    filter_upwards [hv] with s hs hF0
    exact hs (not_not.1 fun hr => hF0 (hFD _ hr)) l hl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hbc : |∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P| ≤ B * (4 * δ) := by
    have hint : Integrable (fun s => D.indicator (fun r => |c r|) (X s (a, 0) (a, 1))) P := by
      refine Integrable.of_bound (C := C) ?_ (ae_of_all _ fun s => ?_)
      · exact (((continuous_abs.measurable.comp hc).indicator hD).comp
          ((measurable_tentry₁ _ _).comp h.measXU)).aestronglyMeasurable
      · by_cases hr : X s (a, 0) (a, 1) ∈ D
        · simpa [hr] using hC _
        · simpa [hr] using (abs_nonneg _).trans (hC 0)
    calc |∫ s, F (X s, U s) * c (X s (a, 0) (a, 1)) ∂P|
        ≤ ∫ s, B * D.indicator (fun r => |c r|) (X s (a, 0) (a, 1)) ∂P := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hint.const_mul B) (ae_of_all _ fun s => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hr : X s (a, 0) (a, 1) ∈ D
          · simpa [hr] using mul_le_mul_of_nonneg_right (hB (X s, U s)) (abs_nonneg _)
          · simp [hr, hFD (X s, U s) hr]
      _ ≤ B * (4 * δ) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hcl hB0
  have b0 := abs_le.1 (hb (a, 0) (by simp))
  have b1 := abs_le.1 (hb (a, 1) (by simp))
  have b2 := abs_le.1 (hb (a, 2) (by simp))
  have b3 := abs_le.1 hbc
  have e4 := congrArg abs h3
  rw [abs_mul, abs_mul, abs_of_pos (hβ (!a)), abs_of_pos (hβ a)] at e4
  refine e4.trans_le ?_
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (hβ a).le
  · linarith [b0.1, b1.1, b2.2, b3.2]
  · linarith [b0.2, b1.2, b2.1, b3.1]

end KacSpinGlass.Limit
