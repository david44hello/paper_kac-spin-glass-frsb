-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitSpin

/-!
# Groups of replicas in the cavity limit

`cavityLimit_construction`: let `κ` be a construction of `Cons` whose monomial is a product of the
spins of the replicas in `B`. For every `δ > 0` there is `η > 0` such that for all labels `t` and
all bounded measurable `Φ ≥ 0` that vanish unless the overlaps of the replicas `t` are within `η` of
the target matrix of `κ`,
`|∫ Φ(R) (∏_{i ∈ B} tanh Y(v_{t i}) - c)| ≤ δ ∫ Φ(R)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The cutoff -/

section Cutoff

variable {ℓ : ℕ} {η : ℝ} {M₀ S : Fin ℓ → Fin ℓ → ℝ}

/-- A continuous function in `[0, 1]` that is positive exactly where all entries of `S` above the
diagonal are within `η` of those of `M₀`. -/
noncomputable def cutM (η : ℝ) (M₀ S : Fin ℓ → Fin ℓ → ℝ) : ℝ :=
  ∏ a, ∏ b, if a < b then min 1 (max (η - |S a b - M₀ a b|) 0) else 1

theorem cutM_factor (a b : Fin ℓ) :
    0 ≤ (if a < b then min 1 (max (η - |S a b - M₀ a b|) 0) else 1) ∧
      (if a < b then min 1 (max (η - |S a b - M₀ a b|) 0) else 1) ≤ 1 := by
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem cutM_nonneg : 0 ≤ cutM η M₀ S :=
  Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => (cutM_factor a b).1

theorem cutM_le_one : cutM η M₀ S ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => Finset.prod_nonneg fun b _ => (cutM_factor a b).1) fun a _ =>
    Finset.prod_le_one₀ (fun b _ => (cutM_factor a b).1) fun b _ => (cutM_factor a b).2

theorem cutM_pos (h : ∀ a b, a < b → |S a b - M₀ a b| < η) : 0 < cutM η M₀ S := by
  refine Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => ?_
  split_ifs with hab
  · exact lt_min zero_lt_one (lt_max_of_lt_left (sub_pos.mpr (h a b hab)))
  · exact zero_lt_one

theorem cutM_ne_zero (h : cutM η M₀ S ≠ 0) (a b : Fin ℓ) (hab : a < b) :
    |S a b - M₀ a b| < η := by
  by_contra hn
  refine h (Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) ?_))
  rw [ite_eq_left hab, max_eq_right (sub_nonpos.mpr (not_lt.mp hn)), min_eq_right zero_le_one]

theorem continuous_cutM (η : ℝ) (M₀ : Fin ℓ → Fin ℓ → ℝ) : Continuous (cutM η M₀) := by
  unfold cutM
  refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
  split_ifs <;> fun_prop

end Cutoff

/-! ## The bound for the finite systems -/

section Finite

variable {S : Type} (D : Finset S) (κ : Construction) {B : Finset (Fin κ.ℓ)}

theorem abs_spin_prod_le {ι : Type} (B : Finset ι) (e : ι → Bool) : |∏ i ∈ B, spin (e i)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  cases e i <;> simp [spin]

theorem monomialAvg_abs_le (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (σ : Fin κ.ℓ → S → Bool) :
    |monomialAvg D κ σ| ≤ 1 :=
  chaos_abs_avg_le D (fun x => κ.P0 fun a => σ a x) fun x => by
    rw [hP]
    exact abs_spin_prod_le B _

theorem deviation_nonneg (η δ : ℝ) (σ : Fin κ.ℓ → S → Bool) : 0 ≤ deviation D κ η δ σ := by
  unfold deviation
  split_ifs <;> simp

/-- Off the deviation event the monomial is within `δ` of its coefficient. -/
theorem finite_group_bound (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε W C : ℝ} (hδ : 0 < δ)
    (hε : |ε| = 1) (hW : 0 ≤ W) (hC : W ≤ C) (σ : Fin κ.ℓ → S → Bool) :
    W * cutM η κ.M (overlapMatrix D σ) * (ε * (monomialAvg D κ σ - κ.c) - δ) ≤
      C * (1 + |κ.c|) * deviation D κ η δ σ := by
  have hC0 : 0 ≤ C * (1 + |κ.c|) := mul_nonneg (hW.trans hC) (by positivity)
  have h0 := mul_nonneg hC0 (deviation_nonneg D κ η δ σ)
  have hc := cutM_nonneg (η := η) (M₀ := κ.M) (S := overlapMatrix D σ)
  have h1 : ε * (monomialAvg D κ σ - κ.c) ≤ |monomialAvg D κ σ - κ.c| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
  by_cases hcut : cutM η κ.M (overlapMatrix D σ) = 0
  · rw [hcut, mul_zero, zero_mul]
    exact h0
  by_cases hd : δ < |monomialAvg D κ σ - κ.c|
  · have hdev : deviation D κ η δ σ = 1 := by
      unfold deviation
      exact ite_eq_left ⟨fun a b hab => cutM_ne_zero hcut a b hab, hd⟩
    rw [hdev, mul_one]
    have h2 : ε * (monomialAvg D κ σ - κ.c) - δ ≤ 1 + |κ.c| := by
      have := (abs_sub (monomialAvg D κ σ) κ.c).trans
        (add_le_add (monomialAvg_abs_le D κ hP σ) le_rfl)
      linarith
    have h3 : W * cutM η κ.M (overlapMatrix D σ) ≤ C :=
      (mul_le_of_le_one_right hW cutM_le_one).trans hC
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hW hc)).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity))
  · refine (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hW hc) ?_).trans h0
    linarith [not_lt.mp hd]

/-- A function of the replicas `t a` has the same moment as a function of `ℓ` replicas. -/
theorem kacMoment_marginal {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
    {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {t : ι' → ι}
    (ht : Function.Injective t) (f : (ι' → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => f fun a => σ (t a)) = kacMoment J β ι' f := by
  unfold kacMoment
  simp_rw [gibbsAvg_marginal _ ht f]

theorem spinAvg_map (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {n : ℕ} (t : Fin κ.ℓ ↪ Fin n)
    (σ : Fin n → S → Bool) :
    spinAvg D (B.map t) σ = monomialAvg D κ fun a => σ (t a) := by
  unfold spinAvg monomialAvg
  simp_rw [hP, Finset.prod_map]

/-- The finite-volume inequality for a test function of the overlaps of `n` replicas. -/
theorem kac_group_bound {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
    (D : Finset Λ) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε C : ℝ} (hδ : 0 < δ)
    (hε : |ε| = 1) {n : ℕ} (t : Fin κ.ℓ ↪ Fin n) {T : (Fin n → Fin n → ℝ) → ℝ}
    (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ε * kacMoment J β (Fin n) (fun σ => T (overlapMatrix D σ) *
          cutM η κ.M (fun a b => overlapMatrix D σ (t a) (t b)) * spinAvg D (B.map t) σ) -
        (ε * κ.c + δ) * kacMoment J β (Fin n) (fun σ => T (overlapMatrix D σ) *
          cutM η κ.M fun a b => overlapMatrix D σ (t a) (t b)) ≤
      C * (1 + |κ.c|) * kacMoment J β (Fin κ.ℓ) (deviation D κ η δ) := by
  rw [← kacMoment_marginal J β t.injective, ← ident_kacMoment_const_mul,
    ← ident_kacMoment_const_mul, ← ident_kacMoment_const_mul, ← ident_kacMoment_sub]
  refine ident_kacMoment_mono J β _ fun σ => ?_
  rw [spinAvg_map D κ hP t σ]
  have h := finite_group_bound D κ hP (η := η) hδ hε (hT0 (overlapMatrix D σ))
    (hTC (overlapMatrix D σ)) fun a => σ (t a)
  refine le_trans (le_of_eq ?_) h
  change _ = T (overlapMatrix D σ) * cutM η κ.M (fun a b => overlapMatrix D σ (t a) (t b)) * _
  ring

end Finite

/-! ## The bound for the limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ} (κ : Construction) {B : Finset (Fin κ.ℓ)}

omit [IsProbabilityMeasure Q] in
/-- The inequality for the limit, for a continuous test function of a finite block. -/
theorem group_block (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY)
    (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε C : ℝ} (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => kacMoment (J k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {n : ℕ} (t : Fin κ.ℓ ↪ Fin n) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ε * ∫ p, T (block n (gram p.2)) *
          cutM η κ.M (fun a b => block n (gram p.2) (t a) (t b)) *
          ∏ i ∈ B, Real.tanh (Y (p.2 (t i)) p.1.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY -
        (ε * κ.c + δ) * ∫ p, T (block n (gram p.2)) *
          cutM η κ.M (fun a b => block n (gram p.2) (t a) (t b))
          ∂cavityLaw G Q γ (isTiltWeight_radial β) hY ≤ 0 := by
  have hT1 : Continuous fun M : Fin n → Fin n → ℝ =>
      T M * cutM η κ.M fun a b => M (t a) (t b) :=
    hT.mul ((continuous_cutM η κ.M).comp (by fun_prop))
  have h1 := hlim n (B.map t) _ hT1
  simp_rw [Finset.prod_map] at h1
  have h2 := cavityLimit_law h hψ hlim hT1
  have h3 := ((hdev.comp hψ).const_mul (C * (1 + |κ.c|)))
  rw [mul_zero] at h3
  refine le_of_tendsto_of_tendsto' ((h1.const_mul ε).sub (h2.const_mul (ε * κ.c + δ))) h3
    fun l => ?_
  rw [windowMoment_eq]
  exact kac_group_bound κ (J (ψ l)) β (D (ψ l)) hP hδ hε t hT0 hTC

/-- The product of the spin means of the chosen vectors. -/
noncomputable def tanhProd (Y : E → Γ → ℝ) {ℓ : ℕ} (B : Finset (Fin ℓ)) (t : Fin ℓ → ℕ)
    (p : (Ω₀ × Γ) × (ℕ → E)) : ℝ := ∏ i ∈ B, Real.tanh (Y (p.2 (t i)) p.1.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_tanhProd (hY : Measurable fun p : E × Γ => Y p.1 p.2) {ℓ : ℕ}
    (B : Finset (Fin ℓ)) (t : Fin ℓ → ℕ) :
    Measurable (tanhProd Y B t : (Ω₀ × Γ) × (ℕ → E) → ℝ) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_tanh_env hY (t i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Γ] [MeasurableSpace Ω₀] in
theorem tanhProd_abs_le {ℓ : ℕ} (B : Finset (Fin ℓ)) (t : Fin ℓ → ℕ)
    (p : (Ω₀ × Γ) × (ℕ → E)) : |tanhProd Y B t p| ≤ 1 := by
  rw [tanhProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (Real.abs_tanh_lt_one _).le

variable [SecondCountableTopology E]

/-- The inequality for a continuous test function of a finite block, as one integral. -/
theorem group_block_integral [IsProbabilityMeasure γ] (h : LocalInputs β q2 Cons J D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsCavityLimit J D β ψ G Q γ hY) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i))
    {η δ ε C : ℝ} (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => kacMoment (J k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {t : Fin κ.ℓ → ℕ} (ht : Function.Injective t) {n : ℕ} (hn : ∀ a, t a < n)
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ∫ p, T (block n (gram p.2)) * (cutM η κ.M (fun a b => gram p.2 (t a) (t b)) *
        (ε * (tanhProd Y B t p - κ.c) - δ)) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY ≤ 0 := by
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  let t' : Fin κ.ℓ ↪ Fin n := ⟨fun a => ⟨t a, hn a⟩, fun a b hab => ht (congrArg Fin.val hab)⟩
  have key := group_block κ h hψ hlim hP (η := η) hδ hε hdev t' hT hT0 hTC
  let Ψ : Arr → ℝ := fun R => T (block n R) * cutM η κ.M fun a b => R (t a) (t b)
  have hΨ : Measurable Ψ := ((hT.comp (continuous_block n)).mul
    ((continuous_cutM η κ.M).comp (show Continuous fun (R : Arr) a b => R (t a) (t b) by
      fun_prop))).measurable
  have hΨC (R : Arr) : |Ψ R| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (hT0 _) cutM_nonneg)]
    exact (mul_le_of_le_one_right (hT0 _) cutM_le_one).trans (hTC _)
  have hi1 := climit_integrable_test (P := cavityLaw G Q γ (isTiltWeight_radial β) hY) hg
    (measurable_tanhProd hY B t).aestronglyMeasurable
    (ae_of_all _ (tanhProd_abs_le B t)) hΨ hΨC
  have hi2 := climit_integrable_test (P := cavityLaw G Q γ (isTiltWeight_radial β) hY) hg
    (W := fun _ => 1) (C := 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hΨ hΨC
  simp only [mul_one] at hi2
  refine le_trans (le_of_eq ?_) key
  have he : ∀ p : (Ω₀ × Γ) × (ℕ → E), T (block n (gram p.2)) *
      (cutM η κ.M (fun a b => gram p.2 (t a) (t b)) * (ε * (tanhProd Y B t p - κ.c) - δ)) =
      ε * (Ψ (gram p.2) * tanhProd Y B t p) - (ε * κ.c + δ) * Ψ (gram p.2) := fun p => by
    simp only [Ψ]
    ring
  simp_rw [he]
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  rfl

/-- **One construction in the limit.** -/
theorem cavityLimit_construction [IsProbabilityMeasure γ] (h : LocalInputs β q2 Cons J D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsCavityLimit J D β ψ G Q γ hY) (hκ : κ ∈ Cons)
    (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin κ.ℓ → ℕ, Function.Injective t →
      ∀ Φ : Arr → ℝ, Measurable Φ → (∃ C, ∀ R, Φ R ≤ C) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → ∀ a b, a < b → |R (t a) (t b) - κ.M a b| < η) →
        |∫ p, Φ (gram p.2) * (tanhProd Y B t p - κ.c)
            ∂cavityLaw G Q γ (isTiltWeight_radial β) hY| ≤
          δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  obtain ⟨η, hη, hdev⟩ := h.deviation κ hκ δ hδ
  refine ⟨η, hη, fun t ht Φ hΦ ⟨C, hC⟩ h0 hcut => ?_⟩
  have hdev' := hdev η ⟨hη, le_rfl⟩
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  have hχ : Measurable fun R : Arr => cutM η κ.M fun a b => R (t a) (t b) :=
    ((continuous_cutM η κ.M).comp (show Continuous fun (R : Arr) a b => R (t a) (t b) by
      fun_prop)).measurable
  have hm := measurable_tanhProd (Ω₀ := Ω₀) hY B t
  have hW (p : (Ω₀ × Γ) × (ℕ → E)) : |tanhProd Y B t p - κ.c| ≤ 1 + |κ.c| :=
    (abs_sub _ _).trans (add_le_add (tanhProd_abs_le B t p) le_rfl)
  have hΦC (R : Arr) : |Φ R| ≤ C := (abs_of_nonneg (h0 R)).trans_le (hC R)
  have hi1 := climit_integrable_test (P := cavityLaw G Q γ (isTiltWeight_radial β) hY) hg
    (hm.sub_const κ.c).aestronglyMeasurable (ae_of_all _ hW) hΦ hΦC
  have hi2 := climit_integrable_test (P := cavityLaw G Q γ (isTiltWeight_radial β) hY) hg
    (W := fun _ => 1) (C := 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hΦ hΦC
  simp only [mul_one] at hi2
  have key : ∀ ε : ℝ, |ε| = 1 → ε * ∫ p, Φ (gram p.2) * (tanhProd Y B t p - κ.c)
      ∂cavityLaw G Q γ (isTiltWeight_radial β) hY ≤
      δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
    intro ε hε
    have h1 := integral_nonpos_of_cut (P := cavityLaw G Q γ (isTiltWeight_radial β) hY) hg
      (W := fun p => ε * (tanhProd Y B t p - κ.c) - δ) (C := 1 + |κ.c| + δ)
      (((hm.sub_const κ.c).const_mul ε).sub_const δ).aestronglyMeasurable
      (ae_of_all _ fun p => (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul, hε, one_mul]; exact hW p) (abs_of_pos hδ).le)) hχ
      (fun R => cutM_nonneg) (fun R => cutM_le_one) (N := Finset.univ.sup t + 1)
      (fun n hn T hT hT0 ⟨C', hTC⟩ => group_block_integral κ h hψ hlim hP hδ hε hdev' ht
        (fun a => (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))).trans_le hn)
        hT hT0 hTC) hΦ h0 hC fun R hR => cutM_pos (hcut R hR)
    have he : ∀ p : (Ω₀ × Γ) × (ℕ → E), Φ (gram p.2) * (ε * (tanhProd Y B t p - κ.c) - δ) =
        ε * (Φ (gram p.2) * (tanhProd Y B t p - κ.c)) - δ * Φ (gram p.2) := fun p => by ring
    simp_rw [he] at h1
    rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [key (-1) (by simp)]
  · linarith [key 1 (by simp)]

end Limit

end KacSpinGlass.Limit
