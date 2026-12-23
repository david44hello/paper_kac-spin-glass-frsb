-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondLimitSite
public import KacSpinGlass.Limit.CavityLimitGroup

/-!
# Groups of replicas in the cavity limit of systems with a general matrix of bonds

`bondLim_construction`: let `κ` be a construction of `Cons` whose monomial is a product of the
spins of the replicas in `B`. For every `δ > 0` there is `η > 0` such that for all labels `t` and
all bounded measurable `Φ ≥ 0` that vanish unless the overlaps of the replicas `t` are within `η` of
the target matrix of `κ`,
`|∫ Φ(R) (∏_{i ∈ B} tanh Y(v_{t i}) - c)| ≤ δ ∫ Φ(R)`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The bound for the finite systems -/

section Finite

variable (κ : Construction) {B : Finset (Fin κ.ℓ)}

/-- The finite-volume inequality for a test function of the overlaps of `n` replicas. -/
theorem bondLim_group_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ] (W : Λ → Λ → ℝ) (β : ℝ)
    (D : Finset Λ) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε C : ℝ} (hδ : 0 < δ)
    (hε : |ε| = 1) {n : ℕ} (t : Fin κ.ℓ ↪ Fin n) {T : (Fin n → Fin n → ℝ) → ℝ}
    (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ε * bondMoment W β (Fin n) (fun σ => T (overlapMatrix D σ) *
          cutM η κ.M (fun a b => overlapMatrix D σ (t a) (t b)) * spinAvg D (B.map t) σ) -
        (ε * κ.c + δ) * bondMoment W β (Fin n) (fun σ => T (overlapMatrix D σ) *
          cutM η κ.M fun a b => overlapMatrix D σ (t a) (t b)) ≤
      C * (1 + |κ.c|) * bondMoment W β (Fin κ.ℓ) (deviation D κ η δ) := by
  rw [← bondLim_moment_marginal W β t.injective, ← bondLim_moment_const_mul,
    ← bondLim_moment_const_mul, ← bondLim_moment_const_mul, ← bondLim_moment_sub]
  refine bondLim_moment_mono W β _ fun σ => ?_
  rw [spinAvg_map D κ hP t σ]
  have h := finite_group_bound D κ hP (η := η) hδ hε (hT0 (overlapMatrix D σ))
    (hTC (overlapMatrix D σ)) fun a => σ (t a)
  refine le_trans (le_of_eq ?_) h
  change _ = T (overlapMatrix D σ) * cutM η κ.M (fun a b => overlapMatrix D σ (t a) (t b)) * _
  ring

end Finite

/-! ## The bound for the limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {W : ∀ k, Λ k → Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {Y : E → Γ → ℝ} {ψ : ℕ → ℕ} (κ : Construction) {B : Finset (Fin κ.ℓ)}

omit [IsProbabilityMeasure Q] in
/-- The inequality for the limit, for a continuous test function of a finite block. -/
theorem bondLim_groupBlock (h : BondInputs β Cons W D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsBondCavityLimit W D β ψ G Q γ hY)
    (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) {η δ ε C : ℝ} (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => bondMoment (W k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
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
  have h2 := bondLim_law h hψ hlim hT1
  have h3 := ((hdev.comp hψ).const_mul (C * (1 + |κ.c|)))
  rw [mul_zero] at h3
  refine le_of_tendsto_of_tendsto' ((h1.const_mul ε).sub (h2.const_mul (ε * κ.c + δ))) h3
    fun l => ?_
  rw [bondWindow_eq]
  exact bondLim_group_bound κ (W (ψ l)) β (D (ψ l)) hP hδ hε t hT0 hTC

variable [SecondCountableTopology E]

/-- The inequality for a continuous test function of a finite block, as one integral. -/
theorem bondLim_groupBlock_integral [IsProbabilityMeasure γ] (h : BondInputs β Cons W D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsBondCavityLimit W D β ψ G Q γ hY) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i))
    {η δ ε C : ℝ} (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => bondMoment (W k) β (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {t : Fin κ.ℓ → ℕ} (ht : Function.Injective t) {n : ℕ} (hn : ∀ a, t a < n)
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ∫ p, T (block n (gram p.2)) * (cutM η κ.M (fun a b => gram p.2 (t a) (t b)) *
        (ε * (tanhProd Y B t p - κ.c) - δ)) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY ≤ 0 := by
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => gram p.2 :=
    climit_measurable_gram.comp measurable_snd
  let t' : Fin κ.ℓ ↪ Fin n := ⟨fun a => ⟨t a, hn a⟩, fun a b hab => ht (congrArg Fin.val hab)⟩
  have key := bondLim_groupBlock κ h hψ hlim hP (η := η) hδ hε hdev t' hT hT0 hTC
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
theorem bondLim_construction [IsProbabilityMeasure γ] (h : BondInputs β Cons W D)
    (hψ : Tendsto ψ atTop atTop) {hY : Measurable fun p : E × Γ => Y p.1 p.2}
    (hlim : IsBondCavityLimit W D β ψ G Q γ hY) (hκ : κ ∈ Cons)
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
      (fun n hn T hT hT0 ⟨C', hTC⟩ => bondLim_groupBlock_integral κ h hψ hlim hP hδ hε hdev' ht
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
