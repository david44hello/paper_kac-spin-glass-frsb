-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Parisi
public import KacSpinGlass.Limit.CavityLimitGroup

/-!
# The cavity limit is a spin system

`cavityLimit_isSpinSystem`: for a cavity limit of systems whose constructions contain the one-group
and the two-group constructions with the coefficients `c₁`, `c₂`, the reweighted random law with the
spin means `tanh Y` satisfies `IsSpinSystem`. The approximation of the spin means by continuous
functions of the vector is a property of the Gaussian field alone; it is a hypothesis here.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The monomials of one and of two groups -/

section Monomial

/-- The replicas in the monomial of one group. -/
def oneSet (k a : ℕ) : Finset (Fin k) := Finset.univ.filter fun i => (i : ℕ) < a

theorem oneGroup_P0 (k a : ℕ) (S c : ℝ) (e : Fin (oneGroup k a S c).ℓ → Bool) :
    (oneGroup k a S c).P0 e = ∏ i ∈ oneSet k a, spin (e i) := by
  rw [oneSet, Finset.prod_filter]
  rfl

theorem oneGroup_M {k a : ℕ} {S c : ℝ} {i j : Fin k} (hij : i ≠ j) :
    (oneGroup k a S c).M i j = S :=
  ite_eq_right hij

/-- The target overlaps of one group. -/
theorem oneGroup_close {k a : ℕ} {S c η : ℝ} {R : Arr} {t : Fin k → ℕ}
    (h : ∀ i j : Fin k, i ≠ j → |R (t i) (t j) - S| < η) (i j : Fin k) (hij : i < j) :
    |R (t i) (t j) - (oneGroup k a S c).M i j| < η := by
  rw [oneGroup_M hij.ne]
  exact h i j hij.ne

theorem prod_oneSet {k : ℕ} (a : ℕ) (f : Fin k → ℝ) :
    ∏ i ∈ oneSet k a, f i = ∏ i : Fin k, if (i : ℕ) < a then f i else 1 := by
  rw [oneSet, Finset.prod_filter]

/-- The replicas in the monomial of two groups. -/
def twoSet (k a b : ℕ) : Finset (Fin (k + k)) :=
  Finset.univ.filter fun i => (i : ℕ) < a ∨ (k ≤ (i : ℕ) ∧ (i : ℕ) < k + b)

theorem twoGroup_P0 (k a b : ℕ) (r S c : ℝ) (e : Fin (twoGroup k a b r S c).ℓ → Bool) :
    (twoGroup k a b r S c).P0 e = ∏ i ∈ twoSet k a b, spin (e i) := by
  rw [twoSet, Finset.prod_filter]
  rfl

/-- The label of the group and the position in the group. -/
def groupIdx (k : ℕ) : Fin (k + k) → Fin 2 × Fin k :=
  Fin.addCases (fun i => (0, i)) fun i => (1, i)

theorem groupIdx_castAdd {k : ℕ} (i : Fin k) : groupIdx k (Fin.castAdd k i) = (0, i) :=
  Fin.addCases_left i

theorem groupIdx_natAdd {k : ℕ} (i : Fin k) : groupIdx k (Fin.natAdd k i) = (1, i) :=
  Fin.addCases_right i

theorem groupIdx_injective (k : ℕ) : Function.Injective (groupIdx k) := by
  intro i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> intro h
  · rw [groupIdx_castAdd, groupIdx_castAdd] at h
    have h2 : i' = j' := (Prod.ext_iff.mp h).2
    rw [h2]
  · rw [groupIdx_castAdd, groupIdx_natAdd] at h
    have h2 : (0 : Fin 2) = 1 := (Prod.ext_iff.mp h).1
    exact absurd h2 (by decide)
  · rw [groupIdx_natAdd, groupIdx_castAdd] at h
    have h2 : (1 : Fin 2) = 0 := (Prod.ext_iff.mp h).1
    exact absurd h2 (by decide)
  · rw [groupIdx_natAdd, groupIdx_natAdd] at h
    have h2 : i' = j' := (Prod.ext_iff.mp h).2
    rw [h2]

/-- The product over the two groups. -/
theorem prod_twoSet {k a b : ℕ} (ha : a ≤ k) (f : Fin 2 × Fin k → ℝ) :
    ∏ i ∈ twoSet k a b, f (groupIdx k i) =
      (∏ i : Fin k, if (i : ℕ) < a then f (0, i) else 1) *
        ∏ i : Fin k, if (i : ℕ) < b then f (1, i) else 1 := by
  rw [twoSet, Finset.prod_filter, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h : ((Fin.castAdd k i : Fin (k + k)) : ℕ) < a ∨
        (k ≤ ((Fin.castAdd k i : Fin (k + k)) : ℕ) ∧ ((Fin.castAdd k i : Fin (k + k)) : ℕ) < k + b)
          ↔ (i : ℕ) < a := by
      rw [Fin.val_castAdd]
      have := i.2
      omega
    simp only [h, groupIdx_castAdd]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h : ((Fin.natAdd k i : Fin (k + k)) : ℕ) < a ∨
        (k ≤ ((Fin.natAdd k i : Fin (k + k)) : ℕ) ∧ ((Fin.natAdd k i : Fin (k + k)) : ℕ) < k + b)
          ↔ (i : ℕ) < b := by
      rw [Fin.val_natAdd]
      omega
    simp only [h, groupIdx_natAdd]

theorem twoGroup_M {k a b : ℕ} {r S c : ℝ} {i j : Fin (k + k)} (hij : i ≠ j) :
    (twoGroup k a b r S c).M i j = if ((i : ℕ) < k ↔ (j : ℕ) < k) then S else r :=
  ite_eq_right hij

/-- The target overlaps of two groups, in terms of the groups. -/
theorem twoGroup_close {k a b : ℕ} {r S c η : ℝ} {R : Arr} {t : Fin 2 × Fin k → ℕ}
    (h1 : ∀ g, ∀ i j : Fin k, i ≠ j → |R (t (g, i)) (t (g, j)) - S| < η)
    (h2 : ∀ i j : Fin k, |R (t (0, i)) (t (1, j)) - r| < η) (i j : Fin (k + k)) (hij : i < j) :
    |R (t (groupIdx k i)) (t (groupIdx k j)) - (twoGroup k a b r S c).M i j| < η := by
  rw [twoGroup_M hij.ne]
  revert hij
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> intro hij
  · rw [groupIdx_castAdd, groupIdx_castAdd, Fin.val_castAdd, Fin.val_castAdd,
      ite_eq_left (iff_of_true i'.2 j'.2)]
    exact h1 0 i' j' fun h => hij.ne (by rw [h])
  · rw [groupIdx_castAdd, groupIdx_natAdd, Fin.val_castAdd, Fin.val_natAdd,
      ite_eq_right (fun h => absurd (h.mp i'.2) (by omega))]
    exact h2 i' j'
  · have h : k + (i' : ℕ) < j' := by
      simpa only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] using hij
    exact absurd j'.2 (by omega)
  · rw [groupIdx_natAdd, groupIdx_natAdd, Fin.val_natAdd, Fin.val_natAdd,
      ite_eq_left (iff_of_false (by omega) (by omega))]
    exact h1 1 i' j' fun h => hij.ne (by rw [h])

end Monomial

/-! ## The spin system -/

section System

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  [IsProbabilityMeasure γ] {Y : E → Γ → ℝ} {ψ : ℕ → ℕ}

/-- One group of replicas in the limit. -/
theorem cavityLimit_one (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY)
    {k a : ℕ} {S c : ℝ} (hc : oneGroup k a S c ∈ Cons) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin k → ℕ, Function.Injective t →
      ∀ Φ : Arr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → ∀ i j : Fin k, i ≠ j → |R (t i) (t j) - S| < η) →
        |∫ p, Φ (gram p.2) *
            ((∏ i : Fin k, if (i : ℕ) < a then Real.tanh (Y (p.2 (t i)) p.1.2) else 1) - c)
            ∂cavityLaw G Q γ (isTiltWeight_radial β) hY| ≤
          δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  obtain ⟨η, hη, H⟩ := cavityLimit_construction (oneGroup k a S c) h hψ hlim hc
    (oneGroup_P0 k a S c) hδ
  refine ⟨η, hη, fun t ht Φ hΦ hB h0 hcut => ?_⟩
  have h1 := H t ht Φ hΦ hB h0 fun R hR i j hij => oneGroup_close (hcut R hR) i j hij
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [tanhProd]
  rw [← prod_oneSet a fun i => Real.tanh (Y (p.2 (t i)) p.1.2)]
  rfl

/-- Two groups of replicas in the limit. -/
theorem cavityLimit_two (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY)
    {k a b : ℕ} (ha : a ≤ k) {r S c : ℝ} (hc : twoGroup k a b r S c ∈ Cons) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin 2 × Fin k → ℕ, Function.Injective t →
      ∀ Φ : Arr → ℝ, Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → (∀ g, ∀ i j : Fin k, i ≠ j → |R (t (g, i)) (t (g, j)) - S| < η) ∧
          ∀ i j : Fin k, |R (t (0, i)) (t (1, j)) - r| < η) →
        |∫ p, Φ (gram p.2) *
            ((∏ i : Fin k, if (i : ℕ) < a then Real.tanh (Y (p.2 (t (0, i))) p.1.2) else 1) *
              (∏ i : Fin k, if (i : ℕ) < b then Real.tanh (Y (p.2 (t (1, i))) p.1.2) else 1) - c)
            ∂cavityLaw G Q γ (isTiltWeight_radial β) hY| ≤
          δ * ∫ p, Φ (gram p.2) ∂cavityLaw G Q γ (isTiltWeight_radial β) hY := by
  obtain ⟨η, hη, H⟩ := cavityLimit_construction (twoGroup k a b r S c) h hψ hlim hc
    (twoGroup_P0 k a b r S c) hδ
  refine ⟨η, hη, fun t ht Φ hΦ hB h0 hcut => ?_⟩
  have h1 := H (fun i => t (groupIdx k i)) (ht.comp (groupIdx_injective k)) Φ hΦ hB h0
    fun R hR i j hij => twoGroup_close (hcut R hR).1 (hcut R hR).2 i j hij
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [tanhProd]
  rw [← prod_twoSet ha fun q => Real.tanh (Y (p.2 (t q)) p.1.2)]
  rfl

/-- **The cavity limit is a spin system.** `happrox` is the field `approx` of `IsSpinSystem`. -/
theorem cavityLimit_isSpinSystem (h : LocalInputs β q2 Cons J D) (hψ : Tendsto ψ atTop atTop)
    {hY : Measurable fun p : E × Γ => Y p.1 p.2} (hlim : IsCavityLimit J D β ψ G Q γ hY)
    (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Set.Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Set.Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ φ : Ω₀ × Γ → E → ℝ,
      (Measurable fun p : (Ω₀ × Γ) × E => φ p.1 p.2) ∧ (∀ q v, |φ q v| ≤ 1) ∧
      (∀ q, Continuous (φ q)) ∧
      ∫ q, ∫ v, |Real.tanh (Y v q.2) - φ q v|
        ∂tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY q ∂Q.prod γ ≤ ε) :
    haveI := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY
    IsSpinSystem (Q.prod γ) (tiltKernel G (radial β) Y (isTiltWeight_radial β).meas hY)
      (fun q v => Real.tanh (Y v q.2)) c₁ c₂ := by
  have := isMarkovKernel_tiltKernel G (isTiltWeight_radial (E := E) β) hY
  exact
    { ball := climit_tiltKernel_ball _ hY hG
      meas := continuous_tanh_real.measurable.comp (hY.comp
        (show Measurable fun p : (Ω₀ × Γ) × E => (p.2, p.1.2) by fun_prop))
      bound := fun q v => (Real.abs_tanh_lt_one _).le
      approx := happrox
      site := fun Φ hΦ ⟨_, hB⟩ i j hij => cavityLimit_site h hψ hlim hG hΦ hB hij
      one := fun k a ha hak S hS δ hδ => cavityLimit_one h hψ hlim (hone k a ha hak S hS) hδ
      two := fun k a b hab ha hb r S hr hS δ hδ =>
        cavityLimit_two h hψ hlim ha (htwo k a b hab ha hb r S hr hS) hδ
      cont_one := hc₁
      cont_two := hc₂ }

end System

end KacSpinGlass.Limit
