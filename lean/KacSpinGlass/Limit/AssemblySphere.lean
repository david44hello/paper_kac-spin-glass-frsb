-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.AssemblyNorm

/-!
# One sphere: from the spin moments and the integration by parts to the cascade law

`IsSphereSystem 𝐏 X β S pair` collects what is known for the vectors on the sphere `‖v‖² = S`: the
moments of two magnetizations `tanh X(v_i)`, `tanh X(v_j)` given the overlaps are those of the
scalar law `pair S`, and the Gaussian integration by parts for `sinh`. With the scalar identities
`cross` and `crossW` this gives the overlap identities for the array `T i j = β² ⟪v i, v j⟫`,
`T i i = β² S` (`IsSphereSystem.identity`), and so the cascade law (`IsSphereSystem.cascade`).
-/

@[expose] public section

namespace KacSpinGlass.Limit.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The covariance array on the sphere: `β² ⟪v i, v j⟫` with diagonal `β² S`. -/
noncomputable abbrev covArr (β S : ℝ) (v : ℕ → E) : Arr := gramK (β ^ 2 * S) (β ^ 2) v

/-- What is known for the vectors on the sphere `‖v‖² = S`. -/
structure IsSphereSystem (P : Measure (α × (ℕ → E))) (X : α → E → ℝ) (β S : ℝ)
    (pair : ℝ → ℝ → Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  meas : Measurable fun p : α × E => X p.1 p.2
  sphere : ∀ᵐ p ∂P, ∀ i, ‖p.2 i‖ ^ 2 = S
  exp : ∀ (c : ℝ) (i : ℕ), Integrable (fun p => Real.exp (c * |X p.1 (p.2 i)|)) P
  moments : ∀ (n : ℕ) (i j : Fin n) (k l : ℕ) (Φ : (Fin n → Fin n → ℝ) → ℝ), Measurable Φ →
    (∃ B, ∀ x, |Φ x| ≤ B) →
    ∫ p, Φ (block n (covArr β S p.2)) *
        (Real.tanh (X p.1 (p.2 i)) ^ k * Real.tanh (X p.1 (p.2 j)) ^ l) ∂P
      = ∫ p, Φ (block n (covArr β S p.2)) *
        ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (gramK S 1 p.2 i j) ∂P
  ibp : ∀ (n : ℕ) (i j : Fin n) (θ : ℝ) (Φ : (Fin n → Fin n → ℝ) → ℝ), Measurable Φ →
    (∃ B, ∀ x, |Φ x| ≤ B) →
    ∫ p, Φ (block n (covArr β S p.2)) * (X p.1 (p.2 i) * Real.sinh (θ * X p.1 (p.2 j))) ∂P
      = β ^ 2 * ∫ p, Φ (block n (covArr β S p.2)) *
          (⟪p.2 i, p.2 j⟫ * (θ * Real.cosh (θ * X p.1 (p.2 j)))
            + Real.sinh (θ * X p.1 (p.2 j)) *
              ∑ l : Fin n, ⟪p.2 i, p.2 l⟫ * Real.tanh (X p.1 (p.2 l))
            - n * (Real.sinh (θ * X p.1 (p.2 j)) *
              (⟪p.2 i, p.2 n⟫ * Real.tanh (X p.1 (p.2 n))))) ∂P

theorem covArr_eq (β S : ℝ) (v : ℕ → E) (i j : ℕ) :
    covArr β S v i j = β ^ 2 * gramK S 1 v i j := by
  by_cases h : i = j
  · rw [h, covArr, gramK_diag, gramK_diag]
  · rw [covArr, gramK_ne h, gramK_ne h, one_mul]

namespace IsSphereSystem

variable {P : Measure (α × (ℕ → E))} {X : α → E → ℝ} {β S Q : ℝ} {μ : Measure ℝ}
  {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ}
  {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}

section Array

variable (H : IsSphereSystem P X β S pair)
include H

theorem ae_level_eq : ∀ᵐ p ∂P, ∀ i j : ℕ, gramK S 1 p.2 i j = ⟪p.2 i, p.2 j⟫ := by
  filter_upwards [H.sphere] with p hp i j
  by_cases h : i = j
  · rw [h, gramK_diag, real_inner_self_eq_norm_sq, hp j]
  · rw [gramK_ne h, one_mul]

theorem ae_abs_level_le : ∀ᵐ p ∂P, ∀ i j : ℕ, |gramK S 1 p.2 i j| ≤ S := by
  filter_upwards [H.sphere, H.ae_level_eq] with p hp hl i j
  rw [hl]
  exact abs_inner_le_of_sq (hp i).le (hp j).le

theorem ae_abs_covArr_le : ∀ᵐ p ∂P, ∀ i j : ℕ, |covArr β S p.2 i j| ≤ β ^ 2 * S := by
  filter_upwards [H.ae_abs_level_le] with p hp i j
  rw [covArr_eq, abs_mul, abs_of_nonneg (sq_nonneg β)]
  exact mul_le_mul_of_nonneg_left (hp i j) (sq_nonneg β)

theorem measurable_field (i : ℕ) : Measurable fun p : α × (ℕ → E) => X p.1 (p.2 i) :=
  H.meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

end Array

theorem measurable_level (K c : ℝ) (i j : ℕ) :
    Measurable fun p : α × (ℕ → E) => gramK K c p.2 i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((measurable_gramK K c).comp measurable_snd))

theorem measurable_blockArr (n : ℕ) (K c : ℝ) :
    Measurable fun p : α × (ℕ → E) => block n (gramK K c p.2) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_level K c i j

section Pair

variable (H : IsSphereSystem P X β S pair) (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
  (hS : S ∈ Icc Q 1)
include H hs hS

theorem level_nonneg : 0 ≤ S := hs.top_mem.1.le.trans hS.1

/-- The two fields of the labels `i, j`, with any bounded test. -/
theorem pairSetup {φ : α × (ℕ → E) → ℝ} (hφ : AEStronglyMeasurable φ P)
    (hb : ∃ B, ∀ᵐ p ∂P, |φ p| ≤ B) (i j : ℕ) :
    PairSetup P φ (fun p => X p.1 (p.2 i)) (fun p => X p.1 (p.2 j))
      (fun p => gramK S 1 p.2 i j) (pair S) where
  meas_one := (H.measurable_field i).aemeasurable
  meas_two := (H.measurable_field j).aemeasurable
  exp c := by
    refine ((H.exp (2 * c) i).add (H.exp (2 * c) j)).mono' ((measurable_expW c).comp
      ((H.measurable_field i).prodMk (H.measurable_field j))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1 : ∀ x : ℝ, Real.exp (2 * c * x) = Real.exp (c * x) ^ 2 := fun x => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [Real.norm_of_nonneg (expW_pos _ _).le, expW, mul_add, Real.exp_add, Pi.add_apply, h1, h1]
    nlinarith [sq_nonneg (Real.exp (c * |X p.1 (p.2 i)|) - Real.exp (c * |X p.1 (p.2 j)|)),
      sq_nonneg (Real.exp (c * |X p.1 (p.2 i)|)), sq_nonneg (Real.exp (c * |X p.1 (p.2 j)|))]
  test_meas := hφ
  test_bdd := hb
  law c := by
    obtain ⟨B, hB⟩ := hs.pair_exp c
    exact ⟨B, H.ae_abs_level_le.mono fun p hp => hB S hS _ (hp i j)⟩

variable (hc : ∀ k l : ℕ, 1 ≤ k + l → ContinuousOn (fun r => c₂ k l r S) (Icc (-S) S))
include hc

/-- The conditional moments are measurable functions of the overlap. -/
theorem aesm_pair (k l i j : ℕ) : AEStronglyMeasurable (fun p : α × (ℕ → E) =>
    ∫ z, Real.tanh z.1 ^ k * Real.tanh z.2 ^ l ∂pair S (gramK S 1 p.2 i j)) P := by
  rcases Nat.eq_zero_or_pos (k + l) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    refine (aestronglyMeasurable_const (b := (1 : ℝ))).congr ?_
    filter_upwards [H.ae_abs_level_le] with p hp
    have := hs.pair_prob S hS _ (hp i j)
    simp
  · have hS0 := H.level_nonneg hs hS
    refine (aesm_comp_Icc (by linarith) (hc k l h0) (measurable_level S 1 i j).aemeasurable
      (H.ae_abs_level_le.mono fun p hp => abs_le.1 (hp i j))).congr ?_
    filter_upwards [H.ae_abs_level_le] with p hp
    exact (hs.pair_moment S hS _ (hp i j) k l h0).symm

variable {n : ℕ} {Φ : (Fin n → Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) (hb : ∃ B, ∀ x, |Φ x| ≤ B)
include hΦ hb

theorem good_base (i j : Fin n) (k l : ℕ) :
    PairGood P (fun p => Φ (block n (covArr β S p.2))) (fun p => X p.1 (p.2 i))
      (fun p => X p.1 (p.2 j)) (fun p => gramK S 1 p.2 i j) (pair S)
      (fun z => Real.tanh z.1 ^ k * Real.tanh z.2 ^ l) where
  meas := by
    have htm : Measurable Real.tanh := by
      have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [this]
      exact Real.measurable_sinh.div Real.measurable_cosh
    exact ((htm.comp measurable_fst).pow_const k).mul ((htm.comp measurable_snd).pow_const l)
  growth := PairGood.expGrowth_tanh k l
  aesm := H.aesm_pair hs hS hc k l i j
  eq := H.moments n i j k l Φ hΦ hb

omit hc in
theorem test_meas : AEStronglyMeasurable (fun p => Φ (block n (covArr β S p.2))) P :=
  (hΦ.comp (measurable_blockArr n _ _)).aestronglyMeasurable

omit hc in
theorem test_mul (i l : Fin n) :
    AEStronglyMeasurable (fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 i l) P ∧
      ∃ B, ∀ᵐ p ∂P, |Φ (block n (covArr β S p.2)) * covArr β S p.2 i l| ≤ B := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨(H.test_meas hs hS hΦ ⟨B, hB⟩).mul (measurable_level _ _ i l).aestronglyMeasurable,
    B * (β ^ 2 * S), ?_⟩
  filter_upwards [H.ae_abs_covArr_le] with p hp
  rw [abs_mul]
  exact mul_le_mul (hB _) (hp i l) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))

/-- The same with the additional factor `T i l` in the test. -/
theorem good_mul (a b i j : Fin n) (k l : ℕ) :
    PairGood P (fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 a b)
      (fun p => X p.1 (p.2 i)) (fun p => X p.1 (p.2 j)) (fun p => gramK S 1 p.2 i j) (pair S)
      (fun z => Real.tanh z.1 ^ k * Real.tanh z.2 ^ l) := by
  have := H.prob
  obtain ⟨B, hB⟩ := hb
  set K := β ^ 2 * S with hK
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg β) (H.level_nonneg hs hS)
  let Φ' : (Fin n → Fin n → ℝ) → ℝ := fun x => Φ x * max (-K) (min K (x a b))
  have hab : Measurable fun x : Fin n → Fin n → ℝ => x a b :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hΦ' : Measurable Φ' := hΦ.mul (measurable_const.max (measurable_const.min hab))
  have hb' : ∃ B, ∀ x, |Φ' x| ≤ B := by
    refine ⟨B * K, fun x => ?_⟩
    rw [abs_mul]
    refine mul_le_mul (hB x) (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (hB x))
  refine (H.good_base hs hS hc hΦ' hb' i j k l).congr_test ?_
  filter_upwards [H.ae_abs_covArr_le] with p hp
  have h1 := abs_le.1 (hp a b)
  simp only [Φ', block]
  rw [min_eq_right h1.2, max_eq_right h1.1]

/-! ### The four terms -/

/-- The term with the magnetization of the label `l`. -/
theorem cross_term {θ : ℝ} (hθ : 0 < θ) (i j l : Fin n) :
    Integrable (fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
        (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 l)))) P ∧
      Integrable (fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
        oddExt (C S θ) (covArr β S p.2 j l)) P ∧
      ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
          (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 l))) ∂P
        = ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
          oddExt (C S θ) (covArr β S p.2 j l) ∂P := by
  have := H.prob
  obtain ⟨h1, h2⟩ := H.test_mul hs hS hΦ hb i l
  have hP := H.pairSetup hs hS h1 h2 j l
  have hg := PairGood.sinh_mul_tanh hP (fun k l' => H.good_mul hs hS hc hΦ hb i l j l k l') θ
  have he : (fun p : α × (ℕ → E) => Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
        ∫ z, Real.sinh (θ * z.1) * Real.tanh z.2 ∂pair S (gramK S 1 p.2 j l))
      =ᵐ[P] fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
        oddExt (C S θ) (covArr β S p.2 j l) := by
    filter_upwards [H.ae_abs_level_le] with p hp
    rw [hs.cross S hS _ (hp j l) θ hθ, covArr_eq β S p.2 j l]
  exact ⟨hP.integrable_left hg.meas hg.growth, (hP.integrable_right hg).congr he,
    hg.eq.trans (integral_congr_ae he)⟩

/-- The two terms with the label `i, j` alone. -/
theorem diag_term {θ : ℝ} (hθ : 0 < θ) (i j : Fin n) :
    Integrable (fun p => Φ (block n (covArr β S p.2)) *
        (X p.1 (p.2 i) * Real.sinh (θ * X p.1 (p.2 j)))) P ∧
      Integrable (fun p => Φ (block n (covArr β S p.2)) * covArr β S p.2 i j *
        Real.cosh (θ * X p.1 (p.2 j))) P ∧
      Integrable (fun p => Φ (block n (covArr β S p.2)) *
        ((SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
          (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|)) P ∧
      ∫ p, Φ (block n (covArr β S p.2)) *
          (X p.1 (p.2 i) * Real.sinh (θ * X p.1 (p.2 j))) ∂P
        - θ * ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i j *
          Real.cosh (θ * X p.1 (p.2 j)) ∂P
        = ∫ p, Φ (block n (covArr β S p.2)) *
          ((SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
            (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|) ∂P := by
  have := H.prob
  have hP0 := H.pairSetup hs hS (H.test_meas hs hS hΦ hb)
    (hb.imp fun B hB => Eventually.of_forall fun p => hB _) i j
  obtain ⟨h1, h2⟩ := H.test_mul hs hS hΦ hb i j
  have hP1 := H.pairSetup hs hS h1 h2 i j
  have hg0 := PairGood.sinh_mul_fst hP0 (fun k l => H.good_base hs hS hc hΦ hb i j k l) θ
  have hg1 := PairGood.cosh_snd hP1 (fun k l => H.good_mul hs hS hc hΦ hb i j i j k l) θ
  have he : (fun p : α × (ℕ → E) =>
        Φ (block n (covArr β S p.2)) * ∫ z, Real.sinh (θ * z.2) * z.1 ∂pair S (gramK S 1 p.2 i j)
        - θ * (Φ (block n (covArr β S p.2)) * covArr β S p.2 i j *
          ∫ z, Real.cosh (θ * z.2) ∂pair S (gramK S 1 p.2 i j)))
      =ᵐ[P] fun p => Φ (block n (covArr β S p.2)) *
        ((SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
          (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|) := by
    filter_upwards [H.ae_abs_level_le, hP0.integrable_law hg0.meas hg0.growth,
      hP0.integrable_law hg1.meas hg1.growth] with p hp hi0 hi1
    have hβ : 0 < β ^ 2 := pow_pos hs.beta_pos 2
    have hsg : SignType.sign (covArr β S p.2 i j) = SignType.sign (gramK S 1 p.2 i j) := by
      rw [covArr_eq, sign_mul, sign_pos hβ, one_mul]
    have hab : |covArr β S p.2 i j| = β ^ 2 * |gramK S 1 p.2 i j| := by
      rw [covArr_eq, abs_mul, abs_of_pos hβ]
    have hsplit : ∫ z, (z.1 * Real.sinh (θ * z.2)
          - β ^ 2 * gramK S 1 p.2 i j * (θ * Real.cosh (θ * z.2))) ∂pair S (gramK S 1 p.2 i j)
        = ∫ z, Real.sinh (θ * z.2) * z.1 ∂pair S (gramK S 1 p.2 i j)
          - β ^ 2 * gramK S 1 p.2 i j * θ *
            ∫ z, Real.cosh (θ * z.2) ∂pair S (gramK S 1 p.2 i j) := by
      rw [← integral_const_mul, ← integral_sub hi0 (hi1.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsg, hab, ← hs.crossW S hS _ (hp i j) θ hθ, hsplit, covArr_eq β S p.2 i j]
    ring
  have hr0 := hP0.integrable_right hg0
  have hr1 := hP1.integrable_right hg1
  have hcomm : ∀ p : α × (ℕ → E), Φ (block n (covArr β S p.2)) *
        (X p.1 (p.2 i) * Real.sinh (θ * X p.1 (p.2 j)))
      = Φ (block n (covArr β S p.2)) * (Real.sinh (θ * X p.1 (p.2 j)) * X p.1 (p.2 i)) :=
    fun p => by ring
  refine ⟨?_, hP1.integrable_left hg1.meas hg1.growth, (hr0.sub (hr1.const_mul θ)).congr he, ?_⟩
  · simp only [hcomm]
    exact hP0.integrable_left hg0.meas hg0.growth
  · rw [← integral_congr_ae he, integral_sub hr0 (hr1.const_mul θ), integral_const_mul,
      ← hg0.eq, ← hg1.eq]
    simp only [hcomm]

/-- The integration by parts, term by term, for the array `T`. -/
theorem ibp_terms {θ : ℝ} (hθ : 0 < θ) (i j : Fin n) :
    ∫ p, Φ (block n (covArr β S p.2)) * (X p.1 (p.2 i) * Real.sinh (θ * X p.1 (p.2 j))) ∂P
      = θ * ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i j *
          Real.cosh (θ * X p.1 (p.2 j)) ∂P
        + ∑ l : Fin n, ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
          (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 l))) ∂P
        - n * ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i n *
          (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 n))) ∂P := by
  have hres : Measurable fun x : Fin (n + 1) → Fin (n + 1) → ℝ =>
      Φ fun a b => x a.castSucc b.castSucc := hΦ.comp (measurable_pi_iff.2 fun a =>
    measurable_pi_iff.2 fun b => (measurable_pi_apply _).comp (measurable_pi_apply _))
  have hlast := (H.cross_term hs hS hc hres (hb.imp fun B hB x => hB _) hθ i.castSucc j.castSucc
    (Fin.last n)).1
  simp only [Fin.val_castSucc, Fin.val_last] at hlast
  have h2 := (H.diag_term hs hS hc hΦ hb hθ i j).2.1
  have h3 := fun l => (H.cross_term hs hS hc hΦ hb hθ i j l).1
  have hsum := integrable_finsetSum Finset.univ fun l _ => h3 l
  rw [H.ibp n i j θ Φ hΦ hb, ← integral_const_mul, ← integral_const_mul,
    ← integral_finsetSum _ fun l _ => h3 l, ← integral_const_mul,
    ← integral_add (h2.const_mul θ) hsum]
  refine Eq.trans ?_ (integral_sub ((h2.const_mul θ).add hsum) (hlast.const_mul (n : ℝ)))
  refine integral_congr_ae ?_
  filter_upwards [H.ae_level_eq] with p hp
  have hT : ∀ a b : ℕ, covArr β S p.2 a b = β ^ 2 * ⟪p.2 a, p.2 b⟫ := fun a b => by
    rw [covArr_eq, hp]
  have hsm : ∑ l : Fin n, Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
        (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 l)))
      = β ^ 2 * (Φ (block n (covArr β S p.2)) * (Real.sinh (θ * X p.1 (p.2 j)) *
        ∑ l : Fin n, ⟪p.2 i, p.2 l⟫ * Real.tanh (X p.1 (p.2 l)))) := by
    simp only [Finset.mul_sum, hT]
    exact Finset.sum_congr rfl fun l _ => by ring
  change _ = θ * (_ * covArr β S p.2 i j * _) + _ - (n : ℝ) * (_ * covArr β S p.2 i n * _)
  rw [hsm, hT i j, hT i n]
  ring

/-- **The overlap identities on the sphere.** -/
theorem identity {θ : ℝ} (hθ : 0 < θ) (i j : Fin n) :
    n * ∫ p, Φ (block n (covArr β S p.2)) *
        (covArr β S p.2 i n * oddExt (C S θ) (covArr β S p.2 j n)) ∂P
      = ∫ p, Φ (block n (covArr β S p.2)) *
        ((∑ l : Fin n, covArr β S p.2 i l * oddExt (C S θ) (covArr β S p.2 j l))
          - (SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
            (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|) ∂P := by
  have hres : Measurable fun x : Fin (n + 1) → Fin (n + 1) → ℝ =>
      Φ fun a b => x a.castSucc b.castSucc := hΦ.comp (measurable_pi_iff.2 fun a =>
    measurable_pi_iff.2 fun b => (measurable_pi_apply _).comp (measurable_pi_apply _))
  have hlast := (H.cross_term hs hS hc hres (hb.imp fun B hB x => hB _) hθ i.castSucc j.castSucc
    (Fin.last n)).2.2
  simp only [Fin.val_castSucc, Fin.val_last] at hlast
  obtain ⟨-, -, hKi, hK⟩ := H.diag_term hs hS hc hΦ hb hθ i j
  have h3 := fun l => (H.cross_term hs hS hc hΦ hb hθ i j l).2
  have hibp := H.ibp_terms hs hS hc hΦ hb hθ i j
  have hsum := integrable_finsetSum Finset.univ fun l _ => (h3 l).1
  have hright : ∫ p, Φ (block n (covArr β S p.2)) *
        ((∑ l : Fin n, covArr β S p.2 i l * oddExt (C S θ) (covArr β S p.2 j l))
          - (SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
            (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|) ∂P
      = ∑ l : Fin n, ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i l *
          oddExt (C S θ) (covArr β S p.2 j l) ∂P
        - ∫ p, Φ (block n (covArr β S p.2)) *
          ((SignType.sign (covArr β S p.2 i j) : ℝ) * scalarK (β ^ 2 * S)
            (tailInt (covTime β μ) (β ^ 2 * S)) (covTime β μ) (C S θ) |covArr β S p.2 i j|) ∂P := by
    rw [← integral_finsetSum _ fun l _ => (h3 l).1, ← integral_sub hsum hKi]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [mul_sub, Finset.mul_sum, mul_assoc]
  have hleft : ∫ p, Φ (block n (covArr β S p.2)) *
        (covArr β S p.2 i n * oddExt (C S θ) (covArr β S p.2 j n)) ∂P
      = ∫ p, Φ (block n (covArr β S p.2)) * covArr β S p.2 i n *
          (Real.sinh (θ * X p.1 (p.2 j)) * Real.tanh (X p.1 (p.2 n))) ∂P := by
    refine Eq.trans ?_ hlast.symm
    exact integral_congr_ae (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)
  rw [hright, hleft, ← hK, ← Finset.sum_congr rfl fun l _ => (h3 l).2, hibp]
  ring

end Pair

/-! ### The cascade law on the sphere -/

theorem oddExt_div (f : ℝ → ℝ) (D t : ℝ) : oddExt (fun s => f s / D) t = oddExt f t / D := by
  simp only [oddExt, mul_div_assoc]

theorem scalarK_div (K : ℝ) (A : ℝ → ℝ) (ρ : Measure ℝ) (f : ℝ → ℝ) (D r : ℝ) :
    scalarK K A ρ (fun s => f s / D) r = scalarK K A ρ f r / D := by
  have h : ∫ t, min r t * (f t / D) ∂ρ = (∫ t, min r t * f t ∂ρ) / D := by
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun t => (mul_div_assoc _ _ _).symm)
  rw [scalarK, scalarK, h]
  ring

/-- The measure `ρ` on the interval `[0, β² S]`. -/
theorem covTime_mem (hs : ScalarInput β Q μ c₁ c₂ nu pair C) (hS : S ∈ Icc Q 1) :
    ∀ᵐ t ∂covTime β μ, t ∈ Icc 0 (β ^ 2 * S) := by
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 (hs.supp.mono fun t ht => ?_)
  exact ⟨mul_nonneg (sq_nonneg β) ht.1,
    mul_le_mul_of_nonneg_left (ht.2.trans hS.1) (sq_nonneg β)⟩

theorem isProbabilityMeasure_covTime (hs : ScalarInput β Q μ c₁ c₂ nu pair C) :
    IsProbabilityMeasure (covTime β μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hs.prob

/-- **The cascade law on one sphere.** -/
theorem cascade (H : IsSphereSystem P X β S pair) (hs : ScalarInput β Q μ c₁ c₂ nu pair C)
    (hS : S ∈ Icc Q 1)
    (hc : ∀ k l : ℕ, 1 ≤ k + l → ContinuousOn (fun r => c₂ k l r S) (Icc (-S) S))
    (hT : IsExchArray (β ^ 2 * S) P fun p => covArr β S p.2) :
    HasCascadeLaw P (fun p => covArr β S p.2) (covTime β μ) := by
  have := H.prob
  have := isProbabilityMeasure_covTime hs
  have hK : 0 < β ^ 2 * S := mul_pos (pow_pos hs.beta_pos 2) (hs.top_mem.1.trans_le hS.1)
  have hcθ : ∀ t ∈ Icc 0 (β ^ 2 * S),
      ContinuousOn (fun θ => C S θ t / C S θ (β ^ 2 * S)) (Ioi 0) := fun t ht =>
    (hs.cont_theta S hS t ht).div (hs.cont_theta S hS _ ⟨hK.le, le_rfl⟩)
      fun θ hθ => (hs.top_pos S hS θ hθ).ne'
  refine hasCascadeLaw_of_identities hK (covTime_mem hs hS) (hs.family S hS) hcθ
    (hs.theoremA S hS) hT fun θ hθ n _ i j Φ hΦ hb => ?_
  have h := H.identity hs hS hc hΦ hb hθ i j
  have h1 : ∀ x y : ℝ, x * oddExt (fun t => C S θ t / C S θ (β ^ 2 * S)) y
      = x * oddExt (C S θ) y / C S θ (β ^ 2 * S) := fun x y => by
    rw [oddExt_div, mul_div_assoc]
  simp only [h1, scalarK_div, ← Finset.sum_div, ← mul_div_assoc, ← sub_div]
  rw [integral_div, integral_div, ← h, mul_div_assoc]

end IsSphereSystem

end KacSpinGlass.Limit.Assembly
