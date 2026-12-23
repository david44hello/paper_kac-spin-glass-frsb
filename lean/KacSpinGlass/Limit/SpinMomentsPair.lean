-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMoments

/-!
# Conditional mixed moments of two spins

For a spin system, labels `i ≠ j`, a fixed level `S ∈ [0, 1]` and orders `k + l ≥ 1`:

* `moment_pair`: on the event `‖v i‖² = ‖v j‖² = S` the mixed moment of `M(v i)` and `M(v j)` of
  order `(k, l)`, conditional on the overlap array, is `c₂ k l ⟪v i, v j⟫ S`.
* `moment_pair'`: the version in which `Φ` vanishes outside of this event.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
variable {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]
variable {M : α → E → ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {n : ℕ}

/-! ## The event and the overlap level -/

open Classical in
/-- The indicator of the event `‖v i‖² = S` and `‖v j‖² = S`. -/
noncomputable def onSphere (S : ℝ) (i j : ℕ) (p : α × (ℕ → E)) : ℝ :=
  if ‖p.2 i‖ ^ 2 = S ∧ ‖p.2 j‖ ^ 2 = S then 1 else 0

/-- The overlap of `v i` and `v j`, cut at `±S`. -/
noncomputable def cutInner (S : ℝ) (i j : ℕ) (p : α × (ℕ → E)) : ℝ :=
  max (-S) (min S ⟪p.2 i, p.2 j⟫)

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
lemma measurable_normSq_label (i : ℕ) : Measurable fun p : α × (ℕ → E) => ‖p.2 i‖ ^ 2 := by
  fun_prop

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
lemma measurable_onSphere (S : ℝ) (i j : ℕ) :
    Measurable (onSphere (α := α) (E := E) S i j) :=
  Measurable.ite (((measurable_normSq_label i) (measurableSet_singleton S)).inter
    ((measurable_normSq_label j) (measurableSet_singleton S))) measurable_const measurable_const

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma abs_onSphere_le (S : ℝ) (i j : ℕ) (p : α × (ℕ → E)) : |onSphere S i j p| ≤ 1 := by
  unfold onSphere; split_ifs <;> simp

lemma measurable_cutInner (S : ℝ) (i j : ℕ) :
    Measurable (cutInner (α := α) (E := E) S i j) := by unfold cutInner; fun_prop

omit [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P] in
lemma isArr_cutInner (S : ℝ) {i j : ℕ} (hij : i ≠ j) :
    IsArr P κ (cutInner (α := α) (E := E) S i j) :=
  (isArr_inner hij).comp (u := fun x : ℝ => max (-S) (min S x)) (by fun_prop)

omit [MeasurableSpace α] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] in
lemma cutInner_eq {S : ℝ} {i j : ℕ} {p : α × (ℕ → E)} (hi : ‖p.2 i‖ ^ 2 = S)
    (hj : ‖p.2 j‖ ^ 2 = S) : cutInner S i j p = ⟪p.2 i, p.2 j⟫ := by
  have h : |(⟪p.2 i, p.2 j⟫ : ℝ)| ≤ S := by
    have h1 : ‖p.2 i‖ = ‖p.2 j‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hi.trans hj.symm)
    have h2 := abs_real_inner_le_norm (p.2 i) (p.2 j)
    rwa [← h1, ← sq, hi] at h2
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [cutInner, min_eq_right h2, max_eq_right h1]

/-- A test on the event is again a test. -/
lemma IsTest.onSphere {F : α × (ℕ → E) → ℝ} (hF : IsTest P κ n F)
    (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (S : ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    IsTest P κ n fun p => F p * onSphere S i j p := by
  have h1 := (hF.onEvent (measurable_normSq_label j) (isArr_normSq hball j)
    (fun a v w h => by simp only [h j hj]) (measurableSet_singleton S)).onEvent
      (measurable_normSq_label i) (isArr_normSq hball i)
        (fun a v w h => by simp only [h i hi]) (measurableSet_singleton S)
  convert h1 using 1
  funext p
  by_cases h1 : ‖p.2 i‖ ^ 2 = S <;> by_cases h2 : ‖p.2 j‖ ^ 2 = S <;>
    simp [Limit.onSphere, Limit.onEvent, h1, h2]

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma of_onSphere_ne_zero {S : ℝ} {i j : ℕ} {p : α × (ℕ → E)} {x : ℝ}
    (h : x * onSphere S i j p ≠ 0) : ‖p.2 i‖ ^ 2 = S ∧ ‖p.2 j‖ ^ 2 = S := by
  by_contra hne
  exact h (by simp [onSphere, hne])

/-! ## Two groups -/

/-- The base labels of the two groups. -/
def pairBase (K i j : ℕ) (x : Fin 2 × Fin K) : ℕ := if x.1 = 0 then i else j

/-- The factors of the two groups: `k` spins of the first group and `l` of the second. -/
noncomputable def pairSpin (M : α → E → ℝ) (K k l : ℕ) (x : Fin 2 × Fin K) : α → E → ℝ :=
  if (x.2 : ℕ) < (if x.1 = 0 then k else l) then M else fun _ _ => 1

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P]
  [IsMarkovKernel κ] in
lemma isSpinLike_pairSpin (hM : IsSpinLike P κ M) (h1 : IsSpinLike P κ fun _ _ => 1)
    (K k l : ℕ) (x : Fin 2 × Fin K) : IsSpinLike P κ (pairSpin M K k l x) := by
  rw [pairSpin]
  split_ifs
  · exact hM
  · exact h1
  · exact hM
  · exact h1

omit [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma prod_pairSpin (M : α → E → ℝ) (K k l : ℕ) (a : α) (v : Fin 2 × Fin K → E) :
    ∏ x, pairSpin M K k l x a (v x)
      = (∏ m : Fin K, if (m : ℕ) < k then M a (v (0, m)) else 1) *
        ∏ m : Fin K, if (m : ℕ) < l then M a (v (1, m)) else 1 := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  congr 1 <;> refine Finset.prod_congr rfl fun m _ => ?_
  · by_cases h : (m : ℕ) < k <;> simp [pairSpin, h]
  · by_cases h : (m : ℕ) < l <;> simp [pairSpin, h]

lemma measurableSet_pairNear (K : ℕ) (t : Fin 2 × Fin K → ℕ) (r S η : ℝ) :
    MeasurableSet {R : Arr | (∀ g, ∀ a b : Fin K, a ≠ b → |R (t (g, a)) (t (g, b)) - S| < η) ∧
      ∀ a b : Fin K, |R (t (0, a)) (t (1, b)) - r| < η} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun g => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => measurableSet_near _ _ _ _).inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_near _ _ _ _)

omit [MeasurableSpace α] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] in
/-- The overlaps of near replicas of `v i` and `v j`. -/
lemma pair_near {K i j : ℕ} {S r η : ℝ} {p : α × (ℕ → E)}
    (hball : ∀ m, ‖p.2 m‖ ≤ 1) (hi : ‖p.2 i‖ ^ 2 = S) (hj : ‖p.2 j‖ ^ 2 = S)
    (hr : |⟪p.2 i, p.2 j⟫ - r| < η / 2)
    (hnear : ∀ x : Fin 2 × Fin K, ‖p.2 (repl n x) - p.2 (pairBase K i j x)‖ < η / 4) :
    (∀ g : Fin 2, ∀ a b : Fin K, a ≠ b →
      |gram p.2 (repl n (g, a)) (repl n (g, b)) - S| < η) ∧
      ∀ a b : Fin K, |gram p.2 (repl n ((0 : Fin 2), a)) (repl n ((1 : Fin 2), b)) - r| < η := by
  have hη : 0 < η := by linarith [abs_nonneg (⟪p.2 i, p.2 j⟫ - r)]
  refine ⟨fun g a b hab => ?_, fun a b => ?_⟩
  · rw [gram_of_ne _ ((repl_injective n).ne (by simpa using hab))]
    have h1 := abs_inner_sub_inner_lt (hball _) (hball _) (hnear (g, a)) (hnear (g, b))
    have h2 : (⟪p.2 (pairBase K i j (g, a)), p.2 (pairBase K i j (g, b))⟫ : ℝ) = S := by
      unfold pairBase
      split_ifs
      · rw [real_inner_self_eq_norm_sq, hi]
      · rw [real_inner_self_eq_norm_sq, hj]
    rw [h2] at h1
    linarith
  · rw [gram_of_ne _ ((repl_injective n).ne (by simp))]
    have h1 := abs_inner_sub_inner_lt (hball _) (hball _) (hnear (0, a)) (hnear (1, b))
    simp only [pairBase, ite_true, one_ne_zero, ite_false] at h1
    have h3 := abs_sub_le ⟪p.2 (repl n ((0 : Fin 2), a)), p.2 (repl n ((1 : Fin 2), b))⟫
      ⟪p.2 i, p.2 j⟫ r
    linarith

/-- Two vectors on the sphere of the level `S`, with overlap near a fixed level `r`. -/
lemma pair_level (h : IsSpinSystem P κ M c₁ c₂) {k l : ℕ} (hkl : 1 ≤ k + l) {r S : ℝ}
    (hr : |r| ≤ S) (hS : S ≤ 1) {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ F, IsTest P κ n F →
      (∀ p, F p ≠ 0 → ‖p.2 i‖ ^ 2 = S ∧ ‖p.2 j‖ ^ 2 = S) →
      (∀ p, F p ≠ 0 → |cutInner S i j p - r| < ρ) →
      |∫ p, F p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l - c₂ k l r S) ∂sampleLaw P κ|
        ≤ δ * ∫ p, F p ∂sampleLaw P κ := by
  obtain ⟨η, hη, H⟩ := h.two (max k l) k l hkl (le_max_left _ _) (le_max_right _ _) r S hr hS δ hδ
  refine ⟨η / 2, half_pos hη, fun F hF hFS hFr => ?_⟩
  have key := core_bound (J := Fin 2 × Fin (max k l)) h.ball (base := pairBase (max k l) i j)
    (fun x => by unfold pairBase; split_ifs; exacts [hi, hj]) hF
    (X := fun _ => c₂ k l r S) measurable_const (C := |c₂ k l r S|) (fun _ => le_rfl)
    (fun _ _ _ _ => rfl) (f := pairSpin M (max k l) k l)
    (isSpinLike_pairSpin h.isSpinLike isSpinLike_one _ k l) (δ := δ) (ε₀ := η / 4)
    (by positivity) ?_
  · refine le_trans (le_of_eq ?_) key
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [prod_pairSpin M (max k l) k l p.1 fun x => p.2 (pairBase (max k l) i j x)]
    simp only [pairBase, ite_true, one_ne_zero, ite_false]
    rw [prod_ite_lt (le_max_left k l), prod_ite_lt (le_max_right k l)]
  intro Z _ hZ0 hZB hZarr hZs
  obtain ⟨Φ, hΦ, hΦB, hΦ0, hΦA, hZΦ⟩ := exists_array_fun hZ0 hZB hZarr
    (measurableSet_pairNear (max k l) (repl n) r S η) (by
      filter_upwards [hZs, ae_norm_le h.ball] with p hp hball hZp
      obtain ⟨hF0, hnear⟩ := hp hZp
      obtain ⟨h1, h2⟩ := hFS p hF0
      have h3 := hFr p hF0
      rw [cutInner_eq h1 h2] at h3
      exact pair_near hball h1 h2 h3 hnear)
  have := H (repl n) (repl_injective n) Φ hΦ hΦB hΦ0 hΦA
  have e1 : ∫ p, Z p * (∏ x, pairSpin M (max k l) k l x p.1 (p.2 (repl n x)) - c₂ k l r S)
        ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) *
        ((∏ a : Fin (max k l), if (a : ℕ) < k then M p.1 (p.2 (repl n ((0 : Fin 2), a))) else 1) *
          (∏ a : Fin (max k l), if (a : ℕ) < l then M p.1 (p.2 (repl n ((1 : Fin 2), a))) else 1)
          - c₂ k l r S) ∂sampleLaw P κ :=
    integral_congr_ae (hZΦ.mono fun p hp => by
      simp only
      rw [hp, prod_pairSpin M (max k l) k l p.1 fun x => p.2 (repl n x)])
  rw [e1, integral_congr_ae hZΦ]
  exact this

/-! ## The mixed moments -/

omit [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P] in
lemma continuousOn_pair (h : IsSpinSystem P κ M c₁ c₂) {k l : ℕ} (hkl : 1 ≤ k + l) {S : ℝ}
    (hS : S ≤ 1) : ContinuousOn (fun r => c₂ k l r S) (Set.Icc (-S) S) :=
  (h.cont_two k l hkl).comp (f := fun r : ℝ => (r, S)) (by fun_prop) fun _ hr =>
    ⟨abs_le.2 hr, hS⟩

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P]
  [IsMarkovKernel κ] in
lemma IsSpinLike.abs_pow_mul_pow_le (hM : IsSpinLike P κ M) (k l : ℕ) (a : α) (x y : E) :
    |M a x ^ k * M a y ^ l| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hM.abs_pow_le k a x)).trans (hM.abs_pow_le l a y)

/-- Two vectors on the sphere, tested with functions of finitely many vectors. -/
lemma pair_test (h : IsSpinSystem P κ M c₁ c₂) {k l : ℕ} (hkl : 1 ≤ k + l) {S : ℝ}
    (hS : S ∈ Set.Icc (0 : ℝ) 1) {i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n)
    {F : α × (ℕ → E) → ℝ} (hF : IsTest P κ n F) :
    ∫ p, F p * onSphere S i j p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l
      - clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p)) ∂sampleLaw P κ = 0 := by
  have hSS : -S ≤ S := by linarith [hS.1]
  have hc := continuousOn_pair h hkl hS.2
  obtain ⟨C, hC⟩ := clamp_bdd hSS hc
  refine integral_eq_zero_of_levels (C := max 1 C) (K := Set.Icc (-S) S)
    (X := fun p => M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l)
    (((h.isSpinLike.measurable_label i).pow_const k).mul
      ((h.isSpinLike.measurable_label j).pow_const l)) (measurable_cutInner S i j)
    (isArr_cutInner S hij) (fun a v w hvw => by simp only [cutInner, hvw i hi, hvw j hj])
    (continuous_clamp hSS hc)
    (fun p => (h.isSpinLike.abs_pow_mul_pow_le k l _ _ _).trans (le_max_left _ _))
    (fun y => (hC y).trans (le_max_right _ _)) isCompact_Icc (hF.onSphere h.ball S hi hj)
    (fun p _ => clamp_mem hSS _) ?_
  intro r hr δ hδ
  obtain ⟨ρ, hρ, H⟩ := pair_level (n := n) h hkl (abs_le.2 hr) hS.2 hδ hi hj
  exact ⟨ρ, hρ, fun G hG hG0 hGr => by
    rw [clamp_of_mem _ hr]
    exact H G hG (fun p hp => of_onSphere_ne_zero (hG0 p hp)) hGr⟩

/-- **Mixed moments of two spins**, on the event `‖v i‖² = ‖v j‖² = S`. -/
theorem moment_pair (h : IsSpinSystem P κ M c₁ c₂) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hB : ∃ B, ∀ R, |Φ R| ≤ B) {S : ℝ} (hS : S ∈ Set.Icc (0 : ℝ) 1) {i j : ℕ} (hij : i ≠ j)
    {k l : ℕ} (hkl : 1 ≤ k + l) :
    ∫ p, Φ (gram p.2) * onSphere S i j p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l)
        ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * onSphere S i j p * c₂ k l ⟪p.2 i, p.2 j⟫ S ∂sampleLaw P κ := by
  have hSS : -S ≤ S := by linarith [hS.1]
  have hc := continuousOn_pair h hkl hS.2
  obtain ⟨C, hC⟩ := clamp_bdd hSS hc
  have hMm : Measurable fun p : α × (ℕ → E) => M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l :=
    ((h.isSpinLike.measurable_label i).pow_const k).mul
      ((h.isSpinLike.measurable_label j).pow_const l)
  have hcm : Measurable fun p : α × (ℕ → E) =>
      clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p) :=
    (continuous_clamp hSS hc).measurable.comp (measurable_cutInner S i j)
  have hWC : ∀ p : α × (ℕ → E), |onSphere S i j p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l
      - clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p))| ≤ 1 + C := fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_onSphere_le S i j p)).trans
      ((abs_sub _ _).trans (add_le_add (h.isSpinLike.abs_pow_mul_pow_le k l _ _ _) (hC _)))
  have h0 := integral_gram_mul_eq_zero (P := P) (κ := κ)
    (W := fun p => onSphere S i j p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l
      - clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p)))
    ((measurable_onSphere S i j).mul (hMm.sub hcm)) hWC (max i j + 1)
    (fun n hn F hF => by
      have := pair_test h hkl hS hij (n := n) (by omega) (by omega) hF
      simpa only [mul_assoc] using this) hΦ hB
  obtain ⟨B, hB⟩ := hB
  have hΦm : Measurable fun p : α × (ℕ → E) => Φ (gram p.2) * onSphere S i j p :=
    (hΦ.comp measurable_gram_snd).mul (measurable_onSphere S i j)
  have hΦB : ∀ p : α × (ℕ → E), |Φ (gram p.2) * onSphere S i j p| ≤ B := fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_onSphere_le S i j p)).trans (hB _)
  have hB0 := fun p => (abs_nonneg _).trans (hΦB p)
  have i1 : Integrable (fun p : α × (ℕ → E) => Φ (gram p.2) * onSphere S i j p *
      (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l)) (sampleLaw P κ) :=
    integrable_of_bdd (hΦm.mul hMm) (B := B * 1) fun p => by
      rw [abs_mul]
      exact mul_le_mul (hΦB p) (h.isSpinLike.abs_pow_mul_pow_le k l _ _ _) (abs_nonneg _) (hB0 p)
  have i2 : Integrable (fun p : α × (ℕ → E) => Φ (gram p.2) * onSphere S i j p *
      clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p)) (sampleLaw P κ) :=
    integrable_of_bdd (hΦm.mul hcm) (B := B * C) fun p => by
      rw [abs_mul]
      exact mul_le_mul (hΦB p) (hC _) (abs_nonneg _) (hB0 p)
  have h1 := integral_sub i1 i2
  have h2 : ∫ p, (Φ (gram p.2) * onSphere S i j p * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l)
      - Φ (gram p.2) * onSphere S i j p *
        clamp (-S) S (fun r => c₂ k l r S) (cutInner S i j p)) ∂sampleLaw P κ = 0 := by
    rw [← h0]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    ring
  rw [h2] at h1
  rw [sub_eq_zero.1 h1.symm]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  by_cases hp : Φ (gram p.2) * onSphere S i j p = 0
  · rw [hp, zero_mul, zero_mul]
  · obtain ⟨hpi, hpj⟩ := of_onSphere_ne_zero hp
    have hm : cutInner S i j p ∈ Set.Icc (-S) S := clamp_mem hSS _
    rw [clamp_of_mem _ hm, cutInner_eq hpi hpj]

/-- The mixed moments, for a function `Φ` that vanishes outside of the event. -/
theorem moment_pair' (h : IsSpinSystem P κ M c₁ c₂) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hB : ∃ B, ∀ R, |Φ R| ≤ B) {S : ℝ} (hS : S ∈ Set.Icc (0 : ℝ) 1) {i j : ℕ} (hij : i ≠ j)
    {k l : ℕ} (hkl : 1 ≤ k + l)
    (hsupp : ∀ᵐ p ∂sampleLaw P κ, Φ (gram p.2) ≠ 0 → ‖p.2 i‖ ^ 2 = S ∧ ‖p.2 j‖ ^ 2 = S) :
    ∫ p, Φ (gram p.2) * (M p.1 (p.2 i) ^ k * M p.1 (p.2 j) ^ l) ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * c₂ k l ⟪p.2 i, p.2 j⟫ S ∂sampleLaw P κ := by
  have h1 : ∀ᵐ p ∂sampleLaw P κ, Φ (gram p.2) * onSphere S i j p = Φ (gram p.2) :=
    hsupp.mono fun p hp => by
      by_cases h0 : Φ (gram p.2) = 0
      · rw [h0, zero_mul]
      · simp [onSphere, hp h0]
  refine Eq.trans (integral_congr_ae (h1.mono fun p hp => ?_))
    ((moment_pair h hΦ hB hS hij hkl).trans (integral_congr_ae (h1.mono fun p hp => ?_)))
  · simp only [hp]
  · simp only [hp]

end KacSpinGlass.Limit
