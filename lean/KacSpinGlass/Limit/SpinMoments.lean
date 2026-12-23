-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsCover

/-!
# Conditional spin moments

For a spin system `IsSpinSystem P κ M c₁ c₂` and bounded measurable functions `Φ` of the overlap
array of the i.i.d. vectors `v i`:

* `moment_single`: `E Φ(gram v) M(v i)^k = E Φ(gram v) c₁ k ‖v i‖²` for `k ≥ 1`.
* `norm_fixed`: `c₁ 2 ‖v i‖² = ‖v i‖²` for all `i`, almost surely.

The mixed moments of two spins are in `SpinMomentsPair`.

The spins at `v i` are replaced by the spins at new vectors in a small cell around `v i`
(`core_bound`). These have nearly constant overlaps, so the bounds for groups of replicas apply.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Preparations -/

/-- The function `c`, made constant outside of `[lo, hi]`. -/
noncomputable def clamp (lo hi : ℝ) (c : ℝ → ℝ) (y : ℝ) : ℝ := c (max lo (min hi y))

lemma clamp_of_mem {lo hi : ℝ} (c : ℝ → ℝ) {y : ℝ} (hy : y ∈ Set.Icc lo hi) :
    clamp lo hi c y = c y := by rw [clamp, min_eq_right hy.2, max_eq_right hy.1]

lemma clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) : max lo (min hi y) ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma continuous_clamp {lo hi : ℝ} (h : lo ≤ hi) {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Icc lo hi)) :
    Continuous (clamp lo hi c) :=
  hc.comp_continuous (by fun_prop) (clamp_mem h)

lemma clamp_bdd {lo hi : ℝ} (h : lo ≤ hi) {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Icc lo hi)) :
    ∃ C, ∀ y, |clamp lo hi c y| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨C, fun y => hC _ (clamp_mem h y)⟩

lemma prod_ite_lt {k K : ℕ} (hk : k ≤ K) (x : ℝ) :
    ∏ m : Fin K, (if (m : ℕ) < k then x else 1) = x ^ k := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt,
    min_eq_right hk]

lemma measurableSet_near (i j : ℕ) (S η : ℝ) : MeasurableSet {R : Arr | |R i j - S| < η} := by
  have h : Measurable fun R : Arr => R i j - S := by fun_prop
  exact measurableSet_lt h.norm measurable_const

section Prep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma abs_inner_sub_inner_lt {x y z w : E} {e : ℝ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hx : ‖x - z‖ < e) (hw : ‖y - w‖ < e) : |⟪x, y⟫ - ⟪z, w⟫| < 2 * e := by
  have h : ⟪x, y⟫ - ⟪z, w⟫ = ⟪x - z, y⟫ + ⟪z, y - w⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have h1 : |⟪x - z, y⟫| ≤ ‖x - z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have h2 : |⟪z, y - w⟫| ≤ ‖y - w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hz)
  rw [h]
  linarith [abs_add_le ⟪x - z, y⟫ ⟪z, y - w⟫]

lemma gram_of_ne (v : ℕ → E) {i j : ℕ} (hij : i ≠ j) : gram v i j = ⟪v i, v j⟫ := by
  simp [gram, hij]

end Prep

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
variable {P : Measure α} {κ : Kernel α E} [IsMarkovKernel κ]

/-- A nonnegative bounded weight that is a function of the array comes from a function `Φ` of the
array with the same properties, and `Φ` obeys everywhere what the weight obeys almost surely. -/
lemma exists_array_fun {Z : α × (ℕ → E) → ℝ} (hZ : ∀ p, 0 ≤ Z p) (hZB : ∃ B, ∀ p, Z p ≤ B)
    (hZarr : IsArr P κ Z) {A : Set Arr} (hA : MeasurableSet A)
    (h : ∀ᵐ p ∂sampleLaw P κ, Z p ≠ 0 → gram p.2 ∈ A) :
    ∃ Φ : Arr → ℝ, Measurable Φ ∧ (∃ B, ∀ R, Φ R ≤ B) ∧ (∀ R, 0 ≤ Φ R) ∧
      (∀ R, Φ R ≠ 0 → R ∈ A) ∧ ∀ᵐ p ∂sampleLaw P κ, Z p = Φ (gram p.2) := by
  classical
  obtain ⟨g, hg, hgZ⟩ := hZarr
  obtain ⟨B, hB⟩ := hZB
  refine ⟨A.indicator fun R => max 0 (min |B| (g R)), (by fun_prop : Measurable
    fun R => max 0 (min |B| (g R))).indicator hA,
    ⟨|B|, fun R => ?_⟩, fun R => ?_, fun R hR => ?_, ?_⟩
  · exact Set.indicator_apply_le' (fun _ => max_le (abs_nonneg _) (min_le_left _ _))
      fun _ => abs_nonneg _
  · exact Set.indicator_nonneg (fun _ _ => le_max_left _ _) R
  · by_contra hRA
    exact hR (Set.indicator_of_notMem hRA _)
  · filter_upwards [h, hgZ] with p h1 h2
    by_cases hp : gram p.2 ∈ A
    · rw [Set.indicator_of_mem hp, ← h2, min_eq_right ((hB p).trans (le_abs_self B)),
        max_eq_right (hZ p)]
    · rw [Set.indicator_of_notMem hp]
      by_contra hne
      exact hp (h1 hne)

variable [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P]
variable {M : α → E → ℝ} {c₁ : ℕ → ℝ → ℝ} {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {n : ℕ}

/-- The squared norm with label `i`, cut at `1`. -/
noncomputable def cutNorm (i : ℕ) (p : α × (ℕ → E)) : ℝ := min (‖p.2 i‖ ^ 2) 1

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
lemma measurable_cutNorm (i : ℕ) : Measurable (cutNorm (α := α) (E := E) i) := by
  unfold cutNorm; fun_prop

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma cutNorm_mem (i : ℕ) (p : α × (ℕ → E)) : cutNorm i p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma abs_cutNorm_le (i : ℕ) (p : α × (ℕ → E)) : |cutNorm i p| ≤ 1 := by
  rw [abs_of_nonneg (cutNorm_mem i p).1]; exact (cutNorm_mem i p).2

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma cutNorm_eq {i : ℕ} {p : α × (ℕ → E)} (h : ‖p.2 i‖ ≤ 1) : cutNorm i p = ‖p.2 i‖ ^ 2 :=
  min_eq_left (pow_le_one₀ (norm_nonneg _) h)

lemma isArr_cutNorm (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (i : ℕ) :
    IsArr P κ (cutNorm (α := α) (E := E) i) :=
  (isArr_normSq hball i).comp (u := fun x : ℝ => min x 1) (by fun_prop)

omit [MeasurableSpace α] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E] in
lemma cutNorm_dep {i : ℕ} (hi : i < n) (a : α) (v w : ℕ → E) (h : ∀ m < n, v m = w m) :
    cutNorm i (a, v) = cutNorm i (a, w) := by simp only [cutNorm, h i hi]

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsProbabilityMeasure P]
  [IsMarkovKernel κ] in
lemma IsSpinLike.abs_pow_le {f : α → E → ℝ} (hf : IsSpinLike P κ f) (k : ℕ) (a : α) (x : E) :
    |f a x ^ k| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf.bound a x)

/-! ## One vector -/

/-- One vector, near a fixed level `S`. -/
lemma single_level (h : IsSpinSystem P κ M c₁ c₂) {k : ℕ} (hk : 1 ≤ k) {S : ℝ}
    (hS : S ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) {i : ℕ} (hi : i < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ F, IsTest P κ n F → (∀ p, F p ≠ 0 → |cutNorm i p - S| < ρ) →
      |∫ p, F p * (M p.1 (p.2 i) ^ k - c₁ k S) ∂sampleLaw P κ| ≤ δ * ∫ p, F p ∂sampleLaw P κ := by
  obtain ⟨η, hη, H⟩ := h.one k k hk le_rfl S hS δ hδ
  refine ⟨η / 2, half_pos hη, fun F hF hFS => ?_⟩
  have key := core_bound (J := Fin k) h.ball (base := fun _ => i) (fun _ => hi) hF
    (X := fun _ => c₁ k S) measurable_const (C := |c₁ k S|) (fun _ => le_rfl)
    (fun _ _ _ _ => rfl) (f := fun _ => M) (fun _ => h.isSpinLike) (δ := δ) (ε₀ := η / 4)
    (by positivity) ?_
  · simpa using key
  intro Z _ hZ0 hZB hZarr hZs
  have hA : MeasurableSet {R : Arr | ∀ a b : Fin k, a ≠ b → |R (repl n a) (repl n b) - S| < η} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_near _ _ _ _
  obtain ⟨Φ, hΦ, hΦB, hΦ0, hΦA, hZΦ⟩ := exists_array_fun hZ0 hZB hZarr hA (by
    filter_upwards [hZs, ae_norm_le h.ball] with p hp hball hZp a b hab
    obtain ⟨hF0, hnear⟩ := hp hZp
    rw [gram_of_ne _ ((repl_injective n).ne hab)]
    have h1 := abs_inner_sub_inner_lt (hball _) (hball i) (hnear a) (hnear b)
    have h2 := hFS p hF0
    rw [cutNorm_eq (hball i), ← real_inner_self_eq_norm_sq] at h2
    have h3 := abs_sub_le ⟪p.2 (repl n a), p.2 (repl n b)⟫ ⟪p.2 i, p.2 i⟫ S
    linarith)
  have := H (repl n) (repl_injective n) Φ hΦ hΦB hΦ0 hΦA
  have e1 : ∫ p, Z p * (∏ a : Fin k, M p.1 (p.2 (repl n a)) - c₁ k S) ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * ((∏ a : Fin k, if (a : ℕ) < k then M p.1 (p.2 (repl n a)) else 1)
          - c₁ k S) ∂sampleLaw P κ :=
    integral_congr_ae (hZΦ.mono fun p hp => by simp [hp])
  rw [e1, integral_congr_ae hZΦ]
  exact this

/-- One vector, tested with functions of finitely many vectors. -/
lemma single_test (h : IsSpinSystem P κ M c₁ c₂) {k : ℕ} (hk : 1 ≤ k) {i : ℕ} (hi : i < n)
    {F : α × (ℕ → E) → ℝ} (hF : IsTest P κ n F) :
    ∫ p, F p * (M p.1 (p.2 i) ^ k - clamp 0 1 (c₁ k) (cutNorm i p)) ∂sampleLaw P κ = 0 := by
  obtain ⟨C, hC⟩ := clamp_bdd zero_le_one (h.cont_one k hk)
  refine integral_eq_zero_of_levels (C := max 1 C) (K := Set.Icc 0 1)
    ((h.isSpinLike.measurable_label i).pow_const k) (measurable_cutNorm i)
    (isArr_cutNorm h.ball i) (cutNorm_dep hi) (continuous_clamp zero_le_one (h.cont_one k hk))
    (fun p => (h.isSpinLike.abs_pow_le k _ _).trans (le_max_left _ _))
    (fun y => (hC y).trans (le_max_right _ _)) isCompact_Icc hF (fun p _ => cutNorm_mem i p) ?_
  intro r hr δ hδ
  obtain ⟨ρ, hρ, H⟩ := single_level (n := n) h hk hr hδ hi
  exact ⟨ρ, hρ, fun G hG _ hGr => by rw [clamp_of_mem _ hr]; exact H G hG hGr⟩

/-- **Moments of one spin.** -/
theorem moment_single (h : IsSpinSystem P κ M c₁ c₂) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hB : ∃ B, ∀ R, |Φ R| ≤ B) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ p, Φ (gram p.2) * M p.1 (p.2 i) ^ k ∂sampleLaw P κ
      = ∫ p, Φ (gram p.2) * c₁ k (‖p.2 i‖ ^ 2) ∂sampleLaw P κ := by
  obtain ⟨C, hC⟩ := clamp_bdd zero_le_one (h.cont_one k hk)
  have hc := continuous_clamp zero_le_one (h.cont_one k hk)
  have hMm : Measurable fun p : α × (ℕ → E) => M p.1 (p.2 i) ^ k :=
    (h.isSpinLike.measurable_label i).pow_const k
  have hcm : Measurable fun p : α × (ℕ → E) => clamp 0 1 (c₁ k) (cutNorm i p) :=
    hc.measurable.comp (measurable_cutNorm i)
  have h0 := integral_gram_mul_eq_zero (P := P) (κ := κ) (hMm.sub hcm) (C := 1 + C)
    (fun p => (abs_sub _ _).trans (add_le_add (h.isSpinLike.abs_pow_le k _ _) (hC _))) (i + 1)
    (fun n hn F hF => single_test h hk (by omega) hF) hΦ hB
  obtain ⟨B, hB⟩ := hB
  have hΦm : Measurable fun p : α × (ℕ → E) => Φ (gram p.2) := hΦ.comp measurable_gram_snd
  have hB0 := fun p : α × (ℕ → E) => (abs_nonneg _).trans (hB (gram p.2))
  have i1 : Integrable (fun p : α × (ℕ → E) => Φ (gram p.2) * M p.1 (p.2 i) ^ k)
      (sampleLaw P κ) := integrable_of_bdd (hΦm.mul hMm) (B := B * 1) fun p => by
    rw [abs_mul]
    exact mul_le_mul (hB _) (h.isSpinLike.abs_pow_le k _ _) (abs_nonneg _) (hB0 p)
  have i2 : Integrable (fun p : α × (ℕ → E) => Φ (gram p.2) * clamp 0 1 (c₁ k) (cutNorm i p))
      (sampleLaw P κ) := integrable_of_bdd (hΦm.mul hcm) (B := B * C) fun p => by
    rw [abs_mul]
    exact mul_le_mul (hB _) (hC _) (abs_nonneg _) (hB0 p)
  simp only [Pi.sub_apply, mul_sub] at h0
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  rw [h0]
  refine integral_congr_ae ((ae_norm_le h.ball).mono fun p hp => ?_)
  simp only
  rw [clamp_of_mem _ (cutNorm_mem i p), cutNorm_eq (hp i)]

/-! ## The site identity -/

/-- The site identity for a group of two near replicas. -/
lemma site_group (h : IsSpinSystem P κ M c₁ c₂) {δ : ℝ} {i : ℕ}
    {F : α × (ℕ → E) → ℝ} :
    GroupBound P κ n (fun _ : Fin 2 => i) (fun _ => M) (cutNorm i) F δ (δ / 2) := by
  intro Z hZm hZ0 hZB hZarr hZs
  obtain ⟨Φ, hΦ, ⟨B, hB⟩, hΦ0, -, hZΦ⟩ := exists_array_fun hZ0 hZB hZarr MeasurableSet.univ
    (ae_of_all _ fun _ _ => Set.mem_univ _)
  have hne : repl n (0 : Fin 2) ≠ repl n (1 : Fin 2) := (repl_injective n).ne (by decide)
  have hs := h.site Φ hΦ ⟨B, fun R => by rw [abs_of_nonneg (hΦ0 R)]; exact hB R⟩ _ _ hne
  obtain ⟨B', hB'⟩ := hZB
  have hB'' : ∀ p, |Z p| ≤ B' := fun p => by rw [abs_of_nonneg (hZ0 p)]; exact hB' p
  have hZi : Integrable Z (sampleLaw P κ) := integrable_of_bdd hZm hB''
  have hM2 : Measurable fun p : α × (ℕ → E) =>
      M p.1 (p.2 (repl n (0 : Fin 2))) * M p.1 (p.2 (repl n (1 : Fin 2))) :=
    (h.isSpinLike.measurable_label _).mul (h.isSpinLike.measurable_label _)
  have i1 : Integrable (fun p : α × (ℕ → E) => Z p *
      (M p.1 (p.2 (repl n (0 : Fin 2))) * M p.1 (p.2 (repl n (1 : Fin 2))))) (sampleLaw P κ) :=
    hZi.mul_bdd (c := 1) hM2.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound _ _)).trans (h.bound _ _))
  have i2 : Integrable (fun p : α × (ℕ → E) => Z p *
      (⟪p.2 (repl n (0 : Fin 2)), p.2 (repl n (1 : Fin 2))⟫ : ℝ)) (sampleLaw P κ) :=
    hZi.mul_bdd (c := 1) (by fun_prop : Measurable fun p : α × (ℕ → E) =>
      (⟪p.2 (repl n (0 : Fin 2)), p.2 (repl n (1 : Fin 2))⟫ : ℝ)).aestronglyMeasurable
      ((ae_norm_le h.ball).mono fun p hp => (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hp _)).trans (hp _)))
  have i3 : Integrable (fun p : α × (ℕ → E) => Z p * cutNorm i p) (sampleLaw P κ) :=
    hZi.mul_bdd (c := 1) (measurable_cutNorm i).aestronglyMeasurable
      (ae_of_all _ fun p => abs_cutNorm_le i p)
  have e : ∫ p, Z p * (∏ j : Fin 2, M p.1 (p.2 (repl n j)) - cutNorm i p) ∂sampleLaw P κ
      = ∫ p, Z p * (⟪p.2 (repl n (0 : Fin 2)), p.2 (repl n (1 : Fin 2))⟫ - cutNorm i p)
        ∂sampleLaw P κ := by
    simp only [Fin.prod_univ_two, mul_sub]
    rw [integral_sub i1 i3, integral_sub i2 i3]
    congr 1
    refine (integral_congr_ae (hZΦ.mono fun p hp => ?_)).trans
      (hs.trans (integral_congr_ae (hZΦ.mono fun p hp => ?_)))
    · simp only [hp]
    · simp only [hp]
  rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hZi.const_mul δ) ?_
  filter_upwards [hZs, ae_norm_le h.ball] with p hp hball
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ0 p), mul_comm δ]
  by_cases hZp : Z p = 0
  · simp [hZp]
  refine mul_le_mul_of_nonneg_left ?_ (hZ0 p)
  have hnear := (hp hZp).2
  have h1 := abs_inner_sub_inner_lt (hball _) (hball i) (hnear 0) (hnear 1)
  rw [cutNorm_eq (hball i), ← real_inner_self_eq_norm_sq]
  linarith

/-- The site identity in the limit of near replicas. -/
lemma site_test (h : IsSpinSystem P κ M c₁ c₂) {i : ℕ} (hi : i < n) {F : α × (ℕ → E) → ℝ}
    (hF : IsTest P κ n F) :
    ∫ p, F p * (M p.1 (p.2 i) ^ 2 - cutNorm i p) ∂sampleLaw P κ = 0 := by
  have key : ∀ δ : ℝ, 0 < δ → |∫ p, F p * (M p.1 (p.2 i) ^ 2 - cutNorm i p) ∂sampleLaw P κ|
      ≤ δ * ∫ p, F p ∂sampleLaw P κ := fun δ hδ => by
    simpa using core_bound (J := Fin 2) h.ball (base := fun _ => i) (fun _ => hi) hF
      (measurable_cutNorm i) (C := 1) (abs_cutNorm_le i) (cutNorm_dep hi) (f := fun _ => M)
      (fun _ => h.isSpinLike) (half_pos hδ) (site_group h)
  have hlim : Tendsto (fun δ : ℝ => δ * ∫ p, F p ∂sampleLaw P κ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ * ∫ p, F p ∂sampleLaw P κ) (𝓝 0)
        (𝓝 (0 * ∫ p, F p ∂sampleLaw P κ)) := (by fun_prop : Continuous _).tendsto _
    simpa using this.mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ))

/-- **The squared norms are fixed points of the second moment.** -/
theorem norm_fixed (h : IsSpinSystem P κ M c₁ c₂) :
    ∀ᵐ p ∂sampleLaw P κ, ∀ i, c₁ 2 (‖p.2 i‖ ^ 2) = ‖p.2 i‖ ^ 2 := by
  refine ae_all_iff.2 fun i => ?_
  have hc := continuous_clamp zero_le_one (h.cont_one 2 one_le_two)
  obtain ⟨C, hC⟩ := clamp_bdd zero_le_one (h.cont_one 2 one_le_two)
  set W : α × (ℕ → E) → ℝ := fun p => clamp 0 1 (c₁ 2) (cutNorm i p) - cutNorm i p with hWdef
  have hWm : Measurable W := (hc.measurable.comp (measurable_cutNorm i)).sub (measurable_cutNorm i)
  have hWC : ∀ p, |W p| ≤ C + 1 := fun p =>
    (abs_sub _ _).trans (add_le_add (hC _) (abs_cutNorm_le i p))
  have hWarr : IsArr P κ W := (isArr_cutNorm h.ball i).comp
    (u := fun y => clamp 0 1 (c₁ 2) y - y) (hc.measurable.sub measurable_id)
  have hM2 : Measurable fun p : α × (ℕ → E) => M p.1 (p.2 i) ^ 2 :=
    (h.isSpinLike.measurable_label i).pow_const 2
  have hW0 : ∀ F, IsTest P κ (i + 1) F → ∫ p, F p * W p ∂sampleLaw P κ = 0 := fun F hF => by
    have h1 := single_test h one_le_two (Nat.lt_succ_self i) hF
    have h2 := site_test h (Nat.lt_succ_self i) hF
    have i1 := hF.integrable_mul (hM2.sub (hc.measurable.comp (measurable_cutNorm i)))
      (C := 1 + C) fun p => (abs_sub _ _).trans
        (add_le_add (h.isSpinLike.abs_pow_le 2 _ _) (hC _))
    have i2 := hF.integrable_mul (hM2.sub (measurable_cutNorm i)) (C := 1 + 1)
      fun p => (abs_sub _ _).trans (add_le_add (h.isSpinLike.abs_pow_le 2 _ _) (abs_cutNorm_le i p))
    have h3 := integral_sub i2 i1
    simp only [Pi.sub_apply, Function.comp_apply] at h3
    rw [h1, h2, sub_zero] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hWdef]
    ring
  have hC0 : 0 ≤ C + 1 := (abs_nonneg _).trans (hWC (Classical.choice
    (nonempty_of_isProbabilityMeasure (sampleLaw P κ))))
  have t1 : IsTest P κ (i + 1) fun p => W p + (C + 1) :=
    ⟨hWm.add_const _, fun p => by linarith [neg_le_of_abs_le (hWC p)],
      ⟨(C + 1) + (C + 1), fun p => by linarith [le_of_abs_le (hWC p)]⟩,
      hWarr.comp (u := fun y => y + (C + 1)) (by fun_prop), fun a v w hvw => by
        simp only [hWdef, cutNorm_dep (Nat.lt_succ_self i) a v w hvw]⟩
  have t2 : IsTest P κ (i + 1) fun _ => C + 1 :=
    ⟨measurable_const, fun _ => hC0, ⟨C + 1, fun _ => le_rfl⟩, isArr_const _, fun _ _ _ _ => rfl⟩
  have i1 := t1.integrable_mul hWm hWC
  have i2 := t2.integrable_mul hWm hWC
  have hsq : ∫ p, W p * W p ∂sampleLaw P κ = 0 := by
    have h3 := integral_sub i1 i2
    rw [hW0 _ t1, hW0 _ t2, sub_zero] at h3
    rw [← h3]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  have hi : Integrable (fun p => W p * W p) (sampleLaw P κ) :=
    integrable_of_bdd (hWm.mul hWm) (B := (C + 1) * (C + 1)) fun p => by
      rw [abs_mul]; exact mul_le_mul (hWC p) (hWC p) (abs_nonneg _) hC0
  have h0 := (integral_eq_zero_iff_of_nonneg (fun p => mul_self_nonneg (W p)) hi).1 hsq
  filter_upwards [h0, ae_norm_le h.ball] with p hp hball
  have hp' : clamp 0 1 (c₁ 2) (cutNorm i p) - cutNorm i p = 0 := mul_self_eq_zero.1 hp
  rw [clamp_of_mem _ (cutNorm_mem i p), cutNorm_eq (hball i)] at hp'
  linarith

end KacSpinGlass.Limit
