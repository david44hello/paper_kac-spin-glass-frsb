-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ChaosCross
public import KacSpinGlass.Limit.TypedBasicFinite
public import KacSpinGlass.Limit.TypedBasicTilt

/-!
# The labels of one type form a one-temperature cavity limit

* `isCavityLimit_type`: if the systems converge to the typed limit system of `(G, z)`, then at the
  inverse temperature `β a` they converge, in the sense of `IsCavityLimit`, to the cavity system of
  the first coordinate of `G a` with the field `β a z`.
* `typedMean_gap`: within one type the two overlap arrays agree in the limit.
-/

@[expose] public section

namespace KacSpinGlass.Limit.TypedBasic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The finite systems -/

section Finite

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β : Bool → ℝ}

theorem abs_prod_spin_le {ι : Type} (A : Finset ι) (e : ι → Bool) : |∏ i ∈ A, spin (e i)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  cases e i <;> simp [spin]

/-- The finite-volume moment of an observable of the labels of type `a`. -/
theorem typedWindow_type (a : Bool) {n : ℕ} (A : Finset (Fin n))
    (T : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    typedWindow β J D x n (A.map ⟨typeLabel a, typeLabel_injective a⟩)
        (fun R => T (fun i j => R.1 (a, i) (a, j), fun i j => R.2 (a, i) (a, j))) k =
      ((D k).card : ℝ)⁻¹ * ∑ w ∈ D k, kacMoment (J k) (β a) (Fin n) fun σ =>
        (∏ i ∈ A, spin (σ i w)) * T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) := by
  unfold typedWindow
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← typedMoment_type]
  congr 1
  funext σ
  rw [Finset.prod_map, mul_comm]
  rfl

/-- Both arrays can be exchanged in the finite-volume moment. -/
theorem typedWindow_close {q2 : Bool → ℝ} {Cons : Bool → Set Construction}
    (h : ChaosInputs β q2 Cons J D x) (a : Bool) {n : ℕ} (A : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, |windowMoment J D (β a) n A T k -
      typedWindow β J D x n (A.map ⟨typeLabel a, typeLabel_injective a⟩)
        (fun R => T fun i j => R.1 (a, i) (a, j)) k| ≤ ε := by
  filter_upwards [moment_field_close (h.inputs a) h.site hT hε] with k hk
  rw [typedWindow_type a A (fun R => T R.1) k, abs_sub_comm]
  unfold windowMoment
  refine window_avg_le (D k) hε.le fun w _ => ?_
  have h1 := hk (fun σ => ∏ i ∈ A, spin (σ i w)) fun σ => abs_prod_spin_le A fun i => σ i w
  simp_rw [mul_comm (T (overlapMatrix _ _))]
  exact h1

/-- An entry of the difference of both arrays is bounded by the sum of all squares. -/
theorem abs_gap_le {S : Type} [AddCommGroup S] [Fintype S] (j : S → ℝ) (d : Finset S) (y : S)
    {n : ℕ} (σ : Fin n → S → Bool) (i i' : Fin n) {ε : ℝ} (hε : 0 < ε) :
    |fieldMatrix j y σ i i' - overlapMatrix d σ i i'| ≤
      ε / 2 + 1 / (2 * ε) * overlapGap j d y σ := by
  set t := fieldMatrix j y σ i i' - overlapMatrix d σ i i' with ht
  have h1 : t ^ 2 ≤ overlapGap j d y σ :=
    (Finset.single_le_sum (f := fun l => (fieldMatrix j y σ i l - overlapMatrix d σ i l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun m => ∑ l, (fieldMatrix j y σ m l - overlapMatrix d σ m l) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h2 : 1 / (2 * ε) * t ^ 2 ≤ 1 / (2 * ε) * overlapGap j d y σ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : |t| ≤ ε / 2 + 1 / (2 * ε) * t ^ 2 := by
    have h4 : ε / 2 + 1 / (2 * ε) * t ^ 2 - |t| = 1 / (2 * ε) * (|t| - ε) ^ 2 := by
      rw [← sq_abs t]
      generalize |t| = s
      field_simp
      ring
    have h5 : 0 ≤ 1 / (2 * ε) * (|t| - ε) ^ 2 := by positivity
    linarith
  linarith

/-- Within one type the difference of both arrays tends to zero in mean. -/
theorem typedWindow_gap {q2 : Bool → ℝ} {Cons : Bool → Set Construction}
    (h : ChaosInputs β q2 Cons J D x) (a : Bool) {n : ℕ} (i i' : Fin n) :
    Tendsto (typedWindow β J D x n ∅ fun R => |R.1 (a, i) (a, i') - R.2 (a, i) (a, i')|) atTop
      (𝓝 0) := by
  refine ident_tendsto_of_close (tendsto_const_nhds (x := (0 : ℝ))) fun ε hε => ?_
  filter_upwards [overlapGap_small (h.inputs a) h.site n (sq_pos_of_pos hε)] with k hk
  have e := typedWindow_type (β := β) (J := J) (D := D) (x := x) a ∅
    (fun R => |R.1 i i' - R.2 i i'|) k
  rw [Finset.map_empty] at e
  rw [e]
  have h1 := window_avg_le (D k) (g := fun _ => 0) (f := fun w => kacMoment (J k) (β a) (Fin n)
    fun σ => (∏ i ∈ (∅ : Finset (Fin n)), spin (σ i w)) *
      |fieldMatrix (J k) (x k) σ i i' - overlapMatrix (D k) σ i i'|) hε.le fun w _ => ?_
  · simpa using h1
  simp only [Finset.prod_empty, one_mul, sub_zero]
  refine (ident_abs_kacMoment_le _ _ _ _).trans ?_
  simp only [abs_abs]
  refine (ident_kacMoment_mono _ _ _ fun σ =>
    abs_gap_le (J k) (D k) (x k) σ i i' hε).trans ?_
  rw [ident_kacMoment_add, ident_kacMoment_const, ident_kacMoment_const_mul]
  have h2 := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 1 / (2 * ε))
  have h3 : 1 / (2 * ε) * ε ^ 2 = ε / 2 := by
    field_simp
  linarith

end Finite

/-! ## The limit -/

section Limit

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {β q2 : Bool → ℝ}
  {Cons : Bool → Set Construction}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} {z : E → Γ → ℝ}

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [∀ a, IsMarkovKernel (G a)]
  [IsProbabilityMeasure Q₀] in
/-- The first coordinate lies in the unit ball. -/
theorem fstKernel_ball (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) (a : Bool) :
    ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂fstKernel (G a) ω, ‖v‖ ≤ 1 := by
  refine ae_of_all _ fun ω => ?_
  rw [fstKernel_apply, ae_map_iff measurable_fst.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  exact (hG a ω).mono fun w hw => hw.1

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The first array of the labels of type `a` is the Gram array of their first coordinates. -/
theorem tgram_fst_type (a : Bool) (v : ℕ → (E × E) × (E × E)) (i j : ℕ) :
    tgram Prod.fst v (a, i) (a, j) = gram (typeVec a v) i j := by
  unfold tgram gram typeVec
  simp only [Prod.mk.injEq, true_and]

theorem measurable_typeTest {n : ℕ} (A : Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ}
    (hT : Continuous T) (b : ℝ) (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → E) =>
      T (block n (gram p.2)) * ∏ i ∈ A, Real.tanh (b * z (p.2 i) p.1.2) :=
  ((hT.comp (continuous_block n)).measurable.comp
    (climit_measurable_gram.comp measurable_snd)).mul
    (Finset.measurable_fun_prod _ fun i _ =>
      measurable_tanh_env (Y := fun v g => b * z v g) (measurable_const_field b hz) (i : ℕ))

theorem abs_prod_tanh_le {ι : Type*} (A : Finset ι) (y : ι → ℝ) :
    |∏ i ∈ A, Real.tanh (y i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (Real.abs_tanh_lt_one _).le

theorem integrable_typeTest [IsProbabilityMeasure γ]
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) (a : Bool) {n : ℕ} (A : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) :
    Integrable (fun p : (Ω₀ × Γ) × (ℕ → E) =>
      T (block n (gram p.2)) * ∏ i ∈ A, Real.tanh (β a * z (p.2 i) p.1.2))
      (typeLaw β G Q₀ γ hz a) := by
  obtain ⟨B, hB0, hB⟩ := exists_clamp_bound hT
  refine Integrable.of_bound (measurable_typeTest A hT (β a) hz).aestronglyMeasurable B ?_
  filter_upwards [cavityLaw_ball (isTiltWeight_radial (β a)) (Y := fun v g => β a * z v g)
    (measurable_const_field (β a) hz) (fstKernel_ball hG a)] with p hp
  have h3 : clampM (block n (gram p.2)) = block n (gram p.2) :=
    clampM_eq fun i j => gram_abs_le hp i j
  rw [Real.norm_eq_abs, abs_mul, ← h3]
  exact (mul_le_mul (hB _) (abs_prod_tanh_le _ _) (abs_nonneg _) hB0).trans_eq (mul_one B)

/-- **The labels of type `a` form a cavity limit** at the inverse temperature `β a`. -/
theorem isCavityLimit_type (h : ChaosInputs β q2 Cons J D x)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) (hz : IsGaussField 1 γ z)
    (hlim : IsTypedLimit β J D x G Q₀ γ z) (a : Bool) :
    IsCavityLimit J D (β a) id (fstKernel (G a)) Q₀ γ (Y := fun v g => β a * z v g)
      (hz.const_mul (β a)).meas := by
  have hγ := hz.prob
  intro n A T hT
  have h1 := hlim n (A.map ⟨typeLabel a, typeLabel_injective a⟩)
    (fun R => T fun i j => R.1 (a, i) (a, j)) (hT.comp (by fun_prop))
  have h2 := typedMean_type (G := G) (β := β) (Q₀ := Q₀) (γ := γ) a hz.meas
    (measurable_typeTest A hT (β a) hz.meas) (integrable_typeTest hG a A hT hz.meas)
  have h3 : (fun (q : Ω₀ × Γ) (v : ℕ → (E × E) × (E × E)) =>
      T (fun i j => tblock n (tgram Prod.fst v) (a, i) (a, j)) *
        ∏ l ∈ A.map ⟨typeLabel a, typeLabel_injective a⟩, typedMag β z q v (l.1, l.2)) =
      fun q v => T (block n (gram (typeVec a v))) *
        ∏ i ∈ A, Real.tanh (β a * z (typeVec a v i) q.2) := by
    funext q v
    rw [Finset.prod_map]
    congr 2
    funext i j
    exact tgram_fst_type a v i j
  rw [h3, h2] at h1
  exact ident_tendsto_of_close h1 fun ε hε => typedWindow_close h a A hT hε

omit [SecondCountableTopology E] [BorelSpace E] [∀ a, IsMarkovKernel (G a)]
  [IsProbabilityMeasure Q₀] in
/-- **Within one type both arrays agree.** -/
theorem typedMean_gap (h : ChaosInputs β q2 Cons J D x) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (a : Bool) (i j : ℕ) :
    typedMean β G Q₀ γ z (fun _ v =>
      |tgram Prod.fst v (a, i) (a, j) - tgram Prod.snd v (a, i) (a, j)|) = 0 := by
  have hi : i < max i j + 1 := (le_max_left i j).trans_lt (Nat.lt_succ_self _)
  have hj : j < max i j + 1 := (le_max_right i j).trans_lt (Nat.lt_succ_self _)
  have h1 := hlim (max i j + 1) ∅
    (fun R => |R.1 (a, ⟨i, hi⟩) (a, ⟨j, hj⟩) - R.2 (a, ⟨i, hi⟩) (a, ⟨j, hj⟩)|) (by fun_prop)
  simp only [Finset.prod_empty, mul_one] at h1
  exact tendsto_nhds_unique h1 (typedWindow_gap h a _ _)

end Limit

end KacSpinGlass.Limit.TypedBasic
