-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.ChaosCross
public import KacSpinGlass.Limit.SpinMomentsCore
public import KacSpinGlass.Limit.TypedMomentsFinite
public import KacSpinGlass.Limit.TypedMomentsLaw

/-!
# Two temperatures: groups of replicas of one type in the limit

`tmom_construction`: let `κ` be a construction of `Cons a` whose monomial is the product of the
spins of the replicas in `B`. For every `δ > 0` there is `η > 0` such that for all distinct numbers
`t i`, all signs `s i` and all bounded measurable functions `Φ ≥ 0` of both arrays that vanish
unless the overlaps of the labels `(a, t i)`, multiplied by the signs, are within `η` of the target
matrix of `κ`, `|E[Φ (∏_{i ∈ B} s i M (a, t i) - c)]| ≤ δ E[Φ]`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The monomial and the cutoff -/

section Monomial

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace E]

/-- The product of the magnetizations of the labels `(a, t i)`, `i ∈ B`, with signs `s i`. -/
noncomputable def tmomProd (β : Bool → ℝ) (z : E → Γ → ℝ) (a : Bool) {ℓ : ℕ} (B : Finset (Fin ℓ))
    (t : Fin ℓ → ℕ) (s : Fin ℓ → Bool) (p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) : ℝ :=
  ∏ i ∈ B, spin (s i) * typedMag β z p.1 p.2 (a, t i)

theorem tmom_abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

omit [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace E] in
theorem tmomProd_abs_le (β : Bool → ℝ) (z : E → Γ → ℝ) (a : Bool) {ℓ : ℕ} (B : Finset (Fin ℓ))
    (t : Fin ℓ → ℕ) (s : Fin ℓ → Bool) (p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) :
    |tmomProd β z a B t s p| ≤ 1 := by
  rw [tmomProd, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_mul, tmom_abs_spin, one_mul]
  exact tmom_abs_mag_le _ _ _ _ _

theorem tmom_measurable_prod {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (β : Bool → ℝ) (a : Bool) {ℓ : ℕ} (B : Finset (Fin ℓ)) (t : Fin ℓ → ℕ) (s : Fin ℓ → Bool) :
    Measurable (tmomProd (Ω₀ := Ω₀) β z a B t s) :=
  Finset.measurable_fun_prod _ fun _ _ => (tmom_measurable_mag hz β _).const_mul _

/-- The cutoff at the target matrix of `κ`, for the labels `(a, t i)` with signs `s i`. -/
noncomputable def tmomCut (κ : Construction) (η : ℝ) (a : Bool) (t : Fin κ.ℓ → ℕ)
    (s : Fin κ.ℓ → Bool) (R : TArr) : ℝ :=
  cutM η κ.M fun i j => spin (s i) * spin (s j) * R (a, t i) (a, t j)

theorem tmom_continuous_cut (κ : Construction) (η : ℝ) (a : Bool) (t : Fin κ.ℓ → ℕ)
    (s : Fin κ.ℓ → Bool) : Continuous (tmomCut κ η a t s) :=
  (continuous_cutM η κ.M).comp (by fun_prop)

end Monomial

/-! ## Continuous tests of finite blocks -/

section Limit

variable {β q2 : Bool → ℝ} {Cons : Bool → Set Construction} {Λ : ℕ → Type}
  [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ] {z : E → Γ → ℝ}
  {κ : Construction} {B : Finset (Fin κ.ℓ)} {η δ ε C : ℝ}

/-- The labels `(a, t i)` in the block of the numbers `< n`. -/
def tmomEmb (a : Bool) {ℓ n : ℕ} {t : Fin ℓ → ℕ} (ht : Function.Injective t) (hn : ∀ i, t i < n) :
    Fin ℓ ↪ Bool × Fin n :=
  ⟨fun i => (a, ⟨t i, hn i⟩), fun _ _ hij => ht (congrArg (fun l => (l.2 : ℕ)) hij)⟩

omit [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The inequality for the limits of the window moments. -/
theorem tmom_block_mean (h : ChaosInputs β q2 Cons J D x)
    (a : Bool) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => kacMoment (J k) (β a) (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {n : ℕ} (t' : Fin κ.ℓ ↪ Bool × Fin n) (ht' : ∀ i, (t' i).1 = a) (s : Fin κ.ℓ → Bool)
    {T₁ T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT₁ : ∀ M, T₁ M = T M * cutM η κ.M fun i j => spin (s i) * spin (s j) * M.2 (t' i) (t' j))
    (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) {I₁ I₂ : ℝ}
    (h1 : Tendsto (typedWindow β J D x n (B.map t') T₁) atTop (𝓝 I₁))
    (h2 : Tendsto (typedWindow β J D x n ∅ T₁) atTop (𝓝 I₂)) :
    ε * ((∏ i ∈ B, spin (s i)) * I₁) - (ε * κ.c + δ) * I₂ ≤ 0 := by
  have h3 := hdev.const_mul (C * (1 + |κ.c|))
  rw [mul_zero] at h3
  refine le_of_tendsto_of_tendsto (((h1.const_mul _).const_mul ε).sub
    (h2.const_mul (ε * κ.c + δ))) h3 ?_
  filter_upwards [h.site] with k hk
  rw [tmom_window_map, tmom_window_empty ⟨x k, hk⟩]
  have h4 (σ : Bool × Fin n → Λ k → Bool) :
      T₁ (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) =
        T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) *
          cutM η κ.M (signedOverlap (D k) t' s σ) := hT₁ _
  simp only [h4]
  have h5 := tmom_finite_bound (J k) (D k) κ hP (η := η) hδ hε t'.injective (b := fun l => β l.1)
    (β := β a) (fun i => congrArg β (ht' i)) s
    (T := fun σ => T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ))
    (fun _ => hT0 _) fun _ => hTC _
  exact h5

/-- The limit of the window moments of a continuous test of a finite block. -/
theorem tmom_window_tendsto (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (hlim : IsTypedLimit β J D x G Q₀ γ z) {n : ℕ} (A : Finset (Bool × Fin n))
    {T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT : Continuous T) (hTC : ∀ M, |T M| ≤ C) :
    Tendsto (typedWindow β J D x n A T) atTop
      (𝓝 (∫ p, T (tblock n (tmomArr p.2).1, tblock n (tmomArr p.2).2) *
        ∏ l ∈ A, typedMag β z p.1 p.2 (l.1, l.2) ∂tmomLaw β G Q₀ γ hz)) := by
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) =>
      ∏ l ∈ A, typedMag β z p.1 p.2 (l.1, l.2) :=
    Finset.measurable_fun_prod _ fun _ _ => tmom_measurable_mag hz β _
  have hT' : Measurable fun R : TArr × TArr => T (tblock n R.1, tblock n R.2) := by
    refine (hT.comp ?_).measurable
    unfold tblock
    fun_prop
  have hi := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz) (C := 1) tmom_measurable_arr_snd
    hm.aestronglyMeasurable (ae_of_all _ fun p => abs_prod_le_one A fun l =>
      tmom_abs_mag_le β z p.1 p.2 (l.1, l.2)) hT' fun R => hTC _
  rw [← tmom_mean_eq (hz := hz) (f := fun q v =>
    T (tblock n (tmomArr v).1, tblock n (tmomArr v).2) * ∏ l ∈ A, typedMag β z q v (l.1, l.2)) hi]
  exact hlim n A T hT

/-- The inequality in the limit for a continuous test of a finite block, as one integral. -/
theorem tmom_block_integral (h : ChaosInputs β q2 Cons J D x)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (a : Bool) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (hδ : 0 < δ) (hε : |ε| = 1)
    (hdev : Tendsto (fun k => kacMoment (J k) (β a) (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {t : Fin κ.ℓ → ℕ} (ht : Function.Injective t) (s : Fin κ.ℓ → Bool) {n : ℕ}
    (hn : ∀ i, t i < n)
    {T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT : Continuous T) (hT0 : ∀ M, 0 ≤ T M) (hTC : ∀ M, T M ≤ C) :
    ∫ p, T (tblock n (tmomArr p.2).1, tblock n (tmomArr p.2).2) *
        (tmomCut κ η a t s (tmomArr p.2).2 * (ε * (tmomProd β z a B t s p - κ.c) - δ))
        ∂tmomLaw β G Q₀ γ hz ≤ 0 := by
  let T₁ : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ :=
    fun M => T M * cutM η κ.M fun i j =>
      spin (s i) * spin (s j) * M.2 (tmomEmb a ht hn i) (tmomEmb a ht hn j)
  have hc : Continuous T₁ := hT.mul ((continuous_cutM η κ.M).comp (by fun_prop))
  have hT₁C (M : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ)) :
      |T₁ M| ≤ C :=
    (abs_of_nonneg (mul_nonneg (hT0 _) cutM_nonneg)).trans_le
      ((mul_le_of_le_one_right (hT0 _) cutM_le_one).trans (hTC _))
  let Ψ : TArr × TArr → ℝ := fun R => T₁ (tblock n R.1, tblock n R.2)
  have hΨ : Measurable Ψ := by
    refine (hc.comp ?_).measurable
    unfold tblock
    fun_prop
  have hi1 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz) tmom_measurable_arr_snd
    (tmom_measurable_prod hz β a B t s).aestronglyMeasurable
    (ae_of_all _ (tmomProd_abs_le β z a B t s)) hΨ fun R => hT₁C _
  have hi2 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz) tmom_measurable_arr_snd
    (W := fun _ => 1) (C := 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hΨ
    fun R => hT₁C _
  have key := tmom_block_mean h a hP hδ hε hdev (tmomEmb a ht hn) (fun _ => rfl) s
    (fun _ => rfl) hT0 hTC (tmom_window_tendsto hz hlim (B.map (tmomEmb a ht hn)) hc hT₁C)
    (tmom_window_tendsto hz hlim ∅ hc hT₁C)
  simp only [Finset.prod_map, Finset.prod_empty] at key
  refine le_trans (le_of_eq ?_) key
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  rw [← integral_sub ?_ (hi2.const_mul _)]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change T _ * (tmomCut κ η a t s (tmomArr p.2).2 * _) =
      ε * ((∏ i ∈ B, spin (s i)) * (T _ * tmomCut κ η a t s (tmomArr p.2).2 *
        ∏ i ∈ B, typedMag β z p.1 p.2 (a, t i))) -
        (ε * κ.c + δ) * (T _ * tmomCut κ η a t s (tmomArr p.2).2 * 1)
    rw [tmomProd, Finset.prod_mul_distrib]
    ring
  · refine (hi1.const_mul ε).congr (ae_of_all _ fun p => ?_)
    change ε * (Ψ (tmomArr p.2) * tmomProd β z a B t s p) =
      ε * ((∏ i ∈ B, spin (s i)) * (Ψ (tmomArr p.2) * ∏ i ∈ B, typedMag β z p.1 p.2 (a, t i)))
    rw [tmomProd, Finset.prod_mul_distrib]
    ring

/-! ## Measurable tests -/

/-- One construction in the limit, for tests that vanish where the cutoff vanishes. -/
theorem tmom_construction_cut (h : ChaosInputs β q2 Cons J D x)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (a : Bool) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (hδ : 0 < δ)
    (hdev : Tendsto (fun k => kacMoment (J k) (β a) (Fin κ.ℓ) (deviation (D k) κ η δ)) atTop (𝓝 0))
    {t : Fin κ.ℓ → ℕ} (ht : Function.Injective t) (s : Fin κ.ℓ → Bool)
    {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hC : ∀ R, Φ R ≤ C) (h0 : ∀ R, 0 ≤ Φ R)
    (hcut : ∀ R, Φ R ≠ 0 → 0 < tmomCut κ η a t s R.2) :
    |∫ p, Φ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c) ∂tmomLaw β G Q₀ γ hz| ≤
      δ * ∫ p, Φ (tmomArr p.2) ∂tmomLaw β G Q₀ γ hz := by
  have hm := tmom_measurable_prod (Ω₀ := Ω₀) hz β a B t s
  have hW (p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) :
      |tmomProd β z a B t s p - κ.c| ≤ 1 + |κ.c| :=
    (abs_sub _ _).trans (add_le_add (tmomProd_abs_le β z a B t s p) le_rfl)
  have hΦC (R : TArr × TArr) : |Φ R| ≤ C := (abs_of_nonneg (h0 R)).trans_le (hC R)
  have hi1 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz) tmom_measurable_arr_snd
    (hm.sub_const κ.c).aestronglyMeasurable (ae_of_all _ hW) hΦ hΦC
  have hi2 := tmom_integrable_test (P := tmomLaw β G Q₀ γ hz) tmom_measurable_arr_snd
    (W := fun _ => 1) (C := 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hΦ hΦC
  simp only [mul_one] at hi2
  have key : ∀ ε : ℝ, |ε| = 1 →
      ε * ∫ p, Φ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c) ∂tmomLaw β G Q₀ γ hz ≤
        δ * ∫ p, Φ (tmomArr p.2) ∂tmomLaw β G Q₀ γ hz := by
    intro ε hε
    have h1 := tmom_nonpos_of_cut (P := tmomLaw β G Q₀ γ hz) tmom_measurable_arr_snd
      (W := fun p => ε * (tmomProd β z a B t s p - κ.c) - δ) (C := 1 + |κ.c| + δ)
      (((hm.sub_const κ.c).const_mul ε).sub_const δ).aestronglyMeasurable
      (ae_of_all _ fun p => (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul, hε, one_mul]; exact hW p) (abs_of_pos hδ).le))
      (χ := fun R => tmomCut κ η a t s R.2)
      ((tmom_continuous_cut κ η a t s).comp continuous_snd).measurable
      (fun R => cutM_nonneg) (fun R => cutM_le_one) (N := Finset.univ.sup t + 1)
      (fun n hn T hT hT0 ⟨C', hTC⟩ => tmom_block_integral h hz hlim a hP hδ hε hdev ht s
        (fun i => (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))).trans_le hn)
        hT hT0 hTC) hΦ h0 hC hcut
    have he : ∀ p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)),
        Φ (tmomArr p.2) * (ε * (tmomProd β z a B t s p - κ.c) - δ) =
        ε * (Φ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c)) - δ * Φ (tmomArr p.2) :=
      fun p => by ring
    simp_rw [he] at h1
    rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [key (-1) (by simp)]
  · linarith [key 1 (by simp)]

/-- **One construction in the limit.** `hsame`: the two arrays agree for labels of equal types. -/
theorem tmom_construction (h : ChaosInputs β q2 Cons J D x)
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (hsame : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ a i j,
      (tmomArr p.2).2 (a, i) (a, j) = (tmomArr p.2).1 (a, i) (a, j))
    (a : Bool) (hκ : κ ∈ Cons a) (hP : ∀ e, κ.P0 e = ∏ i ∈ B, spin (e i)) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin κ.ℓ → ℕ, Function.Injective t → ∀ s : Fin κ.ℓ → Bool,
      ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ C, ∀ R, Φ R ≤ C) → (∀ R, 0 ≤ Φ R) →
        (∀ R, Φ R ≠ 0 → ∀ i j, i < j →
          |spin (s i) * spin (s j) * R.1 (a, t i) (a, t j) - κ.M i j| < η) →
        |∫ p, Φ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c) ∂tmomLaw β G Q₀ γ hz| ≤
          δ * ∫ p, Φ (tmomArr p.2) ∂tmomLaw β G Q₀ γ hz := by
  classical
  obtain ⟨η, hη, hdev⟩ := (h.inputs a).deviation κ hκ δ hδ
  refine ⟨η, hη, fun t ht s Φ hΦ ⟨C, hC⟩ h0 hcut => ?_⟩
  have hχ : MeasurableSet {R : TArr × TArr | 0 < tmomCut κ η a t s R.2} :=
    measurableSet_lt measurable_const
      ((tmom_continuous_cut κ η a t s).comp continuous_snd).measurable
  let Ψ : TArr × TArr → ℝ := fun R => if 0 < tmomCut κ η a t s R.2 then Φ R else 0
  have hΨ : Measurable Ψ := Measurable.ite hχ hΦ measurable_const
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have key := tmom_construction_cut (Φ := Ψ) (C := C) h hz hlim a hP hδ (hdev η ⟨hη, le_rfl⟩) ht s
    hΨ (fun R => by simp only [Ψ]; split_ifs; exacts [hC R, hC0])
    (fun R => by simp only [Ψ]; split_ifs; exacts [h0 R, le_rfl])
    (fun R hR => by
      by_contra hn
      exact hR (ite_eq_right hn))
  have he : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, Ψ (tmomArr p.2) = Φ (tmomArr p.2) := by
    filter_upwards [hsame] with p hp
    by_cases hR : Φ (tmomArr p.2) = 0
    · simp only [Ψ, hR, ite_self]
    · refine ite_eq_left (cutM_pos fun i j hij => ?_)
      rw [hp]
      exact hcut _ hR i j hij
  have e1 : ∫ p, Ψ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c) ∂tmomLaw β G Q₀ γ hz =
      ∫ p, Φ (tmomArr p.2) * (tmomProd β z a B t s p - κ.c) ∂tmomLaw β G Q₀ γ hz :=
    integral_congr_ae (he.mono fun p hp => by simp only [hp])
  rw [e1, integral_congr_ae he] at key
  exact key

end Limit

end KacSpinGlass.Limit
