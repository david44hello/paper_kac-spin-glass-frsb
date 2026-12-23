-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedLimitCompact
public import KacSpinGlass.Limit.TypedLimitSample

/-!
# The two arrays of the reduced finite systems at two temperatures

Given the disorder and the removed site `w` of the window, infinitely many replicas of the two types
are independent draws from the two Gibbs measures of the system without the bonds at `w`. The array
of their interaction-weighted overlaps at a site `x` and the array of their overlaps in the window
have a law with the properties `IsTypedGramLaw` (`tlim_exists_reducedLaw`), and along a subsequence
these laws converge (`tlim_exists_limitArray`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-! ## The arrays of configurations -/

section Arrays

/-- An array of weighted overlaps is positive semidefinite. -/
theorem tlim_ker_of_sum {S : Type} (D : Finset S) {q : S → ℝ} (hq : ∀ y ∈ D, 0 ≤ q y)
    (s : TLabel → S → ℝ) : IsTKer fun l l' => ∑ y ∈ D, q y * (s l y * s l' y) := by
  intro I c
  have h : ∑ l ∈ I, ∑ l' ∈ I, c l * c l' * ∑ y ∈ D, q y * (s l y * s l' y) =
      ∑ y ∈ D, q y * (∑ l ∈ I, c l * s l y) ^ 2 := by
    have h1 (l : TLabel) : ∑ l' ∈ I, c l * c l' * ∑ y ∈ D, q y * (s l y * s l' y) =
        ∑ y ∈ D, ∑ l' ∈ I, c l * c l' * (q y * (s l y * s l' y)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ => by ring
  rw [h]
  exact Finset.sum_nonneg fun y hy => mul_nonneg (hq y hy) (sq_nonneg _)

variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ]

/-- The two arrays of a sequence of pairs of configurations. -/
noncomputable def tlimArr (J : Λ → ℝ) (D : Finset Λ) (x : Λ)
    (v : ℕ → (Λ → Bool) × (Λ → Bool)) : TArr × TArr :=
  (fun l l' => jOverlap J (tsample v l) (tsample v l') x,
    fun l l' => overlap D (tsample v l) (tsample v l'))

theorem tlim_measurable_arr (J : Λ → ℝ) (D : Finset Λ) (x : Λ) : Measurable (tlimArr J D x) := by
  have h (f : (Λ → Bool) × (Λ → Bool) → ℝ) (l l' : TLabel) :
      Measurable fun v : ℕ → (Λ → Bool) × (Λ → Bool) => f (tsample v l, tsample v l') :=
    (Measurable.of_discrete (f := f)).comp
      ((tlim_measurable_tsample l).prodMk (tlim_measurable_tsample l'))
  exact (Measurable.of_eval fun l => Measurable.of_eval fun l' =>
    h (fun p => jOverlap J p.1 p.2 x) l l').prodMk
      (Measurable.of_eval fun l => Measurable.of_eval fun l' => h (fun p => overlap D p.1 p.2) l l')

theorem tlim_jOverlap_self {J : Λ → ℝ} (hJ : IsCouplingProfile J) (σ : Λ → Bool) (x : Λ) :
    jOverlap J σ σ x = 1 := by
  simp only [jOverlap, spin_mul_self, mul_one]
  rw [← hJ.2.2]
  exact Equiv.sum_comp (Equiv.subLeft x) J

theorem tlim_arr_mem {J : Λ → ℝ} (hJ : IsCouplingProfile J) {D : Finset Λ} (hD : D.Nonempty)
    (x : Λ) (v : ℕ → (Λ → Bool) × (Λ → Bool)) : tlimArr J D x v ∈ tlimSet := by
  obtain ⟨y, hy⟩ := hD
  refine ⟨fun l => ⟨tlim_jOverlap_self hJ _ _, overlap_self D hy _⟩, fun l l' => ⟨?_,
    overlap_comm' D _ _⟩, ?_, ?_⟩
  · simp only [tlimArr, jOverlap]
    exact Finset.sum_congr rfl fun y _ => by ring
  · exact tlim_ker_of_sum Finset.univ (fun y _ => hJ.1 (x - y)) fun l y => spin (tsample v l y)
  · have h := tlim_ker_of_sum D (q := fun _ => (D.card : ℝ)⁻¹) (fun _ _ => by positivity)
      fun l y => spin (tsample v l y)
    simp only [← Finset.mul_sum] at h
    exact h

end Arrays

/-! ## Gibbs averages with their own Hamiltonians -/

section Gibbs

variable {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `typedAvg` is the mean under the product of the Gibbs measures. -/
theorem tlim_integral_gibbs (H : ι → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) :
    ∫ σ, f σ ∂(Measure.pi fun i => gibbsLaw (H i)) = typedAvg H f := by
  rw [integral_fintype (Integrable.of_finite), typedAvg, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.real, Measure.pi_singleton, smul_eq_mul]
  simp_rw [gibbsLaw_singleton]
  rw [ENNReal.toReal_prod, mul_div_right_comm, ← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (chaos_partition_pos (H i)).le)

theorem tlim_avg_abs_le (H : ι → (S → Bool) → ℝ) {f : (ι → S → Bool) → ℝ} {B : ℝ}
    (hB : ∀ σ, |f σ| ≤ B) : |typedAvg H f| ≤ B := by
  rw [← tlim_integral_gibbs, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun i => gibbsLaw (H i))
    (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (hB σ))
  simpa using h

theorem tlim_measurable_avg {Θ : Type*} [MeasurableSpace Θ] {H : ι → Θ → (S → Bool) → ℝ}
    (hH : ∀ i σ, Measurable fun θ => H i θ σ) (f : (ι → S → Bool) → ℝ) :
    Measurable fun θ => typedAvg (fun i => H i θ) f := by
  unfold typedAvg
  exact (Finset.measurable_fun_sum _ fun σ _ =>
    (Finset.measurable_fun_prod _ fun i _ => (hH i _).exp).mul_const _).div
      (Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_sum _ fun σ _ => (hH i σ).exp)

end Gibbs

/-! ## The law of the arrays -/

section Law

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]

/-- The random law of a pair of configurations, one of each type. -/
noncomputable def tlimPairKer {V : Type*} [MeasurableSpace V] (κ : Bool → Kernel Θ V) :
    Kernel Θ (V × V) := κ false ×ₖ κ true

instance {V : Type*} [MeasurableSpace V] (κ : Bool → Kernel Θ V) [∀ a, IsMarkovKernel (κ a)] :
    IsMarkovKernel (tlimPairKer κ) := by unfold tlimPairKer; infer_instance

theorem tlim_pairKer_apply {V : Type*} [MeasurableSpace V] (κ : Bool → Kernel Θ V)
    [∀ a, IsMarkovKernel (κ a)] (θ : Θ) : tlimPairKer κ θ = (κ false θ).prod (κ true θ) :=
  Kernel.prod_apply _ _ _

theorem tlim_sample_shuffle {V : Type*} [MeasurableSpace V] (κ : Bool → Kernel Θ V)
    [∀ a, IsMarkovKernel (κ a)] (s : Bool → Equiv.Perm ℕ) :
    (sampleLaw P (tlimPairKer κ)).map (fun p => (p.1, tlimShuffle s p.2)) =
      sampleLaw P (tlimPairKer κ) := by
  have hm : Measurable fun p : Θ × (ℕ → V × V) => (p.1, tlimShuffle s p.2) :=
    measurable_fst.prodMk ((tlim_measurable_shuffle s).comp measurable_snd)
  ext t ht
  rw [Measure.map_apply hm ht]
  unfold sampleLaw
  rw [Measure.compProd_apply (hm ht), Measure.compProd_apply ht]
  refine lintegral_congr fun a => ?_
  have h := tlim_map_shuffle (fun b => κ b a) s
  simp only [← tlim_pairKer_apply] at h
  change (Measure.infinitePi fun _ : ℕ => tlimPairKer κ a) _ =
    (Measure.infinitePi fun _ : ℕ => tlimPairKer κ a) _
  conv_rhs => rw [← h]
  rw [Measure.map_apply (tlim_measurable_shuffle s) (measurable_prodMk_left ht)]
  rfl

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]

theorem tlim_arr_isTypedGramLaw {J : Λ → ℝ} (hJ : IsCouplingProfile J) {D : Finset Λ}
    (hD : D.Nonempty) (x : Λ) (κ : Bool → Kernel Θ (Λ → Bool)) [∀ a, IsMarkovKernel (κ a)] :
    IsTypedGramLaw ((sampleLaw P (tlimPairKer κ)).map fun p => tlimArr J D x p.2) := by
  have hm : Measurable fun p : Θ × (ℕ → (Λ → Bool) × (Λ → Bool)) => tlimArr J D x p.2 :=
    (tlim_measurable_arr J D x).comp measurable_snd
  refine tlim_isTypedGramLaw ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance) ?_ fun s => ?_
  · exact (ae_map_iff hm.aemeasurable tlim_isClosed_set.measurableSet).mpr
      (ae_of_all _ fun p => tlim_arr_mem hJ hD x p.2)
  · have hs : Measurable fun p : Θ × (ℕ → (Λ → Bool) × (Λ → Bool)) =>
        (p.1, tlimShuffle s p.2) :=
      measurable_fst.prodMk ((tlim_measurable_shuffle s).comp measurable_snd)
    conv_rhs => rw [← tlim_sample_shuffle κ s]
    rw [Measure.map_map (tlim_continuous_perm s).measurable hm, Measure.map_map hm hs]
    congr 1
    funext p
    simp only [Function.comp_apply, tlimPerm, tlimArr, tlim_tsample_shuffle]

/-- Both arrays with the labels `e i`. -/
def tlimSub {κ : Type} (e : κ → TLabel) (R : TArr × TArr) : (κ → κ → ℝ) × (κ → κ → ℝ) :=
  (fun i j => R.1 (e i) (e j), fun i j => R.2 (e i) (e j))

theorem tlim_continuous_sub {κ : Type} (e : κ → TLabel) : Continuous (tlimSub e) := by
  unfold tlimSub
  fun_prop

/-- The means of finite blocks under the law of the arrays. -/
theorem tlim_integral_arr [DecidableEq Λ] {H : Bool → Θ → (Λ → Bool) → ℝ}
    (hH : ∀ a σ, Measurable fun θ => H a θ σ) (J : Λ → ℝ) (D : Finset Λ) (x : Λ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {e : κ → TLabel} (he : Function.Injective e)
    {F : (κ → κ → ℝ) × (κ → κ → ℝ) → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ y, |F y| ≤ B) :
    ∫ R, F (tlimSub e R) ∂((sampleLaw P (tlimPairKer fun a => gibbsKer (H a) (hH a))).map
        fun p => tlimArr J D x p.2) =
      ∫ θ, typedAvg (fun i => H (e i).1 θ)
        (fun τ => F (fieldMatrix J x τ, overlapMatrix D τ)) ∂P := by
  have hm : Measurable fun p : Θ × (ℕ → (Λ → Bool) × (Λ → Bool)) => tlimArr J D x p.2 :=
    (tlim_measurable_arr J D x).comp measurable_snd
  have hF' : Measurable fun R : TArr × TArr => F (tlimSub e R) :=
    (hF.comp (tlim_continuous_sub e)).measurable
  have hi : Integrable (fun p : Θ × (ℕ → (Λ → Bool) × (Λ → Bool)) =>
      F (tlimSub e (tlimArr J D x p.2)))
        (sampleLaw P (tlimPairKer fun a => gibbsKer (H a) (hH a))) :=
    Integrable.of_bound (hF'.comp hm).aestronglyMeasurable B (ae_of_all _ fun p => hB _)
  rw [integral_map hm.aemeasurable hF'.aestronglyMeasurable, sampleLaw_integral hi]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [tlim_pairKer_apply]
  rw [← tlim_integral_gibbs]
  exact tlim_integral_inj (fun a => gibbsLaw (H a θ)) he
    (f := fun τ => F (fieldMatrix J x τ, overlapMatrix D τ))
    (Measurable.of_discrete).aestronglyMeasurable

end Law

/-! ## The average over the disorder and the window -/

section Average

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]

/-- **The arrays of the reduced systems**, averaged over the disorder and over the removed site. -/
theorem tlim_exists_reducedLaw {J : Λ → ℝ} (hJ : IsCouplingProfile J) (β : Bool → ℝ)
    {D : Finset Λ} (hD : D.Nonempty) (x : Λ) :
    ∃ L : Measure (TArr × TArr), IsTypedGramLaw L ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : κ → TLabel), Function.Injective e →
        ∀ F : (κ → κ → ℝ) × (κ → κ → ℝ) → ℝ, Continuous F → (∃ B, ∀ y, |F y| ≤ B) →
          (D.card : ℝ)⁻¹ * ∑ w ∈ D, typedMoment (cutSite (fun y y' => J (y - y')) w)
              (fun i => β (e i).1) (fun τ => F (fieldMatrix J x τ, overlapMatrix D τ)) =
            ∫ R, F (tlimSub e R) ∂L := by
  let _ : MeasurableSpace Λ := ⊤
  have hp := isProbabilityMeasure_unifLaw hD
  have hg : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := by unfold stdGaussian; infer_instance
  let H : Bool → Λ × (Λ × Λ → ℝ) → (Λ → Bool) → ℝ := fun a θ =>
    gaussHam (bondCoeff (cutSite (fun y y' => J (y - y')) θ.1) (β a)) θ.2
  have hH : ∀ a σ, Measurable fun θ => H a θ σ := fun a σ =>
    Finset.measurable_fun_sum _ fun p _ =>
      ((Measurable.of_discrete (f := fun w =>
        bondCoeff (cutSite (fun y y' => J (y - y')) w) (β a) σ p)).comp measurable_fst).mul
          ((measurable_pi_apply p).comp measurable_snd)
  refine ⟨(sampleLaw ((unifLaw D).prod (stdGaussian (Λ × Λ)))
    (tlimPairKer fun a => gibbsKer (H a) (hH a))).map fun p => tlimArr J D x p.2,
    tlim_arr_isTypedGramLaw hJ hD x _, ?_⟩
  intro κ _ _ e he F hF ⟨B, hB⟩
  rw [tlim_integral_arr hH J D x he hF hB, integral_prod _ (Integrable.of_bound
    (tlim_measurable_avg (fun i => hH (e i).1) _).aestronglyMeasurable B
    (ae_of_all _ fun θ => tlim_avg_abs_le _ fun τ => hB _)), integral_unifLaw]
  rfl

end Average

/-! ## The limit along a subsequence -/

section Limit

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- The window average of the reduced moments; `t i` is the type of the replica `i`. -/
noncomputable def tlimRed (β : Bool → ℝ) (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (x : ∀ k, Λ k)
    {κ : Type} [Fintype κ] [DecidableEq κ] (t : κ → Bool)
    (F : (κ → κ → ℝ) × (κ → κ → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ w ∈ D k, typedMoment (cutSite (fun y y' => J k (y - y')) w)
    (fun i => β (t i)) fun τ => F (fieldMatrix (J k) (x k) τ, overlapMatrix (D k) τ)

/-- Along a subsequence, the pairs of arrays of the reduced systems converge in law. -/
theorem tlim_exists_limitArray (β : Bool → ℝ) {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)}
    (h : ∀ᶠ k in atTop, IsCouplingProfile (J k) ∧ (D k).Nonempty) (x : ∀ k, Λ k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure (TArr × TArr), IsTypedGramLaw L ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : κ → TLabel), Function.Injective e →
        ∀ F : ((κ → κ → ℝ) × (κ → κ → ℝ)) →ᵇ ℝ,
          Tendsto (fun l => tlimRed β J D x (fun i => (e i).1) F (φ l)) atTop
            (𝓝 (∫ R, F (tlimSub e R) ∂L)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 (l : ℕ) := tlim_exists_reducedLaw (hN (l + N) (Nat.le_add_left N l)).1 β
    (hN (l + N) (Nat.le_add_left N l)).2 (x (l + N))
  choose L hL hLF using h1
  obtain ⟨φ, hφ, L', hL', hlim⟩ := tlim_exists_subseq hL
  refine ⟨fun l => φ l + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, L', hL', ?_⟩
  intro κ _ _ e he F
  have h2 := hlim (F.compContinuous ⟨tlimSub e, tlim_continuous_sub e⟩)
  refine h2.congr fun l => ?_
  exact (hLF (φ l) κ e he F F.continuous ⟨‖F‖, fun y => F.norm_coe_le_norm y⟩).symm

end Limit

end KacSpinGlass.Limit
