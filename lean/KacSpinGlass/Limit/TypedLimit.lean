-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedLimitMean

/-!
# Two temperatures: the limit system along a subsequence

`ChaosInputs.exists_typedLimit`: for systems with the finite-volume inputs at two temperatures there
are a subsequence and a pair of random laws `G a` of pairs of vectors in the unit ball, so that the
joint moments of the two typed overlap arrays and of the spins at a uniform site of the window
converge to those of the limit system of `G` and of one common Gaussian field `z`.

The proof takes a weak limit of the pairs of arrays of the systems without the bonds at the site
(`tlim_exists_limitArray`), represents it by the Dovbysh–Sudakov theorem for two typed arrays, and
uses the typed cavity step with `m` auxiliary replicas for each displayed one, first for the systems
(`tlim_window_approx`) and then for `m → ∞` (`tlim_gram_tendsto`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## Bounded test functions -/

section Clamp

variable {ι : Type}

/-- Both arrays with the entries cut off at `±1`. -/
noncomputable def tlimClamp (P : (ι → ι → ℝ) × (ι → ι → ℝ)) : (ι → ι → ℝ) × (ι → ι → ℝ) :=
  (fun i j => max (-1) (min 1 (P.1 i j)), fun i j => max (-1) (min 1 (P.2 i j)))

theorem tlim_continuous_clamp : Continuous (tlimClamp (ι := ι)) := by
  unfold tlimClamp
  fun_prop

theorem tlim_clamp_num {r : ℝ} (h : |r| ≤ 1) : max (-1) (min 1 r) = r := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [min_eq_right h2, max_eq_right h1]

theorem tlim_clamp_eq {P : (ι → ι → ℝ) × (ι → ι → ℝ)} (h1 : ∀ i j, |P.1 i j| ≤ 1)
    (h2 : ∀ i j, |P.2 i j| ≤ 1) : tlimClamp P = P :=
  Prod.ext (funext fun i => funext fun j => tlim_clamp_num (h1 i j))
    (funext fun i => funext fun j => tlim_clamp_num (h2 i j))

theorem tlim_clamp_mem [Fintype ι] (P : (ι → ι → ℝ) × (ι → ι → ℝ)) :
    tlimClamp P ∈ Metric.closedBall 0 1 := by
  have h (r : ℝ) : |max (-1) (min 1 r)| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (ident_norm_le2 _ fun i j => h _) (ident_norm_le2 _ fun i j => h _)

end Clamp

/-! ## The cutoff changes neither the systems nor the limit -/

section Cutoff

variable {β q2 : Bool → ℝ} {Cons : Bool → Set Construction} {Λ : ℕ → Type}
  [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {J : ∀ k, Λ k → ℝ}
  {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} {n : ℕ} (A : Finset (Bool × Fin n))
  (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ)

theorem tlim_window_clamp {k : ℕ} (hJ : IsCouplingProfile (J k)) :
    typedWindow β J D x n A (fun P => T (tlimClamp P)) k = typedWindow β J D x n A T k := by
  have h (σ : Bool × Fin n → Λ k → Bool) :
      tlimClamp (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) =
        (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) :=
    tlim_clamp_eq (fun i j => tlim_jOverlap_abs_le hJ _ _) fun i j => ident_abs_overlap_le _ _ _
  unfold typedWindow
  simp_rw [h]

theorem tlim_tgram_abs_le {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : V → E}
    {v : ℕ → V × V} (hv : ∀ l, ‖f (tsample v l)‖ ≤ 1) (l l' : TLabel) : |tgram f v l l'| ≤ 1 := by
  unfold tgram
  split_ifs
  · simp
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hv l) (hv l') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] {γ : Measure Γ} {z : E → Γ → ℝ}
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {Q₀ : Measure Ω₀}

theorem tlim_mean_clamp (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) :
    typedMean β G Q₀ γ z (fun q v =>
        T (tlimClamp (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v))) *
          ∏ l ∈ A, typedMag β z q v (l.1, l.2)) =
      typedMean β G Q₀ γ z fun q v =>
        T (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v)) *
          ∏ l ∈ A, typedMag β z q v (l.1, l.2) := by
  unfold typedMean
  refine integral_congr_ae (ae_of_all _ fun q => integral_congr_ae ?_)
  have hp (a : Bool) : IsProbabilityMeasure (typedTilt (G a) (β a) z q) :=
    tlim_tiltBy_prob (μ := G a q.1) (w := typedWeight (β a) z q.2) fun v =>
      tlimWeight_pos (b := β a) (y := fun v => z v q.2) v
  filter_upwards [tlim_sample_ae (fun a => typedTilt (G a) (β a) z q)
    (p := fun w => ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1)
    fun a => (tlim_tiltBy_ac (typedWeight (β a) z q.2)).ae_le (hG a q.1)] with v hv
  rw [tlim_clamp_eq (fun i j => tlim_tgram_abs_le (fun l => (hv l).1) _ _)
    fun i j => tlim_tgram_abs_le (fun l => (hv l).2) _ _]

end Cutoff

/-! ## The main theorem -/

/-- **The typed limit along a subsequence.** -/
theorem ChaosInputs.exists_typedLimit {β q2 : Bool → ℝ} {Cons : Bool → Set Construction}
    {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k} (h : ChaosInputs β q2 Cons J D x)
    {Γ : Type} [MeasurableSpace Γ] {γ : Measure Γ} {z : HilbertSeq → Γ → ℝ}
    (hz : IsGaussField 1 γ z) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q₀ : Measure Ω₀)
      (_ : IsProbabilityMeasure Q₀) (G : Bool → Kernel Ω₀ (HilbertSeq × HilbertSeq))
      (_ : ∀ a, IsMarkovKernel (G a)), (∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) ∧
      IsTypedLimit β (fun k => J (φ k)) (fun k => D (φ k)) (fun k => x (φ k)) G Q₀ γ z := by
  obtain ⟨φ, hφ, L, hL, hlim⟩ := tlim_exists_limitArray β h.tlim_nonempty x
  obtain ⟨Ω₀, mΩ, Q₀, hQ, G, hGm, hG, hDS⟩ := typed_dovbyshSudakov L hL
  refine ⟨φ, hφ, Ω₀, mΩ, Q₀, hQ, G, hGm, hG, fun n A T hT => ?_⟩
  have hT' : Continuous fun P => T (tlimClamp P) := hT.comp tlim_continuous_clamp
  obtain ⟨B, -, hB⟩ := tlim_exists_bound hT
  choose F hF using fun m => tlim_exists_test (fun l : Bool × Fin n => β l.1) m A hT'
  obtain ⟨C, hC⟩ := tlim_window_approx h A hT' F hF
  have h1 := tlim_gram_tendsto G Q₀ β A hz hG hT' (fun P => hB _ (tlim_clamp_mem P)) F hF
  rw [tlim_mean_clamp A T hG] at h1
  have h2 (m : ℕ) : ∫ R, F m (tlimSub (tlimIdx n m) R) ∂L =
      ∫ ω, ∫ v, F m (tlimSub (tlimIdx n m) (tgram Prod.fst v, tgram Prod.snd v))
        ∂(Measure.infinitePi fun _ : ℕ => (G false ω).prod (G true ω)) ∂Q₀ :=
    hDS (fun R => F m (tlimSub (tlimIdx n m) R))
      ((F m).continuous.comp (tlim_continuous_sub _)).measurable
      ⟨‖F m‖, fun R => (F m).norm_coe_le_norm _⟩
  have h3 := tendsto_of_double
    (a := fun l => typedWindow β J D x n A (fun P => T (tlimClamp P)) (φ l))
    (fun m => hlim _ (tlimIdx n m) (tlimIdx_injective n m) (F m))
    (h1.congr fun m => (h2 m).symm)
    fun m hm ε hε => hφ.tendsto_atTop.eventually (hC m hm ε hε)
  refine h3.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually h.tlim_nonempty] with l hl
  exact tlim_window_clamp A T hl.1

end KacSpinGlass.Limit
