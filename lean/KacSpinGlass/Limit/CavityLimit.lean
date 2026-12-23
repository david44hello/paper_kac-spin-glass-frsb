-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitCompact
public import KacSpinGlass.Limit.CavityLimitGram

/-!
# The limit of the finite systems is a cavity system on a Hilbert space

`IsCavityLimit J D β ψ G Q γ hY`: along `k = ψ l` the joint moments of the overlaps of `n` replicas
in the window `D k` and of their spins at a uniformly chosen site of the window converge to
`∫ T(gram v) ∏_{a ∈ A} tanh Y(v_a)` under the cavity law of the random law `G`.

`exists_cavityLimit`: for systems with the finite-volume inputs `LocalInputs`, every subsequence has
a further subsequence with this property, for some random law `G` on the unit ball. The proof takes
a weak limit of the overlap arrays of the reduced systems, represents it by the Dovbysh–Sudakov
theorem, and uses the one-site cavity step with `m` auxiliary replicas, first for the systems and
then for `m → ∞`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## The definition -/

section Definition

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- The joint moment of the overlaps of `n` replicas in the window and of the spins of the replicas
`a ∈ A` at a site `U`, averaged over `U` in the window. -/
noncomputable def windowMoment (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ) (n : ℕ)
    (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ U ∈ D k, kacMoment (J k) β (Fin n)
    fun σ => T (overlapMatrix (D k) σ) * ∏ a ∈ A, spin (σ a U)

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Along `k = ψ l` the joint moments of overlaps and spins converge to those of the cavity system
with the random law `G` of the vectors, the field `Y` and the spin means `tanh Y`. -/
def IsCavityLimit (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ) (ψ : ℕ → ℕ)
    (G : Kernel Ω₀ E) [IsMarkovKernel G] (Q : Measure Ω₀) (γ : Measure Γ) {Y : E → Γ → ℝ}
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
    Tendsto (fun l => windowMoment J D β n A T (ψ l)) atTop
      (𝓝 (∫ p, T (block n (gram p.2)) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY))

end Definition

/-! ## The vectors of the cavity law are in the unit ball -/

section Ball

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ} [IsProbabilityMeasure γ]
  {Y : E → Γ → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tiltMeasure_ac (G : Measure E) (a y : E → ℝ) : tiltMeasure G a y ≪ G := by
  unfold tiltMeasure
  split_ifs
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.rfl

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure γ] in
theorem climit_tiltKernel_ball {a : E → ℝ} (ha : Measurable a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) :
    ∀ᵐ q ∂(Q.prod γ), ∀ᵐ v ∂tiltKernel G a Y ha hY q, ‖v‖ ≤ 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG] with q hq
  exact (tiltMeasure_ac _ _ _).ae_le hq

theorem cavityLaw_ball {a : E → ℝ} (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (hG : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) :
    ∀ᵐ p ∂cavityLaw G Q γ ha hY, ∀ i, ‖p.2 i‖ ≤ 1 := by
  have hk := isMarkovKernel_tiltKernel G ha hY
  exact sampleLaw_ae_all (P := Q.prod γ) (κ := tiltKernel G a Y ha.meas hY)
    (p := fun _ v => ‖v‖ ≤ 1) (measurableSet_le measurable_snd.norm measurable_const)
    (climit_tiltKernel_ball ha.meas hY hG)

instance climit_isProbabilityMeasure_cavityLaw {a : E → ℝ} (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) :
    IsProbabilityMeasure (cavityLaw G Q γ ha hY) := by
  have hk := isMarkovKernel_tiltKernel G ha hY
  unfold cavityLaw
  infer_instance

omit [MeasurableSpace E] [BorelSpace E] in
theorem gram_abs_le {v : ℕ → E} (hv : ∀ i, ‖v i‖ ≤ 1) (i j : ℕ) : |gram v i j| ≤ 1 := by
  unfold gram
  split_ifs
  · simp
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hv i) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end Ball

/-! ## Bounded test functions -/

section Clamp

variable {n : ℕ}

/-- The array with the entries cut off at `±1`. -/
noncomputable def clampM (M : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => max (-1) (min 1 (M i j))

theorem continuous_clampM : Continuous (clampM : (Fin n → Fin n → ℝ) → _) := by
  unfold clampM
  fun_prop

theorem clampM_eq {M : Fin n → Fin n → ℝ} (h : ∀ i j, |M i j| ≤ 1) : clampM M = M := by
  funext i j
  obtain ⟨h1, h2⟩ := abs_le.mp (h i j)
  rw [clampM, min_eq_right h2, max_eq_right h1]

theorem clampM_abs_le (M : Fin n → Fin n → ℝ) (i j : Fin n) : |clampM M i j| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- A continuous function is bounded on the arrays with entries in `[-1, 1]`. -/
theorem exists_clamp_bound {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    ∃ B, 0 ≤ B ∧ ∀ M, |T (clampM M)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).exists_bound_of_continuousOn
    hT.continuousOn
  have h (M : Fin n → Fin n → ℝ) : |T (clampM M)| ≤ B :=
    hB _ (mem_closedBall_zero_iff.mpr (ident_norm_le2 _ (clampM_abs_le M)))
  exact ⟨B, (abs_nonneg _).trans (h 0), h⟩

end Clamp

/-! ## A weak limit of the overlap arrays of the reduced systems -/

section Array

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}

theorem LocalInputs.nonempty (h : LocalInputs β q2 Cons J D) : ∀ᶠ k in atTop, (D k).Nonempty := by
  filter_upwards [h.window.eventually_ge_atTop 1] with k hk
  refine Finset.card_pos.mp ?_
  have : (0 : ℝ) < (D k).card := zero_lt_one.trans_le hk
  exact_mod_cast this

/-- The window average of the reduced moments. -/
noncomputable def windowRed (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (β : ℝ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (F : (ι → ι → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ U ∈ D k, redMoment (J k) β U ι fun τ => F (overlapMatrix (D k) τ)

/-- Along a subsequence, the overlap arrays of the reduced systems converge in law. -/
theorem exists_limitArray (h : ∀ᶠ k in atTop, (D k).Nonempty) (J : ∀ k, Λ k → ℝ) (β : ℝ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) →ᵇ ℝ, Tendsto (fun l => windowRed J D β ι F (ψ (φ l))) atTop
          (𝓝 (∫ R, F (fun i j => R (e i) (e j)) ∂L)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ.tendsto_atTop.eventually h)
  have h1 (l : ℕ) := exists_reducedLaw (J (ψ (l + N))) β (hN (l + N) (Nat.le_add_left N l))
  choose L hL hLF using h1
  obtain ⟨φ, hφ, L', hL', hlim⟩ := exists_gramLaw_subseq hL
  refine ⟨fun l => φ l + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, L', hL', ?_⟩
  intro ι _ _ e he F
  have h2 := hlim (F.compContinuous ⟨fun (R : Arr) i j => R (e i) (e j), by fun_prop⟩)
  refine h2.congr fun l => ?_
  exact (hLF (φ l) ι e he F F.continuous ⟨‖F‖, fun x => F.norm_coe_le_norm x⟩).symm

end Array

/-! ## The limit in the number of auxiliary replicas -/

section Double

/-- If `a` is close to `b m` up to `C/√m`, if `b m` converges to `I m`, and `I m` converges to `I₀`,
then `a` converges to `I₀`. -/
theorem tendsto_of_double {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {I : ℕ → ℝ} {I₀ C : ℝ}
    (hb : ∀ m, Tendsto (b m) atTop (𝓝 (I m))) (hI : Tendsto I atTop (𝓝 I₀))
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, |a l - b m l| ≤ C / Real.sqrt m + ε) :
    Tendsto a atTop (𝓝 I₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun m : ℕ => C / Real.sqrt m) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  obtain ⟨m, hm1, hm2, hm3⟩ := ((h1.eventually_le_const (by positivity : (0 : ℝ) < ε / 4)).and
    ((Metric.tendsto_nhds.mp hI (ε / 4) (by positivity)).and (eventually_ge_atTop 1))).exists
  filter_upwards [hC m hm3 (ε / 8) (by positivity),
    Metric.tendsto_nhds.mp (hb m) (ε / 4) (by positivity)] with l h2 h3
  rw [Real.dist_eq] at hm2 h3 ⊢
  have h4 : a l - I₀ = (a l - b m l) + (b m l - I m) + (I m - I₀) := by ring
  rw [h4]
  have h5 := abs_add_three (a l - b m l) (b m l - I m) (I m - I₀)
  linarith

/-- A mean over the window of numbers that are at most `c` in absolute value. -/
theorem window_avg_le {S : Type} (D : Finset S) {f g : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ U ∈ D, |f U - g U| ≤ c) :
    |(D.card : ℝ)⁻¹ * ∑ U ∈ D, f U - (D.card : ℝ)⁻¹ * ∑ U ∈ D, g U| ≤ c := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  have h1 : |∑ U ∈ D, (f U - g U)| ≤ D.card * c :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul D _ c h).trans_eq
      (nsmul_eq_mul _ _))
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · simpa [h0] using hc
  · rw [inv_mul_le_iff₀ (by exact_mod_cast h0)]
    exact h1

end Double

/-! ## The main theorem -/

section Main

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {β q2 : ℝ} {Cons : Set Construction}

/-- The window average is close to the reduced one with `m` auxiliary replicas. -/
theorem window_approx (h : LocalInputs β q2 Cons J D) {n : ℕ} (A : Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (F : ∀ m, (Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) →ᵇ ℝ)
    (hF : ∀ m, ∀ M ∈ corrSet (Fin n ⊕ Fin m), F m M = T (fun a b => M (.inl a) (.inl b)) *
      cavGauss n m A (Matrix.of fun i j => β ^ 2 * M i j)) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      |windowMoment J D β n A T k - windowRed J D β (Fin n ⊕ Fin m) (F m) k| ≤
        C / Real.sqrt m + ε := by
  obtain ⟨C, hC⟩ := cavity_approx h n A T hT
  refine ⟨C, fun m hm ε hε => ?_⟩
  filter_upwards [hC m hm ε hε, LocalInputs.nonempty h] with k hk hD
  obtain ⟨U₀, hU₀⟩ := hD
  refine window_avg_le (D k) ((abs_nonneg _).trans (hk U₀ hU₀)) fun U hU => ?_
  have h1 (τ : Fin n ⊕ Fin m → Λ k → Bool) : F m (overlapMatrix (D k) τ) =
      T (fun a b => overlapMatrix (D k) τ (.inl a) (.inl b)) *
        cavGauss n m A (fun i j => β ^ 2 * overlapMatrix (D k) τ i j) :=
    hF m _ ⟨overlapMatrix_posSemidef _ τ, fun i => overlap_self (D k) hU₀ (τ i)⟩
  simp_rw [h1]
  exact hk U hU

/-- Cutting off the test function outside `[-1, 1]` does not change the finite systems. -/
theorem windowMoment_clamp {n : ℕ} (A : Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    windowMoment J D β n A (fun M => T (clampM M)) k = windowMoment J D β n A T k := by
  have h (σ : Fin n → Λ k → Bool) : clampM (overlapMatrix (D k) σ) = overlapMatrix (D k) σ :=
    clampM_eq fun a b => ident_abs_overlap_le (D k) (σ a) (σ b)
  unfold windowMoment
  simp_rw [h]

variable {Γ : Type*} [MeasurableSpace Γ] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {γ : Measure Γ} {Y : E → Γ → ℝ}

/-- **The limit of the finite systems is a cavity system.** Every subsequence has a further
subsequence along which the joint moments of overlaps and spins converge to those of the cavity
system of a random law `G` on the unit ball of `E`. -/
theorem exists_cavityLimit (hDS : DovbyshSudakov E) (h : LocalInputs β q2 Cons J D)
    (hY : IsGaussField β γ Y) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
        (G : Kernel Ω₀ E) (_ : IsMarkovKernel G),
        (∀ ω, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) ∧ IsCavityLimit J D β (ψ ∘ φ) G Q γ hY.meas := by
  have := hY.prob
  obtain ⟨φ, hφ, L, hL, hlim⟩ := exists_limitArray (LocalInputs.nonempty h) J β hψ
  obtain ⟨Ω₀, mΩ, Q, hQ, G, hGm, hG, rfl⟩ := hDS L hL
  refine ⟨φ, hφ, Ω₀, mΩ, Q, hQ, G, hGm, hG, fun n A T hT => ?_⟩
  obtain ⟨B, -, hB⟩ := exists_clamp_bound hT
  have hT' : Continuous fun M => T (clampM M) := hT.comp continuous_clampM
  choose F hF using fun m => exists_cavTest β n m A hT'
  obtain ⟨C, hC⟩ := window_approx h A hT' F hF
  have h1 := tendsto_of_double
    (fun m => hlim (Fin n ⊕ Fin m) (idx n m) (idx_injective n m) (F m))
    (gramMean_tendsto G Q hY hG A hT' hB F hF)
    fun m hm ε hε => (hψ.comp hφ).tendsto_atTop.eventually (hC m hm ε hε)
  have h2 : ∫ p, T (clampM (block n (gram p.2))) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
      ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas =
      ∫ p, T (block n (gram p.2)) * ∏ a ∈ A, Real.tanh (Y (p.2 a) p.1.2)
        ∂cavityLaw G Q γ (isTiltWeight_radial β) hY.meas := by
    refine integral_congr_ae ?_
    filter_upwards [cavityLaw_ball (isTiltWeight_radial β) hY.meas (ae_of_all Q hG)] with p hp
    have h3 : clampM (block n (gram p.2)) = block n (gram p.2) :=
      clampM_eq fun i j => gram_abs_le hp i j
    rw [h3]
  rw [h2] at h1
  exact h1.congr fun l => windowMoment_clamp A T _

end Main

end KacSpinGlass.Limit
