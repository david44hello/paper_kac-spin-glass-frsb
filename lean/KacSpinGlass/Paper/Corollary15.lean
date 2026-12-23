-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Paper.Theorem13
public import KacSpinGlass.Limit.VolumeTransfer

/-!
# Corollary 1.5: the infinite-volume-first limit

For every large range `R` let `ℒ R` be the law of a random state on `ℤ^d` that is a limit in
distribution of the periodic Gibbs measures along some torus sizes `L → ∞` at the fixed range `R`
(`IsVolumeLimit`; such limits exist, `exists_isVolumeLimit`). As `R → ∞` the statements of Theorems
1.2 and 1.3 hold with the random state in place of the finite-volume Gibbs measure:

* `corollary_1_5_array`: Theorem 1.2 (a); `corollary_1_5_quenched`, `corollary_1_5_variance`,
  `corollary_1_5_no_deterministic_limit`: Theorem 1.2 (b);
* `corollary_1_5_spins`, `corollary_1_5_state`: Theorem 1.3 (a) and (b).

The part for Theorem 1.4 is `corollary_1_5_chaos` in the file `Corollary15Chaos.lean`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal BoundedContinuousFunction

/-- The mean of the quenched array law of a directing measure is the cascade law. -/
theorem integral_diagLaw_directing {μ : Measure ℝ} {Ω₀ E : Type} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E}
    [IsMarkovKernel G] (hG : IsDirectingMeasure μ Q₀ G) {p : ℕ} (f : (Fin p → Arr) →ᵇ ℝ) :
    ∫ ω, ∫ y, f y ∂(diagLaw p (vectorArrayLaw (G ω)) : Measure (Fin p → Arr)) ∂Q₀ =
      ∫ U, f (fun _ => U) ∂cascadeLaw 1 μ := by
  have hd : Measurable fun (U : Arr) (_ : Fin p) => U := by fun_prop
  have hf : Measurable fun U : Arr => f fun _ => U := f.continuous.measurable.comp hd
  have hg : Measurable fun q : Ω₀ × (ℕ → E) => gram q.2 := measurable_gram_sequence.comp
      measurable_snd
  rw [← hG, integral_map hg.aemeasurable hf.aestronglyMeasurable, sampleLaw,
    Measure.integral_compProd]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change ∫ y, f y ∂(((Measure.infinitePi fun _ : ℕ => G ω).map gram).map _) = _
    rw [integral_map hd.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map measurable_gram_sequence.aemeasurable hf.aestronglyMeasurable]
    rfl
  · exact Integrable.of_bound (hf.comp hg).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun q => f.norm_coe_le_norm _)

/-- The variance of the truncated identity under a law on `[0,1]` that is not a point mass. -/
theorem variance_clamp_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hnd : ∀ a, μ ≠ Measure.dirac a) :
    0 < variance (fun x => min (max x 0) 1) μ := by
  have hc : Continuous fun x : ℝ => min (max x 0) 1 := by fun_prop
  have hb : ∀ x : ℝ, |min (max x 0) 1| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_min (le_max_right x 0) zero_le_one)]
    exact min_le_right _ _
  refine (variance_nonneg _ μ).lt_of_ne' fun hzero => ?_
  have hae := ae_eq_integral_of_variance_eq_zero
    (MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall hb)) hzero
  refine hnd (∫ x, min (max x 0) 1 ∂μ) ?_
  have hid : (fun x : ℝ => x) =ᵐ[μ] fun _ => ∫ x, min (max x 0) 1 ∂μ := by
    filter_upwards [hμ, hae] with x hx heq
    rw [← heq, max_eq_left hx.1, min_eq_left hx.2]
  simpa using Measure.map_congr hid

section Corollary15
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1` and `0 < c < a(d)/12`. For all large `R`
the law `ℒ R` of the random state `Γ_R` is a limit in distribution of the periodic Gibbs measures at the fixed
range `R` (`IsVolumeLimit`). The windows are cubes in `ℤ^d` whose sides tend to infinity, inside one cube of
side `O(R ^ (1 + c))`. The cited theorems are hypotheses. -/

-- the model
variable {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
  {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
-- the Parisi measure and its diffusion
variable {μ : Measure ℝ} {φ u V φ₃ : ℝ → ℝ → ℝ} (hμ : IsParisiMeasure β μ φ u V φ₃)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}
  (hX : IsParisiDiffusionOf β μ u P B X)
-- cited theorems
variable (hAL : ∃ Cβ, ALFiniteSizeBound β (skLimit β) Cβ)
  (h34 : ALLemma34 β (coefOne β u P X) (coefTwo β u P X))
  (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X)) (hB1 : ALLemmaB1 β μ)
  (hLop : LopattoTheorem μ)
-- the laws of the random infinite-volume states
variable {ℒ : ℝ → Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool))}
  (hℒ : ∀ᶠ R in atTop, IsVolumeLimit K R β (ℒ R))

include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hℒ

section Windows

-- the windows
variable {p : ℕ} (z : ℝ → Fin p → Fin d → ℤ) (s : ℝ → Fin p → ℕ)
  (hs : ∀ j, Tendsto (fun R => s R j) atTop atTop) (A₀ : ℝ)
  (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ, ∀ j,
    latticeCube (z R j) (s R j) ⊆ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊)

include hs hdiam

/-- **Corollary 1.5 for Theorem 1.2 (b)**, first part: the random law of the overlap arrays of
i.i.d. replicas from the random state `Γ_R` in the `p` windows converges in distribution to the
`p`-fold repetition of the quenched law of the cascade array. -/
theorem corollary_1_5_quenched {Ω₀ E : Type} [MeasurableSpace Ω₀] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hG : IsDirectingMeasure μ Q₀ G) (Ψ : ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, Ψ (stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ) ∂ℒ R) atTop
      (𝓝 (∫ ω, Ψ (diagLaw p (vectorArrayLaw (G ω))) ∂Q₀)) := by
  refine tendsto_of_volume_limits (c := c) (fun R L _ =>
    ∫ g, Ψ (stateArrayLaw (fun j => latticeCube (z R j) (s R j))
      (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) β) g)))
        ∂stdGaussian (Torus d L × Torus d L)) _ (fun R => Finset.univ.sup (s R)) _ ?_ ?_
  · filter_upwards [hℒ] with R hR
    obtain ⟨L, hL, h1, h2⟩ := hR.lim
    exact ⟨L, hL, h1, h2 (Ψ.compContinuous ⟨_, continuous_stateArrayLaw _⟩)⟩
  · intro L _ R hR hLR hM
    have h := theorem_1_2_b_quenched hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
      (fun n j => reduceMod d (L n) (z (R n) j)) (fun n => s (R n)) (fun j => (hs j).comp hR) A₀
      ((hR.eventually hdiam).mono fun n ⟨z₀, h⟩ => ⟨_, fun j => cube_subset_of_latticeCube (h j)⟩)
      hG Ψ
    refine h.congr fun n => integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact congrArg Ψ (stateArrayLaw_periodicLaw _ _ _ fun j =>
      (Finset.le_sup (Finset.mem_univ j)).trans (hM n)).symm

/-- **Corollary 1.5 for Theorem 1.2 (a)**: the overlap arrays of i.i.d. replicas from the random
state `Γ_R` in the `p` windows converge jointly in law to `p` copies of the same array, the cascade
array of the Parisi measure. -/
theorem corollary_1_5_array (f : (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, ∫ y, f y ∂(stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ :
      Measure (Fin p → Arr)) ∂ℒ R) atTop (𝓝 (∫ U, f (fun _ => U) ∂cascadeLaw 1 μ)) := by
  obtain ⟨L, _, R, hR, hLR⟩ := exists_volume_sequence c
  obtain ⟨Ω₀, _, Q₀, _, G, _, -, hG⟩ :=
    theorem_1_2_directing hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
  rw [← integral_diagLaw_directing hG f]
  have hc' : Continuous fun ρ : ProbabilityMeasure (Fin p → Arr) =>
      ∫ y, f y ∂(ρ : Measure (Fin p → Arr)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hb : ∀ ρ : ProbabilityMeasure (Fin p → Arr),
      ‖∫ y, f y ∂(ρ : Measure (Fin p → Arr))‖ ≤ ‖f‖ := fun ρ => by
    simpa using norm_integral_le_of_norm_le_const (μ := (ρ : Measure (Fin p → Arr)))
      (Eventually.of_forall fun y => f.norm_coe_le_norm y)
  exact corollary_1_5_quenched hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hℒ z s hs A₀ hdiam hG
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hc' ‖f‖ hb)

/-- **Corollary 1.5 for Theorem 1.2 (b)**, non-self-averaging: for every bounded Borel function `ψ`
whose discontinuity set in `[0,1]` is a null set of `μ_β`, the variance over the law of the random
state `Γ_R` of `⟨ψ(|R¹²|)⟩` in each window tends to a third of the variance of `ψ` under `μ_β`. -/
theorem corollary_1_5_variance (j : Fin p) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ M, ∀ t, |ψ t| ≤ M) (hcont : ∀ᵐ t ∂μ, ContinuousWithinAt ψ (Icc 0 1) t) :
    Tendsto (fun R => variance (fun Γ =>
        pairMean (latticeCube (z R j) (s R j)) (fun t => ψ |t|) Γ Γ) (ℒ R)) atTop
      (𝓝 (1 / 3 * variance ψ μ)) := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  obtain ⟨M, hM⟩ := hb
  let Φ : ℝ → ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ := fun R =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun Γ => pairMean (latticeCube (z R j) (s R j)) (fun t => ψ |t|) Γ Γ)
      (continuous_pairMean_self _ _) M
      fun Γ => abs_pairMean_le _ (fun t => hM |t|) Γ Γ
  refine tendsto_of_volume_limits (c := c) (fun R L _ => variance (fun g =>
    Φ R (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) β) g)))
      (stdGaussian (Torus d L × Torus d L))) _ (fun R => s R j) _ ?_ ?_
  · filter_upwards [hℒ] with R hR
    obtain ⟨L, hL, h1, h2⟩ := hR.lim
    have := hR.prob
    exact ⟨L, hL, h1, tendsto_variance_of_law
      (fun k => measurable_periodicLaw (kacProfile K R (L k)) β) h2 (Φ R)⟩
  · intro L _ R hR hLR hM'
    have h := theorem_1_2_b_variance hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
      (fun n j => reduceMod d (L n) (z (R n) j)) (fun n => s (R n)) (fun j => (hs j).comp hR) A₀
      ((hR.eventually hdiam).mono fun n ⟨z₀, h⟩ => ⟨_, fun j => cube_subset_of_latticeCube (h j)⟩)
      j hψ ⟨M, hM⟩ hcont
    refine h.congr fun n => ?_
    congr 1
    funext g
    have h3 := pairMean_periodicLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g)
      (z (R n) j) (hM' n) fun t => ψ |t|
    exact h3.symm

/-- **Corollary 1.5 for Theorem 1.2 (b)**, last sentence: the quenched law of `|R¹²|` in a window
under the random state `Γ_R` does not converge weakly in probability to a deterministic measure. -/
theorem corollary_1_5_no_deterministic_limit (j : Fin p) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun R => (ℒ R).real {Γ | ε ≤
        |pairMean (latticeCube (z R j) (s R j)) (fun t => f |t|) Γ Γ - ∫ t, f t ∂ν|}) atTop
          (𝓝 0) := by
  have := borelSpace_probabilityMeasure (X := (Fin d → ℤ) → Bool)
  have hp := hμ.prob
  rintro ⟨ν, hν, hconv⟩
  let ψ : ℝ → ℝ := fun x => min (max x 0) 1
  have hψc : Continuous ψ := by fun_prop
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_min (le_max_right x 0) zero_le_one)]
    exact min_le_right _ _
  have hpos : 0 < 1 / 3 * variance ψ μ := by
    have h := variance_clamp_pos hμ.supp hLop.ne_dirac
    positivity
  have hvar := corollary_1_5_variance hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hℒ z s hs A₀
    hdiam j hψc.measurable ⟨1, hψb⟩ (Eventually.of_forall fun x => hψc.continuousWithinAt)
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ψ hψc 1 hψb
  let a : ℝ := ∫ t, f t ∂ν
  have ha : |a| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := 1)
      (Eventually.of_forall hψb)
  let v : ℝ := 1 / 3 * variance ψ μ
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 < v :=
    ⟨√(v / 2), Real.sqrt_pos.2 (half_pos hpos), by
      rw [Real.sq_sqrt (half_pos hpos).le]
      exact half_lt_self hpos⟩
  have h1 := ((hconv f ε hε).const_mul (2 ^ 2)).const_add (ε ^ 2)
  rw [mul_zero, add_zero] at h1
  refine absurd (le_of_tendsto_of_tendsto hvar h1 ?_) (not_le.2 hεv)
  filter_upwards [hℒ] with R hR
  have := hR.prob
  have hm : Measurable fun Γ => pairMean (latticeCube (z R j) (s R j)) (fun t => ψ |t|) Γ Γ :=
    (continuous_pairMean_self _ _).measurable
  refine variance_le_of_tail hm (M := 2) (a := a) fun Γ => ?_
  have h2 := abs_pairMean_le (latticeCube (z R j) (s R j)) (fun t => hψb |t|) Γ Γ
  exact (abs_sub _ _).trans (by linarith)

end Windows

section Spins

-- a directing measure of the limit array and a Gaussian field with covariance `β² ⟪v, w⟫`
variable {Ω₀ Γ₀ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ₀] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  (hG : IsDirectingMeasure μ Q₀ G) {γ : Measure Γ₀} {Y : E → Γ₀ → ℝ} (hY : IsGaussField β γ Y)

include hG hY

/-- **Corollary 1.5 for Theorem 1.3 (a)**: for `m` distinct sites `a R` of `ℤ^d` and `p` growing
windows in a common cube of side `O(R^(1+c))`, the pair (law of the spins at the sites, law of the
overlap arrays in the windows) of the random state `Γ_R` converges in distribution to the pair
(quenched spin law, quenched array law of the reweighted directing measure). -/
theorem corollary_1_5_spins {m : ℕ} (a : ℝ → Fin m → Fin d → ℤ)
    (ha : ∀ᶠ R in atTop, Function.Injective (a R)) {p : ℕ} (z : ℝ → Fin p → Fin d → ℤ)
    (s : ℝ → Fin p → ℕ) (hs : ∀ j, Tendsto (fun R => s R j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ,
      (∀ j, latticeCube (z R j) (s R j) ⊆ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊) ∧
      ∀ r, a R r ∈ latticeCube z₀ ⌊A₀ * R ^ (1 + c)⌋₊)
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun R => ∫ Γ, Ψ (siteMarginal (a R) Γ,
        stateArrayLaw (fun j => latticeCube (z R j) (s R j)) Γ) ∂ℒ R) atTop
      (𝓝 (∫ q, Ψ (⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩,
          diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
        ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by
  refine tendsto_of_volume_limits (c := c) (fun R L _ =>
    ∫ g, Ψ (siteMarginal (a R) (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) β) g)),
      stateArrayLaw (fun j => latticeCube (z R j) (s R j))
        (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) β) g)))
        ∂stdGaussian (Torus d L × Torus d L)) _
    (fun R => max (Finset.univ.sup (s R)) ⌊A₀ * R ^ (1 + c)⌋₊) _ ?_ ?_
  · filter_upwards [hℒ] with R hR
    obtain ⟨L, hL, h1, h2⟩ := hR.lim
    exact ⟨L, hL, h1, h2 (Ψ.compContinuous
      ⟨_, (continuous_siteMarginal _).prodMk (continuous_stateArrayLaw _)⟩)⟩
  · intro L _ R hR hLR hM
    have h := theorem_1_3_a hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG hY
      (fun n r => reduceMod d (L n) (a (R n) r)) ?_
      (fun n j => reduceMod d (L n) (z (R n) j)) (fun n => s (R n)) (fun j => (hs j).comp hR) A₀
      ((hR.eventually hdiam).mono fun n ⟨z₀, h, h'⟩ =>
        ⟨_, fun j => cube_subset_of_latticeCube (h j), fun r => mem_cube_of_latticeCube (h' r)⟩) Ψ
    · refine h.congr fun n => integral_congr_ae (Eventually.of_forall fun g => ?_)
      exact congrArg Ψ (Prod.ext (siteMarginal_periodicLaw _ _).symm
        (stateArrayLaw_periodicLaw _ _ _ fun j => (Finset.le_sup (Finset.mem_univ j)).trans
          ((le_max_left _ _).trans (hM n))).symm)
    · filter_upwards [hR.eventually ha, hR.eventually hdiam] with n h1 hz r r' hr
      obtain ⟨z₀, -, h2⟩ := hz
      exact h1 (injOn_latticeCube z₀ ((le_max_right _ _).trans (hM n)) (h2 r) (h2 r') hr)

/-- **Corollary 1.5 for Theorem 1.3 (b)**: the random states `Γ_R` converge in distribution as
`R → ∞` to the random state whose marginals at finitely many distinct sites are the quenched spin
laws. -/
theorem corollary_1_5_state :
    ∃ ℒ₀ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ₀ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ₀ ∧
      (∀ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ' →
        HasQuenchedMarginals Q₀ G γ Y ℒ' → ℒ' = ℒ₀) ∧
      ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
        Tendsto (fun R => ∫ Γ, Ψ Γ ∂ℒ R) atTop (𝓝 (∫ Γ, Ψ Γ ∂ℒ₀)) := by
  obtain ⟨L, _, R, hR, hLR⟩ := exists_volume_sequence c
  obtain ⟨ℒ₀, hp, hq, huniq, -⟩ :=
    theorem_1_3_b hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG hY
  refine ⟨ℒ₀, hp, hq, huniq, fun Ψ => ?_⟩
  refine tendsto_of_volume_limits (c := c) (fun R L _ =>
    ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (kacProfile K R L) β) g))
      ∂stdGaussian (Torus d L × Torus d L)) _ (fun _ => 0) _ ?_ ?_
  · filter_upwards [hℒ] with R hR
    obtain ⟨L, hL, h1, h2⟩ := hR.lim
    exact ⟨L, hL, h1, h2 Ψ⟩
  · intro L _ R hR hLR _
    obtain ⟨ℒ₁, hp₁, hq₁, -, hlim⟩ :=
      theorem_1_3_b hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG hY
    rw [← huniq ℒ₁ hp₁ hq₁]
    exact hlim Ψ

end Spins

end Corollary15

end KacSpinGlass
