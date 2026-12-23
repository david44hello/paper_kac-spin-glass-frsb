-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Paper.Theorem12
public import KacSpinGlass.Limit.VolumeLaw
public import KacSpinGlass.Limit.WindowSpins

/-!
# Theorem 1.3: the limiting quenched local spin laws and the infinite-volume Gibbs law
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit KacSpinGlass.General
open scoped NNReal BoundedContinuousFunction

section Theorem13
/-! In this section `d ≥ 1`, `K` is an admissible profile, `β > 1`, `0 < c < a(d)/12`, `R n → ∞` and
`L n / R n ^ (1 + c) → ∞`. The windows are cubes whose sides tend to infinity, and the windows and the sites
lie inside one cube of side `O(R n ^ (1 + c))`. The cited theorems are hypotheses. -/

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
-- the sequence of tori
variable (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
  (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
-- a directing measure of the limit array and a Gaussian field with covariance `β² ⟪v, w⟫`
variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  (hG : IsDirectingMeasure μ Q₀ G) {γ : Measure Γ} {Y : E → Γ → ℝ} (hY : IsGaussField β γ Y)

include hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop hR hLR

/-- Every directing measure of the limit array lives on the sphere of radius `√q_β`. The statement
is about `β` and `μ_β` only; `K`, `L` and `R` are used only in the proof. -/
theorem directing_sphere (hG : IsDirectingMeasure μ Q₀ G) :
    ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = topPoint μ := by
  obtain ⟨Ω₁, _, Q₁, _, G₁, _, hsph, hdir⟩ :=
    theorem_1_2_directing hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR
  exact sphere_of_arrayLaw (hdir.trans hG.symm) hsph

/-- The norms of the vectors of a directing measure are at most `1`. -/
theorem directing_ball (hG : IsDirectingMeasure μ Q₀ G) : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1 := by
  filter_upwards [directing_sphere hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG]
    with ω hω
  filter_upwards [hω] with v hv
  exact (sq_le_one_iff₀ (norm_nonneg v)).1 (hv.trans_le (hLop.lopattoSupport).1.2.le)

/-- **The definitions of the quenched spin law and of the reweighted law are used in their proper
case only**: for almost every value of the directing measure and of the `m` fields the fields are
measurable and the weight `∏_r cosh(Y_r(v))` is integrable. The statement is about `β` and `μ_β`
only; `K`, `L` and `R` are used only in the proof. -/
theorem theorem_1_3_weights (hG : IsDirectingMeasure μ Q₀ G) (hY : IsGaussField β γ Y) (m : ℕ) :
    ∀ᵐ q ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)),
      (∀ r : Fin m, AEMeasurable (fun v => Y v (q.2 r)) (G q.1)) ∧
        Integrable (coshWeight fun r v => Y v (q.2 r)) (G q.1) := by
  have hball := directing_ball hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG
  filter_upwards [ae_integrable_coshWeight_env (m := m) hball hY] with q hq
  exact ⟨fun r => (hY.meas.comp (measurable_id.prodMk measurable_const)).aemeasurable, hq⟩

include hG hY

/-- The joint moments at `m` distinct sites of the large cube at `0`. -/
theorem joint_sites_cube {A₁ : ℝ} (hA₁ : 0 < A₁) {m : ℕ} (y : ∀ n, Fin m → Torus d (L n))
    (hy : ∀ᶠ n in atTop, Function.Injective (y n))
    (hyD : ∀ᶠ n in atTop, ∀ r, y n r ∈ cube 0 ⌊A₁ * R n ^ (1 + c)⌋₊) (n : ℕ)
    (A : Fin m → Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun N => kacMoment (kacProfile K (R N) (L N)) β (Fin n) fun σ =>
        T (overlapMatrix (cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) σ) *
          ∏ r, ∏ a ∈ A r, spin (σ a (y N r))) atTop (𝓝 (sitesLimit Q₀ G γ Y n A T)) := by
  have hsph := directing_sphere hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG
  obtain ⟨Cβ, hAL⟩ := hAL
  have hp := hμ.prob
  obtain ⟨nu, pair, C, hscal⟩ :=
    exists_scalarInput_flow (one_pos.trans hβ) hμ hX h53 h54 hLop.lopattoSupport
  have hin := sec_4_3_inputs_proof window_sync_closed deviation_closed energy_closed hd hK hβ hc hca
    Cβ hAL (∫ q, q ^ 2 ∂μ) hB1 _ (skDeviationBound_of_lemma34 h34) L R hR hLR A₁ hA₁
  have hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1,
      oneGroup k a S (coefOne β u P X a S) ∈ groupCons (coefOne β u P X) (coefTwo β u P X) :=
    fun k a ha hak S hS => Or.inl ⟨k, a, S, ha, hak, hS, rfl⟩
  have htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (coefTwo β u P X a b r S) ∈
        groupCons (coefOne β u P X) (coefTwo β u P X) :=
    fun k a b hab hak hbk r S hr hS => Or.inr ⟨k, a, b, r, S, hab, hak, hbk, hr, hS, rfl⟩
  have hc₁ := fun (a : ℕ) (_ : 1 ≤ a) => continuousOn_coefOne hμ.sol hX a
  have hc₂ := fun (a b : ℕ) (_ : 1 ≤ a + b) =>
    continuousOn_coefTwo (covMeasure_ae_mem hμ.supp) hμ.sol hX a b
  have harr : ArraysTo β (fun N x y => kacProfile K (R N) (L N) (x - y))
      (fun N => cube 0 ⌊A₁ * R N ^ (1 + c)⌋₊) μ :=
    fun m T hT => tendsto_cascade hscal rfl hone htwo hc₁ hc₂ hin m hT
  exact BondInputs.joint_sites hscal hone htwo hc₁ hc₂ hG hsph hY (LocalInputs.bondInputs hin) harr
    hy hyD n A T hT

/-- **Theorem 1.3 (a)**: for `m` distinct sites `a n` and `p` growing windows in a common cube of
side `O(R_n^(1+c))`, the pair (law of the spins at the sites, law of the overlap arrays in the
windows) of the random Gibbs measure converges in distribution to the pair (quenched spin law,
quenched array law of the reweighted directing measure). The sites and windows are arbitrary
sequences, so the convergence is uniform over all lists of `m` distinct sites in such cubes. -/
theorem theorem_1_3_a {m : ℕ} (a : ∀ n, Fin m → Torus d (L n))
    (ha : ∀ᶠ n in atTop, Function.Injective (a n)) {p : ℕ} (x : ∀ n, Fin p → Torus d (L n))
    (s : ℕ → Fin p → ℕ) (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n),
      (∀ j, cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) ∧
      ∀ r, a n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (Ψ : ProbabilityMeasure (Fin m → Bool) × ProbabilityMeasure (Fin p → Arr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ g, Ψ
        (localSpinLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g) (a n),
          overlapArrayLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g)
            fun j => cube (x n j) (s n j)) ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop
      (𝓝 (∫ q, Ψ (⟨quenchedSpinLaw (G q.1) fun r v => Y v (q.2 r), inferInstance⟩,
          diagLaw p (vectorArrayLaw (cavityMeasure (G q.1) fun r v => Y v (q.2 r))))
        ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ)))) := by
  have hball := directing_ball hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG
  obtain ⟨Cβ, hAL'⟩ := hAL
  refine tendsto_spinLaw_arrayLaw (μ := μ) hball hY (fun n A T hT => ?_) Ψ
  exact tendsto_windows_spins hd hc L R hR
    (monomial_sync_closed hd hK hβ hc hca Cβ hAL' L R hR hLR)
    (lim := fun n A T => sitesLimit Q₀ G γ Y n A T)
    (fun A₁ hA₁ y hy hyD n A T hT => joint_sites_cube hd hK hβ hc hca hμ hX ⟨Cβ, hAL'⟩ h34 h53 h54
        hB1
      hLop L R hR hLR hG hY hA₁ y hy hyD n A T hT) x s hs a ha A₀ hdiam n A T hT

/-- **Theorem 1.3 (b)**: there is exactly one law of a random probability measure on `{-1,1}^{ℤ^d}`
whose marginals at finitely many distinct sites are the quenched spin laws of (a), and the Gibbs
measures of the Kac model, extended periodically, converge to it in distribution. -/
theorem theorem_1_3_b :
    ∃ ℒ : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ ∧
      HasQuenchedMarginals Q₀ G γ Y ℒ ∧
      (∀ ℒ' : Measure (ProbabilityMeasure ((Fin d → ℤ) → Bool)), IsProbabilityMeasure ℒ' →
        HasQuenchedMarginals Q₀ G γ Y ℒ' → ℒ' = ℒ) ∧
      ∀ Ψ : ProbabilityMeasure ((Fin d → ℤ) → Bool) →ᵇ ℝ,
        Tendsto (fun n => ∫ g, Ψ (periodicLaw (gaussHam (kacCoeff (kacProfile K (R n) (L n)) β) g))
          ∂stdGaussian (Torus d (L n) × Torus d (L n))) atTop (𝓝 (∫ Γ', Ψ Γ' ∂ℒ)) := by
  have hpow : Tendsto (fun n => R n ^ (1 + c)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hR
  have hL : Tendsto L atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop ?_ hLR)
    filter_upwards [hpow.eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) hn
  refine exists_volumeLaw hL fun m a ha Ψ => ?_
  obtain ⟨b, hb⟩ := quenched_bound a
  have hinj : ∀ᶠ n in atTop, Function.Injective fun r => reduceMod d (L n) (a r) := by
    filter_upwards [hL.eventually_gt_atTop (2 * b)] with n hn
    exact quenched_reduceMod_injective a ha b hb (L n) hn
  have hcube : ∀ᶠ n in atTop, ∃ x₀ : Torus d (L n),
      (∀ j : Fin 0, cube ((fun _ => 0 : Fin 0 → Torus d (L n)) j) n ⊆
        cube x₀ ⌊1 * R n ^ (1 + c)⌋₊) ∧
      ∀ r, reduceMod d (L n) (a r) ∈ cube x₀ ⌊1 * R n ^ (1 + c)⌋₊ := by
    filter_upwards [hpow.eventually_ge_atTop ((2 * b + 1 : ℕ) : ℝ)] with n hn
    exact ⟨_, fun j => j.elim0, fun r => quenched_mem_cube (L n) (a r) b _ (hb r)
      (Nat.le_floor (by rwa [one_mul]))⟩
  exact theorem_1_3_a hd hK hβ hc hca hμ hX hAL h34 h53 h54 hB1 hLop L R hR hLR hG hY
    (fun n r => reduceMod d (L n) (a r)) hinj (p := 0) (fun _ _ => 0) (fun n _ => n)
    (fun j => j.elim0) 1 hcube
    (Ψ.compContinuous ⟨Prod.fst, continuous_fst⟩)

end Theorem13

end KacSpinGlass
