-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityLimitIdent
public import KacSpinGlass.Limit.TypedSystemLaw

/-!
# The two typed arrays: their law does not change when labels are flipped

* `signArr e R`: the array `R` with the entries multiplied by the signs `spin (e l)` of both labels.
* `typedMoment_flipRep`: the finite systems do not change when replicas are reversed, since the
  Hamiltonian is even.
* `tarr_ext`: finite blocks determine the law of a pair of typed arrays.
* `tsysLaw_flip`: in the limit system the law of `(X, U)` does not change under `signArr e`, for
  every choice `e` of signs.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

/-! ## Signs -/

section Signs

/-- The entries multiplied by the signs of their two labels. -/
def signArr (e : TLabel → Bool) (R : TArr) : TArr :=
  fun l l' => spin (e l) * spin (e l') * R l l'

/-- The same signs for both arrays. -/
def signPair (e : TLabel → Bool) (R : TArr × TArr) : TArr × TArr :=
  (signArr e R.1, signArr e R.2)

theorem abs_spin_eq_one (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

theorem spin_sq_eq_one (b : Bool) : spin b ^ 2 = 1 := by cases b <;> simp [spin]

theorem measurable_spin : Measurable spin := measurable_of_countable _

theorem signArr_signArr (e : TLabel → Bool) (R : TArr) : signArr e (signArr e R) = R := by
  funext l l'
  unfold signArr
  linear_combination (spin (e l') * spin (e l') * R l l') * spin_mul_self (e l) +
    R l l' * spin_mul_self (e l')

theorem signPair_signPair (e : TLabel → Bool) (R : TArr × TArr) :
    signPair e (signPair e R) = R := by
  unfold signPair
  simp only [signArr_signArr]

theorem abs_signArr (e : TLabel → Bool) (R : TArr) (l l' : TLabel) :
    |signArr e R l l'| = |R l l'| := by
  rw [signArr, abs_mul, abs_mul, abs_spin_eq_one, abs_spin_eq_one, one_mul, one_mul]

theorem measurable_signArr_joint :
    Measurable fun p : (TLabel → Bool) × TArr => signArr p.1 p.2 := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun l' => ?_
  unfold signArr
  exact ((measurable_spin.comp (by fun_prop)).mul (measurable_spin.comp (by fun_prop))).mul
    (by fun_prop)

theorem measurable_signPair_joint :
    Measurable fun p : (TLabel → Bool) × (TArr × TArr) => signPair p.1 p.2 :=
  (measurable_signArr_joint.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_signArr_joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurable_signPair (e : TLabel → Bool) : Measurable (signPair e) :=
  measurable_signPair_joint.comp measurable_prodMk_left

end Signs

/-! ## Finite volume -/

section Finite

theorem bondHam_even {Λ : Type} [Fintype Λ] (W : Λ → Λ → ℝ) (b : ℝ) (g : Λ × Λ → ℝ)
    (σ : Λ → Bool) :
    gaussHam (bondCoeff W b) g (fun x => !σ x) = gaussHam (bondCoeff W b) g σ := by
  unfold gaussHam bondCoeff
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [spin_not]
  ring

theorem typedAvg_flipRep {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    {H : ι → (S → Bool) → ℝ} (hH : ∀ i σ, H i (fun x => !σ x) = H i σ) (s : ι → Bool)
    (f : (ι → S → Bool) → ℝ) : typedAvg H (fun σ => f (flipRep s σ)) = typedAvg H f := by
  let e : (ι → S → Bool) ≃ (ι → S → Bool) :=
    ⟨flipRep s, flipRep s, flipRep_flipRep s, flipRep_flipRep s⟩
  have h1 (σ : ι → S → Bool) (a : ι) : H a (flipRep s σ a) = H a (σ a) := by
    unfold flipRep
    cases s a
    · simpa using hH a (σ a)
    · simp
  unfold typedAvg
  congr 1
  rw [← e.sum_comp fun σ => (∏ a, Real.exp (H a (σ a))) * f σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = (∏ a, Real.exp (H a (flipRep s σ a))) * f (flipRep s σ)
  simp_rw [h1]

/-- Reversing some replicas does not change the moments. -/
theorem typedMoment_flipRep {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι]
    (W : Λ → Λ → ℝ) (b : ι → ℝ) (s : ι → Bool) (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => f (flipRep s σ)) = typedMoment W b f := by
  unfold typedMoment
  simp_rw [typedAvg_flipRep (fun i => bondHam_even W (b i) _) s f]

theorem fieldMatrix_flipRep {Λ ι : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) (x : Λ)
    (s : ι → Bool) (σ : ι → Λ → Bool) (i j : ι) :
    fieldMatrix J x (flipRep s σ) i j = spin (s i) * spin (s j) * fieldMatrix J x σ i j := by
  unfold fieldMatrix jOverlap
  simp_rw [spin_flipRep]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The signs of the labels of a block. -/
def signBlock {n : ℕ} (s : Bool × Fin n → Bool)
    (R : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ)) :
    (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) :=
  (fun l l' => spin (s l) * spin (s l') * R.1 l l', fun l l' => spin (s l) * spin (s l') * R.2 l l')

theorem continuous_signBlock {n : ℕ} (s : Bool × Fin n → Bool) : Continuous (signBlock s) := by
  unfold signBlock
  fun_prop

theorem typedWindow_flip {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)]
    [∀ k, DecidableEq (Λ k)] (β : Bool → ℝ) (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k))
    (x : ∀ k, Λ k) {n : ℕ} (s : Bool × Fin n → Bool)
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ) (k : ℕ) :
    typedWindow β J D x n ∅ (fun R => T (signBlock s R)) k = typedWindow β J D x n ∅ T k := by
  unfold typedWindow
  simp only [Finset.prod_empty, mul_one]
  rw [← typedMoment_flipRep _ _ s fun σ =>
    T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ)]
  have h (σ : Bool × Fin n → Λ k → Bool) :
      signBlock s (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) =
        (fieldMatrix (J k) (x k) (flipRep s σ), overlapMatrix (D k) (flipRep s σ)) := by
    refine Prod.ext ?_ ?_
    · funext l l'
      exact (fieldMatrix_flipRep _ _ s σ l l').symm
    · funext l l'
      exact (overlapMatrix_flipRep _ s σ l l').symm
  simp_rw [h]

end Finite

/-! ## Finite blocks determine the law -/

section Blocks

/-- The typed array that is `M` on the block of the labels `(a, i)`, `i < n`, and `0` elsewhere. -/
def tunblock (n : ℕ) (M : Bool × Fin n → Bool × Fin n → ℝ) : TArr := fun l l' =>
  if h : l.2 < n ∧ l'.2 < n then M (l.1, ⟨l.2, h.1⟩) (l'.1, ⟨l'.2, h.2⟩) else 0

theorem continuous_tunblock (n : ℕ) : Continuous (tunblock n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold tunblock
  split_ifs <;> fun_prop

theorem continuous_tblock (n : ℕ) : Continuous (tblock n) := by
  unfold tblock
  fun_prop

theorem tendsto_tunblock (R : TArr) :
    Tendsto (fun n => tunblock n (tblock n R)) atTop (𝓝 R) := by
  refine tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun l' => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max l.2 l'.2)] with n hn
  simp [tunblock, tblock, (le_max_left l.2 l'.2).trans_lt hn, (le_max_right l.2 l'.2).trans_lt hn]

/-- The blocks of both arrays. -/
def tblocks (n : ℕ) (R : TArr × TArr) :
    (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) :=
  (tblock n R.1, tblock n R.2)

theorem continuous_tblocks (n : ℕ) : Continuous (tblocks n) :=
  ((continuous_tblock n).comp continuous_fst).prodMk ((continuous_tblock n).comp continuous_snd)

theorem tendsto_integral_tblocks (μ : Measure (TArr × TArr)) [IsFiniteMeasure μ]
    (F : (TArr × TArr) →ᵇ ℝ) :
    Tendsto (fun n => ∫ R, F (tunblock n (tblocks n R).1, tunblock n (tblocks n R).2) ∂μ) atTop
      (𝓝 (∫ R, F R ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun R => F.norm_coe_le_norm _)
    (ae_of_all _ fun R => ?_)
  · exact (F.continuous.comp (((continuous_tunblock n).comp
      (continuous_fst.comp (continuous_tblocks n))).prodMk ((continuous_tunblock n).comp
        (continuous_snd.comp (continuous_tblocks n))))).measurable.aestronglyMeasurable
  · exact (F.continuous.tendsto R).comp
      ((tendsto_tunblock R.1).prodMk_nhds (tendsto_tunblock R.2))

/-- **Finite blocks determine the law of a pair of typed arrays.** -/
theorem tarr_ext {μ ν : Measure (TArr × TArr)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ)
      (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ),
      Continuous T → (∃ B, ∀ x, |T x| ≤ B) →
      ∫ R, T (tblocks n R) ∂μ = ∫ R, T (tblocks n R) ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  refine tendsto_nhds_unique (tendsto_integral_tblocks μ F)
    ((tendsto_integral_tblocks ν F).congr fun n => ?_)
  exact (h n (fun M => F (tunblock n M.1, tunblock n M.2)) (F.continuous.comp
    (((continuous_tunblock n).comp continuous_fst).prodMk
      ((continuous_tunblock n).comp continuous_snd))) ⟨‖F‖, fun x => F.norm_coe_le_norm _⟩).symm

end Blocks

/-! ## The limit system -/

section Limit

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem tsys_measurable_tgram {V : Type*}
    [MeasurableSpace V] {f : V → E} (hf : Measurable f) :
    Measurable (tgram f : (ℕ → V × V) → TArr) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun l' => ?_
  unfold tgram
  split_ifs
  · exact measurable_const
  · exact (hf.comp (tsys_measurable_tsample l)).inner (hf.comp (tsys_measurable_tsample l'))

/-- The two arrays of the samples. -/
noncomputable def tgrams (v : ℕ → (E × E) × (E × E)) : TArr × TArr :=
  (tgram Prod.fst v, tgram Prod.snd v)

theorem measurable_tgrams : Measurable (tgrams : (ℕ → (E × E) × (E × E)) → TArr × TArr) :=
  (tsys_measurable_tgram measurable_fst).prodMk (tsys_measurable_tgram measurable_snd)

variable {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {β : Bool → ℝ}
  {z : E → Γ → ℝ} (hz : Measurable fun p : E × Γ => z p.1 p.2)
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ]
  {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}

theorem measurable_tgrams_snd :
    Measurable fun p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) => tgrams p.2 :=
  measurable_tgrams.comp measurable_snd

/-- The mean of a bounded measurable function of both arrays. -/
theorem typedMean_tgrams {Φ : TArr × TArr → ℝ} (hΦ : Measurable Φ) (hB : ∃ B, ∀ R, |Φ R| ≤ B) :
    typedMean β G Q₀ γ z (fun _ v => Φ (tgram Prod.fst v, tgram Prod.snd v)) =
      ∫ R, Φ R ∂(tsysLaw G β z hz Q₀ γ).map fun p => tgrams p.2 := by
  obtain ⟨B, hB⟩ := hB
  rw [integral_map measurable_tgrams_snd.aemeasurable hΦ.aestronglyMeasurable]
  exact typedMean_eq_integral G β z hz Q₀ γ (f := fun _ v => Φ (tgrams v))
    (Integrable.of_bound (hΦ.comp measurable_tgrams_snd).aestronglyMeasurable B
      (ae_of_all _ fun p => hB _))

/-- **The law of both arrays does not change when labels are flipped.** -/
theorem tsysLaw_flip (hlim : IsTypedLimit β J D x G Q₀ γ z) (e : TLabel → Bool) :
    ((tsysLaw G β z hz Q₀ γ).map fun p => tgrams p.2).map (signPair e) =
      (tsysLaw G β z hz Q₀ γ).map fun p => tgrams p.2 := by
  refine tarr_ext fun n T hT hB => ?_
  have hTm : Measurable fun R => T (tblocks n R) := (hT.comp (continuous_tblocks n)).measurable
  obtain ⟨B, hB⟩ := hB
  let s : Bool × Fin n → Bool := fun l => e (l.1, l.2)
  rw [integral_map (measurable_signPair e).aemeasurable hTm.aestronglyMeasurable,
    ← typedMean_tgrams hz hTm ⟨B, fun R => hB _⟩,
    ← typedMean_tgrams (Φ := fun R => T (tblocks n (signPair e R))) hz
      (hTm.comp (measurable_signPair e)) ⟨B, fun R => hB _⟩]
  have h1 := hlim n ∅ (fun R => T (signBlock s R)) (hT.comp (continuous_signBlock s))
  have h2 := hlim n ∅ T hT
  simp only [Finset.prod_empty, mul_one] at h1 h2
  exact tendsto_nhds_unique (h1.congr fun k => typedWindow_flip β J D x s T k) h2

end Limit

end KacSpinGlass.Limit
