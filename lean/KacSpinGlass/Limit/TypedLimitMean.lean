-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedLimitField
public import KacSpinGlass.Limit.TypedLimitWindow

/-!
# Many auxiliary replicas under a pair of random laws

For a pair of random laws `G a` of pairs of vectors in the unit ball, the mean over the displayed
and auxiliary vectors of `T · typedGauss m A (b_i b_j corr_ij)` converges, for `m → ∞`, to
`typedMean` of `T ∏_{l ∈ A} typedMag` (`tlim_gram_tendsto`). The normalizations `Z_l` are dominated
by means of weights of a larger inverse temperature, which are integrable over the environment and
the field (`tlim_bound_integrable`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## The scaled field -/

section Scale

variable {Γ E : Type*} [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {γ : Measure Γ} {z : E → Γ → ℝ}

/-- `β z` is a Gaussian field with covariance `β² ⟪v, w⟫`. -/
theorem IsGaussField.tlim_scale (hz : IsGaussField 1 γ z) (β : ℝ) :
    IsGaussField β γ fun v g => β * z v g where
  prob := hz.prob
  meas := hz.meas.const_mul β
  charFun n v t := by
    have h := hz.charFun n v fun j => t j * β
    have h1 : ∑ j, (t j * β) • v j = β • ∑ j, t j • v j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow, one_mul] at h
    simp only [← mul_assoc]
    exact h
  approx := by
    obtain ⟨Y', h1, h2, h3, h4⟩ := hz.approx
    have h5 (m : ℕ) (v : E) : ∫ g, (β * Y' m v g - β * z v g) ^ 2 ∂γ =
        β ^ 2 * ∫ g, (Y' m v g - z v g) ^ 2 ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g => by simp only; ring)
    refine ⟨fun m v g => β * Y' m v g, fun m => (h1 m).const_mul β,
      fun m g => (h2 m g).const_mul β, fun m v => ?_, fun v => ?_⟩
    · have h6 := h3 m v
      rw [one_pow, one_mul] at h6
      rw [h5]
      exact mul_le_mul_of_nonneg_left h6 (sq_nonneg β)
    · simp_rw [h5]
      simpa using (h4 v).const_mul (β ^ 2)

end Scale

/-- A product of nonnegative numbers is at most `1` plus the sum of their powers. -/
theorem tlim_prod_le {ι : Type} [Fintype ι] {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ 1 + ∑ i, x i ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have h1 : ∏ i, x i ≤ x j ^ Fintype.card ι := by
    calc ∏ i, x i ≤ ∏ _i : ι, x j :=
          Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hj i (Finset.mem_univ i)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  have h2 := Finset.single_le_sum (f := fun i => x i ^ Fintype.card ι)
    (fun i _ => pow_nonneg (h0 i) _) (Finset.mem_univ j)
  linarith

/-! ## The normalizations under a random law -/

section Norm

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {γ : Measure Γ} {z : E → Γ → ℝ}
  (G : Kernel Ω₀ (E × E)) [IsMarkovKernel G] (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀]

theorem tlim_measurable_radial (c : ℝ) : Measurable fun v : E => radial c v :=
  (isTiltWeight_radial (E := E) c).meas

omit [IsMarkovKernel G] in
/-- A weight of the first coordinate as a weight for its marginal. -/
theorem tlim_weight_fst (hz : IsGaussField 1 γ z) (c : ℝ) (ω : Ω₀) (g : Γ) :
    (Integrable (tlimWeight c fun v => z v g) (G ω) ↔
        Integrable (fun v => radial c v * Real.cosh (c * z v g)) (G.fst ω)) ∧
      ∫ v, tlimWeight c (fun v => z v g) v ∂G ω =
        tiltZ (G.fst ω) (radial c) fun v => c * z v g := by
  have hm : Measurable fun v : E => radial c v * Real.cosh (c * z v g) :=
    (tlim_measurable_radial c).mul (Real.measurable_cosh.comp
      ((hz.meas.comp measurable_prodMk_right).const_mul c))
  rw [Kernel.fst_apply]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable]
    rfl
  · rw [tiltZ, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    rfl

/-- For almost every environment and field the weight is integrable. -/
theorem tlim_weight_ae (hz : IsGaussField 1 γ z) (c : ℝ) :
    ∀ᵐ q ∂(Q₀.prod γ), Integrable (tlimWeight c fun v => z v q.2) (G q.1) := by
  filter_upwards [field_weight_ae G.fst Q₀ (hz.tlim_scale c) 1] with q hq
  rw [fieldWeight_one] at hq
  exact (tlim_weight_fst G hz c q.1 q.2).1.mpr hq

/-- The mean of the weight at `N` times the inverse temperature. -/
noncomputable def tlimMajor (N : ℕ) (c : ℝ) (z : E → Γ → ℝ) (q : Ω₀ × Γ) : ℝ :=
  2 * ∫ v, fieldWeight c N (fun v g => c * z v g) q.2 v ∂G.fst q.1

theorem tlim_major_integrable (hz : IsGaussField 1 γ z) (N : ℕ) (c : ℝ) :
    Integrable (tlimMajor G N c z) (Q₀.prod γ) :=
  (field_weight_integrable G.fst Q₀ (hz.tlim_scale c) N).const_mul 2

theorem tlim_norm_pow_le (hz : IsGaussField 1 γ z) (hG : ∀ ω, ∀ᵐ w ∂G ω, ‖w.1‖ ≤ 1) (N : ℕ)
    (c : ℝ) : ∀ᵐ q ∂(Q₀.prod γ),
      (∫ v, tlimWeight c (fun v => z v q.2) v ∂G q.1) ^ N ≤ tlimMajor G N c z q := by
  filter_upwards [field_weight_ae G.fst Q₀ (hz.tlim_scale c) 1,
    field_weight_ae G.fst Q₀ (hz.tlim_scale c) N] with q h1 h2
  rw [fieldWeight_one] at h1
  rw [(tlim_weight_fst G hz c q.1 q.2).2]
  have hb : ∀ᵐ v ∂G.fst q.1, ‖v‖ ≤ 1 := by
    rw [Kernel.fst_apply]
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr (hG q.1)
  exact tiltZ_pow_le ((hz.meas.comp measurable_prodMk_right).const_mul c) hb h1 N h2

end Norm

/-! ## The limit in the number of auxiliary replicas -/

section Limit

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {γ : Measure Γ} {z : E → Γ → ℝ}
  (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)] (Q₀ : Measure Ω₀)
  [IsProbabilityMeasure Q₀] (β : Bool → ℝ) {n : ℕ} (A : Finset (Bool × Fin n))
  {T : (Bool × Fin n → E × E) → ℝ} {B : ℝ}

/-- `tlimAux` for the environment and the field `q`. -/
noncomputable def tlimEnv (m : ℕ) (A : Finset (Bool × Fin n)) (T : (Bool × Fin n → E × E) → ℝ)
    (z : E → Γ → ℝ) (q : Ω₀ × Γ) : ℝ :=
  tlimAux m A T (fun l => β l.1) (fun l => G l.1 q.1) fun v => z v q.2

theorem tlim_measurable_env (hz : IsGaussField 1 γ z) (hT : Measurable T) (m : ℕ) :
    StronglyMeasurable (tlimEnv G β m A T z) := by
  let κ : Bool → Kernel Ω₀ ((E × E) × ℝ) := fun a => G a ×ₖ Kernel.const Ω₀ (gaussianReal 0 1)
  have hκ (a : Bool) (ω : Ω₀) : κ a ω = (G a ω).prod (gaussianReal 0 1) := by
    simp only [κ, Kernel.prod_apply, Kernel.const_apply]
  let F : ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m → (E × E) × ℝ) → Γ → ℝ := fun p g =>
    tlimFun m A T (fun l => β l.1) z (fun i => (p i).1) g fun i => (p i).2
  have hF : Measurable fun p : (Ω₀ × Γ) × (ℕ → ((E × E) × ℝ) × ((E × E) × ℝ)) =>
      F (fun i => tsample p.2 (tlimIdx n m i)) p.1.2 := by
    have hs (i) : Measurable fun p : (Ω₀ × Γ) × (ℕ → ((E × E) × ℝ) × ((E × E) × ℝ)) =>
        tsample p.2 (tlimIdx n m i) := (tlim_measurable_tsample _).comp measurable_snd
    exact tlim_measurable_fun A hz hT m (Measurable.of_eval fun i => (hs i).fst) (by fun_prop)
      (Measurable.of_eval fun i => (hs i).snd)
  have h1 := hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := (iidKernel (tlimPairKer κ)).comap Prod.fst measurable_fst)
  have h3 : tlimEnv G β m A T z = fun q => ∫ v : ℕ → ((E × E) × ℝ) × ((E × E) × ℝ),
      F (fun i => tsample v (tlimIdx n m i)) q.2 ∂(iidKernel (tlimPairKer κ) q.1) := by
    refine funext fun q => ?_
    have hF' : Measurable fun p : (Bool × Fin n) ⊕ (Bool × Fin n) × Fin m → (E × E) × ℝ =>
        F p q.2 :=
      tlim_measurable_fun A hz hT m (by fun_prop) measurable_const (by fun_prop)
    have h2 := tlim_integral_inj (fun a => κ a q.1) (tlimIdx_injective n m) hF'.aestronglyMeasurable
    rw [← tlim_pairKer_apply κ q.1] at h2
    refine Eq.trans ?_ h2.symm
    have h4 : (fun i => κ (tlimIdx n m i).1 q.1) = fun i =>
        (G (tlimOwner m i).1 q.1).prod (gaussianReal 0 1) := by
      funext i
      rw [hκ]
      rcases i with i | i <;> rfl
    simp only [h4]
    rfl
  rw [h3]
  exact h1

/-- A bound for all numbers of auxiliary replicas. -/
noncomputable def tlimBound (B : ℝ) (n : ℕ) (z : E → Γ → ℝ) (q : Ω₀ × Γ) : ℝ :=
  B * (1 + ∑ l : Bool × Fin n, tlimMajor (G l.1) (Fintype.card (Bool × Fin n)) (β l.1) z q)

theorem tlim_bound_integrable (hz : IsGaussField 1 γ z) :
    Integrable (tlimBound G β B n z) (Q₀.prod γ) := by
  have := hz.prob
  exact ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun l _ =>
    tlim_major_integrable (G l.1) Q₀ hz _ (β l.1))).const_mul B

theorem tlim_env_le (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) :
    ∀ᵐ q ∂(Q₀.prod γ), ∀ m, ‖tlimEnv G β m A T z q‖ ≤ tlimBound G β B n z q := by
  have h1 := ae_all_iff.mpr fun l : Bool × Fin n => tlim_weight_ae (G l.1) Q₀ hz (β l.1)
  have h2 := ae_all_iff.mpr fun l : Bool × Fin n => tlim_norm_pow_le (G l.1) Q₀ hz (hG l.1)
    (Fintype.card (Bool × Fin n)) (β l.1)
  filter_upwards [h1, h2] with q h1 h2 m
  refine (tlimAux_abs_le A (hz.meas.comp measurable_prodMk_right) (fun l => hG l.1 q.1) h1 hB0 hB
    m).trans (mul_le_mul_of_nonneg_left ?_ hB0)
  exact (tlim_prod_le fun l => integral_nonneg fun v => (tlimWeight_pos v).le).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun l _ => h2 l))

theorem tlim_env_integrable (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    Integrable (tlimEnv G β m A T z) (Q₀.prod γ) :=
  Integrable.mono' (tlim_bound_integrable G Q₀ β hz)
    (tlim_measurable_env G β A hz hT m).aestronglyMeasurable
    ((tlim_env_le G Q₀ β A hz hG hB0 hB).mono fun _ h => h m)

/-- The mean of the Gaussian average over the vectors is the mean of `tlimEnv` over the environment
and the field. -/
theorem tlim_mean_eq (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) (m : ℕ) :
    ∫ ω, ∫ w, T (fun a => w (.inl a)) * typedGauss m A
        (tlimScale (auxBeta (fun l => β l.1) m) (corr fun i => (w i).1))
        ∂(Measure.pi fun i : (Bool × Fin n) ⊕ (Bool × Fin n) × Fin m =>
          G (tlimOwner m i).1 ω) ∂Q₀ =
      ∫ q, tlimEnv G β m A T z q ∂(Q₀.prod γ) := by
  have := hz.prob
  rw [integral_prod _ (tlim_env_integrable G Q₀ β A hz hG hT hB0 hB m)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact tlim_gauss_mean (μ := fun l : Bool × Fin n => G l.1 ω) (b := fun l => β l.1) A hz
    (fun l => hG l.1 ω) hT hB0 hB m

/-- **Many auxiliary replicas under a pair of random laws.** -/
theorem tlim_mean_tendsto (hz : IsGaussField 1 γ z) (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hT : Measurable T) (hB0 : 0 ≤ B) (hB : ∀ v, |T v| ≤ B) :
    Tendsto (fun m => ∫ ω, ∫ w, T (fun a => w (.inl a)) * typedGauss m A
        (tlimScale (auxBeta (fun l => β l.1) m) (corr fun i => (w i).1))
        ∂(Measure.pi fun i : (Bool × Fin n) ⊕ (Bool × Fin n) × Fin m =>
          G (tlimOwner m i).1 ω) ∂Q₀) atTop
      (𝓝 (∫ q, ∫ v, T v * ∏ a ∈ A, Real.tanh (β a.1 * z (v a).1 q.2)
        ∂(Measure.pi fun a : Bool × Fin n => typedTilt (G a.1) (β a.1) z q) ∂(Q₀.prod γ))) := by
  simp_rw [tlim_mean_eq G Q₀ β A hz hG hT hB0 hB]
  refine tendsto_integral_of_dominated_convergence (tlimBound G β B n z)
    (fun m => (tlim_measurable_env G β A hz hT m).aestronglyMeasurable)
    (tlim_bound_integrable G Q₀ β hz)
    (fun m => (tlim_env_le G Q₀ β A hz hG hB0 hB).mono fun _ h => h m) ?_
  filter_upwards [ae_all_iff.mpr fun l : Bool × Fin n =>
    tlim_weight_ae (G l.1) Q₀ hz (β l.1)] with q h1
  exact tlimAux_tendsto A (hz.meas.comp measurable_prodMk_right) (fun l => hG l.1 q.1) h1 hT hB

end Limit

/-! ## Test functions of the two arrays of the samples -/

section Gram

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {γ : Measure Γ} {z : E → Γ → ℝ}
  (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)] (Q₀ : Measure Ω₀)
  [IsProbabilityMeasure Q₀] (β : Bool → ℝ) {n : ℕ} (A : Finset (Bool × Fin n))

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gram array of labels that are all different. -/
theorem tlim_tgram_corr {κ : Type} {V : Type*} [DecidableEq κ] {e : κ → TLabel}
    (he : Function.Injective e) (f : V → E) (v : ℕ → V × V) :
    (fun i j => tgram f v (e i) (e j)) = corr fun i => f (tsample v (e i)) := by
  funext i j
  simp only [tgram, corr, he.eq_iff]

/-- The two arrays of vectors. -/
noncomputable def tlimCorr {κ : Type} [DecidableEq κ] (w : κ → E × E) :
    (κ → κ → ℝ) × (κ → κ → ℝ) := (corr fun i => (w i).1, corr fun i => (w i).2)

theorem tlim_measurable_corr {κ : Type} [DecidableEq κ] :
    Measurable (tlimCorr : (κ → E × E) → (κ → κ → ℝ) × (κ → κ → ℝ)) :=
  (measurable_corr.comp (f := fun (w : κ → E × E) i => (w i).1) (by fun_prop)).prodMk
    (measurable_corr.comp (f := fun (w : κ → E × E) i => (w i).2) (by fun_prop))

/-- The labels of the displayed replicas. -/
def tlimLab (n : ℕ) (l : Bool × Fin n) : TLabel := (l.1, (l.2 : ℕ))

theorem tlimLab_injective (n : ℕ) : Function.Injective (tlimLab n) := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
  exact congrArg _ (Fin.ext h2)

omit [IsProbabilityMeasure Q₀] in
/-- `typedMean` of an observable of the displayed labels, as an integral over their samples. -/
theorem tlim_typedMean_eq (hz : IsGaussField 1 γ z)
    {T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT : Continuous T) :
    typedMean β G Q₀ γ z (fun q v => T (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v)) *
        ∏ l ∈ A, typedMag β z q v (l.1, l.2)) =
      ∫ q, ∫ v, T (tlimCorr v) * ∏ a ∈ A, Real.tanh (β a.1 * z (v a).1 q.2)
        ∂(Measure.pi fun a : Bool × Fin n => typedTilt (G a.1) (β a.1) z q) ∂(Q₀.prod γ) := by
  unfold typedMean
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hp (a : Bool) : IsProbabilityMeasure (typedTilt (G a) (β a) z q) :=
    tlim_tiltBy_prob (μ := G a q.1) (w := typedWeight (β a) z q.2) fun v =>
      tlimWeight_pos (b := β a) (y := fun v => z v q.2) v
  have hf : Measurable fun v : Bool × Fin n → E × E =>
      T (tlimCorr v) * ∏ a ∈ A, Real.tanh (β a.1 * z (v a).1 q.2) := by
    refine (hT.measurable.comp tlim_measurable_corr).mul
      (Finset.measurable_fun_prod _ fun a _ => ?_)
    exact continuous_tanh_real.measurable.comp ((hz.meas.comp
      (((measurable_pi_apply a).fst).prodMk measurable_const)).const_mul _)
  have h1 := tlim_integral_inj (fun a => typedTilt (G a) (β a) z q) (tlimLab_injective n)
    hf.aestronglyMeasurable
  refine Eq.trans ?_ h1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h2 : (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v)) =
      tlimCorr fun i => tsample v (tlimLab n i) :=
    Prod.ext (tlim_tgram_corr (tlimLab_injective n) Prod.fst v)
      (tlim_tgram_corr (tlimLab_injective n) Prod.snd v)
  simp only [h2]
  rfl

/-- **Many auxiliary replicas**, for the test functions of the two arrays of the samples. -/
theorem tlim_gram_tendsto (hz : IsGaussField 1 γ z)
    (hG : ∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1)
    {T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ}
    (hT : Continuous T) {B : ℝ} (hB : ∀ P, |T P| ≤ B)
    (F : ∀ m, TwoArr ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →ᵇ ℝ)
    (hF : ∀ m P, P.1 ∈ corrSet ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →
      P.2 ∈ corrSet ((Bool × Fin n) ⊕ (Bool × Fin n) × Fin m) →
        F m P = tlimTest (fun l => β l.1) m A T P) :
    Tendsto (fun m => ∫ ω, ∫ v, F m (tlimSub (tlimIdx n m) (tgram Prod.fst v, tgram Prod.snd v))
        ∂(Measure.infinitePi fun _ : ℕ => (G false ω).prod (G true ω)) ∂Q₀) atTop
      (𝓝 (typedMean β G Q₀ γ z fun q v =>
        T (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v)) *
          ∏ l ∈ A, typedMag β z q v (l.1, l.2))) := by
  rw [tlim_typedMean_eq G Q₀ β A hz hT]
  refine (tlim_mean_tendsto G Q₀ β A hz (fun a ω => (hG a ω).mono fun _ h => h.1)
    (T := fun v => T (tlimCorr v)) (hT.measurable.comp tlim_measurable_corr)
    ((abs_nonneg _).trans (hB 0)) fun v => hB _).congr fun m => ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h1 := tlim_integral_inj (fun a => G a ω) (tlimIdx_injective n m)
    (f := fun w => F m (tlimCorr w))
    ((F m).continuous.measurable.comp tlim_measurable_corr).aestronglyMeasurable
  have h2 (v : ℕ → (E × E) × (E × E)) : tlimSub (tlimIdx n m) (tgram Prod.fst v, tgram Prod.snd v) =
      tlimCorr fun i => tsample v (tlimIdx n m i) :=
    Prod.ext (tlim_tgram_corr (tlimIdx_injective n m) Prod.fst v)
      (tlim_tgram_corr (tlimIdx_injective n m) Prod.snd v)
  simp only [h2]
  refine Eq.trans ?_ h1.symm
  have h3 : (fun i => G (tlimIdx n m i).1 ω) = fun i => G (tlimOwner m i).1 ω := by
    funext i
    rcases i with i | i <;> rfl
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [tlim_ae_pi fun i : (Bool × Fin n) ⊕ (Bool × Fin n) × Fin m =>
    hG (tlimOwner m i).1 ω] with w hw
  rw [hF m _ (corr_mem fun i => (hw i).1) (corr_mem fun i => (hw i).2), tlimTest]
  congr 2
  refine Prod.ext ?_ ?_ <;> funext a a' <;> simp only [tlimCorr, tlimDisp, corr, Sum.inl.injEq]

end Gram

end KacSpinGlass.Limit
