-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMoments
public import KacSpinGlass.Limit.TiltTanh
public import KacSpinGlass.Limit.TypedBasic
public import KacSpinGlass.Limit.TypedMomentsGroup

/-!
# Two temperatures: the labels of one type form a cavity limit

The samples of the labels of type `a` are i.i.d. from the reweighted law of the first marginal of
`G a` (`tmom_law_map`), so the limit system of one type is a cavity limit at one temperature
(`tmom_isCavityLimit`), and hence a spin system (`tmom_isSpinSystem`). This gives the second moment
of one magnetization, tested with functions of the array of its type (`tmom_square`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Images of the laws -/

section Image

/-- The reweighting by a function of `f v` and the image under `f`. -/
theorem tmom_tilt_map {V V' : Type*} [MeasurableSpace V] [MeasurableSpace V'] (G : Measure V)
    {f : V → V'} (hf : Measurable f) {a y : V' → ℝ} (ha : Measurable a) (hy : Measurable y) :
    (tiltMeasure G (fun v => a (f v)) fun v => y (f v)).map f = tiltMeasure (G.map f) a y := by
  have hm : Measurable fun v => a v * Real.cosh (y v) := ha.mul (Real.measurable_cosh.comp hy)
  have hi : Integrable (fun v => a v * Real.cosh (y v)) (G.map f) ↔
      Integrable (fun v => a (f v) * Real.cosh (y (f v))) G :=
    integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable
  have hZ : tiltZ (G.map f) a y = tiltZ G (fun v => a (f v)) fun v => y (f v) :=
    integral_map hf.aemeasurable hm.aestronglyMeasurable
  unfold tiltMeasure
  by_cases h : Integrable (fun v => a (f v) * Real.cosh (y (f v))) G
  · rw [ite_eq_left h, ite_eq_left (hi.2 h), hZ]
    ext s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
      setLIntegral_map hs (hm.div_const _).ennreal_ofReal hf]
  · rw [ite_eq_right h, ite_eq_right (hi.not.2 h)]

/-- The image of an i.i.d. sequence under a map of the entries. -/
theorem tmom_iid_map {V V' : Type*} [MeasurableSpace V] [MeasurableSpace V'] (μ : Measure V)
    [IsProbabilityMeasure μ] {f : V → V'} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun v i => f (v i)) =
      Measure.infinitePi fun _ : ℕ => μ.map f := by
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ) (f := fun _ => f) fun _ => hf

theorem tmom_sampleLaw_map {α V V' : Type*} [MeasurableSpace α] [MeasurableSpace V]
    [MeasurableSpace V'] (P : Measure α) [IsProbabilityMeasure P] {κ : Kernel α V}
    [IsMarkovKernel κ] {κ' : Kernel α V'} [IsMarkovKernel κ'] {f : V → V'} (hf : Measurable f)
    (h : ∀ a, (κ a).map f = κ' a) :
    (sampleLaw P κ).map (fun p => (p.1, fun i => f (p.2 i))) = sampleLaw P κ' := by
  have hm : Measurable fun p : α × (ℕ → V) => (p.1, fun i => f (p.2 i)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun K hK => ?_
  rw [lintegral_map hK hm, lintegral_sampleLaw P κ' hK]
  refine (lintegral_sampleLaw P κ (hK.comp hm)).trans (lintegral_congr fun a => ?_)
  have hm' : Measurable fun (v : ℕ → V) i => f (v i) := by fun_prop
  have hK' : Measurable fun v => K (a, v) := hK.comp measurable_prodMk_left
  rw [iidKernel_apply, iidKernel_apply]
  simp_rw [← h]
  rw [← tmom_iid_map (κ a) hf]
  exact (lintegral_map hK' hm').symm

end Image

/-! ## A field with another covariance -/

/-- `β z` has the covariance `β² ⟪v, w⟫`. -/
theorem tmom_gaussField {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Γ] {γ : Measure Γ} {z : E → Γ → ℝ}
    (hz : IsGaussField 1 γ z) (β : ℝ) : IsGaussField β γ fun v g => β * z v g where
  prob := hz.prob
  meas := hz.meas.const_mul β
  charFun n v t := by
    have h1 := hz.charFun n v fun j => t j * β
    have h2 : ∑ j, (t j * β) • v j = β • ∑ j, t j • v j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
    rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow, one_mul] at h1
    simpa only [mul_assoc] using h1
  approx := by
    obtain ⟨Y', h1, h2, h3, h4⟩ := hz.approx
    have h5 (m : ℕ) (v : E) : ∫ g, (β * Y' m v g - β * z v g) ^ 2 ∂γ =
        β ^ 2 * ∫ g, (Y' m v g - z v g) ^ 2 ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g => by ring)
    refine ⟨fun m v g => β * Y' m v g, fun m => (h1 m).const_mul β,
      fun m g => (h2 m g).const_mul β, fun m v => ?_, fun v => ?_⟩
    · rw [h5]
      refine mul_le_mul_of_nonneg_left ((h3 m v).trans_eq ?_) (sq_nonneg β)
      rw [one_pow, one_mul]
    · simp_rw [h5]
      simpa using (h4 v).const_mul (β ^ 2)

/-! ## The samples of one type -/

section OneType

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The first coordinate of the sample of type `a`. -/
def tmomOne {V : Type*} (a : Bool) (w : (V × V) × (V × V)) : V := (if a then w.2 else w.1).1

theorem tmom_measurable_one {V : Type*} [MeasurableSpace V] (a : Bool) :
    Measurable (tmomOne (V := V) a) := by
  cases a
  · exact measurable_fst.comp measurable_fst
  · exact measurable_fst.comp measurable_snd

theorem tmom_sample_one {V : Type*} (a : Bool) (v : ℕ → (V × V) × (V × V)) (i : ℕ) :
    (tsample v (a, i)).1 = tmomOne a (v i) := rfl

omit [MeasurableSpace E] in
/-- The array of one type is the overlap array of the samples. -/
theorem tmom_sameType_eq (a : Bool) (v : ℕ → (E × E) × (E × E)) :
    sameType a (tmomArr v).1 = gram fun i => tmomOne a (v i) := by
  funext i j
  simp only [sameType, tmomArr, tgram, gram, tmom_sample_one, Prod.mk.injEq, true_and]

variable [BorelSpace E] (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) [∀ a, IsMarkovKernel (G a)]
  (Q₀ : Measure Ω₀) (γ : Measure Γ) {z : E → Γ → ℝ}

/-- The random law of the first coordinate, type `a`. -/
noncomputable def tmomFst (a : Bool) : Kernel Ω₀ E := (G a).map Prod.fst

instance (a : Bool) : IsMarkovKernel (tmomFst G a) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tmom_measurable_one_field (hz : Measurable fun p : E × Γ => z p.1 p.2) (a : Bool) :
    Measurable fun p : E × Γ => β a * z p.1 p.2 := hz.const_mul _

theorem tmom_pair_map (hz : Measurable fun p : E × Γ => z p.1 p.2) (a : Bool) (q : Ω₀ × Γ) :
    (tmomPair β G hz q).map (tmomOne a) =
      tiltKernel (tmomFst G a) (radial (β a)) (fun v g => β a * z v g)
        (isTiltWeight_radial (β a)).meas (tmom_measurable_one_field β hz a) q := by
  have h1 : (tmomPair β G hz q).map (tmomOne a) = (tmomKer (G a) (β a) hz q).map Prod.fst := by
    rw [tmomPair, Kernel.prod_apply]
    cases a
    · have h : tmomOne (V := E) false = Prod.fst ∘ Prod.fst := rfl
      rw [h, ← Measure.map_map measurable_fst measurable_fst]
      congr 1
      exact Measure.fst_prod
    · have h : tmomOne (V := E) true = Prod.fst ∘ Prod.snd := rfl
      rw [h, ← Measure.map_map measurable_fst measurable_snd]
      congr 1
      exact Measure.snd_prod
  rw [h1, tiltKernel_apply, tmomFst, Kernel.map_apply _ measurable_fst]
  exact tmom_tilt_map (G a q.1) measurable_fst (isTiltWeight_radial (β a)).meas
    ((hz.comp (measurable_id.prodMk measurable_const)).const_mul (β a))

/-- The environment and the samples of type `a`. -/
def tmomProj (a : Bool) (p : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E))) : (Ω₀ × Γ) × (ℕ → E) :=
  (p.1, fun i => tmomOne a (p.2 i))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tmom_measurable_proj (a : Bool) :
    Measurable (tmomProj a : (Ω₀ × Γ) × (ℕ → (E × E) × (E × E)) → (Ω₀ × Γ) × (ℕ → E)) := by
  have := tmom_measurable_one (V := E) a
  unfold tmomProj
  fun_prop

/-- **The samples of one type have the cavity law** of the first marginal. -/
theorem tmom_law_map [IsProbabilityMeasure Q₀] [IsProbabilityMeasure γ]
    (hz : Measurable fun p : E × Γ => z p.1 p.2) (a : Bool) :
    (tmomLaw β G Q₀ γ hz).map (tmomProj a) =
      cavityLaw (Y := fun v g => β a * z v g) (tmomFst G a) Q₀ γ (isTiltWeight_radial (β a))
        (tmom_measurable_one_field β hz a) := by
  have := isMarkovKernel_tiltKernel (Y := fun v g => β a * z v g) (tmomFst G a)
      (isTiltWeight_radial (β a))
    (tmom_measurable_one_field β hz a)
  exact tmom_sampleLaw_map (Q₀.prod γ) (tmom_measurable_one a) (tmom_pair_map β G hz a)

end OneType

/-! ## The limit system of one type -/

section Cavity

variable {β Q q2 : Bool → ℝ} {μ : Bool → Measure ℝ} {Cons : Bool → Set Construction}
  {c₁ : Bool → ℕ → ℝ → ℝ} {c₂ : Bool → ℕ → ℕ → ℝ → ℝ → ℝ} {nu : Bool → ℝ → Measure ℝ}
  {pair : Bool → ℝ → ℝ → Measure (ℝ × ℝ)} {C : Bool → ℝ → ℝ → ℝ → ℝ}
  {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
  {J : ∀ k, Λ k → ℝ} {D : ∀ k, Finset (Λ k)} {x : ∀ k, Λ k}
  {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Bool → Kernel Ω₀ (E × E)} [∀ a, IsMarkovKernel (G a)] {Q₀ : Measure Ω₀}
  [IsProbabilityMeasure Q₀] {γ : Measure Γ} [IsProbabilityMeasure γ] {z : E → Γ → ℝ}

/-- The labels of type `a` in a block. -/
def tmomRow (a : Bool) (n : ℕ) : Fin n ↪ Bool × Fin n :=
  ⟨fun i => (a, i), fun _ _ hij => congrArg Prod.snd hij⟩

/-- The window moment of the labels of one type is a moment at one temperature. -/
theorem tmom_window_one (a : Bool) {n : ℕ} (A : Finset (Fin n))
    (T : (Fin n → Fin n → ℝ) → ℝ) (k : ℕ) :
    typedWindow β J D x n (A.map (tmomRow a n)) (fun M => T fun i j => M.2 (a, i) (a, j)) k =
      windowMoment J D (β a) n A T k := by
  unfold typedWindow windowMoment
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← tmom_moment_marginal (J k) (b := fun l : Bool × Fin n => β l.1) (β := β a)
    (tmomRow a n).injective (fun _ => rfl)
    fun σ => T (overlapMatrix (D k) σ) * ∏ i ∈ A, spin (σ i w)]
  congr 1
  funext σ
  rw [Finset.prod_map]
  rfl

/-- **The labels of one type form a cavity limit.** -/
theorem tmom_isCavityLimit (hz : Measurable fun p : E × Γ => z p.1 p.2)
    (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (hsame : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ a i j,
      (tmomArr p.2).2 (a, i) (a, j) = (tmomArr p.2).1 (a, i) (a, j))
    (hball : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz, ∀ l, ‖(tsample p.2 l).1‖ ≤ 1) (a : Bool) :
    IsCavityLimit (Y := fun v g => β a * z v g) J D (β a) id (tmomFst G a) Q₀ γ
      (tmom_measurable_one_field β hz a) := by
  intro n A T hT
  obtain ⟨B, -, hB⟩ := exists_clamp_bound hT
  have hT' : Continuous fun M : (Bool × Fin n → Bool × Fin n → ℝ) ×
      (Bool × Fin n → Bool × Fin n → ℝ) => T (clampM fun i j => M.2 (a, i) (a, j)) :=
    hT.comp (continuous_clampM.comp (by fun_prop))
  have h1 := tmom_window_tendsto hz hlim (A.map (tmomRow a n)) hT' fun M => hB _
  have hm : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) =>
      T (block n (gram p.2)) * ∏ i ∈ A, Real.tanh (β a * z (p.2 i) p.1.2) :=
    ((hT.comp (continuous_block n)).measurable.comp
      (climit_measurable_gram.comp measurable_snd)).mul
        (Finset.measurable_fun_prod _ fun i _ =>
          measurable_tanh_env (Y := fun v g => β a * z v g)
            (tmom_measurable_one_field β hz a) i)
  have h2 : ∫ p, T (clampM fun i j => tblock n (tmomArr p.2).2 (a, i) (a, j)) *
      ∏ l ∈ A.map (tmomRow a n), typedMag β z p.1 p.2 (l.1, l.2) ∂tmomLaw β G Q₀ γ hz =
      ∫ p, T (block n (gram p.2)) * ∏ i ∈ A, Real.tanh (β a * z (p.2 i) p.1.2)
        ∂cavityLaw (Y := fun v g => β a * z v g) (tmomFst G a) Q₀ γ (isTiltWeight_radial (β a))
          (tmom_measurable_one_field β hz a) := by
    rw [← tmom_law_map β G Q₀ γ hz a, integral_map (tmom_measurable_proj a).aemeasurable
      hm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hsame, hball] with p hp hb
    have h3 : (fun i j : Fin n => tblock n (tmomArr p.2).2 (a, i) (a, j)) =
        block n (gram (tmomProj a p).2) := by
      funext i j
      refine (hp a i j).trans ?_
      exact congrFun (congrFun (tmom_sameType_eq a p.2) i) j
    have h4 : clampM (block n (gram (tmomProj a p).2)) = block n (gram (tmomProj a p).2) :=
      clampM_eq fun i j => gram_abs_le (v := (tmomProj a p).2) (fun m => hb (a, m)) i j
    rw [h3, h4, Finset.prod_map]
    rfl
  rw [← h2]
  exact h1.congr fun k => (tmom_window_one a A (fun M => T (clampM M)) k).trans
    (windowMoment_clamp A T k)

/-- The spins of the labels of one type form a spin system. -/
theorem tmom_isSpinSystem (hs : ChaosScalars β Q q2 μ Cons c₁ c₂ nu pair C)
    (h : ChaosInputs β q2 Cons J D x) (hz : IsGaussField 1 γ z)
    (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (hsame : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ a i j,
      (tmomArr p.2).2 (a, i) (a, j) = (tmomArr p.2).1 (a, i) (a, j))
    (hG : ∀ a, ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1) (a : Bool) :
    haveI := isMarkovKernel_tiltKernel (Y := fun v g => β a * z v g) (tmomFst G a)
      (isTiltWeight_radial (β a))
      (tmom_measurable_one_field β hz.meas a)
    IsSpinSystem (Q₀.prod γ) (tiltKernel (tmomFst G a) (radial (β a)) (fun v g => β a * z v g)
      (isTiltWeight_radial (β a)).meas (tmom_measurable_one_field β hz.meas a))
      (fun q v => Real.tanh (β a * z v q.2)) (c₁ a) (c₂ a) := by
  have hball : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ l, ‖(tsample p.2 l).1‖ ≤ 1 :=
    tmom_ae_label (C := fun _ w => ‖w.1‖ ≤ 1)
      (fun _ => measurableSet_le measurable_fst.norm measurable_const) hG
  have hG1 : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂tmomFst G a ω, ‖v‖ ≤ 1 := by
    filter_upwards [hG a] with ω hω
    rw [tmomFst, Kernel.map_apply _ measurable_fst]
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).2 hω
  exact cavityLimit_isSpinSystem (h.inputs a) tendsto_id
    (tmom_isCavityLimit hz.meas hlim hsame hball a) hG1 (hs.cont_one a) (hs.cont_two a)
    (hs.one a) (hs.two a)
    fun ε hε => tanh_approx (tmom_gaussField hz (β a)) (isTiltWeight_radial (β a)) ε hε

/-- **The second moment of one magnetization**, tested with the array of its type. -/
theorem tmom_square (hs : ChaosScalars β Q q2 μ Cons c₁ c₂ nu pair C)
    (h : ChaosInputs β q2 Cons J D x) (hz : IsGaussField 1 γ z)
    (hlim : IsTypedLimit β J D x G Q₀ γ z)
    (hsame : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ a i j,
      (tmomArr p.2).2 (a, i) (a, j) = (tmomArr p.2).1 (a, i) (a, j))
    (hG : ∀ a, ∀ᵐ ω ∂Q₀, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1)
    (hsph : ∀ᵐ p ∂tmomLaw β G Q₀ γ hz.meas, ∀ l : TLabel, ‖(tsample p.2 l).1‖ ^ 2 = Q l.1)
    (a : Bool) (hfix : c₁ a 2 (Q a) = Q a) (i : ℕ) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (hB : ∃ B, ∀ R, |Φ R| ≤ B) :
    ∫ p, Φ (sameType a (tmomArr p.2).1) * typedMag β z p.1 p.2 (a, i) ^ 2
        ∂tmomLaw β G Q₀ γ hz.meas =
      ∫ p, Φ (sameType a (tmomArr p.2).1) * Q a ∂tmomLaw β G Q₀ γ hz.meas := by
  have := isMarkovKernel_tiltKernel (Y := fun v g => β a * z v g) (tmomFst G a)
      (isTiltWeight_radial (β a))
    (tmom_measurable_one_field β hz.meas a)
  have key : ∫ p, Φ (gram p.2) * Real.tanh (β a * z (p.2 i) p.1.2) ^ 2
      ∂(tmomLaw β G Q₀ γ hz.meas).map (tmomProj a) =
      ∫ p, Φ (gram p.2) * c₁ a 2 (‖p.2 i‖ ^ 2)
      ∂(tmomLaw β G Q₀ γ hz.meas).map (tmomProj a) := by
    rw [tmom_law_map β G Q₀ γ hz.meas a]
    exact moment_single (tmom_isSpinSystem hs h hz hlim hsame hG a) hΦ hB i one_le_two
  have hn : ∀ᵐ p ∂(tmomLaw β G Q₀ γ hz.meas).map (tmomProj a), ‖p.2 i‖ ^ 2 = Q a :=
    (ae_map_iff (tmom_measurable_proj a).aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)).2 (hsph.mono fun p hp => hp (a, i))
  have hg : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => Φ (gram p.2) :=
    hΦ.comp (climit_measurable_gram.comp measurable_snd)
  have hM : Measurable fun p : (Ω₀ × Γ) × (ℕ → E) => Real.tanh (β a * z (p.2 i) p.1.2) ^ 2 :=
    (measurable_tanh_env (Y := fun v g => β a * z v g)
      (tmom_measurable_one_field β hz.meas a) i).pow_const 2
  have e1 := integral_map (μ := tmomLaw β G Q₀ γ hz.meas) (tmom_measurable_proj a).aemeasurable
    (hg.mul hM).aestronglyMeasurable
  have e2 := integral_map (μ := tmomLaw β G Q₀ γ hz.meas) (tmom_measurable_proj a).aemeasurable
    (hg.mul_const (Q a)).aestronglyMeasurable
  have e3 : ∫ p, Φ (gram p.2) * c₁ a 2 (‖p.2 i‖ ^ 2)
      ∂(tmomLaw β G Q₀ γ hz.meas).map (tmomProj a) =
      ∫ p, Φ (gram p.2) * Q a ∂(tmomLaw β G Q₀ γ hz.meas).map (tmomProj a) :=
    integral_congr_ae (hn.mono fun p hp => by
      change Φ (gram p.2) * c₁ a 2 (‖p.2 i‖ ^ 2) = Φ (gram p.2) * Q a
      rw [hp, hfix])
  simp only [tmom_sameType_eq]
  exact e1.symm.trans (key.trans (e3.trans e2))

end Cavity

end KacSpinGlass.Limit
