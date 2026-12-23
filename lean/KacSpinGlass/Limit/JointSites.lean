-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.SpinLaw
public import KacSpinGlass.Proofs.ChaosAverages
public import KacSpinGlass.Limit.CutCascade
public import KacSpinGlass.Limit.JointSitesKernel
public import KacSpinGlass.Limit.JointSitesLaw
public import KacSpinGlass.Limit.TiltTanh
public import KacSpinGlass.Proofs.ChaosAverages

/-!
# The joint limit of the overlaps and of the spins at finitely many sites

`BondInputs.joint_sites`: for `m` distinct sites of the windows, the overlaps of `n` replicas and
their spins at the sites have the joint limit `sitesLimit`.

Proof. Induction over `m`, for all sequences of systems at once. For `m = 0` this is the convergence
of the overlap arrays. For `m + 1` sites the bonds at the first site are removed: the reduced
systems satisfy the hypotheses again (`BondInputs.cut`, `BondInputs.cut_arraysTo`), and the other
sites lie in the reduced windows, so the claim for `m` holds for them. `HasJointLimit.step` restores
the site, and `integral_splitEnv` identifies the limit.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- The limit value: `n` vectors are drawn from the reweighted law `Ĝ` with `m` independent fields,
and the spin of the replica `a` at the site `r` has the conditional mean `tanh Y_r(v_a)`. -/
noncomputable def sitesLimit {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (Q₀ : Measure Ω₀)
    (G : Kernel Ω₀ E) (γ : Measure Γ) (Y : E → Γ → ℝ) {m : ℕ} (n : ℕ)
    (A : Fin m → Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ) : ℝ :=
  ∫ q, ∫ v, T (block n (gram v)) * ∏ r, ∏ a ∈ A r, Real.tanh (Y (v a) (q.2 r))
      ∂(Measure.infinitePi fun _ : ℕ => cavityMeasure (G q.1) fun r v => Y v (q.2 r))
    ∂(Q₀.prod (Measure.pi fun _ : Fin m => γ))

/-! ## The limit value -/

section Value

variable {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
  {γ : Measure Γ} {β Q : ℝ} {Y : E → Γ → ℝ}

omit [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_siteMean (hY : IsGaussField β γ Y) {m : ℕ} (r : Fin m) :
    Measurable fun p : (Ω₀ × (Fin m → Γ)) × E => Real.tanh (Y p.2 (p.1.2 r)) :=
  measurable_tanh.comp
    (hY.meas.comp (f := fun p : (Ω₀ × (Fin m → Γ)) × E => (p.2, p.1.2 r)) (by fun_prop))

/-- `sitesLimit` as an integral for the joint law of the environment, the fields and the vectors. -/
theorem sitesLimit_eq_sampleLaw (hY : IsGaussField β γ Y)
    (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {m n : ℕ} (A : Fin m → Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    sitesLimit Q₀ G γ Y n A T = ∫ p, T (block n (gram p.2)) *
      ∏ r, ∏ a ∈ A r, Real.tanh (Y (p.2 a) (p.1.2 r))
        ∂sampleLaw (Q₀.prod (Measure.pi fun _ : Fin m => γ)) (siteKernel G hY.meas m) := by
  have := hY.prob
  have hi := integrable_jointTest (siteKernel_ball (γ := γ) hY.meas hball m)
    (Z := fun r q v => Real.tanh (Y v (q.2 r))) (measurable_siteMean hY)
    (fun _ _ _ => abs_tanh_le_one _) hT A
  rw [sampleLaw_integral hi]
  rfl

/-- Without sites the limit value is the mean for the cascade array. -/
theorem sitesLimit_zero {μ : Measure ℝ} (hdir : IsDirectingMeasure μ Q₀ G)
    [IsProbabilityMeasure γ] (hball : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) {n : ℕ}
    (A : Fin 0 → Finset (Fin n)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    sitesLimit Q₀ G γ Y n A T = ∫ U, T (block n U) ∂cascadeLaw 1 μ := by
  have hi := integrable_jointTest (M := Fin 0) hball (Z := fun _ _ _ => 0)
    (fun _ => measurable_const) (fun _ _ _ => by simp) hT A
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hi
  have hm : Measurable fun p : Ω₀ × (ℕ → E) => gram p.2 :=
    measurable_gram_sequence.comp measurable_snd
  have hT' : Measurable fun U : Arr => T (block n U) :=
    hT.measurable.comp (climit_measurable_block n)
  rw [← hdir, integral_map hm.aemeasurable hT'.aestronglyMeasurable, sampleLaw_integral hi]
  simp only [sitesLimit, Finset.univ_eq_empty, Finset.prod_empty, mul_one, cavityMeasure_zero]
  rw [integral_fun_fst (fun ω => ∫ v, T (block n (gram v)) ∂(Measure.infinitePi fun _ : ℕ => G ω)),
    probReal_univ, one_smul]

omit [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_stepMean (hY : IsGaussField β γ Y) {m : ℕ} (r : Option (Fin m)) :
    Measurable fun p : ((Ω₀ × (Fin m → Γ)) × Γ) × E =>
      r.elim (Real.tanh (Y p.2 p.1.2)) fun r => Real.tanh (Y p.2 (p.1.1.2 r)) := by
  rcases r with _ | r
  · exact measurable_tanh.comp (hY.meas.comp
      (f := fun p : ((Ω₀ × (Fin m → Γ)) × Γ) × E => (p.2, p.1.2)) (by fun_prop))
  · exact measurable_tanh.comp (hY.meas.comp
      (f := fun p : ((Ω₀ × (Fin m → Γ)) × Γ) × E => (p.2, p.1.1.2 r)) (by fun_prop))

omit [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_stepMean_le (Y : E → Γ → ℝ) {m : ℕ} (r : Option (Fin m))
    (q : (Ω₀ × (Fin m → Γ)) × Γ) (v : E) :
    |r.elim (Real.tanh (Y v q.2)) fun r => Real.tanh (Y v (q.1.2 r))| ≤ 1 := by
  rcases r with _ | r <;> exact abs_tanh_le_one _

/-- The limit value of the cavity step, for the first site restored to the sites `1, …, m`. -/
theorem integral_step_eq_sitesLimit (hY : IsGaussField β γ Y) (hQ : Q ≤ 1)
    (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q) {m n : ℕ} (A : Fin (m + 1) → Finset (Fin n))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) :
    haveI := isMarkovKernel_tiltKernel (siteKernel G hY.meas m) (isTiltWeight_radial (E := E) β)
      hY.meas
    ∫ p, T (block n (gram p.2)) * ∏ r : Option (Fin m),
          ∏ a ∈ r.elim (A 0) fun r => A r.succ,
            r.elim (Real.tanh (Y (p.2 a) p.1.2)) fun r => Real.tanh (Y (p.2 a) (p.1.1.2 r))
        ∂sampleLaw ((Q₀.prod (Measure.pi fun _ : Fin m => γ)).prod γ)
          (tiltKernel (siteKernel G hY.meas m) (radial β) Y (isTiltWeight_radial β).meas hY.meas)
      = sitesLimit Q₀ G γ Y n A T := by
  have := hY.prob
  have := isMarkovKernel_tiltKernel (siteKernel G hY.meas m) (isTiltWeight_radial (E := E) β)
    hY.meas
  have hball := siteKernel_ball (γ := γ) hY.meas (ball_of_sphere hQ hsph) m
  have hball' := tiltKernel_ball (γ := γ) (isTiltWeight_radial β) hY.meas hball
  have hi := integrable_jointTest hball' (measurable_stepMean hY) (abs_stepMean_le Y) hT
    fun r : Option (Fin m) => r.elim (A 0) fun r => A r.succ
  refine (integral_splitEnv hY hQ hsph m hi).trans ?_
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, sitesLimit,
    Fin.prod_univ_succ, siteKernel_apply]

end Value

/-! ## The induction step for the finite systems -/

section Finite

variable {β Q : ℝ} {Cons : Set Construction} {Ω₀ Γ E : Type} [MeasurableSpace Ω₀]
  [MeasurableSpace Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {γ : Measure Γ} {Y : E → Γ → ℝ} {Λ : ℕ → Type}
  [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ}
  {D : ∀ k, Finset (Λ k)} {m : ℕ} {x : ∀ k, Fin (m + 1) → Λ k}

omit [∀ k, Fintype (Λ k)] in
/-- The other sites lie in the windows without the first site. -/
theorem sites_mem_erase (hinj : ∀ᶠ k in atTop, Function.Injective (x k))
    (hx : ∀ᶠ k in atTop, ∀ r, x k r ∈ D k) :
    ∀ᶠ k in atTop, ∀ r : Fin m, x k r.succ ∈ (D k).erase (x k 0) := by
  filter_upwards [hinj, hx] with k h1 h2 r
  exact Finset.mem_erase.2 ⟨h1.ne (Fin.succ_ne_zero r), h2 _⟩

/-- **The first site is restored.** -/
theorem BondInputs.joint_sites_succ (h : BondInputs β Cons W D) (hY : IsGaussField β γ Y)
    (hQ : Q ≤ 1) (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q)
    (hinj : ∀ᶠ k in atTop, Function.Injective (x k)) (hx : ∀ᶠ k in atTop, ∀ r, x k r ∈ D k)
    (hred : ∀ (n : ℕ) (A : Fin m → Finset (Fin n)) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T →
      Tendsto (fun k => bondMoment (cutSite (W k) (x k 0)) β (Fin n) fun σ =>
        T (overlapMatrix ((D k).erase (x k 0)) σ) * ∏ r, ∏ a ∈ A r, spin (σ a (x k r.succ))) atTop
        (𝓝 (sitesLimit Q₀ G γ Y n A T))) (n : ℕ) (A : Fin (m + 1) → Finset (Fin n))
    (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ =>
        T (overlapMatrix (D k) σ) * ∏ r, ∏ a ∈ A r, spin (σ a (x k r))) atTop
      (𝓝 (sitesLimit Q₀ G γ Y n A T)) := by
  have := hY.prob
  have hball := ball_of_sphere hQ hsph
  have hlim : HasJointLimit β (fun k => cutSite (W k) (x k 0)) (fun k => (D k).erase (x k 0))
      (fun k (r : Fin m) σ => spin (σ (x k r.succ))) (Q₀.prod (Measure.pi fun _ : Fin m => γ))
      (siteKernel G hY.meas m) (fun r q v => Real.tanh (Y v (q.2 r))) := fun n A T hT => by
    rw [← sitesLimit_eq_sampleLaw hY hball A hT]
    exact hred n A T hT
  have key := HasJointLimit.step h (hx.mono fun k hk => hk 0)
    (fun k r σ => (chaos_abs_spin _).le)
    (hinj.mono fun k hk r σ τ hστ => congrArg spin (hστ _ (hk.ne (Fin.succ_ne_zero r))))
    (siteKernel_ball hY.meas hball m) (measurable_siteMean hY) (fun _ _ _ => abs_tanh_le_one _)
    hlim hY n (fun r => r.elim (A 0) fun r => A r.succ) T hT
  rw [← integral_step_eq_sitesLimit hY hQ hsph A hT]
  refine key.congr fun k => ?_
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, Fin.prod_univ_succ]

end Finite

/-- **The joint limit at `m` distinct sites.** -/
theorem BondInputs.joint_sites {β Q : ℝ} {μ : Measure ℝ} {c₁ : ℕ → ℝ → ℝ}
    {c₂ : ℕ → ℕ → ℝ → ℝ → ℝ} {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)}
    {C : ℝ → ℝ → ℝ → ℝ} (hs : ScalarInput β Q μ c₁ c₂ nu pair C) {Cons : Set Construction}
    (hone : ∀ k a : ℕ, 1 ≤ a → a ≤ k → ∀ S ∈ Icc (0 : ℝ) 1, oneGroup k a S (c₁ a S) ∈ Cons)
    (htwo : ∀ k a b : ℕ, 1 ≤ a + b → a ≤ k → b ≤ k → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
      twoGroup k a b r S (c₂ a b r S) ∈ Cons)
    (hc₁ : ∀ a : ℕ, 1 ≤ a → ContinuousOn (c₁ a) (Icc 0 1))
    (hc₂ : ∀ a b : ℕ, 1 ≤ a + b →
      ContinuousOn (fun q : ℝ × ℝ => c₂ a b q.1 q.2) {q | |q.1| ≤ q.2 ∧ q.2 ≤ 1})
    {Ω₀ Γ E : Type} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {G : Kernel Ω₀ E} [IsMarkovKernel G]
    (hdir : IsDirectingMeasure μ Q₀ G) (hsph : ∀ᵐ ω ∂Q₀, ∀ᵐ v ∂G ω, ‖v‖ ^ 2 = Q)
    {γ : Measure Γ} {Y : E → Γ → ℝ} (hY : IsGaussField β γ Y)
    {Λ : ℕ → Type} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)] {W : ∀ k, Λ k → Λ k → ℝ}
    {D : ∀ k, Finset (Λ k)} (h : BondInputs β Cons W D) (hlim : ArraysTo β W D μ) {m : ℕ}
    {x : ∀ k, Fin m → Λ k} (hinj : ∀ᶠ k in atTop, Function.Injective (x k))
    (hx : ∀ᶠ k in atTop, ∀ r, x k r ∈ D k) (n : ℕ) (A : Fin m → Finset (Fin n))
    (T : (Fin n → Fin n → ℝ) → ℝ) (hT : Continuous T) :
    Tendsto (fun k => bondMoment (W k) β (Fin n) fun σ =>
        T (overlapMatrix (D k) σ) * ∏ r, ∏ a ∈ A r, spin (σ a (x k r))) atTop
      (𝓝 (sitesLimit Q₀ G γ Y n A T)) := by
  have := hY.prob
  have hQ : Q ≤ 1 := hs.top_mem.2
  induction m generalizing W D n T with
  | zero =>
    rw [sitesLimit_zero hdir (ball_of_sphere hQ hsph) A hT]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hlim n T hT
  | succ m ih =>
    have h0 : ∀ᶠ k in atTop, x k 0 ∈ D k := hx.mono fun k hk => hk 0
    refine h.joint_sites_succ hY hQ hsph hinj hx (fun n A T hT => ?_) n A T hT
    exact ih (h.cut h0) (h.cut_arraysTo hs hone htwo hc₁ hc₂ hdir hsph hlim h0)
      (hinj.mono fun k hk => hk.comp (Fin.succ_injective m)) (sites_mem_erase hinj hx) n A T hT

end KacSpinGlass.Limit
