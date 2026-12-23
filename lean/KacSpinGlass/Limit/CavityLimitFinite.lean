-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityApprox
public import KacSpinGlass.Limit.CavityLimitSample
public import KacSpinGlass.Limit.DSDefs

/-!
# The overlap array of the reduced finite systems

The Gibbs measure of a finite system is a random law on configurations (`gibbsKer`), so infinitely
many replicas are i.i.d. draws from it, and their overlaps in the window `D` have the law of a
positive semidefinite exchangeable array with diagonal `1`. `exists_reducedLaw`: this holds for the
reduced system without the bonds at `U`, averaged over the disorder and over `U ∈ D`, and the means
under this law are the window averages of the reduced moments.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Arrays that are positive semidefinite with diagonal `1` -/

/-- The symmetric positive semidefinite arrays with diagonal `1`. -/
def gramSet : Set Arr :=
  {R | (∀ i, R i i = 1) ∧ (∀ i j, R i j = R j i) ∧ ∀ n, (Matrix.of (block n R)).PosSemidef}

theorem isClosed_gramSet : IsClosed gramSet := by
  have h1 : IsClosed {R : Arr | ∀ i, R i i = 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {R : Arr | ∀ i j, R i j = R j i} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  have h3 : IsClosed {R : Arr | ∀ n, (Matrix.of (block n R)).PosSemidef} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun n => ?_
    exact (Matrix.posSemidef_is_closed (𝕜 := ℝ) (n := Fin n)).preimage (continuous_block n)
  exact h1.inter (h2.inter h3)

theorem isGramLaw_of_gramSet {L : Measure Arr} (hL : IsProbabilityMeasure L)
    (h : ∀ᵐ R ∂L, R ∈ gramSet) (he : ∀ s : Equiv.Perm ℕ, L.map (fun R i j => R (s i) (s j)) = L) :
    IsGramLaw L where
  prob := hL
  diag := h.mono fun _ hR => hR.1
  symm := h.mono fun _ hR => hR.2.1
  psd := h.mono fun _ hR => hR.2.2
  exch := he

theorem IsGramLaw.ae_gramSet {L : Measure Arr} (h : IsGramLaw L) : ∀ᵐ R ∂L, R ∈ gramSet := by
  filter_upwards [h.diag, h.symm, h.psd] with R h1 h2 h3 using ⟨h1, h2, h3⟩

/-! ## The Gibbs measure as a law -/

section Gibbs

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The Gibbs measure `∝ exp (H σ)`. -/
noncomputable def gibbsLaw (H : (S → Bool) → ℝ) : Measure (S → Bool) :=
  ∑ σ, ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) • Measure.dirac σ

theorem gibbsLaw_apply (H : (S → Bool) → ℝ) (s : Set (S → Bool)) :
    gibbsLaw H s = ∑ σ, ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) *
      s.indicator 1 σ := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  simp [gibbsLaw, Measure.finsetSum_apply, hs]

theorem gibbsLaw_singleton (H : (S → Bool) → ℝ) (σ : S → Bool) :
    gibbsLaw H {σ} = ENNReal.ofReal (Real.exp (H σ) / ∑ τ, Real.exp (H τ)) := by
  rw [gibbsLaw_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    simp [hτ]
  · simp

instance isProbabilityMeasure_gibbsLaw (H : (S → Bool) → ℝ) :
    IsProbabilityMeasure (gibbsLaw H) := by
  refine ⟨?_⟩
  have h := chaos_partition_pos H
  rw [gibbsLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => div_nonneg (Real.exp_pos _).le h.le,
    ← Finset.sum_div, div_self h.ne', ENNReal.ofReal_one]

/-- The mean of a function of finitely many replicas under the product of Gibbs measures. -/
theorem integral_gibbsLaw_pi (H : (S → Bool) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → S → Bool) → ℝ) :
    ∫ σ, f σ ∂(Measure.pi fun _ : ι => gibbsLaw H) = gibbsAvg H ι f := by
  have h := chaos_partition_pos H
  rw [integral_fintype (Integrable.of_finite), chaos_gibbsAvg_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.real, Measure.pi_singleton, smul_eq_mul]
  congr 1
  simp_rw [gibbsLaw_singleton]
  rw [ENNReal.toReal_prod, chaos_replicaWeight, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun a _ =>
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le h.le)

/-- The Gibbs measure as a random law, for a Hamiltonian that depends on a parameter. -/
noncomputable def gibbsKer {Θ : Type*} [MeasurableSpace Θ] (H : Θ → (S → Bool) → ℝ)
    (hH : ∀ σ, Measurable fun θ => H θ σ) : Kernel Θ (S → Bool) where
  toFun θ := gibbsLaw (H θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp_rw [gibbsLaw_apply]
    refine Finset.measurable_fun_sum _ fun σ _ => Measurable.mul_const ?_ _
    exact ((hH σ).exp.div (Finset.measurable_fun_sum _ fun τ _ => (hH τ).exp)).ennreal_ofReal

instance {Θ : Type*} [MeasurableSpace Θ] (H : Θ → (S → Bool) → ℝ)
    (hH : ∀ σ, Measurable fun θ => H θ σ) : IsMarkovKernel (gibbsKer H hH) :=
  ⟨fun θ => isProbabilityMeasure_gibbsLaw (H θ)⟩

end Gibbs

/-! ## The overlap array of infinitely many replicas -/

section Array

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The overlap array of a sequence of configurations in the window `D`. -/
noncomputable def ovArr (D : Finset S) (σ : ℕ → S → Bool) : Arr :=
  fun i j => overlap D (σ i) (σ j)

omit [DecidableEq S] in
theorem measurable_ovArr (D : Finset S) : Measurable (ovArr D) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have h : Measurable fun p : (S → Bool) × (S → Bool) => overlap D p.1 p.2 :=
    Measurable.of_discrete
  exact h.comp (show Measurable fun σ : ℕ → S → Bool => (σ i, σ j) by fun_prop)

omit [Fintype S] [DecidableEq S] in
theorem overlap_comm' (D : Finset S) (σ τ : S → Bool) : overlap D σ τ = overlap D τ σ := by
  unfold overlap
  simp_rw [mul_comm]

/-- Overlap matrices are positive semidefinite with diagonal `1`. -/
theorem overlapMatrix_posSemidef {ι : Type} [Fintype ι] (D : Finset S) (τ : ι → S → Bool) :
    (Matrix.of (overlapMatrix D τ)).PosSemidef := by
  have h := (overlap_mem 1 D τ).1
  simpa using h

theorem ovArr_mem {D : Finset S} (hD : D.Nonempty) (σ : ℕ → S → Bool) : ovArr D σ ∈ gramSet := by
  obtain ⟨x, hx⟩ := hD
  exact ⟨fun i => overlap_self D hx _, fun i j => overlap_comm' D _ _,
    fun n => overlapMatrix_posSemidef D fun i : Fin n => σ i⟩

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
  {κ : Kernel Θ (S → Bool)} [IsMarkovKernel κ]

theorem ovArr_isGramLaw {D : Finset S} (hD : D.Nonempty) :
    IsGramLaw ((sampleLaw P κ).map fun p => ovArr D p.2) := by
  have hm : Measurable fun p : Θ × (ℕ → S → Bool) => ovArr D p.2 :=
    (measurable_ovArr D).comp measurable_snd
  refine isGramLaw_of_gramSet ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance) ?_ (sampleLaw_map_exch (measurable_ovArr D) fun _ _ _ _ => rfl)
  exact (ae_map_iff hm.aemeasurable isClosed_gramSet.measurableSet).mpr
    (ae_of_all _ fun p => ovArr_mem hD p.2)

end Array

/-! ## The average over the disorder and the window -/

section Average

/-- The uniform law on a finite set. -/
noncomputable def unifLaw {Λ : Type} [MeasurableSpace Λ] (D : Finset Λ) : Measure Λ :=
  (D.card : ℝ≥0∞)⁻¹ • ∑ x ∈ D, Measure.dirac x

theorem isProbabilityMeasure_unifLaw {Λ : Type} [MeasurableSpace Λ] {D : Finset Λ}
    (hD : D.Nonempty) : IsProbabilityMeasure (unifLaw D) := by
  refine ⟨?_⟩
  have h : (D.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  simp [unifLaw, Measure.finsetSum_apply, ENNReal.inv_mul_cancel h]

theorem integral_unifLaw {Λ : Type} [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]
    (D : Finset Λ) (f : Λ → ℝ) : ∫ x, f x ∂unifLaw D = (D.card : ℝ)⁻¹ * ∑ x ∈ D, f x := by
  rw [unifLaw, integral_smul_measure, integral_finsetSum_measure]
  · simp
  · exact fun x _ => integrable_dirac (by simp)

variable {S : Type} [Fintype S] [DecidableEq S] {Θ : Type*} [MeasurableSpace Θ]

theorem measurable_gibbsAvg {H : Θ → (S → Bool) → ℝ} (hH : ∀ σ, Measurable fun θ => H θ σ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → S → Bool) → ℝ) :
    Measurable fun θ => gibbsAvg (H θ) ι f := by
  unfold gibbsAvg
  exact (Finset.measurable_fun_sum _ fun σ _ =>
    (Finset.measurable_fun_prod _ fun a _ => (hH _).exp).mul_const _).div
      ((Finset.measurable_fun_sum _ fun σ _ => (hH σ).exp).pow_const _)

theorem gibbsAvg_abs_le (H : (S → Bool) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → S → Bool) → ℝ} {B : ℝ} (hB : ∀ σ, |f σ| ≤ B) : |gibbsAvg H ι f| ≤ B :=
  (ident_abs_gibbsAvg_le H ι f).trans
    ((ident_gibbsAvg_mono H ι hB).trans_eq (ident_gibbsAvg_const H ι B))

/-- The means of finite blocks under the law of the overlap array of the replicas. -/
theorem integral_ovArr {P : Measure Θ} [IsProbabilityMeasure P] {H : Θ → (S → Bool) → ℝ}
    (hH : ∀ σ, Measurable fun θ => H θ σ) (D : Finset S) {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι → ℕ} (he : Function.Injective e) {F : (ι → ι → ℝ) → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) :
    ∫ R, F (fun i j => R (e i) (e j)) ∂((sampleLaw P (gibbsKer H hH)).map fun p => ovArr D p.2) =
      ∫ θ, gibbsAvg (H θ) ι (fun τ => F (overlapMatrix D τ)) ∂P := by
  have hm : Measurable fun p : Θ × (ℕ → S → Bool) => ovArr D p.2 :=
    (measurable_ovArr D).comp measurable_snd
  have hF' : Measurable fun R : Arr => F fun i j => R (e i) (e j) :=
    (hF.comp (show Continuous fun (R : Arr) i j => R (e i) (e j) by fun_prop)).measurable
  rw [integral_map hm.aemeasurable hF'.aestronglyMeasurable]
  have hf : Measurable fun p : Θ × (ι → S → Bool) => F (overlapMatrix D p.2) :=
    (Measurable.of_discrete (f := fun τ : ι → S → Bool => F (overlapMatrix D τ))).comp
      measurable_snd
  have h := sampleLaw_integral_inj (P := P) (κ := gibbsKer H hH) he
    (f := fun _ τ => F (overlapMatrix D τ)) hf
    (Integrable.of_bound (hF'.comp hm).aestronglyMeasurable B (ae_of_all _ fun p => hB _))
  refine h.trans (integral_congr_ae (ae_of_all _ fun θ => ?_))
  exact integral_gibbsLaw_pi (H θ) fun τ => F (overlapMatrix D τ)

variable {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]

/-- **The overlap array of the reduced systems**, averaged over the disorder and over the removed
site `U` of the window. -/
theorem exists_reducedLaw (J : Λ → ℝ) (β : ℝ) {D : Finset Λ} (hD : D.Nonempty) :
    ∃ L : Measure Arr, IsGramLaw L ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → ℕ), Function.Injective e →
        ∀ F : (ι → ι → ℝ) → ℝ, Continuous F → (∃ B, ∀ x, |F x| ≤ B) →
          (D.card : ℝ)⁻¹ * ∑ U ∈ D, redMoment J β U ι (fun τ => F (overlapMatrix D τ)) =
            ∫ R, F (fun i j => R (e i) (e j)) ∂L := by
  let _ : MeasurableSpace Λ := ⊤
  have hp := isProbabilityMeasure_unifLaw hD
  have hg : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := by unfold stdGaussian; infer_instance
  let H : Λ × (Λ × Λ → ℝ) → (Λ → Bool) → ℝ := fun θ => gaussHam (redCoeff J β θ.1) θ.2
  have hH : ∀ σ, Measurable fun θ => H θ σ := fun σ =>
    Finset.measurable_fun_sum _ fun p _ =>
      ((Measurable.of_discrete (f := fun U => redCoeff J β U σ p)).comp measurable_fst).mul
        ((measurable_pi_apply p).comp measurable_snd)
  refine ⟨(sampleLaw ((unifLaw D).prod (stdGaussian (Λ × Λ))) (gibbsKer H hH)).map
    fun p => ovArr D p.2, ovArr_isGramLaw hD, ?_⟩
  intro ι _ _ e he F hF ⟨B, hB⟩
  rw [integral_ovArr hH D he hF hB, integral_prod _ (Integrable.of_bound
    (measurable_gibbsAvg hH _).aestronglyMeasurable B
    (ae_of_all _ fun θ => gibbsAvg_abs_le (H θ) fun τ => hB _)), integral_unifLaw]
  rfl

end Average

end KacSpinGlass.Limit
