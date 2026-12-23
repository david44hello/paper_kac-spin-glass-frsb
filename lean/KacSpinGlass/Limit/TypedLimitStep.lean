-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondCut
public import KacSpinGlass.Limit.CavityLimitGram
public import KacSpinGlass.Limit.ChaosCross
public import KacSpinGlass.Limit.TypedLimitFinite

/-!
# The typed cavity step for tests of the two arrays

The covariance of the cavity field at a site `w` of the window is, up to `o(1)` uniformly in the
configurations and in `w`, the matrix `b_i b_j X_ij` of the interaction-weighted overlaps at the
fixed site `x` of the window. So the typed cavity step bounds the difference of the window average
of the moments of `T(X, U) ∏_{l ∈ A} σ^l_w` and of the reduced moments of the test function
`tlimTest b m A T` of both arrays of the displayed and auxiliary replicas (`tlim_window_approx`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

/-! ## Rules for `typedMoment` -/

section Rules

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tlim_avg_integrable (W : Λ → Λ → ℝ) (b : ι → ℝ) (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g => typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f)
      (stdGaussian (Λ × Λ)) := by
  have hg : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := by unfold stdGaussian; infer_instance
  obtain ⟨B, hB⟩ := (Set.finite_range fun σ => |f σ|).bddAbove
  refine Integrable.of_bound (tlim_measurable_avg (fun i σ => ?_) f).aestronglyMeasurable B
    (ae_of_all _ fun g => tlim_avg_abs_le _ fun σ => hB ⟨σ, rfl⟩)
  unfold gaussHam
  fun_prop

theorem tlim_avg_sub {S : Type} [Fintype S] [DecidableEq S] (H : ι → (S → Bool) → ℝ)
    (f f' : (ι → S → Bool) → ℝ) :
    typedAvg H f - typedAvg H f' = typedAvg H fun σ => f σ - f' σ := by
  simp_rw [← tlim_integral_gibbs]
  exact (integral_sub Integrable.of_finite Integrable.of_finite).symm

theorem tlim_moment_sub_le (W : Λ → Λ → ℝ) (b : ι → ℝ) {f f' : (ι → Λ → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, |f σ - f' σ| ≤ c) : |typedMoment W b f - typedMoment W b f'| ≤ c := by
  have hg : IsProbabilityMeasure (stdGaussian (Λ × Λ)) := by unfold stdGaussian; infer_instance
  unfold typedMoment
  rw [← integral_sub (tlim_avg_integrable W b f) (tlim_avg_integrable W b f'), ← Real.norm_eq_abs]
  have h1 := norm_integral_le_of_norm_le_const (μ := stdGaussian (Λ × Λ))
    (ae_of_all _ fun g => (Real.norm_eq_abs
      (typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f -
        typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f')).trans_le
      ((congrArg abs (tlim_avg_sub _ f f')).trans_le (tlim_avg_abs_le _ h)))
  simpa using h1

theorem tlim_moment_const_mul (W : Λ → Λ → ℝ) (b : ι → ℝ) (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    typedMoment W b (fun σ => c * f σ) = c * typedMoment W b f := by
  unfold typedMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [← tlim_integral_gibbs, integral_const_mul]

end Rules

/-! ## Covariance matrices -/

section Cov

variable {ι κ : Type} [Fintype κ]

/-- The covariance `b_i b_j M_ij` of the fields with the inverse temperatures `b`. -/
def tlimScale (b : κ → ℝ) (M : κ → κ → ℝ) : Matrix κ κ ℝ := Matrix.of fun i j => b i * b j * M i j

omit [Fintype κ] in
theorem tlim_continuous_scale (b : κ → ℝ) : Continuous (tlimScale b) := by
  unfold tlimScale
  exact continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop

theorem tlim_scale_posSemidef [DecidableEq κ] (b : κ → ℝ) {M : κ → κ → ℝ}
    (hM : (Matrix.of M).PosSemidef) : (tlimScale b M).PosSemidef := by
  have h := hM.mul_mul_conjTranspose_same (Matrix.diagonal b)
  have h1 : Matrix.diagonal b * Matrix.of M * (Matrix.diagonal b).conjTranspose =
      tlimScale b M := by
    ext i j
    simp only [Matrix.diagonal_conjTranspose, star_trivial, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply, tlimScale]
    ring
  rwa [h1] at h

theorem tlim_scale_mem [DecidableEq κ] {b : κ → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B) {M : κ → κ → ℝ}
    (hM : M ∈ corrSet κ) : (tlimScale b M : κ → κ → ℝ) ∈ covSet κ B := by
  refine ⟨tlim_scale_posSemidef b hM.1, fun i => ?_⟩
  simp only [tlimScale, Matrix.of_apply, hM.2 i, mul_one, ← sq]
  exact sq_le_sq' (by linarith [neg_abs_le (b i), hb i]) ((le_abs_self _).trans (hb i))

/-- Matrices of weighted overlaps are covariance matrices. -/
theorem tlim_sum_posSemidef {S : Type} [Fintype S] {q : S → ℝ} (hq : ∀ y, 0 ≤ q y)
    (s : κ → S → ℝ) : (Matrix.of fun i j => ∑ y, q y * (s i y * s j y)).PosSemidef := by
  have h := gramOf_posSemidef fun (i : κ) (y : S) => Real.sqrt (q y) * s i y
  have h1 : gramOf (fun (i : κ) (y : S) => Real.sqrt (q y) * s i y) =
      Matrix.of fun i j => ∑ y, q y * (s i y * s j y) := by
    ext i j
    simp only [gramOf, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    nth_rewrite 3 [← Real.mul_self_sqrt (hq y)]
    ring
  rwa [h1] at h

theorem tlim_auxBeta_le {b : ι → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B) (m : ℕ) (i : ι ⊕ ι × Fin m) :
    |auxBeta b m i| ≤ B := by
  rcases i with i | i
  · exact hb i
  · exact hb i.1

end Cov

/-! ## The test function of the displayed and auxiliary replicas -/

section Test

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two arrays with labels in `κ`. -/
abbrev TwoArr (κ : Type) : Type := (κ → κ → ℝ) × (κ → κ → ℝ)

/-- The block of the displayed replicas. -/
def tlimDisp {m : ℕ} (P : TwoArr (ι ⊕ ι × Fin m)) : (ι → ι → ℝ) × (ι → ι → ℝ) :=
  (fun l l' => P.1 (.inl l) (.inl l'), fun l l' => P.2 (.inl l) (.inl l'))

/-- The test function `T · typedGauss m A (b_i b_j X_ij)` of both arrays. -/
noncomputable def tlimTest (b : ι → ℝ) (m : ℕ) (A : Finset ι)
    (T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ)
    (P : (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ) × (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ)) : ℝ :=
  T (tlimDisp P) * typedGauss m A (tlimScale (auxBeta b m) P.1)

omit [Fintype ι] [DecidableEq ι] in
theorem tlim_continuous_disp {m : ℕ} : Continuous (tlimDisp (ι := ι) (m := m)) := by
  unfold tlimDisp
  fun_prop

/-- Two arrays of a fixed size, with entries in `[-1, 1]`, and a covariance matrix. -/
def tlimDom (ι κ : Type) [Fintype ι] [Fintype κ] (B : ℝ) :
    Set (((ι → ι → ℝ) × (ι → ι → ℝ)) × (κ → κ → ℝ)) :=
  Metric.closedBall 0 1 ×ˢ covSet κ B

omit [DecidableEq ι] in
theorem tlim_dom_compact (κ : Type) [Fintype κ] [DecidableEq κ] (B : ℝ) :
    IsCompact (tlimDom ι κ B) := (isCompact_closedBall 0 1).prod (covSet_compact B)

theorem tlim_gauss_continuousOn (m : ℕ) (A : Finset ι) (B : ℝ) :
    ContinuousOn (fun M : ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ => typedGauss m A (Matrix.of M))
      (covSet (ι ⊕ ι × Fin m) B) :=
  typedGauss_continuousOn m A (B ^ 2)

theorem tlim_prod_continuousOn {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ} (hT : Continuous T) (m : ℕ)
    (A : Finset ι) (B : ℝ) :
    ContinuousOn (fun p : ((ι → ι → ℝ) × (ι → ι → ℝ)) ×
        (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ) => T p.1 * typedGauss m A (Matrix.of p.2))
      (tlimDom ι (ι ⊕ ι × Fin m) B) :=
  (hT.comp continuous_fst).continuousOn.mul
    ((tlim_gauss_continuousOn m A B).comp continuous_snd.continuousOn fun _ hp => hp.2)

/-- Uniform continuity of the product of the test and of the Gaussian average. -/
theorem tlim_prod_unif {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ} (hT : Continuous T) (m : ℕ)
    (A : Finset ι) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tlimDom ι (ι ⊕ ι × Fin m) B, ∀ p' ∈ tlimDom ι (ι ⊕ ι × Fin m) B,
      dist p p' < δ → |T p.1 * typedGauss m A (Matrix.of p.2) -
        T p'.1 * typedGauss m A (Matrix.of p'.2)| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((tlim_dom_compact _ B).uniformContinuousOn_of_continuous
      (tlim_prod_continuousOn hT m A B)) ε hε
  exact ⟨δ, hδ, fun p hp p' hp' hd => by simpa [Real.dist_eq] using h p hp p' hp' hd⟩

/-- **The test function extends** from the correlation matrices to a bounded continuous function of
all pairs of arrays. -/
theorem tlim_exists_test (b : ι → ℝ) (m : ℕ) (A : Finset ι)
    {T : (ι → ι → ℝ) × (ι → ι → ℝ) → ℝ} (hT : Continuous T) :
    ∃ F : ((ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ) × (ι ⊕ ι × Fin m → ι ⊕ ι × Fin m → ℝ)) →ᵇ ℝ,
      ∀ P, P.1 ∈ corrSet (ι ⊕ ι × Fin m) → P.2 ∈ corrSet (ι ⊕ ι × Fin m) →
        F P = tlimTest b m A T P := by
  let K := corrSet (ι ⊕ ι × Fin m) ×ˢ corrSet (ι ⊕ ι × Fin m)
  have hK : IsCompact K := isCompact_corrSet.prod isCompact_corrSet
  have hKc : IsClosed K := isClosed_corrSet.prod isClosed_corrSet
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |b i|).bddAbove
  have hb : ∀ i, |auxBeta b m i| ≤ B := tlim_auxBeta_le (fun i => hB ⟨i, rfl⟩) m
  have hc : ContinuousOn (tlimTest b m A T) K := by
    refine (hT.comp tlim_continuous_disp).continuousOn.mul ?_
    exact (tlim_gauss_continuousOn m A B).comp
      ((tlim_continuous_scale (auxBeta b m)).comp continuous_fst).continuousOn
      fun P hP => tlim_scale_mem hb hP.1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K, ℝ) := ⟨_, hc.domRestrict⟩
  obtain ⟨F, -, hF⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact f) hKc
  exact ⟨F, fun P h1 h2 => congrArg (fun φ => φ ⟨P, h1, h2⟩) hF⟩

end Test

/-! ## The errors in one system -/

section System

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ] {J : Λ → ℝ} {D : Finset Λ} {w x : Λ} {η : ℝ}
  {κ : Type}

theorem tlim_jOverlap_abs_le (hJ : IsCouplingProfile J) (σ τ : Λ → Bool) :
    |jOverlap J σ τ x| ≤ 1 := by
  rw [← tlim_jOverlap_self hJ σ x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, ident_abs_spin_mul, spin_mul_self, abs_of_nonneg (hJ.1 _)]

theorem tlim_field_mem [Fintype κ] (hJ : IsCouplingProfile J) (τ : κ → Λ → Bool) :
    fieldMatrix J x τ ∈ corrSet κ :=
  ⟨tlim_sum_posSemidef (fun y => hJ.1 (x - y)) fun i y => spin (τ i y),
    fun i => tlim_jOverlap_self hJ (τ i) x⟩

theorem tlim_arrays_norm [Fintype κ] (hJ : IsCouplingProfile J) (τ : κ → Λ → Bool) :
    ((fieldMatrix J x τ, overlapMatrix D τ) : (κ → κ → ℝ) × (κ → κ → ℝ)) ∈
      Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (ident_norm_le2 _ fun i j => tlim_jOverlap_abs_le hJ _ _)
    (ident_norm_le2 _ fun i j => ident_abs_overlap_le D _ _)

variable [DecidableEq Λ]

omit [AddCommGroup Λ] in
theorem tlim_overlap_mem [Fintype κ] (hw : w ∈ D) (τ : κ → Λ → Bool) :
    overlapMatrix D τ ∈ corrSet κ :=
  ⟨overlapMatrix_posSemidef D τ, fun i => overlap_self D hw (τ i)⟩

/-- Fixing the spins at `w` changes the weighted overlaps by at most `2 J (x - w)`. -/
theorem tlim_jOverlap_fix (hJ : IsCouplingProfile J) (σ : κ → Λ → Bool) (i j : κ) :
    |fieldMatrix J x (fixAt w σ) i j - fieldMatrix J x σ i j| ≤ 2 * J (x - w) := by
  unfold fieldMatrix jOverlap
  rw [← Finset.sum_sub_distrib]
  have h (y : Λ) : |J (x - y) * (spin (fixAt w σ i y) * spin (fixAt w σ j y)) -
      J (x - y) * (spin (σ i y) * spin (σ j y))| ≤ if y = w then 2 * J (x - w) else 0 := by
    split_ifs with hy
    · subst hy
      rw [← mul_sub, abs_mul, abs_of_nonneg (hJ.1 _), mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hJ.1 _)
      rw [ident_abs_spin_mul, ident_abs_spin_mul]
      norm_num
    · simp [fixAt, hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => h y).trans_eq ?_)
  simp

/-- The overlaps weighted with the row at `w`, without the diagonal, against those at `x`. -/
theorem tlim_row_error (hJ : IsCouplingProfile J) (σ τ : Λ → Bool) :
    |(∑ y, if y = w then 0 else J (w - y) * (spin (σ y) * spin (τ y))) - jOverlap J σ τ x| ≤
      J 0 + ∑ y, |J (w - y) - J (x - y)| := by
  have h1 : (∑ y, if y = w then 0 else J (w - y) * (spin (σ y) * spin (τ y))) - jOverlap J σ τ x =
      ∑ y, ((J (w - y) - J (x - y)) * (spin (σ y) * spin (τ y)) -
        if y = w then J 0 * (spin (σ w) * spin (τ w)) else 0) := by
    unfold jOverlap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · subst hy
      rw [sub_self]
      ring
    · ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, ident_abs_spin_mul, mul_one, abs_of_nonneg (hJ.1 0), add_comm]
  refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  rw [abs_mul, ident_abs_spin_mul, mul_one]

variable [Fintype κ]

theorem tlim_cutCov_mem [DecidableEq κ] (hJ : IsCouplingProfile J) {b : κ → ℝ} {B : ℝ}
    (hb : ∀ i, |b i| ≤ B) (τ : κ → Λ → Bool) :
    (cutCov (fun y y' => J (y - y')) w b τ : κ → κ → ℝ) ∈ covSet κ B := by
  have h1 : cutCov (fun y y' => J (y - y')) w b τ = tlimScale b fun i j =>
      ∑ y, (if y = w then 0 else J (w - y)) * (spin (τ i y) * spin (τ j y)) := by
    ext i j
    simp only [cutCov, tlimScale, Matrix.of_apply, ite_mul, zero_mul]
  have hq (y : Λ) : 0 ≤ if y = w then 0 else J (w - y) := by
    split_ifs
    · exact le_rfl
    · exact hJ.1 _
  rw [h1]
  refine ⟨tlim_scale_posSemidef b (tlim_sum_posSemidef hq fun i y => spin (τ i y)), fun i => ?_⟩
  simp only [tlimScale, Matrix.of_apply, spin_mul_self, mul_one]
  rw [← sq]
  have h2 : ∑ y, (if y = w then 0 else J (w - y)) ≤ 1 := by
    rw [← tlim_jOverlap_self hJ (τ i) w]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [spin_mul_self, mul_one]
    split_ifs
    · exact hJ.1 _
    · exact le_rfl
  refine (mul_le_of_le_one_right (sq_nonneg _) h2).trans ?_
  exact sq_le_sq' (by linarith [neg_abs_le (b i), hb i]) ((le_abs_self _).trans (hb i))

/-- The covariance of the cavity field at `w` against the scaled overlaps at `x`. -/
theorem tlim_cutCov_error (hJ : IsCouplingProfile J) (hη : ∀ z, J z ≤ η)
    (hv : ∑ y, |J (w - y) - J (x - y)| ≤ η) {b : κ → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B)
    (τ : κ → Λ → Bool) :
    dist (Matrix.of.symm (cutCov (fun y y' => J (y - y')) w b τ))
      (Matrix.of.symm (tlimScale b (fieldMatrix J x τ))) ≤ B ^ 2 * (2 * η) := by
  have hη0 : 0 ≤ η := (hJ.1 0).trans (hη 0)
  refine (dist_pi_le_iff (by positivity)).mpr fun i => (dist_pi_le_iff (by positivity)).mpr
    fun j => ?_
  rw [Real.dist_eq]
  simp only [cutCov, tlimScale, Matrix.of_symm_apply, Matrix.of_apply, fieldMatrix]
  rw [← mul_sub, abs_mul, abs_mul, sq]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb i)
  refine mul_le_mul (mul_le_mul (hb i) (hb j) (abs_nonneg _) hB) ?_ (abs_nonneg _) (by positivity)
  refine (tlim_row_error hJ (τ i) (τ j)).trans ?_
  linarith [hη 0]

/-- Fixing the spins at `w` changes both arrays by at most `2 η`. -/
theorem tlim_fix_dist (hJ : IsCouplingProfile J) (hη : ∀ z, J z ≤ η) (hD : (D.card : ℝ)⁻¹ ≤ η)
    (σ : κ → Λ → Bool) :
    dist ((fieldMatrix J x (fixAt w σ), overlapMatrix D (fixAt w σ)) :
        (κ → κ → ℝ) × (κ → κ → ℝ)) (fieldMatrix J x σ, overlapMatrix D σ) ≤ 2 * η := by
  have hη0 : 0 ≤ η := (hJ.1 0).trans (hη 0)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_ <;> refine (dist_pi_le_iff (by positivity)).mpr fun i =>
    (dist_pi_le_iff (by positivity)).mpr fun j => ?_ <;> rw [Real.dist_eq]
  · exact (tlim_jOverlap_fix hJ σ i j).trans (mul_le_mul_of_nonneg_left (hη _) zero_le_two)
  · rw [abs_sub_comm]
    exact (overlap_fix w D σ i j).trans (mul_le_mul_of_nonneg_left hD zero_le_two)

end System

end KacSpinGlass.Limit
