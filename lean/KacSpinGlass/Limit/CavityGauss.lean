-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.CavityDefs
public import KacSpinGlass.Proofs.IdentificationInputs

/-!
# Gaussian field vectors of a finite disorder

* `gaussLaw`: a random vector with characteristic function `exp (-½ ∑ t_i t_j C_ij)` has the law
  `multivariateGaussian 0 C`; the vector `(∑_k a_i(k) g_k)_i` is of this kind, with the Gram
  matrix `C_ij = ∑_k a_i(k) a_j(k)`.
* `mix`: two independent copies of the disorder can be used on two disjoint sets of coordinates,
  so functions of disjoint sets of coordinates are independent (`integral_mul_split`).
* `prodCosh_moment`: moments of `∏_a cosh(x_a)^p` for a Gaussian vector, with a bound that depends
  only on the largest variance.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ## Laws and characteristic functions -/

section Law

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The quadratic form `∑ t_i t_j C_ij`. -/
theorem dot_mulVec (C : Matrix ι ι ℝ) (t : ι → ℝ) :
    t ⬝ᵥ C.mulVec t = ∑ i, ∑ j, t i * t j * C i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A random vector with a Gaussian characteristic function has the Gaussian law. -/
theorem gaussLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (h : ∀ t : ι → ℝ, ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * X i ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-(((∑ i, ∑ j, t i * t j * C i j) / 2 : ℝ) : ℂ))) :
    P.map (fun ω => WithLp.toLp 2 fun i => X i ω) = multivariateGaussian 0 C := by
  have hm : AEMeasurable (fun ω => WithLp.toLp 2 fun i => X i ω) P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable (AEMeasurable.of_eval hX)
  have : IsProbabilityMeasure (P.map fun ω => WithLp.toLp 2 fun i => X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hC, charFun_apply, integral_map hm (by fun_prop)]
  have h₁ := h t.ofLp
  rw [← dot_mulVec] at h₁
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  convert h₁ using 4 with ω
  · rw [PiLp.inner_apply, mul_comm]
    simp [mul_comm]
  · push_cast
    ring

/-- The mean of a function of a Gaussian vector depends only on the covariance matrix. -/
theorem gaussLaw_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef)
    (h : ∀ t : ι → ℝ, ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * X i ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-(((∑ i, ∑ j, t i * t j * C i j) / 2 : ℝ) : ℂ)))
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, F (fun i => X i ω) ∂P =
      ∫ x : EuclideanSpace ℝ ι, F (fun i => x i) ∂multivariateGaussian 0 C := by
  have hm : AEMeasurable (fun ω => WithLp.toLp 2 fun i => X i ω) P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable (AEMeasurable.of_eval hX)
  rw [← gaussLaw hX hC h, integral_map hm]
  exact (hF.comp (by fun_prop)).aestronglyMeasurable

end Law

/-! ## Linear functions of the disorder -/

section Linear

variable {κ : Type} [Fintype κ]

/-- The Gram matrix of a family of coefficient vectors. -/
def gramOf {ι : Type} (a : ι → κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, a i k * a j k

theorem gramOf_posSemidef {ι : Type} [Fintype ι] (a : ι → κ → ℝ) : (gramOf a).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of a)
  have he : Matrix.of a * (Matrix.of a).conjTranspose = gramOf a := by
    ext i j
    simp [gramOf, Matrix.mul_apply]
  rwa [he] at h

theorem charFun_linear (c : κ → ℝ) :
    ∫ g, Complex.exp (Complex.I * ((∑ k, c k * g k : ℝ) : ℂ)) ∂stdGaussian κ =
      Complex.exp (-(((∑ k, c k ^ 2) / 2 : ℝ) : ℂ)) := by
  have h₁ (g : κ → ℝ) : Complex.exp (Complex.I * ((∑ k, c k * g k : ℝ) : ℂ)) =
      ∏ k, Complex.exp ((c k : ℂ) * (g k : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    push_cast
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  simp_rw [h₁]
  unfold stdGaussian
  rw [integral_fintype_prod_eq_prod (f := fun k (x : ℝ) =>
    Complex.exp ((c k : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp

theorem charFun_linear_family {ι : Type} [Fintype ι] (a : ι → κ → ℝ) (t : ι → ℝ) :
    ∫ g, Complex.exp (Complex.I * ((∑ i, t i * ∑ k, a i k * g k : ℝ) : ℂ)) ∂stdGaussian κ =
      Complex.exp (-(((∑ i, ∑ j, t i * t j * gramOf a i j) / 2 : ℝ) : ℂ)) := by
  have h₁ (g : κ → ℝ) : ∑ i, t i * ∑ k, a i k * g k = ∑ k, (∑ i, t i * a i k) * g k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : ∑ k, (∑ i, t i * a i k) ^ 2 = ∑ i, ∑ j, t i * t j * gramOf a i j := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gramOf, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h₁]
  rw [charFun_linear, h₂]

/-- The mean of a function of finitely many linear functions of the disorder. -/
theorem integral_linear_family {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → κ → ℝ)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) :
    ∫ g, F (fun i => ∑ k, a i k * g k) ∂stdGaussian κ =
      ∫ x : EuclideanSpace ℝ ι, F (fun i => x i) ∂multivariateGaussian 0 (gramOf a) := by
  have hX (i : ι) : AEMeasurable (fun g : κ → ℝ => ∑ k, a i k * g k) (stdGaussian κ) :=
    (show Measurable fun g : κ → ℝ => ∑ k, a i k * g k by fun_prop).aemeasurable
  have hC := gramOf_posSemidef a
  have hc := charFun_linear_family a
  generalize gramOf a = C at hC hc ⊢
  exact gaussLaw_integral hX hC hc hF

end Linear

/-! ## Two disjoint sets of coordinates -/

section Mix

variable {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p]

/-- The disorder `g` on the coordinates with `p` and `g'` on the others. -/
def mix (z : (κ → ℝ) × (κ → ℝ)) : κ → ℝ := fun k => if p k then z.1 k else z.2 k

omit [Fintype κ] in
theorem measurable_mix : Measurable (mix p) := by
  refine Measurable.of_eval fun k => ?_
  unfold mix
  split_ifs <;> fun_prop

theorem mix_preserving :
    MeasurePreserving (mix p) ((stdGaussian κ).prod (stdGaussian κ)) (stdGaussian κ) := by
  refine ⟨measurable_mix p, Eq.symm ?_⟩
  unfold stdGaussian
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_mix p) (MeasurableSet.univ_pi hs)]
  have he : mix p ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun k => if p k then s k else Set.univ) ×ˢ
        (Set.univ.pi fun k => if p k then Set.univ else s k) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, mix,
      ← forall_and]
    refine forall_congr' fun k => ?_
    split_ifs <;> simp
  rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- Functions of two disjoint sets of coordinates are independent. -/
theorem integral_mul_split {u v : (κ → ℝ) → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hup : ∀ g g', (∀ k, p k → g k = g' k) → u g = u g')
    (hvp : ∀ g g', (∀ k, ¬p k → g k = g' k) → v g = v g') :
    ∫ g, u g * v g ∂stdGaussian κ = (∫ g, u g ∂stdGaussian κ) * ∫ g, v g ∂stdGaussian κ := by
  have h := mix_preserving p
  have h₁ := integral_map (μ := (stdGaussian κ).prod (stdGaussian κ))
    h.measurable.aemeasurable (f := fun g => u g * v g)
    (hu.mul hv).aestronglyMeasurable
  rw [h.map_eq] at h₁
  rw [h₁, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change u (mix p z) * v (mix p z) = u z.1 * v z.2
  rw [hup (mix p z) z.1 fun k hk => by simp [mix, hk],
    hvp (mix p z) z.2 fun k hk => by simp [mix, hk]]

end Mix

/-! ## Moments of products of hyperbolic cosines -/

section Moments

variable {ι : Type} [Fintype ι]

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg x))
  linarith

theorem exp_abs_le (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases abs_cases x with h | h <;> rw [h.1] <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- A product of powers of hyperbolic cosines is bounded by exponentials of single terms. -/
theorem prodCosh_le (x : ι → ℝ) (p : ℕ) :
    ∏ a, Real.cosh (x a) ^ p ≤
      1 + ∑ a, (Real.exp ((p * Fintype.card ι : ℕ) * x a) +
        Real.exp (-(p * Fintype.card ι : ℕ) * x a)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => |x a|) Finset.univ_nonempty
  have h₁ : ∏ a, Real.cosh (x a) ^ p ≤ Real.exp (((p * Fintype.card ι : ℕ) : ℝ) * |x b|) := by
    calc ∏ a, Real.cosh (x a) ^ p ≤ ∏ _a : ι, Real.exp |x b| ^ p :=
          Finset.prod_le_prod₀ (fun a _ => pow_nonneg (Real.cosh_pos _).le _) fun a _ =>
            pow_le_pow_left₀ (Real.cosh_pos _).le
              ((cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (hb a (Finset.mem_univ a)))) _
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← Real.exp_nat_mul]
  have h₂ : Real.exp (((p * Fintype.card ι : ℕ) : ℝ) * |x b|) ≤
      Real.exp ((p * Fintype.card ι : ℕ) * x b) +
        Real.exp (-(p * Fintype.card ι : ℕ) * x b) := by
    have h₃ := exp_abs_le (((p * Fintype.card ι : ℕ) : ℝ) * x b)
    rw [abs_mul, Nat.abs_cast] at h₃
    simpa only [neg_mul] using h₃
  have h₄ := Finset.single_le_sum (f := fun a => Real.exp ((p * Fintype.card ι : ℕ) * x a) +
    Real.exp (-(p * Fintype.card ι : ℕ) * x a)) (fun a _ => by positivity) (Finset.mem_univ b)
  linarith

variable {κ : Type} [Fintype κ]

theorem exp_linear (c : κ → ℝ) (t : ℝ) :
    Integrable (fun g => Real.exp (t * ∑ k, c k * g k)) (stdGaussian κ) ∧
      ∫ g, Real.exp (t * ∑ k, c k * g k) ∂stdGaussian κ =
        Real.exp (t ^ 2 * (∑ k, c k ^ 2) / 2) := by
  have h₁ (g : κ → ℝ) : Real.exp (t * ∑ k, c k * g k) = ∏ k, Real.exp (t * c k * g k) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  simp_rw [h₁]
  unfold stdGaussian
  constructor
  · exact Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (t * c k * x))
      fun k => integrable_exp_mul_gaussianReal _
  · rw [integral_fintype_prod_eq_prod (f := fun k (x : ℝ) => Real.exp (t * c k * x))]
    have h₂ (k : κ) : ∫ x, Real.exp (t * c k * x) ∂gaussianReal 0 1 =
        Real.exp (t ^ 2 * c k ^ 2 / 2) := by
      have h := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
        HasLaw.id (t * c k)
      simp only [mgf, id] at h
      rw [h]
      congr 1
      simp
      ring
    simp_rw [h₂]
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.mul_sum]

/-- The bound of the moments of `∏_a cosh(x_a)^p`. -/
noncomputable def momBound (β : ℝ) (N p : ℕ) : ℝ :=
  1 + N * (2 * Real.exp ((p * N : ℕ) ^ 2 * β ^ 2 / 2))

theorem prodCosh_integrable (a : ι → κ → ℝ) (p : ℕ) :
    Integrable (fun g => ∏ i, Real.cosh (∑ k, a i k * g k) ^ p) (stdGaussian κ) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ
    fun i _ => (exp_linear (a i) (p * Fintype.card ι : ℕ)).1.add
      (exp_linear (a i) (-(p * Fintype.card ι : ℕ))).1)) ?_ (ae_of_all _ fun g => ?_)
  · exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
      pow_nonneg (Real.cosh_pos _).le _)]
    exact prodCosh_le (fun i => ∑ k, a i k * g k) p

theorem prodCosh_moment (a : ι → κ → ℝ) (p : ℕ) {β : ℝ} (ha : ∀ i, ∑ k, a i k ^ 2 ≤ β ^ 2) :
    ∫ g, ∏ i, Real.cosh (∑ k, a i k * g k) ^ p ∂stdGaussian κ ≤
      momBound β (Fintype.card ι) p := by
  let N : ℕ := p * Fintype.card ι
  have hi (i : ι) : Integrable (fun g => Real.exp ((N : ℝ) * ∑ k, a i k * g k) +
      Real.exp (-(N : ℝ) * ∑ k, a i k * g k)) (stdGaussian κ) :=
    (exp_linear (a i) (N : ℝ)).1.add (exp_linear (a i) (-(N : ℝ))).1
  have hb (i : ι) (s : ℝ) (hs : s ^ 2 = (N : ℝ) ^ 2) :
      Real.exp (s ^ 2 * (∑ k, a i k ^ 2) / 2) ≤ Real.exp ((N : ℝ) ^ 2 * β ^ 2 / 2) := by
    rw [hs, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (ha i) (sq_nonneg (N : ℝ))
    linarith
  calc ∫ g, ∏ i, Real.cosh (∑ k, a i k * g k) ^ p ∂stdGaussian κ
      ≤ ∫ g, (1 + ∑ i, (Real.exp ((N : ℝ) * ∑ k, a i k * g k) +
          Real.exp (-(N : ℝ) * ∑ k, a i k * g k))) ∂stdGaussian κ :=
        integral_mono (prodCosh_integrable a p)
          ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun i _ => hi i))
          fun g => prodCosh_le (fun i => ∑ k, a i k * g k) p
    _ = 1 + ∑ i, (Real.exp ((N : ℝ) ^ 2 * (∑ k, a i k ^ 2) / 2) +
          Real.exp ((-(N : ℝ)) ^ 2 * (∑ k, a i k ^ 2) / 2)) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ => hi i),
          integral_finsetSum Finset.univ fun i _ => hi i]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add (exp_linear (a i) (N : ℝ)).1 (exp_linear (a i) (-(N : ℝ))).1,
            (exp_linear (a i) (N : ℝ)).2, (exp_linear (a i) (-(N : ℝ))).2]
    _ ≤ 1 + ∑ _i : ι, (2 * Real.exp ((N : ℝ) ^ 2 * β ^ 2 / 2)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        rw [two_mul]
        exact add_le_add (hb i _ rfl) (hb i _ (neg_sq _))
    _ = _ := by simp [momBound, N]

end Moments

end KacSpinGlass.Limit
