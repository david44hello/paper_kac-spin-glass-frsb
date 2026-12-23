-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Identification
public import KacSpinGlass.Proofs.Analysis
public import KacSpinGlass.Proofs.PressureInterpolation
public import KacSpinGlass.Proofs.Oscillation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Kac systems satisfy the finite-volume inputs of the identification step

* Replica Gibbs averages are linear, monotone, normalized positive functionals of the test
  function; the disorder averages `kacMoment` inherit these properties, and both are invariant
  under relabelling of the replicas.
* Cubic windows: membership, translation, monotonicity in the side and cardinality.
* For `L > 2 rK R` every residue class modulo `L` contains at most one integer point of the
  support of `J_R`, so `max J_{R,L} ≤ max K / Z_R ≤ max K / R^d → 0`.
* Assembly of `LocalInputs` for the Kac systems on the macroblocks `D_0 = {0, …, W-1}^d`,
  `W = ⌊A₀ R^{1+c}⌋`, from window synchronization, deviation suppression and the energy identity.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Replica Gibbs averages -/

section Gibbs

variable {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem ident_Z_pos : 0 < ∑ τ : S → Bool, Real.exp (H τ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The total replica weight factorizes: `∑_σ ∏_a e^{H(σ^a)} = Z^{|ι|}`. -/
theorem ident_sum_prod_exp :
    ∑ σ : ι → S → Bool, ∏ a, Real.exp (H (σ a)) = (∑ τ, Real.exp (H τ)) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) τ => Real.exp (H τ))]
  simp [Finset.prod_const, Finset.card_univ]

theorem ident_gibbsAvg_add (f g : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => f σ + g σ) = gibbsAvg H ι f + gibbsAvg H ι g := by
  unfold gibbsAvg
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [mul_add]

theorem ident_gibbsAvg_const_mul (c : ℝ) (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => c * f σ) = c * gibbsAvg H ι f := by
  unfold gibbsAvg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem ident_gibbsAvg_sum {κ : Type} (s : Finset κ) (f : κ → (ι → S → Bool) → ℝ) :
    gibbsAvg H ι (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, gibbsAvg H ι (f i) := by
  unfold gibbsAvg
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem ident_gibbsAvg_const (c : ℝ) : gibbsAvg H ι (fun _ => c) = c := by
  unfold gibbsAvg
  rw [← Finset.sum_mul, ident_sum_prod_exp]
  have : (∑ τ, Real.exp (H τ)) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (ident_Z_pos H).ne'
  field_simp

theorem ident_gibbsAvg_mono {f g : (ι → S → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    gibbsAvg H ι f ≤ gibbsAvg H ι g := by
  unfold gibbsAvg
  apply div_le_div_of_nonneg_right _ (pow_nonneg (ident_Z_pos H).le _)
  exact Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (h σ) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem ident_abs_gibbsAvg_le (f : (ι → S → Bool) → ℝ) :
    |gibbsAvg H ι f| ≤ gibbsAvg H ι (fun σ => |f σ|) := by
  rw [abs_le]
  constructor
  · have h := ident_gibbsAvg_mono H ι (f := fun σ => (-1) * |f σ|) (g := f)
      (fun σ => by linarith [neg_abs_le (f σ)])
    rw [ident_gibbsAvg_const_mul] at h
    linarith
  · exact ident_gibbsAvg_mono H ι fun σ => le_abs_self _

theorem ident_abs_gibbsAvg_le_sum (f : (ι → S → Bool) → ℝ) :
    |gibbsAvg H ι f| ≤ ∑ σ, |f σ| := by
  refine (ident_abs_gibbsAvg_le H ι f).trans ?_
  calc gibbsAvg H ι (fun σ => |f σ|) ≤ gibbsAvg H ι (fun _ => ∑ τ, |f τ|) :=
        ident_gibbsAvg_mono H ι fun σ =>
          Finset.single_le_sum (f := fun τ => |f τ|) (fun τ _ => abs_nonneg _)
            (Finset.mem_univ σ)
    _ = ∑ τ, |f τ| := ident_gibbsAvg_const H ι _

/-- Relabelling the replicas along a bijection does not change the replica average. -/
theorem ident_gibbsAvg_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H ι f = gibbsAvg H κ (fun τ => f (fun a => τ (e a))) := by
  unfold gibbsAvg
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_apply_apply]
  congr 1
  exact (Equiv.prod_comp e.symm (fun k => Real.exp (H (σ k)))).symm

end Gibbs

/-! ## Disorder averages -/

section Moments

variable {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

instance ident_isProbabilityMeasure_stdGaussian (κ : Type) [Fintype κ] :
    IsProbabilityMeasure (stdGaussian κ) := by
  unfold stdGaussian
  infer_instance

theorem ident_measurable_gibbsAvg (f : (ι → Λ → Bool) → ℝ) :
    Measurable fun g : Λ × Λ → ℝ => gibbsAvg (gaussHam (kacCoeff J β) g) ι f := by
  unfold gibbsAvg gaussHam
  fun_prop

theorem ident_integrable_gibbsAvg (f : (ι → Λ → Bool) → ℝ) :
    Integrable (fun g => gibbsAvg (gaussHam (kacCoeff J β) g) ι f) (stdGaussian (Λ × Λ)) :=
  Integrable.of_bound (ident_measurable_gibbsAvg J β ι f).aestronglyMeasurable (∑ σ, |f σ|)
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact ident_abs_gibbsAvg_le_sum _ ι f)

theorem ident_kacMoment_add (f g : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => f σ + g σ) = kacMoment J β ι f + kacMoment J β ι g := by
  unfold kacMoment
  simp_rw [ident_gibbsAvg_add]
  exact integral_add (ident_integrable_gibbsAvg J β ι f) (ident_integrable_gibbsAvg J β ι g)

theorem ident_kacMoment_const_mul (c : ℝ) (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => c * f σ) = c * kacMoment J β ι f := by
  unfold kacMoment
  simp_rw [ident_gibbsAvg_const_mul]
  exact integral_const_mul c _

theorem ident_kacMoment_sub (f g : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => f σ - g σ) = kacMoment J β ι f - kacMoment J β ι g := by
  have h := ident_kacMoment_add J β ι f (fun σ => (-1) * g σ)
  rw [ident_kacMoment_const_mul] at h
  have e : (fun σ => f σ - g σ) = fun σ => f σ + (-1) * g σ := by
    funext σ
    ring
  rw [e, h]
  ring

theorem ident_kacMoment_sum {κ : Type} (s : Finset κ) (f : κ → (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, kacMoment J β ι (f i) := by
  unfold kacMoment
  simp_rw [ident_gibbsAvg_sum]
  exact integral_finsetSum s fun i _ => ident_integrable_gibbsAvg J β ι (f i)

theorem ident_kacMoment_const (c : ℝ) : kacMoment J β ι (fun _ => c) = c := by
  unfold kacMoment
  simp_rw [ident_gibbsAvg_const]
  simp

theorem ident_kacMoment_mono {f g : (ι → Λ → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    kacMoment J β ι f ≤ kacMoment J β ι g :=
  integral_mono (ident_integrable_gibbsAvg J β ι f) (ident_integrable_gibbsAvg J β ι g)
    fun _ => ident_gibbsAvg_mono _ ι h

theorem ident_abs_kacMoment_le (f : (ι → Λ → Bool) → ℝ) :
    |kacMoment J β ι f| ≤ kacMoment J β ι (fun σ => |f σ|) := by
  unfold kacMoment
  calc |∫ g, gibbsAvg (gaussHam (kacCoeff J β) g) ι f ∂(stdGaussian (Λ × Λ))|
      ≤ ∫ g, |gibbsAvg (gaussHam (kacCoeff J β) g) ι f| ∂(stdGaussian (Λ × Λ)) :=
        abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (ident_integrable_gibbsAvg J β ι f).abs
        (ident_integrable_gibbsAvg J β ι _) fun g => ident_abs_gibbsAvg_le _ ι f

/-- Relabelling the replicas along a bijection does not change the disorder average. -/
theorem ident_kacMoment_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β ι f = kacMoment J β κ (fun τ => f (fun a => τ (e a))) := by
  unfold kacMoment
  congr 1
  funext g
  exact ident_gibbsAvg_reindex _ ι e f

end Moments

/-! ## Spins, overlaps and cubic windows -/

theorem ident_abs_spin_mul (a b : Bool) : |spin a * spin b| = 1 := by
  cases a <;> cases b <;> simp [spin]

theorem ident_abs_overlap_le {S : Type} (D : Finset S) (σ τ : S → Bool) :
    |overlap D σ τ| ≤ 1 := by
  unfold overlap
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos D.card with h | h
  · simp [h]
  · calc ((D.card : ℝ))⁻¹ * |∑ x ∈ D, spin (σ x) * spin (τ x)|
        ≤ ((D.card : ℝ))⁻¹ * ∑ x ∈ D, |spin (σ x) * spin (τ x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = 1 := by
          rw [Finset.sum_congr rfl (fun x _ => ident_abs_spin_mul _ _), Finset.sum_const,
            nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

section Cube

variable {d L : ℕ}

theorem ident_mem_cube {x₀ z : Torus d L} {s : ℕ} :
    z ∈ cube x₀ s ↔ ∃ y : Fin d → Fin s, x₀ + (fun i => ((y i : ℕ) : ZMod L)) = z := by
  simp [cube]

theorem ident_mem_cube_sub {x v z : Torus d L} {s : ℕ} :
    z ∈ cube (x - v) s ↔ z + v ∈ cube x s := by
  simp only [ident_mem_cube]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [← hy, sub_add_eq_add_sub, sub_add_cancel]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [sub_add_eq_add_sub, hy, add_sub_cancel_right]⟩

theorem ident_cube_sub_image (x v : Torus d L) (s : ℕ) :
    (cube (x - v) s).image (· + v) = cube x s := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ident_mem_cube_sub.mp hw
  · intro hz
    exact ⟨z - v, ident_mem_cube_sub.mpr (by simpa using hz), sub_add_cancel z v⟩

/-- The overlap on a translated window of translated configurations. -/
theorem ident_overlap_shift (x v : Torus d L) (s : ℕ) (σ τ : Torus d L → Bool) :
    overlap (cube (x - v) s) (fun y => σ (y + v)) (fun y => τ (y + v)) =
      overlap (cube x s) σ τ := by
  unfold overlap
  rw [← ident_cube_sub_image x v s, Finset.card_image_of_injective _ (add_left_injective v),
    Finset.sum_image (fun a _ b _ h => add_right_cancel h)]

theorem ident_cube_subset_shift {x x₀ : Torus d L} {s W : ℕ} (h : cube x s ⊆ cube x₀ W) :
    cube (x - x₀) s ⊆ cube 0 W := by
  intro z hz
  have h2 : z ∈ cube (x₀ - x₀) W := ident_mem_cube_sub.mpr (h (ident_mem_cube_sub.mp hz))
  simpa using h2

theorem ident_mem_cube_shift {z x₀ : Torus d L} {W : ℕ} (h : z ∈ cube x₀ W) :
    z - x₀ ∈ cube 0 W := by
  have h2 : z - x₀ ∈ cube (x₀ - x₀) W := ident_mem_cube_sub.mpr (by simpa using h)
  simpa using h2

theorem ident_cube_mono (x : Torus d L) {s s' : ℕ} (h : s ≤ s') : cube x s ⊆ cube x s' := by
  intro z hz
  rw [ident_mem_cube] at hz ⊢
  obtain ⟨y, rfl⟩ := hz
  exact ⟨fun i => Fin.castLE h (y i), rfl⟩

theorem ident_cube_zero (hd : 1 ≤ d) (x : Torus d L) : cube x 0 = ∅ := by
  have : IsEmpty (Fin d → Fin 0) := ⟨fun y => (y ⟨0, hd⟩).elim0⟩
  simp [cube]

theorem ident_card_cube [NeZero L] (x : Torus d L) {W : ℕ} (hW : W ≤ L) :
    (cube x W).card = W ^ d := by
  unfold cube
  rw [Finset.card_image_of_injective]
  · simp
  intro y y' h
  have h' : (fun i => ((y i : ℕ) : ZMod L)) = fun i => ((y' i : ℕ) : ZMod L) := add_left_cancel h
  funext i
  have hi := congrArg ZMod.val (congrFun h' i)
  simp only [ZMod.val_natCast] at hi
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (y i).isLt hW),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (y' i).isLt hW)] at hi
  exact Fin.ext hi

end Cube

/-! ## The maximum of the coupling profile -/

section Range

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}

theorem ident_K_bdd (hK : Admissible d K rK) : ∃ M, ∀ x, K x ≤ M := by
  have hcs : HasCompactSupport K :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) rK) fun x hx => by
      by_contra hne
      exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using hK.support x hne)
  obtain ⟨C, hC⟩ := hK.smooth.continuous.bounded_above_of_compact_support hcs
  exact ⟨C, fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x)⟩

/-- When `L > 2 rK R`, every value of `J_{R,L}` is at most `M / Z_R` for a bound `M` of `K`:
each residue class modulo `L` meets the support of `J_R` in at most one point. -/
theorem ident_kacProfile_le (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R)
    (hZ : 0 < latticeMass K R) {M : ℝ} (hM : ∀ x, K x ≤ M) {L : ℕ} [NeZero L]
    (hL : 2 * rK * R < L) (x : Torus d L) :
    kacProfile K R L x ≤ M / latticeMass K R := by
  have hM0 : 0 ≤ M := (hK.nonneg 0).trans (hM 0)
  have huniq : ∀ y y' : {y : Fin d → ℤ // reduceMod d L y = x},
      latticeProfile K R y ≠ 0 → latticeProfile K R y' ≠ 0 → y = y' := by
    intro y y' hy hy'
    apply Subtype.ext
    funext i
    have h1 := abs_le.mp (Oscillation_coord_le hK hR hy i)
    have h2 := abs_le.mp (Oscillation_coord_le hK hR hy' i)
    have hmod : ((y.1 i : ℤ) : ZMod L) = ((y'.1 i : ℤ) : ZMod L) := by
      have := congrFun (y.2.trans y'.2.symm) i
      simpa [reduceMod] using this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
    have hlt : |y'.1 i - y.1 i| < (L : ℤ) := by
      have : |((y'.1 i - y.1 i : ℤ) : ℝ)| < (L : ℝ) := by
        rw [Int.cast_sub]
        exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hL
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hmod hlt
    omega
  unfold kacProfile periodize
  by_cases hex : ∃ y : {y : Fin d → ℤ // reduceMod d L y = x}, latticeProfile K R y ≠ 0
  · obtain ⟨y₀, hy₀⟩ := hex
    rw [tsum_eq_single y₀ (fun y hy => by_contra fun hne => hy (huniq y y₀ hne hy₀))]
    exact div_le_div_of_nonneg_right (hM _) hZ.le
  · push Not at hex
    rw [tsum_congr hex, tsum_zero]
    exact div_nonneg hM0 hZ.le

/-- Along `R_n → ∞` with `L_n / R_n^{1+c} → ∞`, eventually `B R_n^{1+c} ≤ L_n` and `1 ≤ R_n`. -/
theorem ident_eventually_L_ge {c : ℝ} {L : ℕ → ℕ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (B : ℝ) :
    ∀ᶠ n in atTop, B * R n ^ (1 + c) ≤ L n ∧ 1 ≤ R n := by
  filter_upwards [hR.eventually_ge_atTop 1, hLR.eventually_ge_atTop B] with n hn1 hnB
  have hpos : 0 < R n ^ (1 + c) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨(le_div_iff₀ hpos).mp hnB, hn1⟩

theorem ident_floor_tendsto {c A₀ : ℝ} (hc : 0 < c) (hA₀ : 0 < A₀) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => ⌊A₀ * R n ^ (1 + c)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (((tendsto_rpow_atTop (by linarith)).comp hR).const_mul_atTop hA₀)

end Range

/-! ## Assembly of the finite-volume inputs -/

/-- The finite-volume inputs for the Kac systems on the macroblocks, from the window
synchronization at the corner `0`, deviation suppression and the energy identity on the
macroblocks. -/
theorem ident_sec_4_3_inputs_of {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β c q2 : ℝ} {Cons : Set Construction} (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (hcav : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube (0 : Torus d (L n)) ⌊A₀ * R n ^ (1 + c)⌋₊,
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
          overlap (cube (0 : Torus d (L n)) ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε)
    (hdev : ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ)) atTop (𝓝 0))
    (hen : Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2) fun σ =>
      overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2)) :
    LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) where
  profile := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have hpsd := lemma_2_1_psd_proof hK hn (L n)
    have hZ : 0 < latticeMass K (R n) := lt_of_lt_of_le (pow_pos hn d) hpsd.1
    exact ⟨sec_1_1_kacProfile_coupling_proof hK hn hZ (L n), hpsd.2.1⟩
  range := by
    intro ε hε
    obtain ⟨M, hM⟩ := ident_K_bdd hK
    have hM0 : 0 ≤ M := (hK.nonneg 0).trans (hM 0)
    have hpow : Tendsto (fun n => M / R n ^ d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp hR)
    filter_upwards [hpow.eventually (eventually_le_nhds hε),
      ident_eventually_L_ge hR hLR (2 * |rK| + 1)] with n hnε hnL z
    obtain ⟨hnL, hn1⟩ := hnL
    have hn0 : 0 < R n := by linarith
    have hpsd := lemma_2_1_psd_proof hK hn0 (L n)
    have hZ : 0 < latticeMass K (R n) := lt_of_lt_of_le (pow_pos hn0 d) hpsd.1
    have hRR : R n ≤ R n ^ (1 + c) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤ 1 + c)
    have hL2 : 2 * rK * R n < L n := by
      have h1 : 2 * rK * R n ≤ 2 * |rK| * R n :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self rK]) hn0.le
      have h2 : (2 * |rK| + 1) * R n ≤ (2 * |rK| + 1) * R n ^ (1 + c) :=
        mul_le_mul_of_nonneg_left hRR (by positivity)
      nlinarith
    calc kacProfile K (R n) (L n) z ≤ M / latticeMass K (R n) :=
          ident_kacProfile_le hK hn0 hZ hM hL2 z
      _ ≤ M / R n ^ d := div_le_div_of_nonneg_left hM0 (pow_pos hn0 d) hpsd.1
      _ ≤ ε := hnε
  window := by
    have hW := ident_floor_tendsto hc hA₀ hR
    have hWL : ∀ᶠ n in atTop, ⌊A₀ * R n ^ (1 + c)⌋₊ ≤ L n :=
      (ident_eventually_L_ge hR hLR A₀).mono fun n hn =>
        (Nat.floor_mono hn.1).trans (Nat.floor_natCast _).le
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' atTop ?_ hW)
    filter_upwards [hWL] with n hn
    rw [ident_card_cube 0 hn]
    exact Nat.le_self_pow (by omega) _
  energy := hen
  cavity := hcav
  deviation := hdev

/-! ## The cited rows, as hypotheses

Each abbreviation below is, verbatim, the statement of the corresponding row: window
synchronization (`prop_3_2_window`), macroblock deviation suppression (`lemma_4_1`), the energy
identity (`lemma_4_2`), synchronization of local monomials (`prop_3_4`), and translation invariance
of disorder-averaged statistics. -/

/-- The statement of `prop_3_2_window`. -/
abbrev ident_WindowSyncStatement : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
    (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
    (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_hA₀ : 0 < A₀)
    (x₀ : ∀ n, Torus d (L n)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊,
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
          overlap (cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε

/-- The statement of `lemma_4_1`. -/
abbrev ident_DeviationStatement : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
    (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (Cons : Set Construction) (_hdev : SKDeviationBound β Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
    (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_hA₀ : 0 < A₀),
    ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ)) atTop (𝓝 0)

/-- The statement of `lemma_4_2`. -/
abbrev ident_EnergyStatement : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
    (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (_hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
    (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_hA₀ : 0 < A₀),
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2) fun σ =>
      overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2)

/-- The statement of `prop_3_4`. -/
abbrev ident_MonomialSyncStatement : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
    (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
    (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ)
    {k : ℕ} (f : (Fin k → Bool) → ℝ) (_hf : ∀ v, |f v| ≤ 1)
    (x x' : ∀ n, Torus d (L n)) (s s' : ℕ → ℕ) (_hs : Tendsto s atTop atTop)
    (_hs' : Tendsto s' atTop atTop)
    (_hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊),
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
      (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0)

/-- Translation invariance of disorder-averaged Kac statistics. -/
abbrev ident_TranslationHyp : Prop :=
  ∀ {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β : ℝ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (f : (ι → Λ → Bool) → ℝ) (v : Λ),
    kacMoment J β ι (fun σ => f (fun a x => σ a (x + v))) = kacMoment J β ι f

/-- **Section 4.3** (the Kac model satisfies the inputs of the identification step), assuming
window synchronization, macroblock deviation suppression and the energy identity in the form of
the corresponding statements. -/
theorem sec_4_3_inputs_proof (HW : ident_WindowSyncStatement) (H41 : ident_DeviationStatement)
    (H42 : ident_EnergyStatement)
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) :=
  ident_sec_4_3_inputs_of hd hK hc L R hR hLR A₀ hA₀
    (HW hd hK hβ hc hca Cβ hAL L R hR hLR A₀ hA₀ fun _ => 0)
    (H41 hd hK hβ hc hca Cβ hAL Cons hdev L R hR hLR A₀ hA₀)
    (H42 hd hK hβ hc hca Cβ hAL q2 hq2 L R hR hLR A₀ hA₀)

end KacSpinGlass
