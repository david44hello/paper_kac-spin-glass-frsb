-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Defs
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Independent draws, finite marginals, and tests of overlap arrays by finite blocks

* `iid_integral_inj`, `sampleLaw_integral_inj`: the mean of a function of finitely many draws.
* `sampleLaw_exch`: the law of a random environment and i.i.d. draws from it does not change when
  the labels of the draws are permuted.
* `arr_ext`: a finite measure on arrays is determined by the continuous functions of finite blocks.
* `integral_nonpos_of_blocks`, `integral_nonpos_of_cut`: an inequality `∫ T(R) W ≤ 0` for all
  continuous nonnegative functions `T` of finite blocks of a random array `R` extends to bounded
  measurable nonnegative functions of the whole array.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Finite marginals of independent draws -/

section Marginal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem iid_map_inj {ι : Type*} [Fintype ι] {e : ι → ℕ} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun v i => v (e i)) =
      Measure.pi fun _ : ι => μ := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) he,
    Measure.infinitePi_eq_pi]

theorem iid_map_perm (s : Equiv.Perm ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun v i => v (s i)) =
      Measure.infinitePi fun _ : ℕ => μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) s.injective

theorem measurable_reindex {ι : Type*} (e : ι → ℕ) :
    Measurable fun (v : ℕ → X) (i : ι) => v (e i) := by fun_prop

theorem iid_integral_inj {ι : Type*} [Fintype ι] {e : ι → ℕ} (he : Function.Injective e)
    {f : (ι → X) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι => μ)) :
    ∫ v, f (fun i => v (e i)) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫ w, f w ∂(Measure.pi fun _ : ι => μ) := by
  rw [← iid_map_inj μ he, integral_map (measurable_reindex e).aemeasurable]
  rwa [iid_map_inj μ he]

end Marginal

section Sample

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X] {P : Measure α}
  [IsProbabilityMeasure P] {κ : Kernel α X} [IsMarkovKernel κ]

theorem sampleLaw_integral {F : α × (ℕ → X) → ℝ} (hF : Integrable F (sampleLaw P κ)) :
    ∫ p, F p ∂sampleLaw P κ =
      ∫ a, ∫ v, F (a, v) ∂(Measure.infinitePi fun _ : ℕ => κ a) ∂P :=
  Measure.integral_compProd hF

/-- The mean of a function of the environment and of finitely many draws. -/
theorem sampleLaw_integral_inj {ι : Type*} [Fintype ι] {e : ι → ℕ} (he : Function.Injective e)
    {f : α → (ι → X) → ℝ} (hf : Measurable fun p : α × (ι → X) => f p.1 p.2)
    (hi : Integrable (fun p => f p.1 fun i => p.2 (e i)) (sampleLaw P κ)) :
    ∫ p, f p.1 (fun i => p.2 (e i)) ∂sampleLaw P κ =
      ∫ a, ∫ w, f a w ∂(Measure.pi fun _ : ι => κ a) ∂P := by
  rw [sampleLaw_integral hi]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact iid_integral_inj (κ a) he (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- A property of one draw that holds almost surely holds for all draws. -/
theorem sampleLaw_ae_all {p : α → X → Prop} (hp : MeasurableSet {q : α × X | p q.1 q.2})
    (h : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, p a x) : ∀ᵐ q ∂sampleLaw P κ, ∀ i, p q.1 (q.2 i) := by
  rw [ae_all_iff]
  intro i
  have hm : MeasurableSet {q : α × (ℕ → X) | p q.1 (q.2 i)} :=
    (show Measurable fun q : α × (ℕ → X) => (q.1, q.2 i) by fun_prop) hp
  refine (Measure.ae_compProd_iff hm).mpr ?_
  filter_upwards [h] with a ha
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => κ a) i).quasiMeasurePreserving.ae ha

/-- Permuting the labels does not change the law. -/
theorem sampleLaw_exch (s : Equiv.Perm ℕ) :
    (sampleLaw P κ).map (fun p => (p.1, fun i => p.2 (s i))) = sampleLaw P κ := by
  have hm : Measurable fun p : α × (ℕ → X) => (p.1, fun i => p.2 (s i)) :=
    measurable_fst.prodMk ((measurable_reindex s).comp measurable_snd)
  ext t ht
  rw [Measure.map_apply hm ht]
  unfold sampleLaw
  rw [Measure.compProd_apply (hm ht), Measure.compProd_apply ht]
  refine lintegral_congr fun a => ?_
  have h := iid_map_perm (κ a) s
  change (Measure.infinitePi fun _ : ℕ => κ a) _ = (Measure.infinitePi fun _ : ℕ => κ a) _
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_reindex s) (measurable_prodMk_left ht)]
  rfl

/-- The law of an array of a function of pairs of draws does not change under permutations. -/
theorem sampleLaw_map_exch {f : (ℕ → X) → Arr} (hf : Measurable f)
    (h : ∀ (s : Equiv.Perm ℕ) v i j, f (fun l => v (s l)) i j = f v (s i) (s j))
    (s : Equiv.Perm ℕ) :
    ((sampleLaw P κ).map fun p => f p.2).map (fun R i j => R (s i) (s j)) =
      (sampleLaw P κ).map fun p => f p.2 := by
  have hm : Measurable fun p : α × (ℕ → X) => (p.1, fun i => p.2 (s i)) :=
    measurable_fst.prodMk ((measurable_reindex s).comp measurable_snd)
  have hs : Measurable fun (R : Arr) i j => R (s i) (s j) := by fun_prop
  have hf' : Measurable fun p : α × (ℕ → X) => f p.2 := hf.comp measurable_snd
  conv_rhs => rw [← sampleLaw_exch (P := P) (κ := κ) s]
  rw [Measure.map_map hs hf', Measure.map_map hf' hm]
  congr 1
  funext p i j
  exact (h s p.2 i j).symm

end Sample

/-! ## Finite blocks of an array -/

section Block

/-- The array that is `M` on the block of the labels `< n` and `0` elsewhere. -/
def unblock (n : ℕ) (M : Fin n → Fin n → ℝ) : Arr := fun i j =>
  if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem continuous_unblock (n : ℕ) : Continuous (unblock n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold unblock
  split_ifs <;> fun_prop

theorem continuous_block (n : ℕ) : Continuous (block n) := by
  unfold block
  fun_prop

theorem climit_measurable_block (n : ℕ) : Measurable (block n) := (continuous_block n).measurable

theorem unblock_block {n i j : ℕ} (hi : i < n) (hj : j < n) (R : Arr) :
    unblock n (block n R) i j = R i j := by
  simp [unblock, block, hi, hj]

theorem tendsto_unblock (R : Arr) : Tendsto (fun n => unblock n (block n R)) atTop (𝓝 R) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max i j)] with n hn
  exact (unblock_block ((le_max_left i j).trans_lt hn) ((le_max_right i j).trans_lt hn) R).symm

end Block

/-! ## Tests by finite blocks -/

section Tests

open scoped BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Arr}
  {W : Ω → ℝ} {C : ℝ}

/-- A bounded function times a bounded weight is integrable. -/
theorem climit_integrable_test (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {Φ : Arr → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ R, |Φ R| ≤ B) :
    Integrable (fun ω => Φ (X ω) * W ω) P := by
  refine Integrable.of_bound ((hΦ.comp hX).aestronglyMeasurable.mul hW) (B * C) ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _) hω (abs_nonneg _) ((abs_nonneg _).trans (hB (X ω)))

theorem tendsto_integral_blocks (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) (F : Arr →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (unblock n (block n (X ω))) * W ω ∂P) atTop
      (𝓝 (∫ ω, F (X ω) * W ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖ * C) (fun n => ?_)
    (integrable_const _) (fun n => ?_) (ae_of_all _ fun ω => ?_)
  · have h : Measurable fun ω => F (unblock n (block n (X ω))) :=
      (F.continuous.comp ((continuous_unblock n).comp (continuous_block n))).measurable.comp hX
    exact h.aestronglyMeasurable.mul hW
  · filter_upwards [hC] with ω hω
    rw [norm_mul]
    exact mul_le_mul (F.norm_coe_le_norm _) hω (norm_nonneg _) (norm_nonneg _)
  · exact ((F.continuous.tendsto _).comp (tendsto_unblock (X ω))).mul_const _

/-- The inequality for bounded continuous functions of the whole array. -/
theorem integral_nonpos_of_blocks_cont (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : (Fin n → Fin n → ℝ) → ℝ, Continuous T → (∀ x, 0 ≤ T x) →
      (∃ B, ∀ x, T x ≤ B) → ∫ ω, T (block n (X ω)) * W ω ∂P ≤ 0)
    (F : Arr →ᵇ ℝ) (hF : ∀ R, 0 ≤ F R) : ∫ ω, F (X ω) * W ω ∂P ≤ 0 := by
  refine le_of_tendsto (tendsto_integral_blocks hX hW hC F) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact h n hn (fun M => F (unblock n M)) (F.continuous.comp (continuous_unblock n))
    (fun _ => hF _) ⟨‖F‖, fun x => (le_abs_self _).trans (F.norm_coe_le_norm _)⟩

/-- A bounded measurable nonnegative function of an array is close in mean to a bounded continuous
nonnegative one. -/
theorem exists_cont_test (hX : Measurable X) {Φ : Arr → ℝ} (hΦ : Measurable Φ)
    (h0 : ∀ R, 0 ≤ Φ R) {B : ℝ} (hB : ∀ R, Φ R ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Arr →ᵇ ℝ, (∀ R, 0 ≤ F R) ∧ ∫ ω, |Φ (X ω) - F (X ω)| ∂P ≤ ε := by
  have hi : Integrable Φ (P.map X) := by
    refine Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 R)]
    exact hB R
  obtain ⟨g, hg, -⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  let F : Arr →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun R => |g R|)
    g.continuous.abs ‖g‖ fun R => by simpa using g.norm_coe_le_norm R
  refine ⟨F, fun R => abs_nonneg _, ?_⟩
  have hm : Measurable fun R => ‖Φ R - g R‖ := (hΦ.sub g.continuous.measurable).norm
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable] at hg
  have hgi : Integrable (fun ω => ‖Φ (X ω) - g (X ω)‖) P := by
    refine Integrable.of_bound (hm.comp hX).aestronglyMeasurable (B + ‖g‖)
      (ae_of_all _ fun ω => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (g.norm_coe_le_norm _))
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact hB _
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hgi
    (ae_of_all _ fun ω => ?_)).trans hg
  have h := abs_abs_sub_abs_le (Φ (X ω)) (g (X ω))
  rwa [abs_of_nonneg (h0 (X ω))] at h

/-- **From finite blocks to the whole array.** -/
theorem integral_nonpos_of_blocks (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : (Fin n → Fin n → ℝ) → ℝ, Continuous T → (∀ x, 0 ≤ T x) →
      (∃ B, ∀ x, T x ≤ B) → ∫ ω, T (block n (X ω)) * W ω ∂P ≤ 0)
    {Φ : Arr → ℝ} (hΦ : Measurable Φ) (h0 : ∀ R, 0 ≤ Φ R) {B : ℝ} (hB : ∀ R, Φ R ≤ B) :
    ∫ ω, Φ (X ω) * W ω ∂P ≤ 0 := by
  have hB' : ∀ R, |Φ R| ≤ B := fun R => (abs_of_nonneg (h0 R)).trans_le (hB R)
  have key : ∀ ε : ℝ, 0 < ε → ∫ ω, Φ (X ω) * W ω ∂P ≤ 0 + ε * |C| := by
    intro ε hε
    obtain ⟨F, hF0, hF⟩ := exists_cont_test (P := P) hX hΦ h0 hB hε
    have h1 := integral_nonpos_of_blocks_cont hX hW hC h F hF0
    have hiΦ := climit_integrable_test hX hW hC hΦ hB'
    have hiF := climit_integrable_test hX hW hC F.continuous.measurable
      fun R => F.norm_coe_le_norm R
    have hd : Integrable (fun ω => |Φ (X ω) - F (X ω)|) P := by
      refine Integrable.of_bound
        (continuous_abs.measurable.comp ((hΦ.comp hX).sub
          (F.continuous.measurable.comp hX))).aestronglyMeasurable (B + ‖F‖)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hB' _) (F.norm_coe_le_norm _))
    have h2 : ∫ ω, (Φ (X ω) * W ω - F (X ω) * W ω) ∂P ≤ ∫ ω, |Φ (X ω) - F (X ω)| * |C| ∂P := by
      refine integral_mono_ae (hiΦ.sub hiF) (hd.mul_const _) ?_
      filter_upwards [hC] with ω hω
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hω.trans (le_abs_self C)) (abs_nonneg _)
    rw [integral_sub hiΦ hiF, integral_mul_const] at h2
    have h3 := mul_le_mul_of_nonneg_right hF (abs_nonneg C)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => (key (δ / (|C| + 1)) (by positivity)).trans ?_
  have : δ / (|C| + 1) * |C| ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

/-- The truncated quotient `Φ / χ`. -/
noncomputable def cutDiv (χ Φ : Arr → ℝ) (m : ℕ) (R : Arr) : ℝ :=
  if ((m : ℝ) + 1)⁻¹ ≤ χ R then Φ R / χ R else 0

theorem cutDiv_nonneg {χ Φ : Arr → ℝ} (hχ : ∀ R, 0 ≤ χ R) (hΦ : ∀ R, 0 ≤ Φ R) (m : ℕ) (R : Arr) :
    0 ≤ cutDiv χ Φ m R := by
  unfold cutDiv
  split_ifs
  · exact div_nonneg (hΦ R) (hχ R)
  · exact le_rfl

theorem cutDiv_le {χ Φ : Arr → ℝ} (hΦ : ∀ R, 0 ≤ Φ R) {B : ℝ} (hB : ∀ R, Φ R ≤ B) (m : ℕ)
    (R : Arr) : cutDiv χ Φ m R ≤ B * ((m : ℝ) + 1) := by
  have hB0 : 0 ≤ B := (hΦ R).trans (hB R)
  unfold cutDiv
  split_ifs with h
  · have hm : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    rw [div_eq_mul_inv]
    exact mul_le_mul (hB R) (inv_le_of_inv_le₀ (by positivity) h)
      (inv_nonneg.mpr (hm.le.trans h)) hB0
  · positivity

theorem cutDiv_mul_abs_le {χ Φ : Arr → ℝ} (hΦ : ∀ R, 0 ≤ Φ R) {B : ℝ}
    (hB : ∀ R, Φ R ≤ B) (m : ℕ) (R : Arr) : |cutDiv χ Φ m R * χ R| ≤ B := by
  have hB0 : 0 ≤ B := (hΦ R).trans (hB R)
  unfold cutDiv
  split_ifs with h
  · have hm : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    rw [div_mul_cancel₀ _ (hm.trans_le h).ne', abs_of_nonneg (hΦ R)]
    exact hB R
  · simpa using hB0

theorem measurable_cutDiv {χ Φ : Arr → ℝ} (hχ : Measurable χ) (hΦ : Measurable Φ) (m : ℕ) :
    Measurable (cutDiv χ Φ m) :=
  Measurable.ite (measurableSet_le measurable_const hχ) (hΦ.div hχ) measurable_const

theorem tendsto_cutDiv {χ Φ : Arr → ℝ} (h : ∀ R, Φ R ≠ 0 → 0 < χ R) (R : Arr) :
    Tendsto (fun m => cutDiv χ Φ m R * χ R) atTop (𝓝 (Φ R)) := by
  by_cases hR : Φ R = 0
  · refine tendsto_const_nhds.congr fun m => ?_
    unfold cutDiv
    split_ifs <;> simp [hR]
  · have hχ := h R hR
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [ht.eventually_le_const hχ] with m hm
    rw [cutDiv, ite_eq_left hm, div_mul_cancel₀ _ hχ.ne']

/-- **From finite blocks to the whole array, with a cutoff** `χ` that is positive where the test
function does not vanish. -/
theorem integral_nonpos_of_cut (hX : Measurable X) (hW : AEStronglyMeasurable W P)
    (hC : ∀ᵐ ω ∂P, |W ω| ≤ C) {χ : Arr → ℝ} (hχ : Measurable χ) (hχ0 : ∀ R, 0 ≤ χ R)
    (hχ1 : ∀ R, χ R ≤ 1) {N : ℕ}
    (h : ∀ n, N ≤ n → ∀ T : (Fin n → Fin n → ℝ) → ℝ, Continuous T → (∀ x, 0 ≤ T x) →
      (∃ B, ∀ x, T x ≤ B) → ∫ ω, T (block n (X ω)) * (χ (X ω) * W ω) ∂P ≤ 0)
    {Φ : Arr → ℝ} (hΦ : Measurable Φ) (h0 : ∀ R, 0 ≤ Φ R) {B : ℝ} (hB : ∀ R, Φ R ≤ B)
    (hcut : ∀ R, Φ R ≠ 0 → 0 < χ R) : ∫ ω, Φ (X ω) * W ω ∂P ≤ 0 := by
  have hW' : AEStronglyMeasurable (fun ω => χ (X ω) * W ω) P :=
    (hχ.comp hX).aestronglyMeasurable.mul hW
  have hC' : ∀ᵐ ω ∂P, |χ (X ω) * W ω| ≤ C := by
    filter_upwards [hC] with ω hω
    rw [abs_mul, abs_of_nonneg (hχ0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans hω
  have hlim : Tendsto (fun m => ∫ ω, cutDiv χ Φ m (X ω) * (χ (X ω) * W ω) ∂P) atTop
      (𝓝 (∫ ω, Φ (X ω) * W ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * C) (fun m => ?_)
      (integrable_const _) (fun m => ?_) (ae_of_all _ fun ω => ?_)
    · exact ((measurable_cutDiv hχ hΦ m).comp hX).aestronglyMeasurable.mul hW'
    · filter_upwards [hC] with ω hω
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul (cutDiv_mul_abs_le h0 hB m _) hω (norm_nonneg _)
        ((h0 (X ω)).trans (hB _))
    · simp_rw [← mul_assoc]
      exact (tendsto_cutDiv hcut (X ω)).mul_const _
  refine le_of_tendsto hlim (Eventually.of_forall fun m => ?_)
  exact integral_nonpos_of_blocks hX hW' hC' h (measurable_cutDiv hχ hΦ m)
    (cutDiv_nonneg hχ0 h0 m) (cutDiv_le h0 hB m)

/-- **Finite blocks determine the law of an array.** -/
theorem arr_ext {μ ν : Measure Arr} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T → (∃ B, ∀ x, |T x| ≤ B) →
      ∫ R, T (block n R) ∂μ = ∫ R, T (block n R) ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have h1 (ρ : Measure Arr) [IsFiniteMeasure ρ] := tendsto_integral_blocks (P := ρ) (X := id)
    (W := fun _ => 1) (C := 1) measurable_id aestronglyMeasurable_const (by simp) F
  simp only [mul_one, id] at h1
  refine tendsto_nhds_unique (h1 μ) ((h1 ν).congr fun n => ?_)
  exact (h n (fun M => F (unblock n M)) (F.continuous.comp (continuous_unblock n))
    ⟨‖F‖, fun x => F.norm_coe_le_norm _⟩).symm

end Tests

end KacSpinGlass.Limit
