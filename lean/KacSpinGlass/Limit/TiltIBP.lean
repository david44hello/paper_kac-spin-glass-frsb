-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.FieldFormula
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gaussian integration by parts under the cavity law

`cavity_ibp`: for vectors `v_1, …, v_n, v_{n+1}` of the cavity law, a bounded function `F` of the
first `n` vectors and a `C¹` function `f` of exponential growth,

`E[F Y(v_i) f(Y(v_j))] = β² E[F (⟪v_i, v_j⟫ f'(Y(v_j)) + f(Y(v_j)) ∑_{l ≤ n} ⟪v_i, v_l⟫ tanh Y(v_l)
  - n f(Y(v_j)) ⟪v_i, v_{n+1}⟫ tanh Y(v_{n+1}))]`,

with the true inner products, `⟪v_i, v_i⟫ = ‖v_i‖²`. In Lean the labels are `0, …, n-1` and `n`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ## One more vector -/

section Succ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {a y : E → ℝ} {n : ℕ}

/-- The vectors `v` followed by `w`. -/
def snocVec (v : Fin n → E) (w : E) : Fin (n + 1) → E := Fin.snoc (α := fun _ => E) v w

@[simp] theorem snocVec_castSucc (v : Fin n → E) (w : E) (l : Fin n) :
    snocVec v w l.castSucc = v l := Fin.snoc_castSucc (α := fun _ => E) _ _ _

@[simp] theorem snocVec_last (v : Fin n → E) (w : E) : snocVec v w (Fin.last n) = w :=
  Fin.snoc_last (α := fun _ => E) _ _

theorem integral_pi_succ {H : (Fin (n + 1) → E) → ℝ}
    (hH : Integrable H (Measure.pi fun _ : Fin (n + 1) => μ)) :
    ∫ v, H v ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ v, ∫ w, H (snocVec v w) ∂μ ∂(Measure.pi fun _ : Fin n => μ) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
  have he : ∀ q : E × (Fin n → E),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).symm q
        = snocVec q.2 q.1 := fun q => by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_last' _ _
  have hi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hH
  rw [← mp.integral_comp', integral_prod_symm (fun q : E × (Fin n → E) => H
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).symm q)) hi]
  simp only [he]

theorem tiltW_snocVec (v : Fin n → E) (w : E) :
    tiltW μ a y (n + 1) (snocVec v w)
      = tiltW μ a y n v * (a w * Real.cosh (y w) / tiltZ μ a y) := by
  rw [tiltW, tiltW, Fin.prod_univ_castSucc]
  simp only [snocVec_castSucc, snocVec_last]
  rw [pow_succ, mul_div_mul_comm]

/-- Integration over the last vector turns `⟪u, w⟫ tanh Y(w)` into `D / Z`. -/
theorem integral_last_vector (ha : IsTiltWeight a) (hy : Measurable y) {k : E → ℝ}
    (hkm : Measurable k) (hk : ∀ᵐ w ∂μ, |k w| ≤ 1)
    (hi : Integrable (fun w => a w * Real.cosh (y w)) μ) (hZ : tiltZ μ a y ≠ 0) {f f' : ℝ → ℝ}
    (j : Fin n) (s t : Fin n → ℝ) :
    ∫ w, a w * Real.cosh (y w) / tiltZ μ a y
        * ibpTerm n f f' j s t (k w * Real.tanh (y w)) ∂μ
      = ibpTerm n f f' j s t (tiltD μ a y k / tiltZ μ a y) := by
  have hD : Integrable (fun w => a w * (k w * Real.sinh (y w))) μ := by
    refine hi.mono' (ha.meas.mul (hkm.mul (Real.measurable_sinh.comp hy))).aestronglyMeasurable ?_
    filter_upwards [hk] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha.pos w)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hw (abs_sinh_le_cosh _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)) (ha.pos w).le
  have h1 : ∀ w, a w * Real.cosh (y w) / tiltZ μ a y
      * ibpTerm n f f' j s t (k w * Real.tanh (y w))
      = a w * Real.cosh (y w) * (ibpTerm n f f' j s t 0 / tiltZ μ a y)
        - a w * (k w * Real.sinh (y w)) * (n * f (t j) / tiltZ μ a y) := fun w => by
    have h2 : Real.cosh (y w) * Real.tanh (y w) = Real.sinh (y w) := by
      rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne']
    rw [ibpTerm, ibpTerm, ← h2]
    ring
  simp only [h1]
  rw [integral_sub (hi.mul_const _) (hD.mul_const _), integral_mul_const, integral_mul_const]
  change tiltZ μ a y * _ - tiltD μ a y k * _ = _
  rw [mul_div_cancel₀ _ hZ, ibpTerm, ibpTerm]
  ring

end Succ

/-! ## The formula -/

section Cavity

variable {Ω₀ Γ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {G : Kernel Ω₀ E} [IsMarkovKernel G] {Q : Measure Ω₀} [IsProbabilityMeasure Q] {γ : Measure Γ}
  {β : ℝ} {a : E → ℝ} {Y : E → Γ → ℝ} {n : ℕ} {f f' : ℝ → ℝ} {C c : ℝ} {F : (Fin n → E) → ℝ}

theorem measurable_inner_eval {ι : Type*} (i l : ι) :
    Measurable fun q : (Ω₀ × Γ) × (ι → E) => ⟪q.2 i, q.2 l⟫ :=
  Measurable.inner ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_pi_apply l).comp measurable_snd)

theorem measurable_tiltD_eval (G : Kernel Ω₀ E) [IsMarkovKernel G] (ha : IsTiltWeight a)
    (hY : Measurable fun p : E × Γ => Y p.1 p.2) (i : Fin n) :
    Measurable fun q : (Ω₀ × Γ) × (Fin n → E) =>
      tiltD (G q.1.1) a (fun w => Y w q.1.2) fun w => ⟪q.2 i, w⟫ := by
  have h1 : Measurable fun z : ((Ω₀ × Γ) × (Fin n → E)) × E => Y z.2 z.1.1.2 :=
    hY.comp (f := fun z : ((Ω₀ × Γ) × (Fin n → E)) × E => (z.2, z.1.1.2))
      (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have h2 : Measurable fun z : ((Ω₀ × Γ) × (Fin n → E)) × E => ⟪z.1.2 i, z.2⟫ :=
    Measurable.inner ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
      measurable_snd
  have h3 : Measurable fun z : ((Ω₀ × Γ) × (Fin n → E)) × E =>
      a z.2 * (⟪z.1.2 i, z.2⟫ * Real.sinh (Y z.2 z.1.1.2)) :=
    (ha.meas.comp measurable_snd).mul (h2.mul (Real.measurable_sinh.comp h1))
  exact (StronglyMeasurable.integral_kernel_prod_right
    (κ := G.comap (fun q : (Ω₀ × Γ) × (Fin n → E) => q.1.1) (measurable_fst.comp measurable_fst))
    (f := fun q w => a w * (⟪q.2 i, w⟫ * Real.sinh (Y w q.1.2))) h3.stronglyMeasurable).measurable

/-- The left side of the formula, as a function of `n` vectors. -/
def ibpLeft (F : (Fin n → E) → ℝ) (Y : E → Γ → ℝ) (f : ℝ → ℝ) (i j : Fin n) :
    (Ω₀ × Γ) × (Fin n → E) → ℝ :=
  fun q => F q.2 * (Y (q.2 i) q.1.2 * f (Y (q.2 j) q.1.2))

/-- The right side of the formula, as a function of `n + 1` vectors. -/
noncomputable def ibpRight (F : (Fin n → E) → ℝ) (Y : E → Γ → ℝ) (f f' : ℝ → ℝ) (i j : Fin n) :
    (Ω₀ × Γ) × (Fin (n + 1) → E) → ℝ :=
  fun q => F (fun l => q.2 l.castSucc) * ibpTerm n f f' j
    (fun l => ⟪q.2 i.castSucc, q.2 l.castSucc⟫) (fun l => Y (q.2 l.castSucc) q.1.2)
    (⟪q.2 i.castSucc, q.2 (Fin.last n)⟫ * Real.tanh (Y (q.2 (Fin.last n)) q.1.2))

/-- The right side of the formula, with the last vector integrated out. -/
noncomputable def ibpMid (G : Kernel Ω₀ E) (a : E → ℝ) (F : (Fin n → E) → ℝ) (Y : E → Γ → ℝ)
    (f f' : ℝ → ℝ) (i j : Fin n) : (Ω₀ × Γ) × (Fin n → E) → ℝ :=
  fun q => F q.2 * ibpTerm n f f' j (fun l => ⟪q.2 i, q.2 l⟫) (fun l => Y (q.2 l) q.1.2)
    (tiltD (G q.1.1) a (fun w => Y w q.1.2) (fun w => ⟪q.2 i, w⟫)
      / tiltZ (G q.1.1) a fun w => Y w q.1.2)

theorem measurable_ibpLeft (hY : Measurable fun p : E × Γ => Y p.1 p.2) (hF : Measurable F)
    (hf : IsExpTest f f' C c) (i j : Fin n) :
    Measurable (ibpLeft (Ω₀ := Ω₀) F Y f i j) :=
  (hF.comp measurable_snd).mul ((measurable_field_eval hY i).mul
    (hf.meas_f.comp (measurable_field_eval hY j)))

theorem measurable_ibpRight (hY : Measurable fun p : E × Γ => Y p.1 p.2) (hF : Measurable F)
    (hf : IsExpTest f f' C c) (i j : Fin n) :
    Measurable (ibpRight (Ω₀ := Ω₀) F Y f f' i j) :=
  (hF.comp (Measurable.of_eval fun l => (measurable_pi_apply l.castSucc).comp measurable_snd)).mul
    (measurable_ibpTerm hf.meas_f hf.meas j (fun _ => measurable_inner_eval _ _)
      (fun _ => measurable_field_eval hY _)
      ((measurable_inner_eval _ _).mul (measurable_tanh.comp (measurable_field_eval hY _))))

theorem measurable_ibpMid (hY : Measurable fun p : E × Γ => Y p.1 p.2) (ha : IsTiltWeight a)
    (hF : Measurable F) (hf : IsExpTest f f' C c) (i j : Fin n) :
    Measurable (ibpMid G a F Y f f' i j) :=
  (hF.comp measurable_snd).mul (measurable_ibpTerm hf.meas_f hf.meas j
    (fun _ => measurable_inner_eval _ _) (fun _ => measurable_field_eval hY _)
    ((measurable_tiltD_eval G ha hY i).div ((measurable_tiltZ G ha.meas hY).comp measurable_fst)))

theorem abs_ibpLeft_le (hf : IsExpTest f f' C c) {B : ℝ} (hB : ∀ v, |F v| ≤ B) (i j : Fin n)
    (q : (Ω₀ × Γ) × (Fin n → E)) :
    |ibpLeft F Y f i j q| ≤ B * C * Real.exp ((1 + c) * ∑ l, |Y (q.2 l) q.1.2|) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB q.2)
  have hC := hf.C_nonneg
  have h1 : |Y (q.2 i) q.1.2| ≤ Real.exp (∑ l, |Y (q.2 l) q.1.2|) := by
    have h2 := exp_single_le zero_le_one i fun l => Y (q.2 l) q.1.2
    rw [one_mul, one_mul] at h2
    exact ((by linarith : _ ≤ |Y (q.2 i) q.1.2| + 1).trans (Real.add_one_le_exp _)).trans h2
  have h3 := (hf.bound (Y (q.2 j) q.1.2)).trans (mul_le_mul_of_nonneg_left
    (exp_single_le hf.c_nonneg j fun l => Y (q.2 l) q.1.2) hC)
  rw [ibpLeft, abs_mul, abs_mul]
  calc _ ≤ B * (Real.exp (∑ l, |Y (q.2 l) q.1.2|)
        * (C * Real.exp (c * ∑ l, |Y (q.2 l) q.1.2|))) :=
        mul_le_mul (hB _) (mul_le_mul h1 h3 (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity) hB0
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

theorem abs_ibpRight_le (hf : IsExpTest f f' C c) {B : ℝ} (hB : ∀ v, |F v| ≤ B) (i j : Fin n)
    (p : Ω₀ × Γ) {v : Fin (n + 1) → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    |ibpRight F Y f f' i j (p, v)|
      ≤ B * (1 * C * (1 + 2 * n)) * Real.exp (c * ∑ l, |Y (v l) p.2|) := by
  have hC := hf.C_nonneg
  have hq : |⟪v i.castSucc, v (Fin.last n)⟫ * Real.tanh (Y (v (Fin.last n)) p.2)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_inner_le_one (hv _) (hv _)) (abs_tanh_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h1 := abs_ibpTerm_le (y := fun l : Fin n => Y (v l.castSucc) p.2) hf.c_nonneg hC hf.bound
    hf.bound' j (fun l => abs_inner_le_one (hv i.castSucc) (hv l.castSucc)) hq
  have h2 : ∑ l : Fin n, |Y (v l.castSucc) p.2| ≤ ∑ l, |Y (v l) p.2| := by
    rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (abs_nonneg _)
  rw [ibpRight, abs_mul, mul_assoc]
  refine mul_le_mul (hB _) (h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (abs_nonneg _) ((abs_nonneg _).trans (hB fun _ => 0))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hf.c_nonneg)

theorem abs_ibpMid_le (hf : IsExpTest f f' C c) (ha : IsTiltWeight a) {B : ℝ}
    (hB : ∀ v, |F v| ≤ B) (i j : Fin n) {ω : Ω₀} (hω : ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (g : Γ)
    {v : Fin n → E} (hv : ∀ l, ‖v l‖ ≤ 1) :
    |ibpMid G a F Y f f' i j ((ω, g), v)|
      ≤ B * (1 * C * (1 + 2 * n)) * Real.exp (c * ∑ l, |Y (v l) g|) := by
  have hq := abs_tiltD_div_le (μ := G ω) (y := fun w => Y w g) (c := fun w => ⟪v i, w⟫) ha
    zero_le_one (hω.mono fun w hw => abs_inner_le_one (hv i) hw)
  have h1 := abs_ibpTerm_le (y := fun l => Y (v l) g) hf.c_nonneg hf.C_nonneg hf.bound hf.bound' j
    (fun l => abs_inner_le_one (hv i) (hv l)) hq
  rw [ibpMid, abs_mul, mul_assoc]
  exact mul_le_mul (hB _) h1 (abs_nonneg _) ((abs_nonneg _).trans (hB v))

/-- The formula, with the last vector integrated out. -/
theorem integral_ibpLeft (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (hF : Measurable F)
    {B : ℝ} (hB : ∀ v, |F v| ≤ B) (hf : IsExpTest f f' C c) (i j : Fin n) :
    ∫ q, tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * ibpLeft F Y f i j q ∂baseLaw G Q γ n
      = β ^ 2 * ∫ q, tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * ibpMid G a F Y f f' i j q
          ∂baseLaw G Q γ n := by
  have i1 := integrable_base_tiltW h hball ha (measurable_ibpLeft h.meas hF hf i j)
    (c := 1 + c) (by linarith [hf.c_nonneg]) fun ω _ g v _ => abs_ibpLeft_le hf hB i j ((ω, g), v)
  have i2 := integrable_base_tiltW h hball ha (measurable_ibpMid (G := G) h.meas ha hF hf i j)
    hf.c_nonneg fun ω hω g v hv => abs_ibpMid_le hf ha hB i j hω g hv
  rw [integral_base i1, integral_base i2, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ q ∂(Q ⊗ₘ piKernel G n), (∀ᵐ v ∂G q.1, ‖v‖ ≤ 1) ∧ ∀ l, ‖q.2 l‖ ≤ 1 := by
    have h1 : ∀ᵐ q ∂(Q ⊗ₘ piKernel G n), ∀ᵐ v ∂G q.1, ‖v‖ ≤ 1 := by
      have h2 := Measure.fst_compProd Q (piKernel G n)
      refine ae_of_ae_map (f := Prod.fst) (p := fun ω => ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
        measurable_fst.aemeasurable ?_
      rw [Measure.fst] at h2
      rwa [h2]
    have h3 : ∀ᵐ q ∂(Q ⊗ₘ piKernel G n), ∀ l, ‖q.2 l‖ ≤ 1 := by
      refine Measure.ae_compProd_of_ae_ae ?_ (ae_base_ball hball n)
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun l => measurableSet_le
        (((measurable_pi_apply l).comp measurable_snd).norm) measurable_const
    exact h1.and h3
  filter_upwards [hae] with q hq
  have key := field_ibp h hq.1 ha hf hq.2 i j
  have e1 : ∀ g, tiltW (G q.1) a (fun v => Y v g) n q.2 * ibpLeft F Y f i j ((q.1, g), q.2)
      = F q.2 * (tiltW (G q.1) a (fun v => Y v g) n q.2
        * (Y (q.2 i) g * f (Y (q.2 j) g))) := fun g => mul_left_comm _ _ _
  have e2 : ∀ g, tiltW (G q.1) a (fun v => Y v g) n q.2 * ibpMid G a F Y f f' i j ((q.1, g), q.2)
      = F q.2 * (tiltW (G q.1) a (fun v => Y v g) n q.2
        * ibpTerm n f f' j (fun l => ⟪q.2 i, q.2 l⟫) (fun l => Y (q.2 l) g)
          (tiltD (G q.1) a (fun w => Y w g) (fun w => ⟪q.2 i, w⟫)
            / tiltZ (G q.1) a fun w => Y w g)) := fun g => mul_left_comm _ _ _
  simp only [e1, e2, integral_const_mul]
  rw [key]
  ring

/-- Integration over the last vector. -/
theorem integral_ibpRight (h : IsFieldLaw β γ Y) [IsProbabilityMeasure γ]
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (hF : Measurable F)
    {B : ℝ} (hB : ∀ v, |F v| ≤ B) (hf : IsExpTest f f' C c) (i j : Fin n) :
    ∫ q, tiltW (G q.1.1) a (fun v => Y v q.1.2) (n + 1) q.2 * ibpRight F Y f f' i j q
        ∂baseLaw G Q γ (n + 1)
      = ∫ q, tiltW (G q.1.1) a (fun v => Y v q.1.2) n q.2 * ibpMid G a F Y f f' i j q
          ∂baseLaw G Q γ n := by
  have i1 := integrable_base_tiltW h hball ha (measurable_ibpRight h.meas hF hf i j)
    hf.c_nonneg fun ω _ g v hv => abs_ibpRight_le hf hB i j (ω, g) hv
  have i2 := integrable_base_tiltW h hball ha (measurable_ibpMid (G := G) h.meas ha hF hf i j)
    hf.c_nonneg fun ω hω g v hv => abs_ibpMid_le hf ha hB i j hω g hv
  have i3 := ae_integrable_base i1
  rw [baseLaw] at i1 i2 ⊢
  rw [Measure.integral_compProd i1, baseLaw, Measure.integral_compProd i2]
  refine integral_congr_ae ?_
  have hω : ∀ᵐ p ∂Q.prod γ, ∀ᵐ v ∂G p.1, ‖v‖ ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hball
  filter_upwards [i3, hω, ae_integrable_weight h hball ha] with p hp hb hi
  simp only [piKernel_apply, Kernel.comap_apply]
  rw [integral_pi_succ hp]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_of_ae hb] with v hv
  have hZ := (zero_lt_one.trans_le (one_le_tiltZ ha hb hi)).ne'
  have key := integral_last_vector ha (measurable_field_right h p.2) (measurable_inner_left (v i))
    (hb.mono fun w hw => abs_inner_le_one (hv i) hw) hi hZ (f := f) (f' := f') j
    (fun l => ⟪v i, v l⟫) fun l => Y (v l) p.2
  simp only [ibpRight, ibpMid, snocVec_castSucc, snocVec_last, tiltW_snocVec]
  rw [← key, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by ring)

/-- A `C¹` function that grows at most exponentially together with its derivative. -/
theorem isExpTest_of_contDiff (hf : ContDiff ℝ 1 f)
    (hfb : ∀ x, |f x| + |deriv f x| ≤ C * Real.exp (c * |x|)) :
    IsExpTest f (deriv f) C |c| := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hfb 0)) (Real.exp_pos _)
  have h1 : ∀ x, C * Real.exp (c * |x|) ≤ C * Real.exp (|c| * |x|) := fun x =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg x))) hC
  refine ⟨fun x => ((hf.differentiable one_ne_zero) x).hasDerivAt,
    (hf.continuous_deriv le_rfl).measurable, abs_nonneg c, fun x => ?_, fun x => ?_⟩
  · exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hfb x)).trans (h1 x)
  · exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (hfb x)).trans (h1 x)

/-- The left side of the integration by parts formula is integrable. -/
theorem integrable_cavity_ibp_left (h : IsGaussField β γ Y)
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (i j : Fin n)
    (hF : Measurable F) (hFb : ∃ B, ∀ v, |F v| ≤ B) (hf : ContDiff ℝ 1 f)
    (hfb : ∀ x, |f x| + |deriv f x| ≤ C * Real.exp (c * |x|)) :
    Integrable (fun p => F (fun l => p.2 l) * (Y (p.2 i) p.1.2 * f (Y (p.2 j) p.1.2)))
      (cavityLaw G Q γ ha h.meas) := by
  obtain ⟨B, hB⟩ := hFb
  have := h.prob
  have hT := isExpTest_of_contDiff hf hfb
  exact integrable_cavityLaw h.law hball ha (measurable_ibpLeft h.meas hF hT i j) (c := 1 + |c|)
    (by linarith [abs_nonneg c]) fun ω _ g v _ => abs_ibpLeft_le hT hB i j ((ω, g), v)

/-- The right side of the integration by parts formula is integrable. -/
theorem integrable_cavity_ibp_right (h : IsGaussField β γ Y)
    (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1) (ha : IsTiltWeight a) (i j : Fin n)
    (hF : Measurable F) (hFb : ∃ B, ∀ v, |F v| ≤ B) (hf : ContDiff ℝ 1 f)
    (hfb : ∀ x, |f x| + |deriv f x| ≤ C * Real.exp (c * |x|)) :
    Integrable (fun p => F (fun l => p.2 l)
        * (⟪p.2 i, p.2 j⟫ * deriv f (Y (p.2 j) p.1.2)
          + f (Y (p.2 j) p.1.2) * ∑ l : Fin n, ⟪p.2 i, p.2 l⟫ * Real.tanh (Y (p.2 l) p.1.2)
          - n * f (Y (p.2 j) p.1.2) * (⟪p.2 i, p.2 n⟫ * Real.tanh (Y (p.2 n) p.1.2))))
      (cavityLaw G Q γ ha h.meas) := by
  obtain ⟨B, hB⟩ := hFb
  have := h.prob
  have hT := isExpTest_of_contDiff hf hfb
  exact integrable_cavityLaw h.law hball ha (measurable_ibpRight h.meas hF hT i j)
    (abs_nonneg c) fun ω _ g v hv => abs_ibpRight_le hT hB i j (ω, g) hv

/-- **Gaussian integration by parts under the cavity law.** -/
theorem cavity_ibp (h : IsGaussField β γ Y) (hball : ∀ᵐ ω ∂Q, ∀ᵐ v ∂G ω, ‖v‖ ≤ 1)
    (ha : IsTiltWeight a) (i j : Fin n) (hF : Measurable F) (hFb : ∃ B, ∀ v, |F v| ≤ B)
    (hf : ContDiff ℝ 1 f) (hfb : ∀ x, |f x| + |deriv f x| ≤ C * Real.exp (c * |x|)) :
    ∫ p, F (fun l => p.2 l) * (Y (p.2 i) p.1.2 * f (Y (p.2 j) p.1.2))
        ∂cavityLaw G Q γ ha h.meas
      = β ^ 2 * ∫ p, F (fun l => p.2 l)
        * (⟪p.2 i, p.2 j⟫ * deriv f (Y (p.2 j) p.1.2)
          + f (Y (p.2 j) p.1.2) * ∑ l : Fin n, ⟪p.2 i, p.2 l⟫ * Real.tanh (Y (p.2 l) p.1.2)
          - n * f (Y (p.2 j) p.1.2) * (⟪p.2 i, p.2 n⟫ * Real.tanh (Y (p.2 n) p.1.2)))
        ∂cavityLaw G Q γ ha h.meas := by
  obtain ⟨B, hB⟩ := hFb
  have := h.prob
  have hT := isExpTest_of_contDiff hf hfb
  have e1 := integral_cavityLaw_base (Q := Q) (G := G) h.law hball ha
    (measurable_ibpLeft h.meas hF hT i j)
  have e2 := integral_cavityLaw_base (Q := Q) (G := G) h.law hball ha
    (measurable_ibpRight h.meas hF hT i j)
  have e3 := integral_ibpLeft (Q := Q) (G := G) h.law hball ha hF hB hT i j
  have e4 := integral_ibpRight (Q := Q) (G := G) h.law hball ha hF hB hT i j
  exact (e1.trans e3).trans (congrArg _ (e2.trans e4).symm)

end Cavity

end KacSpinGlass.Limit
