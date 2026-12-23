-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.SpinMomentsApprox

/-!
# Replacing vectors by groups of near replicas

`IsTest P κ n F`: `F ≥ 0` is bounded, uses only the vectors with labels `< n`, and is a function of
the overlap array. For a finite family `j ∈ J` of base labels `base j < n`, the replica `repl n j`
is conditioned to lie in the cell of `v (base j)`; the conditioning is the weight `groupTest`, which
is again a function of the overlap array.

`core_bound`: suppose that for all weights `Z` that are functions of the array and force the
replicas `repl n j` to be `ε₀`-close to `v (base j)`,
`|E Z (∏ f_j(v (repl n j)) - X)| ≤ δ E Z`. Then `|E F (∏ f_j(v (base j)) - X)| ≤ δ E F`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Elementary bounds -/

/-- `w⁻¹`, cut off for `w < ϑ`. -/
noncomputable def cutInv (ϑ w : ℝ) : ℝ := if ϑ ≤ w then w⁻¹ else 0

/-- The indicator of `ϑ ≤ w`. -/
noncomputable def gate (ϑ w : ℝ) : ℝ := if ϑ ≤ w then 1 else 0

lemma measurable_cutInv (ϑ : ℝ) : Measurable (cutInv ϑ) :=
  Measurable.ite measurableSet_Ici measurable_inv measurable_const

lemma measurable_gate (ϑ : ℝ) : Measurable (gate ϑ) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma cutInv_nonneg {ϑ : ℝ} (hϑ : 0 < ϑ) (w : ℝ) : 0 ≤ cutInv ϑ w := by
  unfold cutInv
  split_ifs with h
  · exact inv_nonneg.2 (hϑ.le.trans h)
  · exact le_rfl

lemma cutInv_le {ϑ : ℝ} (hϑ : 0 < ϑ) (w : ℝ) : cutInv ϑ w ≤ ϑ⁻¹ := by
  unfold cutInv
  split_ifs with h
  · exact inv_anti₀ hϑ h
  · exact inv_nonneg.2 hϑ.le

lemma gate_nonneg (ϑ w : ℝ) : 0 ≤ gate ϑ w := by unfold gate; split_ifs <;> simp

lemma gate_le_one (ϑ w : ℝ) : gate ϑ w ≤ 1 := by unfold gate; split_ifs <;> simp

lemma cutInv_mul (ϑ w c : ℝ) : cutInv ϑ w * c = gate ϑ w * (c / w) := by
  unfold cutInv gate
  split_ifs
  · rw [one_mul, div_eq_inv_mul]
  · simp

lemma gate_mul_div_self {ϑ : ℝ} (hϑ : 0 < ϑ) (w : ℝ) : gate ϑ w * (w / w) = gate ϑ w := by
  unfold gate
  split_ifs with h
  · rw [div_self (hϑ.trans_le h).ne', one_mul]
  · simp

lemma tendsto_gate {w : ℝ} (hw : 0 < w) :
    Tendsto (fun m : ℕ => gate (1 / ((m : ℝ) + 1)) w) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hw
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
  have : 1 / ((m : ℝ) + 1) ≤ w := (Nat.one_div_le_one_div hm).trans hN.le
  simp only [gate, this, ite_true]

lemma abs_prod_le_one {J : Type*} (s : Finset J) {a : J → ℝ} (ha : ∀ j, |a j| ≤ 1) :
    |∏ j ∈ s, a j| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ha j

lemma abs_prod_sub_prod_le {J : Type*} [DecidableEq J] (s : Finset J) {a b : J → ℝ}
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, |a j - b j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : a j * ∏ j ∈ s, a j - b j * ∏ j ∈ s, b j
        = (a j - b j) * ∏ j ∈ s, a j + b j * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one s ha)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb j)).trans ih

/-! ## Tests and groups -/

section Core

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- A nonnegative bounded test that uses only the vectors with labels `< n`, and that is a function
of the overlap array. -/
structure IsTest (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ)
    (F : α × (ℕ → E) → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ p, 0 ≤ F p
  bdd : ∃ B, ∀ p, F p ≤ B
  arr : IsArr P κ F
  dep : ∀ a v w, (∀ m < n, v m = w m) → F (a, v) = F (a, w)

/-- The label of the replica `j`. -/
def repl {J : Type*} [Encodable J] (n : ℕ) (j : J) : ℕ := n + 3 * Encodable.encode j + 2

lemma repl_injective {J : Type*} [Encodable J] (n : ℕ) :
    Function.Injective (repl n : J → ℕ) := fun j j' h => by
  unfold repl at h
  exact Encodable.encode_injective (by omega)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
lemma glue_repl {J : Type*} [Encodable J] {n m : ℕ} (hm : m < n) (j : J) (v y : ℕ → E) :
    glue {repl n j} v y m = v m :=
  glue_notMem (by unfold repl; simp; omega) v y

variable {J : Type*} [Fintype J] [Encodable J]

/-- The weight that conditions the replica `j` to lie in the cell of `v (base j)`, for all `j`. -/
noncomputable def groupTest (κ : Kernel α E) (n : ℕ) (ε ϑ : ℝ) (base : J → ℕ)
    (F : α × (ℕ → E) → ℝ) (p : α × (ℕ → E)) : ℝ :=
  (F p * ∏ j, cutInv ϑ (mass κ n ε p (p.2 (base j)))) *
    ∏ j, same n ε p (p.2 (base j)) (p.2 (repl n j))

variable [SecondCountableTopology E] [BorelSpace E]
variable {P : Measure α} [IsProbabilityMeasure P] {κ : Kernel α E} [IsMarkovKernel κ]
variable {n : ℕ} {ε ϑ : ℝ} {base : J → ℕ} {F : α × (ℕ → E) → ℝ}

omit [InnerProductSpace ℝ E] [Fintype J] [Encodable J] in
lemma measurable_mass_label (n : ℕ) (ε : ℝ) (i : ℕ) :
    Measurable fun p : α × (ℕ → E) => mass κ n ε p (p.2 i) :=
  (measurable_mass n ε).comp (by fun_prop : Measurable fun p : α × (ℕ → E) => (p, p.2 i))

omit [InnerProductSpace ℝ E] in
lemma measurable_same_label (n : ℕ) (ε : ℝ) (i j : ℕ) :
    Measurable fun p : α × (ℕ → E) => same n ε p (p.2 i) (p.2 j) :=
  (measurable_same n ε).comp (by fun_prop : Measurable
    fun p : α × (ℕ → E) => ((p, p.2 i), p.2 j))

omit [InnerProductSpace ℝ E] in
lemma measurable_groupTest (hF : Measurable F) : Measurable (groupTest κ n ε ϑ base F) :=
  (hF.mul (Finset.measurable_prod _ fun j _ =>
    (measurable_cutInv ϑ).comp (measurable_mass_label n ε (base j)))).mul
      (Finset.measurable_prod _ fun j _ => measurable_same_label n ε (base j) (repl n j))

lemma isArr_groupTest (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (hbase : ∀ j, base j < n)
    (hF : IsArr P κ F) : IsArr P κ (groupTest κ n ε ϑ base F) :=
  (hF.mul (IsArr.finset_prod _ fun j =>
    (isArr_mass hball (hbase j) ε).comp (measurable_cutInv ϑ))).mul
      (IsArr.finset_prod _ fun j => isArr_same hball n ε (base j) (repl n j))

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsMarkovKernel κ] in
lemma groupTest_nonneg (hϑ : 0 < ϑ) (hF : ∀ p, 0 ≤ F p) (p : α × (ℕ → E)) :
    0 ≤ groupTest κ n ε ϑ base F p :=
  mul_nonneg (mul_nonneg (hF p) (Finset.prod_nonneg fun _ _ => cutInv_nonneg hϑ _))
    (Finset.prod_nonneg fun _ _ => same_nonneg ..)

omit [InnerProductSpace ℝ E] [Encodable J] [SecondCountableTopology E] [BorelSpace E]
  [IsMarkovKernel κ] in
lemma abs_weight_le (hϑ : 0 < ϑ) {B : ℝ} (hB : ∀ p, |F p| ≤ B) (p : α × (ℕ → E)) :
    |F p * ∏ j, cutInv ϑ (mass κ n ε p (p.2 (base j)))| ≤ B * ϑ⁻¹ ^ Fintype.card J := by
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (hB p) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    ((abs_nonneg _).trans (hB p))
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
    rw [abs_of_nonneg (cutInv_nonneg hϑ _)]; exact cutInv_le hϑ _

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [IsMarkovKernel κ] in
lemma abs_groupTest_le (hϑ : 0 < ϑ) {B : ℝ} (hB : ∀ p, |F p| ≤ B) (p : α × (ℕ → E)) :
    |groupTest κ n ε ϑ base F p| ≤ B * ϑ⁻¹ ^ Fintype.card J := by
  rw [groupTest, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one _ fun j => by
    rw [abs_of_nonneg (same_nonneg ..)]; exact same_le_one ..)).trans (abs_weight_le hϑ hB p)

omit [InnerProductSpace ℝ E] in
/-- The support of the weight: `F ≠ 0`, and the replicas are close to their base vectors. -/
lemma groupTest_support (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α E)
    [IsMarkovKernel κ] (hbase : ∀ j, base j < n) (k : ℕ) :
    ∀ᵐ p ∂sampleLaw P κ, groupTest κ n (1 / ((k : ℝ) + 1)) ϑ base F p ≠ 0 →
      F p ≠ 0 ∧ ∀ j, ‖p.2 (repl n j) - p.2 (base j)‖ < 2 * (1 / ((k : ℝ) + 1)) := by
  have h1 : ∀ j : J, ∀ᵐ p ∂sampleLaw P κ, ∀ k : ℕ, ∃ r : ℕ,
      ‖p.2 (base j) - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1) := fun j =>
    ae_covered_label fun r => by have := hbase j; omega
  have h2 : ∀ j : J, ∀ᵐ p ∂sampleLaw P κ, ∀ k : ℕ, ∃ r : ℕ,
      ‖p.2 (repl n j) - p.2 (n + 3 * r)‖ < 1 / ((k : ℝ) + 1) := fun j =>
    ae_covered_label fun r => by unfold repl; omega
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with p h1 h2 hp
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp), fun j => ?_⟩
  have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hp) j (Finset.mem_univ j)
  refine norm_sub_lt_of_cell (h1 j k) (h2 j k) ?_
  by_contra hne
  exact h3 (ite_eq_right hne)

omit [InnerProductSpace ℝ E] in
/-- The replicas are conditionally independent, with the conditional laws on the cells. -/
lemma integral_groupTest (hϑ : 0 < ϑ) (hbase : ∀ j, base j < n) (hF : Measurable F) {B : ℝ}
    (hB : ∀ p, |F p| ≤ B) (hdep : ∀ a v w, (∀ m < n, v m = w m) → F (a, v) = F (a, w))
    {f : J → α → E → ℝ} (hf : ∀ j, Measurable fun q : α × E => f j q.1 q.2)
    (hf1 : ∀ j a x, |f j a x| ≤ 1) :
    ∫ p, groupTest κ n ε ϑ base F p * ∏ j, f j p.1 (p.2 (repl n j)) ∂sampleLaw P κ
      = ∫ p, F p * ∏ j, (gate ϑ (mass κ n ε p (p.2 (base j))) *
          avg κ n ε (f j) p (p.2 (base j))) ∂sampleLaw P κ := by
  classical
  have hJ : ∀ (j : J) (r : ℕ), n + 3 * r ∉ ({repl n j} : Set ℕ) := fun j r => by
    unfold repl; simp; omega
  have hsm : ∀ j, Measurable fun q : (α × (ℕ → E)) × E =>
      same n ε q.1 (q.1.2 (base j)) q.2 * f j q.1.1 q.2 := fun j =>
    ((measurable_same n ε).comp (by fun_prop : Measurable
      fun q : (α × (ℕ → E)) × E => ((q.1, q.1.2 (base j)), q.2))).mul
        ((hf j).comp (by fun_prop : Measurable fun q : (α × (ℕ → E)) × E => (q.1.1, q.2)))
  have key := integral_resample_prod (P := P) (κ := κ) (repl_injective (J := J) n)
    (H := fun j p x => same n ε p (p.2 (base j)) x * f j p.1 x) (C := 1) hsm
    (fun j p x => by
      rw [abs_mul, abs_of_nonneg (same_nonneg ..)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (same_le_one ..)).trans (hf1 _ _ _))
    (fun j j' a v y x => by
      simp only [same, cell_glue (hJ j'), glue_repl (hbase j) j'])
    Finset.univ
    (G := fun p => F p * ∏ j, cutInv ϑ (mass κ n ε p (p.2 (base j))))
    (hF.mul (Finset.measurable_prod _ fun j _ =>
      (measurable_cutInv ϑ).comp (measurable_mass_label n ε (base j))))
    (abs_weight_le hϑ hB)
    (fun j a v y => by
      rw [hdep a (glue {repl n j} v y) v fun m hm => glue_repl hm j v y]
      simp only [mass, cellInt_glue (hJ j), glue_repl (hbase _) j])
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (key.trans
    (integral_congr_ae (ae_of_all _ fun p => ?_)))
  · simp only [groupTest, Finset.prod_mul_distrib]; ring
  · simp only [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => cutInv_mul _ _ _

omit [InnerProductSpace ℝ E] [Fintype J] [Encodable J] [SecondCountableTopology E]
  [BorelSpace E] [IsMarkovKernel κ] in
lemma gate_mul_avg_one (hϑ : 0 < ϑ) (p : α × (ℕ → E)) (x : E) :
    gate ϑ (mass κ n ε p x) * avg κ n ε (fun _ _ => 1) p x = gate ϑ (mass κ n ε p x) :=
  gate_mul_div_self hϑ _

/-! ## The core bound -/

/-- The bound for all weights `Z` that force the replicas `repl n j` to be `ε₀`-close to the vectors
`v (base j)`: `|E Z (∏ f_j(v (repl n j)) - X)| ≤ δ E Z`. -/
def GroupBound (P : Measure α) (κ : Kernel α E) [IsMarkovKernel κ] (n : ℕ) (base : J → ℕ)
    (f : J → α → E → ℝ) (X F : α × (ℕ → E) → ℝ) (δ ε₀ : ℝ) : Prop :=
  ∀ Z : α × (ℕ → E) → ℝ, Measurable Z → (∀ p, 0 ≤ Z p) → (∃ B, ∀ p, Z p ≤ B) → IsArr P κ Z →
    (∀ᵐ p ∂sampleLaw P κ, Z p ≠ 0 →
      F p ≠ 0 ∧ ∀ j, ‖p.2 (repl n j) - p.2 (base j)‖ < ε₀) →
    |∫ p, Z p * (∏ j, f j p.1 (p.2 (repl n j)) - X p) ∂sampleLaw P κ|
      ≤ δ * ∫ p, Z p ∂sampleLaw P κ

omit [InnerProductSpace ℝ E] [Fintype J] [Encodable J] [SecondCountableTopology E]
  [BorelSpace E] [IsProbabilityMeasure P] [IsMarkovKernel κ] in
lemma IsSpinLike.measurable_label {f : α → E → ℝ} (hf : IsSpinLike P κ f) (i : ℕ) :
    Measurable fun p : α × (ℕ → E) => f p.1 (p.2 i) :=
  hf.meas.comp (by fun_prop : Measurable fun p : α × (ℕ → E) => (p.1, p.2 i))

/-- The bound with the conditional means over the cells, for a positive cut-off of the masses. -/
lemma core_step (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (hbase : ∀ j, base j < n)
    (hF : IsTest P κ n F) {X : α × (ℕ → E) → ℝ} (hX : Measurable X) {C : ℝ}
    (hXC : ∀ p, |X p| ≤ C) (hXdep : ∀ a v w, (∀ m < n, v m = w m) → X (a, v) = X (a, w))
    {f : J → α → E → ℝ} (hf : ∀ j, IsSpinLike P κ (f j)) {δ ε₀ : ℝ} (hϑ : 0 < ϑ) {k : ℕ}
    (hk : 2 * (1 / ((k : ℝ) + 1)) ≤ ε₀) (H : GroupBound P κ n base f X F δ ε₀) :
    |∫ p, F p * (∏ j, avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j)) - X p) *
        ∏ j, gate ϑ (mass κ n (1 / ((k : ℝ) + 1)) p (p.2 (base j))) ∂sampleLaw P κ|
      ≤ δ * ∫ p, F p * ∏ j, gate ϑ (mass κ n (1 / ((k : ℝ) + 1)) p (p.2 (base j)))
        ∂sampleLaw P κ := by
  set ε := 1 / ((k : ℝ) + 1) with hε
  obtain ⟨B, hB⟩ := hF.bdd
  have hB' : ∀ p, |F p| ≤ B := fun p => by rw [abs_of_nonneg (hF.nonneg p)]; exact hB p
  have hFX : ∀ p, |F p * X p| ≤ B * C := fun p => by
    rw [abs_mul]
    exact mul_le_mul (hB' p) (hXC p) (abs_nonneg _) ((abs_nonneg _).trans (hB' p))
  have hZ := H (groupTest κ n ε ϑ base F) (measurable_groupTest hF.meas)
    (groupTest_nonneg hϑ hF.nonneg)
    ⟨_, fun p => (le_abs_self _).trans (abs_groupTest_le hϑ hB' p)⟩
    (isArr_groupTest hball hbase hF.arr)
    ((groupTest_support (ϑ := ϑ) (F := F) P κ hbase k).mono fun p hp h =>
      ⟨(hp h).1, fun j => ((hp h).2 j).trans_le hk⟩)
  have e1 := integral_groupTest (P := P) (κ := κ) (ε := ε) hϑ hbase hF.meas hB' hF.dep
    (fun j => (hf j).meas) (fun j => (hf j).bound)
  have e2 := integral_groupTest (P := P) (κ := κ) (ε := ε) (F := fun p => F p * X p) hϑ hbase
    (hF.meas.mul hX) hFX
    (fun a v w h => by simp only [hF.dep a v w h, hXdep a v w h]) (f := fun _ _ _ => 1)
    (fun _ => measurable_const) (by simp)
  have e3 := integral_groupTest (P := P) (κ := κ) (ε := ε) hϑ hbase hF.meas hB' hF.dep
    (f := fun _ _ _ => 1) (fun _ => measurable_const) (by simp)
  simp only [Finset.prod_const_one, mul_one, gate_mul_avg_one hϑ] at e2 e3
  have hprod : ∀ p : α × (ℕ → E), |∏ j, f j p.1 (p.2 (repl n j))| ≤ 1 := fun p =>
    abs_prod_le_one _ fun j => (hf j).bound _ _
  have hprodm : Measurable fun p : α × (ℕ → E) => ∏ j, f j p.1 (p.2 (repl n j)) :=
    Finset.measurable_prod _ fun j _ => (hf j).measurable_label _
  have havg : ∀ p : α × (ℕ → E), |∏ j, avg κ n ε (f j) p (p.2 (base j))| ≤ 1 := fun p =>
    abs_prod_le_one _ fun j => abs_avg_le (hf j).meas zero_le_one (hf j).bound ..
  have havgm : Measurable fun p : α × (ℕ → E) => ∏ j, avg κ n ε (f j) p (p.2 (base j)) :=
    Finset.measurable_prod _ fun j _ => measurable_avg_label (hf j).meas n ε _
  have hgm : Measurable fun p : α × (ℕ → E) => ∏ j, gate ϑ (mass κ n ε p (p.2 (base j))) :=
    Finset.measurable_prod _ fun j _ => (measurable_gate ϑ).comp (measurable_mass_label n ε _)
  have hg : ∀ p : α × (ℕ → E), |∏ j, gate ϑ (mass κ n ε p (p.2 (base j)))| ≤ 1 := fun p =>
    abs_prod_le_one _ fun j => by rw [abs_of_nonneg (gate_nonneg ..)]; exact gate_le_one ..
  have mulle : ∀ {x y b : ℝ}, |x| ≤ b → |y| ≤ 1 → |x * y| ≤ b := fun hx hy => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
  have hW : ∀ p, groupTest κ n ε ϑ base (fun p => F p * X p) p
      = groupTest κ n ε ϑ base F p * X p := fun p => by simp only [groupTest]; ring
  have i1 : Integrable (fun p : α × (ℕ → E) => groupTest κ n ε ϑ base F p *
      ∏ j, f j p.1 (p.2 (repl n j))) (sampleLaw P κ) :=
    integrable_of_bdd ((measurable_groupTest hF.meas).mul hprodm)
      fun p => mulle (abs_groupTest_le hϑ hB' p) (hprod p)
  have i2 : Integrable (fun p : α × (ℕ → E) => groupTest κ n ε ϑ base F p * X p)
      (sampleLaw P κ) := by
    simp only [← hW]
    exact integrable_of_bdd (measurable_groupTest (hF.meas.mul hX)) (abs_groupTest_le hϑ hFX)
  have i3 : Integrable (fun p : α × (ℕ → E) => F p * ∏ j, (gate ϑ (mass κ n ε p (p.2 (base j))) *
      avg κ n ε (f j) p (p.2 (base j)))) (sampleLaw P κ) := by
    simp only [Finset.prod_mul_distrib]
    exact integrable_of_bdd (hF.meas.mul (hgm.mul havgm)) fun p =>
      mulle (hB' p) (mulle (hg p) (havg p))
  have i4 : Integrable (fun p : α × (ℕ → E) => F p * X p *
      ∏ j, gate ϑ (mass κ n ε p (p.2 (base j)))) (sampleLaw P κ) :=
    integrable_of_bdd ((hF.meas.mul hX).mul hgm) fun p => mulle (hFX p) (hg p)
  simp only [mul_sub, integral_sub i1 i2, e1, e3] at hZ
  simp only [hW] at e2
  rw [e2, ← integral_sub i3 i4] at hZ
  refine le_trans (le_of_eq ?_) hZ
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Finset.prod_mul_distrib]
  ring

omit [InnerProductSpace ℝ E] [Encodable J] in
/-- The cut-off of the masses disappears in the limit. -/
lemma tendsto_integral_gate (hbase : ∀ j, base j < n) (ε : ℝ) {D : α × (ℕ → E) → ℝ}
    (hD : Measurable D) {B : ℝ} (hB : ∀ p, |D p| ≤ B) :
    Tendsto (fun m : ℕ => ∫ p, D p * ∏ j, gate (1 / ((m : ℝ) + 1))
      (mass κ n ε p (p.2 (base j))) ∂sampleLaw P κ) atTop (𝓝 (∫ p, D p ∂sampleLaw P κ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun m => ?_)
    (integrable_const _) (fun m => ae_of_all _ fun p => ?_) ?_
  · exact (hD.mul (Finset.measurable_prod _ fun j _ =>
      (measurable_gate _).comp (measurable_mass_label n ε _))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one _ fun j => by
      rw [abs_of_nonneg (gate_nonneg ..)]; exact gate_le_one ..)).trans (hB p)
  · filter_upwards [ae_all_iff.2 fun j => ae_mass_label_pos (P := P) (κ := κ) (hbase j) ε] with p hp
    simpa using (tendsto_finsetProd Finset.univ fun j _ => tendsto_gate (hp j)).const_mul (D p)

/-- The bound with the conditional means over the cells. -/
lemma core_step' (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (hbase : ∀ j, base j < n)
    (hF : IsTest P κ n F) {X : α × (ℕ → E) → ℝ} (hX : Measurable X) {C : ℝ}
    (hXC : ∀ p, |X p| ≤ C) (hXdep : ∀ a v w, (∀ m < n, v m = w m) → X (a, v) = X (a, w))
    {f : J → α → E → ℝ} (hf : ∀ j, IsSpinLike P κ (f j)) {δ ε₀ : ℝ} {k : ℕ}
    (hk : 2 * (1 / ((k : ℝ) + 1)) ≤ ε₀) (H : GroupBound P κ n base f X F δ ε₀) :
    |∫ p, F p * (∏ j, avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j)) - X p) ∂sampleLaw P κ|
      ≤ δ * ∫ p, F p ∂sampleLaw P κ := by
  obtain ⟨B, hB⟩ := hF.bdd
  have hB' : ∀ p, |F p| ≤ B := fun p => by rw [abs_of_nonneg (hF.nonneg p)]; exact hB p
  have hD : Measurable fun p : α × (ℕ → E) =>
      F p * (∏ j, avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j)) - X p) :=
    hF.meas.mul ((Finset.measurable_prod _ fun j _ =>
      measurable_avg_label (hf j).meas n _ _).sub hX)
  have hDB : ∀ p : α × (ℕ → E),
      |F p * (∏ j, avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j)) - X p)| ≤ B * (1 + C) :=
    fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB' p) ((abs_sub _ _).trans (add_le_add (abs_prod_le_one _ fun j =>
        abs_avg_le (hf j).meas zero_le_one (hf j).bound ..) (hXC p))) (abs_nonneg _)
          ((abs_nonneg _).trans (hB' p))
  exact le_of_tendsto_of_tendsto' (tendsto_integral_gate hbase _ hD hDB).abs
    ((tendsto_integral_gate hbase (1 / ((k : ℝ) + 1)) hF.meas hB').const_mul δ)
    fun m => core_step hball hbase hF hX hXC hXdep hf (by positivity) hk H

omit [InnerProductSpace ℝ E] [Encodable J] in
/-- The conditional means converge to the functions. -/
lemma tendsto_integral_avg (hbase : ∀ j, base j < n) (hF : Measurable F) {B : ℝ}
    (hB : ∀ p, |F p| ≤ B) {X : α × (ℕ → E) → ℝ} (hX : Measurable X) {C : ℝ}
    (hXC : ∀ p, |X p| ≤ C) {f : J → α → E → ℝ} (hf : ∀ j, IsSpinLike P κ (f j)) :
    Tendsto (fun k : ℕ => ∫ p, F p * (∏ j, avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j))
      - X p) ∂sampleLaw P κ) atTop
      (𝓝 (∫ p, F p * (∏ j, f j p.1 (p.2 (base j)) - X p) ∂sampleLaw P κ)) := by
  classical
  have hbd : ∀ {Y : α × (ℕ → E) → ℝ}, Measurable Y → (∀ p, |Y p| ≤ 1) →
      Integrable (fun p => F p * (Y p - X p)) (sampleLaw P κ) := fun hY hY1 =>
    integrable_of_bdd (hF.mul (hY.sub hX)) (B := B * (1 + C)) fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB p) ((abs_sub _ _).trans (add_le_add (hY1 p) (hXC p))) (abs_nonneg _)
        ((abs_nonneg _).trans (hB p))
  have i1 := fun k : ℕ => hbd (Finset.measurable_prod Finset.univ fun j _ =>
      measurable_avg_label (κ := κ) (hf j).meas n (1 / ((k : ℝ) + 1)) (base j))
    fun p => abs_prod_le_one _ fun j => abs_avg_le (hf j).meas zero_le_one (hf j).bound ..
  have i2 := hbd (Finset.measurable_prod Finset.univ fun j _ => (hf j).measurable_label (base j))
    fun p => abs_prod_le_one _ fun j => (hf j).bound _ _
  have i3 : ∀ (k : ℕ) (j : J), Integrable (fun p : α × (ℕ → E) =>
      |avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j)) - f j p.1 (p.2 (base j))|)
      (sampleLaw P κ) := fun k j =>
    ((integrable_of_bdd (measurable_avg_label (hf j).meas n _ _) fun p =>
      abs_avg_le (hf j).meas zero_le_one (hf j).bound ..).sub
        (integrable_of_bdd ((hf j).measurable_label _) fun p => (hf j).bound _ _)).abs
  have h0 : Tendsto (fun k : ℕ => B * ∑ j, ∫ p, |avg κ n (1 / ((k : ℝ) + 1)) (f j) p (p.2 (base j))
      - f j p.1 (p.2 (base j))| ∂sampleLaw P κ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_avg (hf j) (hbase j)).const_mul B
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0)
  rw [← integral_sub (i1 k) i2, ← integral_finsetSum _ fun j _ => i3 k j, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun j _ => i3 k j).const_mul B)
    (ae_of_all _ fun p => ?_)
  rw [← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB p) (abs_prod_sub_prod_le _ (fun j =>
    abs_avg_le (hf j).meas zero_le_one (hf j).bound ..) fun j => (hf j).bound _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hB p))

/-- The core bound: a bound for groups of near replicas gives the bound for the vectors. -/
theorem core_bound (hball : ∀ᵐ a ∂P, ∀ᵐ x ∂κ a, ‖x‖ ≤ 1) (hbase : ∀ j, base j < n)
    (hF : IsTest P κ n F) {X : α × (ℕ → E) → ℝ} (hX : Measurable X) {C : ℝ}
    (hXC : ∀ p, |X p| ≤ C) (hXdep : ∀ a v w, (∀ m < n, v m = w m) → X (a, v) = X (a, w))
    {f : J → α → E → ℝ} (hf : ∀ j, IsSpinLike P κ (f j)) {δ ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : GroupBound P κ n base f X F δ ε₀) :
    |∫ p, F p * (∏ j, f j p.1 (p.2 (base j)) - X p) ∂sampleLaw P κ|
      ≤ δ * ∫ p, F p ∂sampleLaw P κ := by
  obtain ⟨B, hB⟩ := hF.bdd
  have hB' : ∀ p, |F p| ≤ B := fun p => by rw [abs_of_nonneg (hF.nonneg p)]; exact hB p
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε₀)
  refine le_of_tendsto (tendsto_integral_avg hbase hF.meas hB' hX hXC hf).abs
    (eventually_atTop.2 ⟨K, fun k hk => core_step' hball hbase hF hX hXC hXdep hf ?_ H⟩)
  have : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := Nat.one_div_le_one_div hk
  linarith

end Core

end KacSpinGlass.Limit
