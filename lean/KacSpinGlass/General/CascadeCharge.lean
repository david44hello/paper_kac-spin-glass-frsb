-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.CascadeGeometry
public import KacSpinGlass.General.B6
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Theorem C.1, Step 6 for the array: `ρ` charges every interval `(0, ε)`

* `extBlock` puts the old block and the new row together to the next block;
* `ae_exchange`: given the old block, the overlaps of the label `0` with the two next labels are
  exchangeable, under the conditional laws;
* `IdentityArray.ae_newLaw_eq_of_charge`: `n Π = ρ + ∑_{l ≠ 0} δ_{|x 0 l|}` for almost every block,
  where `Π` is the conditional law of the absolute new overlap of the label `0`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.Limit
open scoped ENNReal NNReal

/-! ## One fixed conditional law -/

section Fixed

variable {n : ℕ} {K : ℝ} {A : ℝ → ℝ} {ρ : Measure ℝ} {T : Fin n → Fin n → ℝ}
  {Q : Measure (Fin n → ℝ)}

theorem integral_etaNeg {f : ℝ → ℝ} (hf : Integrable f ρ) (T : Fin n → Fin n → ℝ) (i : Fin n) :
    ∫ t, f t ∂etaNeg ρ T i = ∫ t, f t ∂ρ + ∑ l ∈ Finset.univ.erase i, f |T i l| := by
  have hd : ∀ l ∈ Finset.univ.erase i, Integrable f (Measure.dirac |T i l|) := fun l _ =>
    integrable_dirac (by simp)
  rw [etaNeg, integral_add_measure hf (integrable_finsetSum_measure.2 hd),
    integral_finsetSum_measure hd]
  simp only [integral_dirac]

theorem etaNeg_univ [IsProbabilityMeasure ρ] (T : Fin n → Fin n → ℝ) (i : Fin n) :
    etaNeg ρ T i univ = n := by
  have h1 : 1 + (n - 1) = n := by have := i.pos; omega
  rw [etaNeg, Measure.add_apply, Measure.finsetSum_apply, measure_univ]
  simp only [measure_univ, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast congrArg (Nat.cast : ℕ → ℝ≥0∞) h1

/-- (6.18) as an identity between integrals for the law of `|z i|` and for the measure `etaNeg`. -/
theorem diagonal_etaNeg [IsFiniteMeasure ρ] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T Q) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 K))
    (hid : OverlapIdentity K A ρ T Q c) (i : Fin n) :
    n * ∫ z, |z i| * c |z i| ∂Q = ∫ t, t * c t ∂etaNeg ρ T i := by
  have hi : Integrable (fun t => t * c t) ρ :=
    integrable_of_continuousOn_Icc hgeo.rho_mem (continuousOn_id.mul hc)
  rw [integral_etaNeg hi, diagonal_identity hK hA hgeo hid i]

/-- **Step 5,** in the form that Step 6 uses: above `|T i j| > 0` the two measures agree. -/
theorem newLaw_Ioi_eq [IsFiniteMeasure ρ] [IsFiniteMeasure Q] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T Q) {C : ℝ → ℝ → ℝ}
    (hC : ∀ θ : ℝ, 0 < θ → ContinuousOn (C θ) (Icc 0 K))
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K A ρ T Q (C θ)) {i j : Fin n} (hij : i ≠ j)
    (hT : T i j ≠ 0) (hTA : TheoremAOn C |T i j| K) {τ : ℝ} (hτ : |T i j| ≤ τ) :
    n * (newLaw Q i).real (Ioi τ) = (etaNeg ρ T i).real (Ioi τ) := by
  have h := restrict_Ioi_eq_of_theoremAOn (hgeo.abs_le i j) hTA
    (fun θ hθ => (hC θ hθ).mono (Icc_subset_Icc_left (abs_nonneg _)))
    ((newLaw_mem hgeo i).mono fun t ht => ht.2) ((etaNeg_mem hgeo i).mono fun t ht => ht.2)
    fun θ hθ => integral_parts_eta hK hA hgeo (hC θ hθ) (hid θ hθ) hij hT
  have hsub : Ioi τ ⊆ Ioi |T i j| := Ioi_subset_Ioi hτ
  have hval : ((n : ℝ≥0) • newLaw Q i) (Ioi τ) = etaNeg ρ T i (Ioi τ) := by
    rw [← Measure.restrict_eq_self _ hsub, h, Measure.restrict_eq_self _ hsub]
  rw [measureReal_def, measureReal_def, ← hval, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul]
  simp

end Fixed

/-! ## The next block -/

section ExtBlock

variable {n : ℕ} {K : ℝ}

/-- The block of the labels `≤ n`, from the block of the labels `< n` and the new row; the diagonal
is `K`. -/
noncomputable def extBlock (K : ℝ) (y : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => Fin (n + 1) → ℝ) (fun i => Fin.snoc (α := fun _ => ℝ) (y.1 i) (y.2 i))
    (Fin.snoc (α := fun _ => ℝ) y.2 K)

variable (y : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n)

@[simp] theorem extBlock_castSucc_castSucc : extBlock K y i.castSucc j.castSucc = y.1 i j := by
  simp [extBlock]

@[simp] theorem extBlock_castSucc_last : extBlock K y i.castSucc (Fin.last n) = y.2 i := by
  simp [extBlock]

@[simp] theorem extBlock_last_castSucc : extBlock K y (Fin.last n) j.castSucc = y.2 j := by
  simp [extBlock]

@[simp] theorem extBlock_last_last : extBlock K y (Fin.last n) (Fin.last n) = K := by
  simp [extBlock]

theorem measurable_extBlock : Measurable (extBlock (n := n) K) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [extBlock_last_last]; fun_prop
  · simp only [extBlock_last_castSucc]; fun_prop
  · simp only [extBlock_castSucc_last]; fun_prop
  · simp only [extBlock_castSucc_castSucc]; fun_prop

theorem extBlock_block {R : Arr} (hs : ∀ i j, R i j = R j i) (hd : ∀ i, R i i = K) :
    extBlock K (block n R, newRow n R) = block (n + 1) R := by
  funext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [block, hd]
  · simpa [block, newRow] using hs _ _
  · simp [block, newRow]
  · simp [block]

/-- The old block and the new row, from the block of the labels `≤ n`. -/
def restrBlock (X : Fin (n + 1) → Fin (n + 1) → ℝ) : (Fin n → Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i j => X i.castSucc j.castSucc, fun i => X i.castSucc (Fin.last n))

theorem measurable_restrBlock : Measurable (restrBlock (n := n)) := by
  unfold restrBlock
  fun_prop

theorem restrBlock_extBlock : restrBlock (extBlock K y) = y := by
  simp [restrBlock]

/-- The measure `etaNeg` of the next block has one more atom. -/
theorem etaNeg_extBlock {m : ℕ} (ρ : Measure ℝ) (x : Fin (m + 1) → Fin (m + 1) → ℝ)
    (z : Fin (m + 1) → ℝ) :
    etaNeg ρ (extBlock K (x, z)) 0 = etaNeg ρ x 0 + Measure.dirac |z 0| := by
  have h1 : ∀ (k : ℕ) (f : Fin (k + 1) → Measure ℝ),
      ∑ l ∈ Finset.univ.erase 0, f l = ∑ l : Fin k, f l.succ := fun k f => by
    rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map]
    rfl
  have h2 : ∀ l : Fin m, extBlock K (x, z) 0 l.castSucc.succ = x 0 l.succ := fun l => by
    rw [Fin.succ_castSucc]
    exact extBlock_castSucc_castSucc (x, z) 0 l.succ
  have h3 : extBlock K (x, z) 0 (Fin.last m).succ = z 0 := extBlock_castSucc_last (x, z) 0
  rw [etaNeg, etaNeg, h1, h1, Fin.sum_univ_castSucc]
  simp only [h2, h3]
  exact (add_assoc _ _ _).symm

end ExtBlock

/-! ## Two new rows -/

section TwoRows

theorem map_compProd_comap {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (η : Kernel Y Z) [IsSFiniteKernel η] {e : X → Y}
    (he : Measurable e) : μ.map e ⊗ₘ η = (μ ⊗ₘ η.comap e he).map (Prod.map e id) := by
  have hm : Measurable (Prod.map e (id : Z → Z)) := he.prodMap measurable_id
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) he]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Ω → Arr} {n : ℕ} {κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
  {κ' : Kernel (Fin (n + 1) → Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)} [IsMarkovKernel κ']

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] in
theorem blockLaw_succ (hT : IsExchArray K P T) (hκ : IsRowLaw n P T κ) :
    (blockLaw n P T ⊗ₘ κ).map (extBlock K) = blockLaw (n + 1) P T := by
  rw [← hκ, Measure.map_map measurable_extBlock (measurable_pair hT.meas n), blockLaw]
  congr 1
  funext ω
  exact extBlock_block (hT.symm ω) (hT.diag ω)

/-- A property of almost every next block passes to the old block and the conditional law. -/
theorem ae_extBlock (hT : IsExchArray K P T) (hκ : IsRowLaw n P T κ)
    {p : (Fin (n + 1) → Fin (n + 1) → ℝ) → Prop} (h : ∀ᵐ X ∂blockLaw (n + 1) P T, p X) :
    ∀ᵐ x ∂blockLaw n P T, ∀ᵐ z ∂κ x, p (extBlock K (x, z)) := by
  have := isProbabilityMeasure_blockLaw (P := P) hT.meas n
  rw [← blockLaw_succ hT hκ] at h
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_extBlock.aemeasurable h)

/-- The conditional law of the next two rows. -/
noncomputable def twoRows (K : ℝ) (κ : Kernel (Fin n → Fin n → ℝ) (Fin n → ℝ))
    (κ' : Kernel (Fin (n + 1) → Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) :
    Kernel (Fin n → Fin n → ℝ) ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) :=
  κ ⊗ₖ κ'.comap (extBlock K) measurable_extBlock

instance : IsMarkovKernel (twoRows K κ κ') := by
  unfold twoRows
  infer_instance

omit [IsMarkovKernel κ] in
theorem map_twoRows (hT : IsExchArray K P T) (hκ : IsRowLaw n P T κ)
    (hκ' : IsRowLaw (n + 1) P T κ') :
    P.map (fun ω => (block n (T ω), newRow n (T ω), newRow (n + 1) (T ω)))
      = blockLaw n P T ⊗ₘ twoRows K κ κ' := by
  have := isProbabilityMeasure_blockLaw (P := P) hT.meas n
  have hb := measurable_blockOf hT.meas (n + 1)
  have hr := (measurable_newRow (n + 1)).comp hT.meas
  have hm : Measurable (Prod.map (restrBlock (n := n)) (id : (Fin (n + 1) → ℝ) → _)) :=
    measurable_restrBlock.prodMap measurable_id
  have h1 := map_compProd_comap (blockLaw n P T ⊗ₘ κ) κ' (measurable_extBlock (n := n) (K := K))
  rw [blockLaw_succ hT hκ, ← hκ'] at h1
  have h2 := congrArg (Measure.map (Prod.map (restrBlock (n := n)) id)) h1
  rw [Measure.map_map hm (measurable_extBlock.prodMap measurable_id),
    Measure.map_map hm (measurable_pair hT.meas (n + 1))] at h2
  have h3 : Prod.map (restrBlock (n := n)) (id : (Fin (n + 1) → ℝ) → _)
      ∘ Prod.map (extBlock K) id = id := by
    funext p
    exact Prod.ext (restrBlock_extBlock p.1) rfl
  rw [h3, Measure.map_id] at h2
  have h4 := congrArg (Measure.map MeasurableEquiv.prodAssoc) h2
  rw [Measure.compProd_assoc', Measure.map_map (by fun_prop)
    (hm.comp (measurable_pair hT.meas (n + 1)))] at h4
  exact h4

end TwoRows

/-! ## The exchange of the two next labels -/

section Exchange

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {P : Measure Ω} {T : Ω → Arr} {m : ℕ}

theorem map_exchange (hT : IsExchArray K P T) (m : ℕ) :
    P.map (fun ω => (block (m + 1) (T ω), |T ω 0 (m + 1)|, |T ω 0 (m + 2)|))
      = P.map (fun ω => (block (m + 1) (T ω), |T ω 0 (m + 2)|, |T ω 0 (m + 1)|)) := by
  set s : Equiv.Perm ℕ := Equiv.swap (m + 1) (m + 2) with hs
  set f : Arr → (Fin (m + 1) → Fin (m + 1) → ℝ) × ℝ × ℝ := fun R =>
    (block (m + 1) R, |R 0 (m + 1)|, |R 0 (m + 2)|) with hf
  have hab : ∀ i j : ℕ, Measurable fun R : Arr => |R i j| := fun i j =>
    continuous_abs.measurable.comp (by fun_prop)
  have hfm : Measurable f := (measurable_block _).prodMk ((hab _ _).prodMk (hab _ _))
  have hm : Measurable fun ω i j => T ω (s i) (s j) := by
    have := hT.meas
    fun_prop
  have h1 := congrArg (Measure.map f) (hT.exch s)
  rw [Measure.map_map hfm hm, Measure.map_map hfm hT.meas] at h1
  have h0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hl : s (m + 1) = m + 2 := Equiv.swap_apply_left _ _
  have hr : s (m + 2) = m + 1 := Equiv.swap_apply_right _ _
  have hi : ∀ i : Fin (m + 1), s i = i := fun i =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h2 : (f ∘ fun ω i j => T ω (s i) (s j))
      = fun ω => (block (m + 1) (T ω), |T ω 0 (m + 2)|, |T ω 0 (m + 1)|) := by
    funext ω
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j
      simp only [hf, Function.comp, block, hi]
    · simp only [hf, Function.comp, h0, hl]
    · simp only [hf, Function.comp, h0, hr]
  rw [h2] at h1
  exact h1.symm

variable [IsProbabilityMeasure P]
  {κ : Kernel (Fin (m + 1) → Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)} [IsMarkovKernel κ]
  {κ' : Kernel (Fin (m + 2) → Fin (m + 2) → ℝ) (Fin (m + 2) → ℝ)} [IsMarkovKernel κ']

/-- **The exchange of the labels** `m + 1` and `m + 2` under the conditional laws. -/
theorem ae_exchange (hT : IsExchArray K P T) (hκ : IsRowLaw (m + 1) P T κ)
    (hκ' : IsRowLaw (m + 2) P T κ') :
    ∀ᵐ x ∂blockLaw (m + 1) P T, (twoRows K κ κ' x).map (fun p => (|p.1 0|, |p.2 0|))
      = (twoRows K κ κ' x).map fun p => (|p.2 0|, |p.1 0|) := by
  have := isProbabilityMeasure_blockLaw (P := P) hT.meas (m + 1)
  have ha : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin (m + 2) → ℝ) => (|p.1 0|, |p.2 0|) := by
    fun_prop
  have hb : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin (m + 2) → ℝ) => (|p.2 0|, |p.1 0|) := by
    fun_prop
  have hm : Measurable fun ω =>
      (block (m + 1) (T ω), newRow (m + 1) (T ω), newRow (m + 2) (T ω)) :=
    (measurable_blockOf hT.meas _).prodMk (((measurable_newRow _).comp hT.meas).prodMk
      ((measurable_newRow _).comp hT.meas))
  have e1 : blockLaw (m + 1) P T ⊗ₘ (twoRows K κ κ').map (fun p => (|p.1 0|, |p.2 0|))
      = P.map fun ω => (block (m + 1) (T ω), |T ω 0 (m + 1)|, |T ω 0 (m + 2)|) := by
    rw [Measure.compProd_map ha, ← map_twoRows hT hκ hκ',
      Measure.map_map (measurable_id.prodMap ha) hm]
    rfl
  have e2 : blockLaw (m + 1) P T ⊗ₘ (twoRows K κ κ').map (fun p => (|p.2 0|, |p.1 0|))
      = P.map fun ω => (block (m + 1) (T ω), |T ω 0 (m + 2)|, |T ω 0 (m + 1)|) := by
    rw [Measure.compProd_map hb, ← map_twoRows hT hκ hκ',
      Measure.map_map (measurable_id.prodMap hb) hm]
    rfl
  have h1 := Kernel.ae_eq_of_compProd_eq (e1.trans ((map_exchange hT m).trans e2.symm))
  filter_upwards [h1] with x hx
  rwa [Kernel.map_apply _ ha, Kernel.map_apply _ hb] at hx

/-- The conditional law of the absolute overlap of the labels `0` and `m + 2`, as a function of the
row of the label `m + 1`, for a fixed old block `x`. -/
noncomputable def nextAbs (K : ℝ) (κ' : Kernel (Fin (m + 2) → Fin (m + 2) → ℝ) (Fin (m + 2) → ℝ))
    (x : Fin (m + 1) → Fin (m + 1) → ℝ) : Kernel (Fin (m + 1) → ℝ) ℝ :=
  (Kernel.sectR (κ'.comap (extBlock K) measurable_extBlock) x).map fun w => |w 0|

theorem measurable_abs_zero (k : ℕ) : Measurable fun w : Fin (k + 1) → ℝ => |w 0| :=
  continuous_abs.measurable.comp (measurable_pi_apply 0)

instance (x : Fin (m + 1) → Fin (m + 1) → ℝ) : IsMarkovKernel (nextAbs K κ' x) := by
  unfold nextAbs
  exact Kernel.IsMarkovKernel.map _ (measurable_abs_zero _)

omit [IsMarkovKernel κ'] in
theorem nextAbs_apply (x : Fin (m + 1) → Fin (m + 1) → ℝ) (z : Fin (m + 1) → ℝ) :
    nextAbs K κ' x z = newLaw (κ' (extBlock K (x, z))) 0 := by
  rw [nextAbs, Kernel.map_apply _ (measurable_abs_zero _)]
  rfl

theorem compProd_nextAbs (x : Fin (m + 1) → Fin (m + 1) → ℝ) :
    κ x ⊗ₘ nextAbs K κ' x = (twoRows K κ κ' x).map (Prod.map id fun w => |w 0|) := by
  rw [nextAbs, Measure.compProd_map (measurable_abs_zero _), twoRows,
    Kernel.compProd_apply_eq_compProd_sectR]

/-- The exchange, in the form that Step 6 uses. -/
theorem exchange_nextAbs {x : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hex : (twoRows K κ κ' x).map (fun p => (|p.1 0|, |p.2 0|))
      = (twoRows K κ κ' x).map fun p => (|p.2 0|, |p.1 0|)) :
    (κ x ⊗ₘ nextAbs K κ' x).map (fun p => (|p.1 0|, p.2))
      = (κ x ⊗ₘ nextAbs K κ' x).map fun p => (p.2, |p.1 0|) := by
  have hm : Measurable (Prod.map (id : (Fin (m + 1) → ℝ) → _) fun w : Fin (m + 2) → ℝ => |w 0|) :=
    measurable_id.prodMap (measurable_abs_zero (m + 1))
  rw [compProd_nextAbs, Measure.map_map (by fun_prop) hm, Measure.map_map (by fun_prop) hm]
  exact hex

end Exchange

/-! ## Step 6 -/

namespace IdentityArray

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
  {C : ℝ → ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Arr} {m : ℕ}

theorem tailInt_top (ρ : Measure ℝ) (K : ℝ) : tailInt ρ K K = 0 := intervalIntegral.integral_same

omit [IsProbabilityMeasure ρ] in
theorem newLaw_mem_Icc {n : ℕ} {x : Fin n → Fin n → ℝ} {Q : Measure (Fin n → ℝ)}
    (hgeo : RowGeometry K ρ x Q) (i : Fin n) : ∀ᵐ t ∂newLaw Q i, t ∈ Icc 0 K :=
  (ae_map_iff (continuous_abs.measurable.comp (measurable_pi_apply i)).aemeasurable
    measurableSet_Icc).2 (hgeo.new_abs_le.mono fun _ hz => ⟨abs_nonneg _, hz i⟩)

/-- (6.18) for the next block, in terms of the old block and the new row. -/
theorem next_diagonal (hK : 0 < K) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 K))
    {x : Fin (m + 1) → Fin (m + 1) → ℝ} {z : Fin (m + 1) → ℝ} {Q : Measure (Fin (m + 2) → ℝ)}
    [IsFiniteMeasure Q] (hgeo : RowGeometry K ρ (extBlock K (x, z)) Q)
    (hid : OverlapIdentity K (tailInt ρ K) ρ (extBlock K (x, z)) Q c) (hz : |z 0| ≤ K)
    (hν : ∀ᵐ t ∂etaNeg ρ x 0, t ∈ Icc 0 K) :
    ((m + 1 : ℕ) + 1) * ∫ y, y * c y ∂newLaw Q 0
      = ∫ t, t * c t ∂etaNeg ρ x 0 + |z 0| * c |z 0| := by
  have hc' : ContinuousOn (fun t => t * c t) (Icc 0 K) := continuousOn_id.mul hc
  have h1 := diagonal_etaNeg hK (tailInt_top ρ K) hgeo hc hid 0
  rw [etaNeg_extBlock, integral_add_measure (integrable_of_continuousOn_Icc hν hc')
    (integrable_of_continuousOn_Icc ((ae_dirac_iff measurableSet_Icc).2 ⟨abs_nonneg _, hz⟩) hc'),
    integral_dirac] at h1
  rw [← h1, newLaw, integral_map (measurable_abs_zero _).aemeasurable
    (integrable_of_continuousOn_Icc (newLaw_mem_Icc hgeo 0) hc').aestronglyMeasurable]
  push_cast
  ring

/-- Step 5 for the next block, in terms of the old block and the new row. -/
theorem next_Ioi (hK : 0 < K) (hC : ScalarFamily K C) (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K)
    {x : Fin (m + 1) → Fin (m + 1) → ℝ} {z : Fin (m + 1) → ℝ} {Q : Measure (Fin (m + 2) → ℝ)}
    [IsFiniteMeasure Q] (hgeo : RowGeometry K ρ (extBlock K (x, z)) Q)
    (hid : ∀ θ : ℝ, 0 < θ → OverlapIdentity K (tailInt ρ K) ρ (extBlock K (x, z)) Q (C θ))
    (hz : |z 0| ≤ K) (h0 : 0 < |z 0|) {τ : ℝ} (hτ : |z 0| ≤ τ) :
    ((m + 1 : ℕ) + 1) * (newLaw Q 0).real (Ioi τ) = (etaNeg ρ x 0).real (Ioi τ) := by
  have h3 : extBlock K (x, z) 0 (Fin.last (m + 1)) = z 0 := extBlock_castSucc_last (x, z) 0
  have h4 := newLaw_Ioi_eq hK (tailInt_top ρ K) hgeo hC.cont hid (i := 0) (j := Fin.last (m + 1))
    (Fin.last_pos.ne) (by rw [h3]; exact abs_pos.1 h0) (by rw [h3]; exact hA _ ⟨h0, hz⟩) (τ := τ)
    (by rwa [h3])
  have h5 : (Measure.dirac |z 0|).real (Ioi τ) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    simp [hτ]
  rw [etaNeg_extBlock, measureReal_add_apply, h5, add_zero] at h4
  rw [← h4]
  push_cast
  ring

/-- **Theorem C.1, Step 6,** for almost every block of `m + 1` labels. -/
theorem ae_newLaw_eq_of_charge (h : IdentityArray K ρ C P T)
    (hA : ∀ b ∈ Ioc 0 K, TheoremAOn C b K) (hch : ∀ ε : ℝ, 0 < ε → ρ (Ioo 0 ε) ≠ 0)
    {κ : Kernel (Fin (m + 1) → Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)} [IsMarkovKernel κ]
    (hκ : IsRowLaw (m + 1) P T κ) (hid : ∀ᵐ x ∂blockLaw (m + 1) P T, ∀ θ : ℝ, 0 < θ →
      OverlapIdentity K (tailInt ρ K) ρ x (κ x) (C θ)) :
    ∀ᵐ x ∂blockLaw (m + 1) P T, ((m + 1 : ℕ) : ℝ≥0∞) • newLaw (κ x) 0 = etaNeg ρ x 0 := by
  obtain ⟨κ', hκm', hκ', hid'⟩ := h.exists_row (m + 2) (by omega)
  have hnext := ae_extBlock h.array hκ ((h.ae_rowGeometry hκ').and hid')
  filter_upwards [h.ae_rowGeometry hκ, hid, hnext, ae_exchange h.array hκ hκ']
    with x hgeo hidx hn hex
  have hν : ∀ᵐ t ∂etaNeg ρ x 0, t ∈ Icc 0 K := etaNeg_mem hgeo 0
  refine step6_kernel h.pos h.family (P := κ x) (q := fun z => |z 0|) (κ := nextAbs K κ' x)
    (measurable_abs_zero m) (hgeo.new_abs_le.mono fun z hz => ⟨abs_nonneg _, hz 0⟩) ?_ hν
    m.succ_pos (etaNeg_univ x 0) (fun ε hε h0 => hch ε hε ?_) (exchange_nextAbs hex)
    (fun θ hθ => diagonal_etaNeg h.pos (tailInt_top ρ K) hgeo (h.family.cont θ hθ) (hidx θ hθ) 0)
    ?_ ?_
  · filter_upwards [hn] with z hz
    rw [nextAbs_apply]
    exact newLaw_mem_Icc hz.1 0
  · rw [etaNeg, Measure.add_apply] at h0
    exact (add_eq_zero.1 h0).1
  · filter_upwards [hn, hgeo.new_abs_le] with z hz hzK θ hθ
    rw [nextAbs_apply]
    exact next_diagonal h.pos (h.family.cont θ hθ) hz.1 (hz.2 θ hθ) (hzK 0) hν
  · filter_upwards [hn, hgeo.new_abs_le] with z hz hzK h0 τ hτ
    rw [nextAbs_apply]
    exact next_Ioi h.pos h.family hA hz.1 hz.2 (hzK 0) h0 hτ

end IdentityArray

end KacSpinGlass.General
