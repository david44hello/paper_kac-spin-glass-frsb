-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs
public import KacSpinGlass.Limit.Defs

/-!
# The signs of a flip-invariant array with consistent signs

If the nonzero entries of a random symmetric array have consistent signs, and the law of the array
does not change when finitely many labels are flipped, then its law is determined by the law of the
absolute values.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-- The array of absolute values. -/
def absArr (R : Arr) : Arr := fun i j => |R i j|

/-- Symmetric array with constant diagonal, consistent signs and flip invariance. -/
structure IsSignArray {Ω : Type*} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω) (T : Ω → Arr) :
    Prop where
  meas : Measurable T
  symm : ∀ ω i j, T ω i j = T ω j i
  diag : ∀ ω i, T ω i i = K
  sign : ∀ᵐ ω ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → T ω i j ≠ 0 → T ω i k ≠ 0 →
    T ω j k ≠ 0 ∧ SignType.sign (T ω j k) = SignType.sign (T ω i j) * SignType.sign (T ω i k)
  flip : ∀ s : ℕ → Bool, {i | s i = false}.Finite → P.map (fun ω => flipArr s (T ω)) = P.map T

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {K : ℝ}
  {P : Measure Ω} {P' : Measure Ω'} {T : Ω → Arr} {T' : Ω' → Arr}

/-! ## Elementary sign calculations -/

private theorem sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by
  cases b <;> simp [sgnB]

private theorem flipArr_involutive (s : ℕ → Bool) (R : Arr) :
    flipArr s (flipArr s R) = R := by
  funext i j
  cases hi : s i <;> cases hj : s j <;>
    simp [flipArr, sgnB, hi, hj]

private theorem absArr_flipArr (s : ℕ → Bool) (R : Arr) :
    absArr (flipArr s R) = absArr R := by
  funext i j
  cases hi : s i <;> cases hj : s j <;>
    simp [absArr, flipArr, sgnB, hi, hj]

private theorem sign_real_of_pos {x : ℝ} (hx : 0 < x) :
    SignType.sign x = 1 := by
  change (if 0 < x then (1 : SignType) else if x < 0 then -1 else 0) = 1
  simp only [if_pos hx]

private theorem sign_real_of_neg {x : ℝ} (hx : x < 0) :
    SignType.sign x = -1 := by
  change (if 0 < x then (1 : SignType) else if x < 0 then -1 else 0) = -1
  simp only [if_neg (not_lt_of_ge (le_of_lt hx)), if_pos hx]

private theorem real_eq_sgnB_abs (x : ℝ) :
    x = sgnB (decide (0 ≤ x)) * |x| := by
  by_cases hx : 0 ≤ x
  · simp [sgnB, hx, abs_of_nonneg hx]
  · simp [sgnB, hx, abs_of_neg (lt_of_not_ge hx)]

private theorem real_eq_sign_product_abs {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : SignType.sign z = SignType.sign x * SignType.sign y) :
    z = sgnB (decide (0 ≤ x)) * sgnB (decide (0 ≤ y)) * |z| := by
  have hnn : (-1 : SignType) * (-1) = 1 := by decide
  have hnp : (-1 : SignType) * 1 = -1 := by decide
  have hpn : (1 : SignType) * (-1) = -1 := by decide
  have hpp : (1 : SignType) * 1 = 1 := by decide
  have hne : (-1 : SignType) ≠ 1 := by decide
  have hne' : (1 : SignType) ≠ -1 := by decide
  rcases lt_trichotomy x 0 with hx' | hx' | hx' <;>
    rcases lt_trichotomy y 0 with hy' | hy' | hy' <;>
    rcases lt_trichotomy z 0 with hz' | hz' | hz' <;>
    simp_all [sgnB, sign_real_of_pos, sign_real_of_neg, le_of_lt,
      not_le_of_gt, abs_of_neg, abs_of_pos]

/-! ## Representatives of the nonzero components -/

private abbrev Transitive (r : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃i j k : ℕ⦄, r i j → r j k → r i k

/-- Equality is included so that isolated labels are components too. -/
private def signLinked (R : Arr) (i j : ℕ) : Prop :=
  i = j ∨ R i j ≠ 0

private theorem signLinked_symm {R : Arr}
    (hsymm : ∀ i j, R i j = R j i) {i j : ℕ}
    (hij : signLinked R i j) : signLinked R j i := by
  rcases hij with hij | hij
  · exact Or.inl hij.symm
  · right
    rw [hsymm j i]
    exact hij

private theorem signLinked_trans {R : Arr}
    (hsymm : ∀ i j, R i j = R j i)
    (hsign : ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      R i j ≠ 0 → R i k ≠ 0 →
      R j k ≠ 0 ∧
        SignType.sign (R j k) = SignType.sign (R i j) * SignType.sign (R i k)) :
    Transitive (signLinked R) := by
  intro i j k hij hjk
  by_cases heqij : i = j
  · subst j
    exact hjk
  by_cases heqjk : j = k
  · subst k
    exact hij
  by_cases heqik : i = k
  · exact Or.inl heqik
  right
  have hji : R j i ≠ 0 := by
    rw [hsymm j i]
    exact hij.resolve_left heqij
  exact (hsign j i k (Ne.symm heqij) heqjk heqik hji
    (hjk.resolve_left heqjk)).1

private noncomputable def signRoot (R : Arr) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ j, signLinked R j i from ⟨i, Or.inl rfl⟩)

private theorem signRoot_spec (R : Arr) (i : ℕ) :
    signLinked R (signRoot R i) i := by
  classical
  exact Nat.find_spec (show ∃ j, signLinked R j i from ⟨i, Or.inl rfl⟩)

private theorem signRoot_le (R : Arr) (i j : ℕ)
    (hj : signLinked R j i) : signRoot R i ≤ j := by
  classical
  exact Nat.find_min' (show ∃ k, signLinked R k i from ⟨i, Or.inl rfl⟩) hj

private theorem signRoot_eq {R : Arr}
    (hsymm : ∀ i j, R i j = R j i)
    (htrans : Transitive (signLinked R)) {i j : ℕ}
    (hij : signLinked R i j) : signRoot R i = signRoot R j := by
  apply le_antisymm
  · exact signRoot_le R i (signRoot R j)
      (htrans (signRoot_spec R j) (signLinked_symm hsymm hij))
  · exact signRoot_le R j (signRoot R i)
      (htrans (signRoot_spec R i) hij)

/-- A consistent array is a label flip of its absolute-value array.
The flipping sequence need not have finite support. -/
private theorem exists_flip_of_consistent_signs
    (K : ℝ) (hK : 0 ≤ K) (R : Arr)
    (hsymm : ∀ i j, R i j = R j i)
    (hdiag : ∀ i, R i i = K)
    (hsign : ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      R i j ≠ 0 → R i k ≠ 0 →
      R j k ≠ 0 ∧
        SignType.sign (R j k) = SignType.sign (R i j) * SignType.sign (R i k)) :
    ∃ s : ℕ → Bool, R = flipArr s (absArr R) := by
  classical
  let s : ℕ → Bool := fun i => decide (0 ≤ R (signRoot R i) i)
  refine ⟨s, ?_⟩
  funext i j
  change R i j = sgnB (s i) * sgnB (s j) * |R i j|
  by_cases hij : i = j
  · subst j
    rw [hdiag i, sgnB_mul_self, one_mul, abs_of_nonneg hK]
  by_cases hzero : R i j = 0
  · simp [hzero]
  have hroots : signRoot R i = signRoot R j :=
    signRoot_eq hsymm (signLinked_trans hsymm hsign)
      (Or.inr hzero : signLinked R i j)
  change R i j =
    sgnB (decide (0 ≤ R (signRoot R i) i)) *
      sgnB (decide (0 ≤ R (signRoot R j) j)) * |R i j|
  rw [← hroots]
  by_cases hri : signRoot R i = i
  · rw [hri, hdiag i]
    simpa [sgnB, hK] using real_eq_sgnB_abs (R i j)
  by_cases hrj : signRoot R i = j
  · rw [hrj, hdiag j, hsymm j i]
    simpa [sgnB, hK] using real_eq_sgnB_abs (R i j)
  have hxi : R (signRoot R i) i ≠ 0 :=
    (signRoot_spec R i).resolve_left hri
  have hxj : R (signRoot R i) j ≠ 0 := by
    have hj := signRoot_spec R j
    rw [← hroots] at hj
    exact hj.resolve_left hrj
  exact real_eq_sign_product_abs hxi hxj
    (hsign (signRoot R i) i j hri hrj hij hxi hxj).2

/-! ## Measurable coordinate maps -/

private theorem measurable_flipArr (s : ℕ → Bool) :
    Measurable (flipArr s) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_const.mul measurable_const).mul
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem measurable_absArr : Measurable absArr := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine measurable_pi_iff.mpr fun j => ?_
  have hcoord : Measurable (fun R : Arr => R i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact continuous_abs.measurable.comp hcoord

private theorem measurable_block (n : ℕ) : Measurable (block n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_pi_apply (j : ℕ)).comp (measurable_pi_apply (i : ℕ))

/-! ## Finite flips and orbit sums -/

private def flipBlock {n : ℕ} (s : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => sgnB (s i) * sgnB (s j) * x i j

private theorem measurable_flipBlock {n : ℕ} (s : Fin n → Bool) :
    Measurable (flipBlock s) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_const.mul measurable_const).mul
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Extend a finite sign vector by `true`, so only finitely many labels can be flipped. -/
private def extendBlockSigns {n : ℕ} (s : Fin n → Bool) : ℕ → Bool :=
  fun i => if hi : i < n then s ⟨i, hi⟩ else true

private theorem extendBlockSigns_finite {n : ℕ} (s : Fin n → Bool) :
    {i | extendBlockSigns s i = false}.Finite := by
  refine (Finset.range n).finite_toSet.subset ?_
  intro i hi
  apply Finset.mem_range.mpr
  by_contra hn
  change extendBlockSigns s i = false at hi
  simp [extendBlockSigns, hn] at hi

private theorem block_flipArr_extend {n : ℕ} (s : Fin n → Bool) (R : Arr) :
    block n (flipArr (extendBlockSigns s) R) = flipBlock s (block n R) := by
  funext i j
  simp [block, flipArr, flipBlock, extendBlockSigns, i.isLt, j.isLt]

/-- Multiplication by a fixed Boolean sign vector is a permutation of the sign vectors. -/
private def blockSignEquiv {n : ℕ} (t : Fin n → Bool) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun s i := if t i then s i else !(s i)
  invFun s i := if t i then s i else !(s i)
  left_inv s := by
    funext i
    cases hi : t i <;> simp [hi]
  right_inv s := by
    funext i
    cases hi : t i <;> simp [hi]

private theorem flipBlock_flipBlock {n : ℕ} (s t : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) :
    flipBlock s (flipBlock t x) = flipBlock (blockSignEquiv t s) x := by
  funext i j
  cases hsi : s i <;> cases hsj : s j <;>
    cases hti : t i <;> cases htj : t j <;>
    simp [flipBlock, blockSignEquiv, sgnB, hsi, hsj, hti, htj]

/-- The unnormalized orbit average; nonnegative tests avoid integrability conditions. -/
private noncomputable def blockOrbitSum {n : ℕ}
    (F : (Fin n → Fin n → ℝ) → ℝ≥0∞)
    (x : Fin n → Fin n → ℝ) : ℝ≥0∞ :=
  ∑ s : Fin n → Bool, F (flipBlock s x)

private theorem blockOrbitSum_flip {n : ℕ}
    (F : (Fin n → Fin n → ℝ) → ℝ≥0∞)
    (t : Fin n → Bool) (x : Fin n → Fin n → ℝ) :
    blockOrbitSum F (flipBlock t x) = blockOrbitSum F x := by
  unfold blockOrbitSum
  simp_rw [flipBlock_flipBlock]
  exact Equiv.sum_comp (blockSignEquiv t) (fun s => F (flipBlock s x))

private theorem blockOrbitSum_eq_abs {n : ℕ}
    (F : (Fin n → Fin n → ℝ) → ℝ≥0∞) (R : Arr)
    (horbit : ∃ s : ℕ → Bool, R = flipArr s (absArr R)) :
    blockOrbitSum F (block n R) =
      blockOrbitSum F (block n (absArr R)) := by
  obtain ⟨s, hs⟩ := horbit
  have hb : block n R =
      flipBlock (fun i : Fin n => s i) (block n (absArr R)) :=
    congrArg (block n) hs
  rw [hb, blockOrbitSum_flip]

private theorem map_block_flip
    (hTm : Measurable T)
    (hTflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T)
    (n : ℕ) (s : Fin n → Bool) :
    P.map (fun ω => flipBlock s (block n (T ω))) =
      P.map (fun ω => block n (T ω)) := by
  calc
    _ = (P.map (flipArr (extendBlockSigns s) ∘ T)).map (block n) := by
      symm
      have hm :
          (P.map (flipArr (extendBlockSigns s) ∘ T)).map (block n) =
            P.map ((block n) ∘ (flipArr (extendBlockSigns s) ∘ T)) :=
        Measure.map_map (measurable_block n)
          ((measurable_flipArr (extendBlockSigns s)).comp hTm)
      simpa only [Function.comp_def, block_flipArr_extend] using hm
    _ = (P.map T).map (block n) :=
      congrArg (fun μ : Measure Arr => μ.map (block n))
        (hTflip (extendBlockSigns s) (extendBlockSigns_finite s))
    _ = _ := by
      have hm : (P.map T).map (block n) = P.map ((block n) ∘ T) :=
        Measure.map_map (measurable_block n) hTm
      simpa only [Function.comp_def] using hm

/-! ## Integrating finite-block orbit sums -/

private theorem lintegral_map_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Measurable f)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂μ.map f) = ∫⁻ x, F (f x) ∂μ := by
  first
  | exact lintegral_map hF hf
  | exact lintegral_map hF hf.aemeasurable
  | exact lintegral_map hf hF
  | exact lintegral_map hf hF.aemeasurable
  | exact lintegral_map hF.aemeasurable hf
  | exact lintegral_map hF.aemeasurable hf.aemeasurable
  | exact lintegral_map hf.aemeasurable hF
  | exact lintegral_map hf.aemeasurable hF.aemeasurable

private theorem lintegral_comp_eq_of_map_eq
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {f : X → Z} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) (hmap : μ.map f = ν.map g)
    (F : Z → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (f x) ∂μ) = ∫⁻ y, F (g y) ∂ν := by
  calc
    _ = ∫⁻ z, F z ∂μ.map f := (lintegral_map_of_measurable hf hF).symm
    _ = ∫⁻ z, F z ∂ν.map g :=
      congrArg (fun ρ : Measure Z => ∫⁻ z, F z ∂ρ) hmap
    _ = _ := lintegral_map_of_measurable hg hF

private theorem measurable_blockOrbitSum {n : ℕ}
    (F : (Fin n → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (blockOrbitSum F) := by
  classical
  unfold blockOrbitSum
  exact Finset.measurable_sum _ fun s _ => hF.comp (measurable_flipBlock s)

private theorem lintegral_blockOrbitSum
    (hTm : Measurable T)
    (hTflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T)
    (n : ℕ) (F : (Fin n → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, blockOrbitSum F (block n (T ω)) ∂P) =
      (Fintype.card (Fin n → Bool) : ℝ≥0∞) *
        ∫⁻ ω, F (block n (T ω)) ∂P := by
  classical
  have hbm : Measurable (fun ω => block n (T ω)) :=
    (measurable_block n).comp hTm
  calc
    _ = ∑ s : Fin n → Bool, ∫⁻ ω, F (flipBlock s (block n (T ω))) ∂P := by
      unfold blockOrbitSum
      first
      | exact lintegral_finset_sum _ (fun s _ =>
          (hF.comp ((measurable_flipBlock s).comp hbm)).aemeasurable)
      | exact lintegral_finset_sum _ (fun s _ =>
          hF.comp ((measurable_flipBlock s).comp hbm))
    _ = ∑ _s : Fin n → Bool, ∫⁻ ω, F (block n (T ω)) ∂P := by
      apply Finset.sum_congr rfl
      intro s hs
      exact lintegral_comp_eq_of_map_eq
        ((measurable_flipBlock s).comp hbm) hbm
        (map_block_flip hTm hTflip n s) F hF
    _ = _ := by
      simp [nsmul_eq_mul]

private theorem map_block_eq_of_absolute_flip_orbits
    (hTm : Measurable T) (hT'm : Measurable T')
    (hTorbit : ∀ᵐ ω ∂P,
      ∃ s : ℕ → Bool, T ω = flipArr s (absArr (T ω)))
    (hT'orbit : ∀ᵐ ω ∂P',
      ∃ s : ℕ → Bool, T' ω = flipArr s (absArr (T' ω)))
    (hTflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T)
    (hT'flip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P'.map (fun ω => flipArr s (T' ω)) = P'.map T')
    (habs : P.map (fun ω => absArr (T ω)) =
      P'.map (fun ω => absArr (T' ω)))
    (n : ℕ) :
    P.map (fun ω => block n (T ω)) =
      P'.map (fun ω => block n (T' ω)) := by
  classical
  apply Measure.ext_of_lintegral
  intro F hF
  have hsum :
      (∫⁻ ω, blockOrbitSum F (block n (T ω)) ∂P) =
        ∫⁻ ω, blockOrbitSum F (block n (T' ω)) ∂P' := by
    calc
      _ = ∫⁻ ω, blockOrbitSum F (block n (absArr (T ω))) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hTorbit] with ω hω
        exact blockOrbitSum_eq_abs F (T ω) hω
      _ = ∫⁻ ω, blockOrbitSum F (block n (absArr (T' ω))) ∂P' :=
        lintegral_comp_eq_of_map_eq
          (measurable_absArr.comp hTm) (measurable_absArr.comp hT'm)
          habs (fun R => blockOrbitSum F (block n R))
          ((measurable_blockOrbitSum F hF).comp (measurable_block n))
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hT'orbit] with ω hω
        exact (blockOrbitSum_eq_abs F (T' ω) hω).symm
  rw [lintegral_blockOrbitSum hTm hTflip n F hF,
    lintegral_blockOrbitSum hT'm hT'flip n F hF] at hsum
  let c : ℝ≥0∞ := Fintype.card (Fin n → Bool)
  have hc0 : c ≠ 0 := by
    change (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Fin n → Bool) ≠ 0)
  have hctop : c ≠ ∞ := by
    simp [c]
  have hci : c⁻¹ * c = 1 := by
    calc
      c⁻¹ * c = c * c⁻¹ := mul_comm _ _
      _ = 1 := ENNReal.mul_inv_cancel hc0 hctop
  have hcancel (a : ℝ≥0∞) : c⁻¹ * (c * a) = a := by
    rw [← mul_assoc, hci, one_mul]
  have heq :
      (∫⁻ ω, F (block n (T ω)) ∂P) =
        ∫⁻ ω, F (block n (T' ω)) ∂P' := by
    calc
      _ = c⁻¹ * (c * ∫⁻ ω, F (block n (T ω)) ∂P) := (hcancel _).symm
      _ = c⁻¹ * (c * ∫⁻ ω, F (block n (T' ω)) ∂P') :=
        congrArg (fun z : ℝ≥0∞ => c⁻¹ * z) hsum
      _ = _ := hcancel _
  calc
    _ = ∫⁻ ω, F (block n (T ω)) ∂P :=
      lintegral_map_of_measurable ((measurable_block n).comp hTm) hF
    _ = ∫⁻ ω, F (block n (T' ω)) ∂P' := heq
    _ = _ :=
      (lintegral_map_of_measurable ((measurable_block n).comp hT'm) hF).symm

/-! ## Finite blocks determine the array law -/

/-- The remaining cylinder-set uniqueness step, independent of signs. -/
private theorem map_eq_of_block_eq
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hTm : Measurable T) (hT'm : Measurable T')
    (hblocks : ∀ n : ℕ,
      P.map (fun ω => block n (T ω)) =
        P'.map (fun ω => block n (T' ω))) :
    P.map T = P'.map T' := by
  classical
  let C : Set (Set Arr) :=
    {s | ∃ (n : ℕ) (A : Set (Fin n → Fin n → ℝ)),
      MeasurableSet A ∧ s = block n ⁻¹' A}
  have hrestrict {n m : ℕ} (h : n ≤ m) :
      Measurable (fun x : Fin m → Fin m → ℝ =>
        fun i j : Fin n => x (Fin.castLE h i) (Fin.castLE h j)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply (Fin.castLE h j)).comp
      (measurable_pi_apply (Fin.castLE h i))
  have hC : IsPiSystem C := by
    intro s hs t ht _hst
    rcases hs with ⟨n, A, hA, rfl⟩
    rcases ht with ⟨m, B, hB, rfl⟩
    let N := max n m
    let f : (Fin N → Fin N → ℝ) → (Fin n → Fin n → ℝ) :=
      fun x i j =>
        x (Fin.castLE (Nat.le_max_left n m) i)
          (Fin.castLE (Nat.le_max_left n m) j)
    let g : (Fin N → Fin N → ℝ) → (Fin m → Fin m → ℝ) :=
      fun x i j =>
        x (Fin.castLE (Nat.le_max_right n m) i)
          (Fin.castLE (Nat.le_max_right n m) j)
    have hf : Measurable f := hrestrict (Nat.le_max_left n m)
    have hg : Measurable g := hrestrict (Nat.le_max_right n m)
    refine ⟨N, f ⁻¹' A ∩ g ⁻¹' B,
      (hA.preimage hf).inter (hB.preimage hg), ?_⟩
    rfl
  have hgen : (inferInstance : MeasurableSpace Arr) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · have hb (n : ℕ) :
          @Measurable Arr (Fin n → Fin n → ℝ)
            (MeasurableSpace.generateFrom C) inferInstance (block n) := by
        intro A hA
        exact MeasurableSpace.measurableSet_generateFrom ⟨n, A, hA, rfl⟩
      have hid :
          @Measurable Arr Arr (MeasurableSpace.generateFrom C) inferInstance id := by
        letI : MeasurableSpace Arr := MeasurableSpace.generateFrom C
        refine measurable_pi_iff.mpr fun i => ?_
        refine measurable_pi_iff.mpr fun j => ?_
        let n := max i j + 1
        have hi : i < n := Nat.lt_succ_of_le (Nat.le_max_left i j)
        have hj : j < n := Nat.lt_succ_of_le (Nat.le_max_right i j)
        exact ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp
          (measurable_pi_apply (⟨i, hi⟩ : Fin n))).comp (hb n)
      simpa using (measurable_iff_comap_le.mp hid)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨n, A, hA, rfl⟩
      exact hA.preimage (measurable_block n)
  have hsets : ∀ s ∈ C, (P.map T) s = (P'.map T') s := by
    rintro s ⟨n, A, hA, rfl⟩
    calc
      (P.map T) (block n ⁻¹' A) =
          (P.map (fun ω => block n (T ω))) A := by
        rw [Measure.map_apply hTm (hA.preimage (measurable_block n))]
        exact (Measure.map_apply ((measurable_block n).comp hTm) hA).symm
      _ = (P'.map (fun ω => block n (T' ω))) A :=
        congrArg (fun μ : Measure (Fin n → Fin n → ℝ) => μ A) (hblocks n)
      _ = (P'.map T') (block n ⁻¹' A) := by
        rw [Measure.map_apply hT'm (hA.preimage (measurable_block n))]
        exact Measure.map_apply ((measurable_block n).comp hT'm) hA
  have huniv : (P.map T) univ = (P'.map T') univ := by
    rw [Measure.map_apply hTm MeasurableSet.univ,
      Measure.map_apply hT'm MeasurableSet.univ]
    simp
  haveI : IsFiniteMeasure (P.map T) := by
    constructor
    rw [Measure.map_apply hTm MeasurableSet.univ]
    simp
  first
  | exact ext_of_generate_finite C hgen hC hsets huniv
  | exact Measure.ext_of_generate_finite C hgen hC hsets huniv

/-- Finite-flip invariance determines the law on each absolute-value flip orbit. -/
private theorem map_eq_of_absolute_flip_orbits
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hTm : Measurable T) (hT'm : Measurable T')
    (hTorbit : ∀ᵐ ω ∂P,
      ∃ s : ℕ → Bool, T ω = flipArr s (absArr (T ω)))
    (hT'orbit : ∀ᵐ ω ∂P',
      ∃ s : ℕ → Bool, T' ω = flipArr s (absArr (T' ω)))
    (hTflip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P.map (fun ω => flipArr s (T ω)) = P.map T)
    (hT'flip : ∀ s : ℕ → Bool, {i | s i = false}.Finite →
      P'.map (fun ω => flipArr s (T' ω)) = P'.map T')
    (habs : P.map (fun ω => absArr (T ω)) =
      P'.map (fun ω => absArr (T' ω))) :
    P.map T = P'.map T' := by
  apply map_eq_of_block_eq hTm hT'm
  intro n
  exact map_block_eq_of_absolute_flip_orbits
    hTm hT'm hTorbit hT'orbit hTflip hT'flip habs n

/-- The law of the array is determined by the law of its absolute values. -/
theorem IsSignArray.map_eq [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hK : 0 ≤ K)
    (hT : IsSignArray K P T) (hT' : IsSignArray K P' T')
    (habs : P.map (fun ω => absArr (T ω)) = P'.map (fun ω => absArr (T' ω))) :
    P.map T = P'.map T' := by
  refine map_eq_of_absolute_flip_orbits hT.meas hT'.meas ?_ ?_
    hT.flip hT'.flip habs
  · filter_upwards [hT.sign] with ω hsign
    exact exists_flip_of_consistent_signs K hK (T ω)
      (hT.symm ω) (hT.diag ω) hsign
  · filter_upwards [hT'.sign] with ω hsign
    exact exists_flip_of_consistent_signs K hK (T' ω)
      (hT'.symm ω) (hT'.diag ω) hsign

end KacSpinGlass.Limit
