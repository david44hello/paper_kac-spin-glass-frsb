-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedGramFinetti
public import KacSpinGlass.Limit.TypedGramResid

/-!
# The Dovbysh–Sudakov theorem for two typed arrays

Proof. The labels `(a, 2 n)` are references and the labels `(a, 2 i + 1)` are main labels. The
vector of a main label for each of the two arrays is the sequence of its coordinates in the
directions of all references. The references of the type of a main label `l'` may be exchanged with
`l'`, so the entry of two main labels is the inner product of their vectors
(`typed_inner_vecOf_ae`). The pairs of vectors of the main labels do not change in law when both
types are permuted separately, so they are independent draws from a pair of random laws
(`typed_deFinetti`).
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace

/-- The law of a pair of positive semidefinite typed arrays with diagonal `1` that does not change
when the labels of each type are permuted. -/
structure IsTypedGramLaw (L : Measure (TArr × TArr)) : Prop where
  prob : IsProbabilityMeasure L
  diag : ∀ᵐ R ∂L, ∀ l, R.1 l l = 1 ∧ R.2 l l = 1
  symm : ∀ᵐ R ∂L, ∀ l l', R.1 l l' = R.1 l' l ∧ R.2 l l' = R.2 l' l
  ker : ∀ᵐ R ∂L, IsTKer R.1 ∧ IsTKer R.2
  exch : ∀ s : Bool → Equiv.Perm ℕ, L.map (fun R => (fun l l' => R.1 (tperm s l) (tperm s l'),
    fun l l' => R.2 (tperm s l) (tperm s l'))) = L

/-! ## Relabelling -/

/-- Both arrays, relabelled by `p`. -/
def pairRel (p : TLabel → TLabel) (R : TArr × TArr) : TArr × TArr :=
  (fun l l' => R.1 (p l) (p l'), fun l l' => R.2 (p l) (p l'))

theorem measurable_pairRel (p : TLabel → TLabel) : Measurable (pairRel p) := by
  unfold pairRel
  fun_prop

theorem IsTypedGramLaw.map_perm {L : Measure (TArr × TArr)} (hL : IsTypedGramLaw L)
    (s : Bool → Equiv.Perm ℕ) : L.map (pairRel (tperm s)) = L := hL.exch s

/-- Invariance under an injection of the numbers of the labels. -/
theorem IsTypedGramLaw.map_injective {L : Measure (TArr × TArr)} (hL : IsTypedGramLaw L)
    {t : ℕ → ℕ} (ht : Function.Injective t) : L.map (pairRel fun l => (l.1, t l.2)) = L := by
  have := hL.prob
  let c : TArr × TArr → ℕ → ℝ × ℝ := fun R k =>
    (R.1 (tcode.symm k.unpair.1) (tcode.symm k.unpair.2),
      R.2 (tcode.symm k.unpair.1) (tcode.symm k.unpair.2))
  let d : (ℕ → ℝ × ℝ) → TArr × TArr := fun x =>
    (fun l l' => (x (Nat.pair (tcode l) (tcode l'))).1,
      fun l l' => (x (Nat.pair (tcode l) (tcode l'))).2)
  have hc : Measurable c := by fun_prop
  have hd : Measurable d := by fun_prop
  have hdc : d ∘ c = id := funext fun R => by simp [c, d]
  have key : (L.map (pairRel fun l => (l.1, t l.2))).map c = L.map c := by
    refine seq_ext fun s A hA => ?_
    obtain ⟨σ, hσ⟩ := exists_perm_eqOn (s.image (fun k => (tcode.symm k.unpair.1).2) ∪
      s.image fun k => (tcode.symm k.unpair.2).2) t ht.injOn
    have hbox : MeasurableSet {x : ℕ → ℝ × ℝ | ∀ i ∈ s, x i ∈ A i} := by
      have : {x : ℕ → ℝ × ℝ | ∀ i ∈ s, x i ∈ A i} = ⋂ i ∈ s, (fun x => x i) ⁻¹' A i := by
        ext x; simp
      rw [this]
      exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply i (hA i)
    conv_rhs => rw [← hL.map_perm fun _ => σ]
    rw [Measure.map_map hc (measurable_pairRel _), Measure.map_map hc (measurable_pairRel _),
      Measure.map_apply (hc.comp (measurable_pairRel _)) hbox,
      Measure.map_apply (hc.comp (measurable_pairRel _)) hbox]
    congr 1
    ext R
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp, c, pairRel, tperm]
    refine forall₂_congr fun k hk => ?_
    rw [hσ _ (mem_union_left _ (mem_image_of_mem _ hk)),
      hσ _ (mem_union_right _ (mem_image_of_mem _ hk))]
  have h2 := congrArg (Measure.map d) key
  rwa [Measure.map_map hd hc, Measure.map_map hd hc, hdc, Measure.map_id, Measure.map_id] at h2

/-- The exchange of two labels of the same type permutes the labels of this type. -/
theorem swap_eq_tperm (a : Bool) (i i' : ℕ) (l : TLabel) :
    Equiv.swap ((a, i) : TLabel) (a, i') l
      = tperm (Function.update (fun _ => 1) a (Equiv.swap i i')) l := by
  obtain ⟨b, k⟩ := l
  by_cases h : b = a
  · subst h
    rw [tperm, Function.update_self]
    exact (Prod.mk_right_injective b).swap_apply i i' k
  · rw [tperm, Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
    rfl

/-! ## The vectors of the main labels -/

/-- A typed array as an array of numbers. -/
def toArr (R : TArr) : Arr := fun i j => R (tcode.symm i) (tcode.symm j)

theorem measurable_toArr : Measurable toArr := by
  unfold toArr
  fun_prop

/-- The references: the labels with an even number. -/
def typedRef (n : ℕ) : TLabel := ((tcode.symm n).1, 2 * (tcode.symm n).2)

/-- The main labels: the labels with an odd number. -/
def typedMain (l : TLabel) : TLabel := (l.1, 2 * l.2 + 1)

theorem typedRef_injective : Function.Injective typedRef := fun m n h => by
  have h1 := Prod.ext_iff.1 h
  simp only [typedRef] at h1
  exact tcode.symm.injective (Prod.ext h1.1 (by omega))

theorem typedMain_injective : Function.Injective typedMain := fun l l' h => by
  have h1 := Prod.ext_iff.1 h
  simp only [typedMain] at h1
  exact Prod.ext h1.1 (by omega)

theorem typedRef_ne_main (n : ℕ) (l : TLabel) : typedRef n ≠ typedMain l := fun h => by
  have h1 := (Prod.ext_iff.1 h).2
  simp only [typedRef, typedMain] at h1
  omega

/-- The vector of the main label that belongs to `l`. -/
noncomputable def typedVec (R : TArr) (l : TLabel) : HilbertSeq :=
  vecOf (toArr R) (fun n => tcode (typedRef n)) (tcode (typedMain l))

theorem measurable_typedVec (l : TLabel) : Measurable fun R : TArr => typedVec R l :=
  (measurable_vecOf _ _).comp measurable_toArr

theorem isKer_toArr {R : TArr} (hs : ∀ l l', R l l' = R l' l) (hk : IsTKer R) :
    IsKer (toArr R) := by
  refine ⟨fun i j => hs _ _, fun c => ?_⟩
  have h := hk (c.support.map tcode.symm.toEmbedding) fun l => c (tcode l)
  simp only [sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
  refine h.trans_eq ?_
  simp only [kform, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_sum, toArr]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

section Inner

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {Y : S → TArr}

omit [IsProbabilityMeasure P] in
/-- A reference of the type of a main label may be exchanged with this main label. -/
theorem map_toArr_swap (hY : Measurable Y)
    (hex : ∀ s : Bool → Equiv.Perm ℕ,
      P.map (fun ω l l' => Y ω (tperm s l) (tperm s l')) = P.map Y) (l : TLabel) (m : ℕ) :
    P.map (fun ω a b =>
        toArr (Y ω) (Equiv.swap (tcode (typedMain l)) (tcode (typedRef (tcode (l.1, m)))) a)
          (Equiv.swap (tcode (typedMain l)) (tcode (typedRef (tcode (l.1, m)))) b))
      = P.map fun ω => toArr (Y ω) := by
  have h1 : ∀ k, tcode.symm (Equiv.swap (tcode (typedMain l))
      (tcode (typedRef (tcode (l.1, m)))) k) = tperm (Function.update (fun _ => 1) l.1
        (Equiv.swap (2 * l.2 + 1) (2 * m))) (tcode.symm k) := fun k => by
    rw [← tcode.symm.injective.swap_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← swap_eq_tperm]
    simp [typedMain, typedRef]
  have h2 := congrArg (Measure.map toArr) (hex (Function.update (fun _ => 1) l.1
    (Equiv.swap (2 * l.2 + 1) (2 * m))))
  rw [Measure.map_map measurable_toArr (by fun_prop), Measure.map_map measurable_toArr hY] at h2
  simp only [toArr, h1]
  exact h2

/-- The entry of two main labels is the inner product of their vectors. -/
theorem typedMain_inner_ae (hY : Measurable Y) (hdiag : ∀ᵐ ω ∂P, ∀ l, Y ω l l = 1)
    (hsymm : ∀ᵐ ω ∂P, ∀ l l', Y ω l l' = Y ω l' l) (hker : ∀ᵐ ω ∂P, IsTKer (Y ω))
    (hex : ∀ s : Bool → Equiv.Perm ℕ,
      P.map (fun ω l l' => Y ω (tperm s l) (tperm s l')) = P.map Y) {l l' : TLabel} (hl : l ≠ l') :
    ∀ᵐ ω ∂P, Y ω (typedMain l) (typedMain l') = ⟪typedVec (Y ω) l, typedVec (Y ω) l'⟫ := by
  have hgood : ∀ᵐ ω ∂P, IsKer (toArr (Y ω)) ∧ ∀ i, toArr (Y ω) i i = 1 := by
    filter_upwards [hdiag, hsymm, hker] with ω h1 h2 h3
    exact ⟨isKer_toArr h2 h3, fun i => h1 _⟩
  have h1 := typed_inner_vecOf_ae (X := fun ω => toArr (Y ω)) (measurable_toArr.comp hY) hgood
    (r := fun n => tcode (typedRef n)) (tcode.injective.comp typedRef_injective)
    (i := tcode (typedMain l)) (j := tcode (typedMain l'))
    (tcode.injective.ne (typedMain_injective.ne hl))
    (fun n => tcode.injective.ne (typedRef_ne_main n l))
    (fun n => tcode.injective.ne (typedRef_ne_main n l')) (tcode_strictMono l'.1)
    (map_toArr_swap hY hex l')
  filter_upwards [h1] with ω h2
  simpa [toArr, typedVec] using h2

end Inner

/-! ## The sequence of the vectors -/

theorem mainPerm_even (s : Equiv.Perm ℕ) (m : ℕ) : mainPerm s (2 * m) = 2 * m := by
  change (if 2 * m % 2 = 0 then 2 * m else _) = 2 * m
  rw [ite_eq_left (by omega)]

theorem mainPerm_odd (s : Equiv.Perm ℕ) (i : ℕ) : mainPerm s (2 * i + 1) = 2 * s i + 1 := by
  change (if (2 * i + 1) % 2 = 0 then _ else 2 * s ((2 * i + 1) / 2) + 1) = _
  rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

theorem typedVec_relabel (s : Bool → Equiv.Perm ℕ) (R : TArr) (l : TLabel) :
    typedVec (fun a b => R (tperm (fun c => mainPerm (s c)) a) (tperm (fun c => mainPerm (s c)) b))
      l = typedVec R (tperm s l) := by
  let p : TLabel → TLabel := tperm fun c => mainPerm (s c)
  have h1 : toArr (fun a b => R (p a) (p b)) = fun i j =>
      toArr R (tcode (p (tcode.symm i))) (tcode (p (tcode.symm j))) := by
    funext i j
    simp [toArr]
  have h2 : ∀ n, p (typedRef n) = typedRef n := fun n => by simp [p, tperm, typedRef, mainPerm_even]
  have h3 : p (typedMain l) = typedMain (tperm s l) := by
    simp [p, tperm, typedMain, mainPerm_odd]
  change vecOf (toArr fun a b => R (p a) (p b)) _ _ = _
  rw [h1, vecOf_relabel _ fun i => tcode (p (tcode.symm i))]
  simp only [Equiv.symm_apply_apply, h2, h3]
  rfl

/-- The vectors of the main labels of both types for both arrays. -/
noncomputable def typedSeq (R : TArr × TArr) (i : ℕ) :
    (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq) :=
  ((typedVec R.1 (false, i), typedVec R.2 (false, i)),
    (typedVec R.1 (true, i), typedVec R.2 (true, i)))

theorem measurable_typedSeq : Measurable typedSeq := by
  have h1 : ∀ l, Measurable fun R : TArr × TArr => typedVec R.1 l := fun l =>
    (measurable_typedVec l).comp measurable_fst
  have h2 : ∀ l, Measurable fun R : TArr × TArr => typedVec R.2 l := fun l =>
    (measurable_typedVec l).comp measurable_snd
  exact Measurable.of_eval fun i => ((h1 _).prodMk (h2 _)).prodMk ((h1 _).prodMk (h2 _))

theorem tsample_typedSeq (R : TArr × TArr) (l : TLabel) :
    tsample (typedSeq R) l = (typedVec R.1 l, typedVec R.2 l) := by
  obtain ⟨a, i⟩ := l
  cases a <;> rfl

theorem measurable_tsample {V : Type*} [MeasurableSpace V] (l : TLabel) :
    Measurable fun v : ℕ → V × V => tsample v l := by
  unfold tsample
  split_ifs <;> fun_prop

theorem measurable_tgram {V : Type*} [MeasurableSpace V] {f : V → HilbertSeq} (hf : Measurable f) :
    Measurable (tgram f) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun l' => ?_
  unfold tgram
  split_ifs
  · exact measurable_const
  · exact (hf.comp (measurable_tsample l)).inner (hf.comp (measurable_tsample l'))

/-- The law of the vectors does not change when both types are permuted separately. -/
theorem map_typedSeq_perm {L : Measure (TArr × TArr)} (hL : IsTypedGramLaw L)
    (s : Bool → Equiv.Perm ℕ) :
    (L.map typedSeq).map (pairShift fun a => s a) = L.map typedSeq := by
  conv_rhs => rw [← hL.map_perm fun c => mainPerm (s c)]
  rw [Measure.map_map (measurable_pairShift _) measurable_typedSeq,
    Measure.map_map measurable_typedSeq (measurable_pairRel _)]
  congr 1
  funext R i
  simp only [Function.comp, pairShift, typedSeq, pairRel, typedVec_relabel]
  rfl

/-- The entries of the main labels are the Gram arrays of the vectors. -/
theorem tgram_typedSeq_ae {L : Measure (TArr × TArr)} (hL : IsTypedGramLaw L) :
    ∀ᵐ R ∂L, (tgram Prod.fst (typedSeq R), tgram Prod.snd (typedSeq R)) = pairRel typedMain R := by
  have := hL.prob
  have e1 : ∀ s : Bool → Equiv.Perm ℕ,
      L.map (fun R l l' => R.1 (tperm s l) (tperm s l')) = L.map Prod.fst := fun s => by
    conv_rhs => rw [← hL.map_perm s, Measure.map_map measurable_fst (measurable_pairRel _)]
    rfl
  have e2 : ∀ s : Bool → Equiv.Perm ℕ,
      L.map (fun R l l' => R.2 (tperm s l) (tperm s l')) = L.map Prod.snd := fun s => by
    conv_rhs => rw [← hL.map_perm s, Measure.map_map measurable_snd (measurable_pairRel _)]
    rfl
  have h1 : ∀ᵐ R ∂L, ∀ l l' : TLabel, l ≠ l' →
      R.1 (typedMain l) (typedMain l') = ⟪typedVec R.1 l, typedVec R.1 l'⟫ ∧
      R.2 (typedMain l) (typedMain l') = ⟪typedVec R.2 l, typedVec R.2 l'⟫ := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun l' => ?_
    by_cases hl : l = l'
    · exact Eventually.of_forall fun R h => absurd hl h
    filter_upwards [typedMain_inner_ae measurable_fst (hL.diag.mono fun R h l => (h l).1)
        (hL.symm.mono fun R h l l' => (h l l').1) (hL.ker.mono fun R h => h.1) e1 hl,
      typedMain_inner_ae measurable_snd (hL.diag.mono fun R h l => (h l).2)
        (hL.symm.mono fun R h l l' => (h l l').2) (hL.ker.mono fun R h => h.2) e2 hl]
      with R h1 h2 _
    exact ⟨h1, h2⟩
  filter_upwards [h1, hL.diag] with R h2 h3
  refine Prod.ext (funext fun l => funext fun l' => ?_) (funext fun l => funext fun l' => ?_)
  · simp only [tgram, tsample_typedSeq, pairRel]
    split_ifs with h
    · rw [h, (h3 _).1]
    · exact (h2 l l' h).1.symm
  · simp only [tgram, tsample_typedSeq, pairRel]
    split_ifs with h
    · rw [h, (h3 _).2]
    · exact (h2 l l' h).2.symm

/-- The Gram arrays of the vectors have the law of the original arrays. -/
theorem map_tgram_typedSeq {L : Measure (TArr × TArr)} (hL : IsTypedGramLaw L) :
    (L.map typedSeq).map (fun v => (tgram Prod.fst v, tgram Prod.snd v)) = L := by
  have hodd : Function.Injective fun i => 2 * i + 1 := fun i j h => by simpa using h
  rw [Measure.map_map ((measurable_tgram measurable_fst).prodMk (measurable_tgram measurable_snd))
    measurable_typedSeq]
  exact (Measure.map_congr (tgram_typedSeq_ae hL)).trans (hL.map_injective hodd)

/-! ## The theorem -/

/-- **Dovbysh–Sudakov for two typed arrays**: they are the Gram arrays of the two coordinates of
independent draws from a pair of random laws, one for each type. -/
theorem typed_dovbyshSudakov (L : Measure (TArr × TArr)) (hL : IsTypedGramLaw L) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
      (G : Bool → Kernel Ω₀ (HilbertSeq × HilbertSeq)) (_ : ∀ a, IsMarkovKernel (G a)),
      (∀ a ω, ∀ᵐ w ∂G a ω, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1) ∧
      ∀ F : TArr × TArr → ℝ, Measurable F → (∃ B, ∀ R, |F R| ≤ B) →
        ∫ R, F R ∂L = ∫ ω, ∫ v, F (tgram Prod.fst v, tgram Prod.snd v)
          ∂(Measure.infinitePi fun _ : ℕ => (G false ω).prod (G true ω)) ∂Q := by
  have := hL.prob
  have hT : Measurable fun v : ℕ → (HilbertSeq × HilbertSeq) × (HilbertSeq × HilbertSeq) =>
    (tgram Prod.fst v, tgram Prod.snd v) :=
    (measurable_tgram measurable_fst).prodMk (measurable_tgram measurable_snd)
  have hM : IsProbabilityMeasure (L.map typedSeq) :=
    (Measure.isProbabilityMeasure_map_iff measurable_typedSeq.aemeasurable).2 inferInstance
  have hB : MeasurableSet {w : HilbertSeq × HilbertSeq | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1} :=
    (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have h0 : ∀ᵐ x ∂L.map typedSeq,
      (x 0).1 ∈ {w : HilbertSeq × HilbertSeq | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1} ∧
      (x 0).2 ∈ {w : HilbertSeq × HilbertSeq | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1} := by
    refine (ae_map_iff measurable_typedSeq.aemeasurable
      ((hB.prod hB).preimage (measurable_pi_apply 0))).2 (Eventually.of_forall fun R => ?_)
    exact ⟨⟨norm_vecOf_le _ _ _, norm_vecOf_le _ _ _⟩, norm_vecOf_le _ _ _, norm_vecOf_le _ _ _⟩
  obtain ⟨G, hG, hG1, hG2⟩ := typed_exists_kernels (fun s => map_typedSeq_perm hL fun _ => s) hB
    (e₀ := 0) (by simp) h0
  refine ⟨_, inferInstance, L.map typedSeq, hM, G, hG, hG1, fun F hF ⟨B, hFB⟩ => ?_⟩
  conv_lhs => rw [← map_tgram_typedSeq hL,
    integral_map hT.aemeasurable hF.aestronglyMeasurable]
  refine (typed_deFinetti (map_typedSeq_perm hL) (hF.comp hT) fun v => hFB _).trans
    (integral_congr_ae ?_)
  filter_upwards [hG2] with y hy
  rw [hy.1, hy.2]
  rfl

end KacSpinGlass.Limit
