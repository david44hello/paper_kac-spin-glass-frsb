-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedMomentsNear
public import KacSpinGlass.Limit.TypedMomentsPiece

/-!
# Two temperatures: moments of two magnetizations from groups of near labels

`tmom_pairs_abs`: let `m n` be the magnetizations of the labels of one type `a`, `S` their array,
and suppose that for two groups of labels with overlaps close to `Q` inside the groups and to
`r₀` between them the product of `p` spins of the first and `q` of the second group is `c r₀` in the
mean, for all tests of both arrays (`TwoGroupBound`). If almost surely there are such groups near
the labels `i` and `j`, then `E[Φ m_i^p m_j^q] = E[Φ c(S i j)]` for all bounded tests `Φ`.

The probability space is cut into countably many pieces, on each of which the near labels are fixed
and the overlap of `i` and `j` is close to a fixed `r₀`.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The monomials -/

section Monomial

variable {k p q : ℕ}

/-- The product of the first `p` entries of the first and the first `q` of the second group. -/
def groupProd (p q : ℕ) (y : Fin 2 × Fin k → ℝ) : ℝ :=
  ∏ x, if (x.2 : ℕ) < (if x.1 = 0 then p else q) then y x else 1

theorem groupProd_eq (y : Fin 2 × Fin k → ℝ) :
    groupProd p q y = (∏ m : Fin k, if (m : ℕ) < p then y (0, m) else 1) *
      ∏ m : Fin k, if (m : ℕ) < q then y (1, m) else 1 := by
  rw [groupProd, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp

theorem groupProd_const (hp : p ≤ k) (hq : q ≤ k) (u w : ℝ) :
    groupProd (k := k) p q (fun x => if x.1 = 0 then u else w) = u ^ p * w ^ q := by
  rw [groupProd_eq]
  simp only [ite_true, one_ne_zero, ite_false]
  rw [prod_ite_lt hp, prod_ite_lt hq]

theorem groupProd_factor_le {y : Fin 2 × Fin k → ℝ} (hy : ∀ x, |y x| ≤ 1) (x : Fin 2 × Fin k) :
    |if (x.2 : ℕ) < (if x.1 = 0 then p else q) then y x else 1| ≤ 1 := by
  by_cases h : (x.2 : ℕ) < (if x.1 = 0 then p else q)
  · rw [ite_eq_left h]
    exact hy x
  · rw [ite_eq_right h, abs_one]

theorem groupProd_abs_le {y : Fin 2 × Fin k → ℝ} (hy : ∀ x, |y x| ≤ 1) :
    |groupProd p q y| ≤ 1 :=
  abs_prod_le_one _ (groupProd_factor_le hy)

theorem groupProd_sub_le {y y' : Fin 2 × Fin k → ℝ} (hy : ∀ x, |y x| ≤ 1) (hy' : ∀ x, |y' x| ≤ 1) :
    |groupProd p q y - groupProd p q y'| ≤ ∑ x, |y x - y' x| := by
  refine (abs_prod_sub_prod_le _ (groupProd_factor_le hy) (groupProd_factor_le hy')).trans
    (Finset.sum_le_sum fun x _ => ?_)
  by_cases h : (x.2 : ℕ) < (if x.1 = 0 then p else q)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, sub_self, abs_zero]
    exact abs_nonneg _

theorem measurable_groupProd {Ω : Type*} [MeasurableSpace Ω] {y : Ω → Fin 2 × Fin k → ℝ}
    (hy : ∀ x, Measurable fun ω => y ω x) : Measurable fun ω => groupProd p q (y ω) := by
  refine Finset.measurable_fun_prod _ fun x _ => ?_
  by_cases h : (x.2 : ℕ) < (if x.1 = 0 then p else q)
  · simp only [h, ite_true]
    exact hy x
  · simp only [h, ite_false]
    exact measurable_const

end Monomial

/-! ## The hypothesis on two groups -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : Ω → TArr × TArr} {a : Bool} {m : Ω → ℕ → ℝ} {Q : ℝ} {k p q i j : ℕ} {c : ℝ → ℝ}

/-- The bound for two groups with overlaps within `η` of `Q` inside and of `r₀` between them. -/
def TwoGroupBound (P : Measure Ω) (R : Ω → TArr × TArr) (a : Bool) (m : Ω → ℕ → ℝ) (Q : ℝ)
    (k p q : ℕ) (c₀ r₀ δ η : ℝ) : Prop :=
  ∀ t : Fin 2 × Fin k → ℕ, Function.Injective t → ∀ Φ : TArr × TArr → ℝ, Measurable Φ →
    (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
    (∀ R, Φ R ≠ 0 → (∀ g, ∀ i j : Fin k, i ≠ j →
        |sameType a R.1 (t (g, i)) (t (g, j)) - Q| < η) ∧
      ∀ i j : Fin k, |sameType a R.1 (t (0, i)) (t (1, j)) - r₀| < η) →
    |∫ ω, Φ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀) ∂P| ≤ δ * ∫ ω, Φ (R ω) ∂P

/-- The arrays for which the labels `t` are near `i` and `j`, and the overlap of `i` and `j` is
near `r₀`. -/
def pairSet (Q r₀ ρ η ε : ℝ) (i j k : ℕ) (t : Fin 2 × Fin k → ℕ) : Set Arr :=
  {S | (Function.Injective t ∧ ∀ x, t x ≠ i ∧ t x ≠ j) ∧ |S i j - r₀| < ρ ∧
    (∀ m, Q - ε < S i (t (0, m))) ∧ (∀ m, Q - ε < S j (t (1, m))) ∧
    (∀ g, ∀ m m' : Fin k, m ≠ m' → |S (t (g, m)) (t (g, m')) - Q| < η) ∧
    ∀ m m' : Fin k, |S (t (0, m)) (t (1, m')) - r₀| < η}

theorem measurableSet_pairSet (Q r₀ ρ η ε : ℝ) (i j k : ℕ) (t : Fin 2 × Fin k → ℕ) :
    MeasurableSet (pairSet Q r₀ ρ η ε i j k t) := by
  have h1 (n n' : ℕ) : MeasurableSet {S : Arr | Q - ε < S n n'} :=
    measurableSet_lt measurable_const (ArrayNorm.measurable_entry n n')
  have h2 (n : ℕ) (g : Fin 2) : MeasurableSet {S : Arr | ∀ m, Q - ε < S n (t (g, m))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => h1 _ _
  have h3 : MeasurableSet {S : Arr | ∀ g, ∀ m m' : Fin k, m ≠ m' →
      |S (t (g, m)) (t (g, m')) - Q| < η} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' =>
      MeasurableSet.iInter fun _ => measurableSet_near _ _ _ _
  have h4 : MeasurableSet {S : Arr | ∀ m m' : Fin k, |S (t (0, m)) (t (1, m')) - r₀| < η} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' => measurableSet_near _ _ _ _
  exact (MeasurableSet.const _).inter ((measurableSet_near _ _ _ _).inter
    ((h2 i 0).inter ((h2 j 1).inter (h3.inter h4))))

/-- The array of the labels of type `a`. -/
def rowArr (R : Ω → TArr × TArr) (a : Bool) (ω : Ω) : Arr := sameType a (R ω).1

omit [IsProbabilityMeasure P] in
theorem tmom_abs_piece_le {S : Ω → Arr} {A : Set Arr} {W V : Ω → ℝ}
    (hV : Integrable (fun ω => pieceInd S A ω * V ω) P) (h : ∀ ω, S ω ∈ A → |W ω| ≤ V ω) :
    |∫ ω, pieceInd S A ω * W ω ∂P| ≤ ∫ ω, pieceInd S A ω * V ω ∂P := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hV (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hω : S ω ∈ A
  · simpa [pieceInd, hω] using h ω hω
  · simp [pieceInd, hω]

/-! ## The three estimates on a piece -/

variable {A : Set Arr} {t : Fin 2 × Fin k → ℕ} {r₀ ρ η s δ B : ℝ} {Φ : TArr × TArr → ℝ}

/-- The base label of each group. -/
def pairLabel (i j : ℕ) (x : Fin 2 × Fin k) : ℕ := if x.1 = 0 then i else j

omit [MeasurableSpace Ω] in
theorem groupProd_label (hp : p ≤ k) (hq : q ≤ k) (ω : Ω) :
    groupProd (k := k) p q (fun x => m ω (pairLabel i j x)) = m ω i ^ p * m ω j ^ q := by
  rw [← groupProd_const (k := k) hp hq]
  congr 1
  funext x
  unfold pairLabel
  split_ifs <;> rfl

/-- The magnetizations of `i` and `j` are replaced by those of the near labels. -/
theorem tmom_piece_replace (h : OneTypeMag P (rowArr R a) m Q) (hA : MeasurableSet A)
    (hAt : A ⊆ pairSet Q r₀ ρ η (s ^ 2 / 2) i j k t)
    (hne : ∀ x, t x ≠ i ∧ t x ≠ j) (hs : 0 < s) (hB : ∀ R, |Φ R| ≤ B) :
    |∫ ω, pieceInd (rowArr R a) A ω * (Φ (R ω) *
        (groupProd (k := k) p q (fun x => m ω (pairLabel i j x)) -
          groupProd p q fun x => m ω (t x))) ∂P| ≤
      B * ((2 * k : ℕ) * (s * ∫ ω, pieceInd (rowArr R a) A ω ∂P)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hi (x : Fin 2 × Fin k) : Integrable (fun ω => pieceInd (rowArr R a) A ω *
      |m ω (pairLabel i j x) - m ω (t x)|) P :=
    tmom_integrable_piece h.measS hA (C := 2)
      (continuous_abs.measurable.comp ((h.meas _).sub (h.meas _))) (ae_of_all _ fun ω => by
        rw [abs_abs]
        exact (abs_sub _ _).trans (by linarith [h.bound ω (pairLabel i j x), h.bound ω (t x)]))
  have hsum : ∀ ω, pieceInd (rowArr R a) A ω *
      (B * ∑ x : Fin 2 × Fin k, |m ω (pairLabel i j x) - m ω (t x)|) =
      B * ∑ x : Fin 2 × Fin k, pieceInd (rowArr R a) A ω *
        |m ω (pairLabel i j x) - m ω (t x)| := fun ω => by
    rw [← Finset.mul_sum]
    ring
  have hV : Integrable (fun ω => pieceInd (rowArr R a) A ω *
      (B * ∑ x : Fin 2 × Fin k, |m ω (pairLabel i j x) - m ω (t x)|)) P := by
    simp_rw [hsum]
    exact (integrable_finsetSum _ fun x _ => hi x).const_mul B
  refine (tmom_abs_piece_le hV fun ω _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (hB _) (groupProd_sub_le (fun x => h.bound ω _) fun x => h.bound ω _)
      (abs_nonneg _) hB0
  · simp_rw [hsum]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    refine (Finset.sum_le_card_nsmul _ _ (s * ∫ ω, pieceInd (rowArr R a) A ω ∂P)
      fun x _ => ?_).trans_eq ?_
    · obtain ⟨g, l⟩ := x
      refine tmom_near_abs h hA ?_ hs fun S hS => ?_
      · unfold pairLabel
        split_ifs
        exacts [(hne _).1.symm, (hne _).2.symm]
      · obtain ⟨-, -, h1, h2, -⟩ := hAt hS
        fin_cases g
        · exact h1 l
        · exact h2 l
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The bound for the two groups on the piece. -/
theorem tmom_piece_group (h : OneTypeMag P (rowArr R a) m Q) (hR : Measurable R)
    (hA : MeasurableSet A) (hAt : A ⊆ pairSet Q r₀ ρ η (s ^ 2 / 2) i j k t)
    (ht : Function.Injective t) {c₀ : ℝ} (htwo : TwoGroupBound P R a m Q k p q c₀ r₀ δ η)
    (hδ : 0 ≤ δ) (hΦ : Measurable Φ) (hB : ∀ R, |Φ R| ≤ B) :
    |∫ ω, pieceInd (rowArr R a) A ω * (Φ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀)) ∂P| ≤
      3 * B * (δ * ∫ ω, pieceInd (rowArr R a) A ω ∂P) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hAm : MeasurableSet {R : TArr × TArr | sameType a R.1 ∈ A} :=
    (show Measurable fun R : TArr × TArr => sameType a R.1 by unfold sameType; fun_prop) hA
  have hW : Measurable fun ω => groupProd p q (fun x => m ω (t x)) - c₀ :=
    (measurable_groupProd fun x => h.meas (t x)).sub_const c₀
  have hWb (ω : Ω) : |groupProd p q (fun x => m ω (t x)) - c₀| ≤ 1 + |c₀| :=
    (abs_sub _ _).trans (add_le_add (groupProd_abs_le fun x => h.bound ω _) le_rfl)
  -- the bound for a nonnegative test
  have key : ∀ Ψ : TArr × TArr → ℝ, Measurable Ψ → (∀ R, 0 ≤ Ψ R) → ∀ K, (∀ R, Ψ R ≤ K) →
      |∫ ω, pieceInd (rowArr R a) A ω * (Ψ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀)) ∂P| ≤
        K * (δ * ∫ ω, pieceInd (rowArr R a) A ω ∂P) := by
    intro Ψ hΨ h0 K hK
    let Ψ' : TArr × TArr → ℝ := fun R => (if sameType a R.1 ∈ A then 1 else 0) * Ψ R
    have hΨ' : Measurable Ψ' := (Measurable.ite hAm measurable_const measurable_const).mul hΨ
    have h1 := htwo t ht Ψ' hΨ' ⟨K, fun R => by
        simp only [Ψ']
        split_ifs
        · rw [one_mul]; exact hK R
        · rw [zero_mul]; exact (h0 R).trans (hK R)⟩
      (fun R => mul_nonneg (by split_ifs <;> simp) (h0 R)) fun R' hR' => by
        have hmem : sameType a R'.1 ∈ A := by
          by_contra hn
          exact hR' (by simp only [Ψ', hn, ite_false, zero_mul])
        obtain ⟨-, -, -, -, h3, h4⟩ := hAt hmem
        exact ⟨h3, h4⟩
    have e1 : ∀ ω, Ψ' (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀) =
        pieceInd (rowArr R a) A ω * (Ψ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀)) :=
      fun ω => mul_assoc _ _ _
    simp_rw [e1] at h1
    refine h1.trans ?_
    have h2 : ∫ ω, Ψ' (R ω) ∂P ≤ ∫ ω, pieceInd (rowArr R a) A ω * K ∂P := by
      have hK' (ω : Ω) : |Ψ (R ω)| ≤ K := (abs_of_nonneg (h0 _)).trans_le (hK _)
      exact integral_mono (tmom_integrable_piece h.measS hA (hΨ.comp hR) (ae_of_all _ hK'))
        (tmom_integrable_piece h.measS hA (C := |K|) measurable_const (ae_of_all _ fun _ => le_rfl))
        fun ω => mul_le_mul_of_nonneg_left (hK (R ω))
          (pieceInd_nonneg (S := rowArr R a) A ω)
    rw [integral_mul_const] at h2
    calc _ ≤ δ * ((∫ ω, pieceInd (rowArr R a) A ω ∂P) * K) := mul_le_mul_of_nonneg_left h2 hδ
      _ = _ := by ring
  have k1 := key (fun R => Φ R + B) (hΦ.add_const B)
    (fun R => by linarith [(abs_le.1 (hB R)).1]) (2 * B)
    fun R => by linarith [(abs_le.1 (hB R)).2]
  have k2 := key (fun _ => B) measurable_const (fun _ => hB0) B fun _ => le_rfl
  have hi (Ψ : TArr × TArr → ℝ) (hΨ : Measurable Ψ) (K : ℝ) (hK : ∀ R, |Ψ R| ≤ K) :
      Integrable (fun ω => pieceInd (rowArr R a) A ω *
        (Ψ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀))) P :=
    tmom_integrable_piece h.measS hA ((hΨ.comp hR).mul hW) (C := K * (1 + |c₀|))
      (ae_of_all _ fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hK _) (hWb ω) (abs_nonneg _) ((abs_nonneg _).trans (hK (R ω))))
  have e2 : ∀ ω, pieceInd (rowArr R a) A ω *
      (Φ (R ω) * (groupProd p q (fun x => m ω (t x)) - c₀)) =
      pieceInd (rowArr R a) A ω * ((Φ (R ω) + B) * (groupProd p q (fun x => m ω (t x)) - c₀)) -
        pieceInd (rowArr R a) A ω * (B * (groupProd p q (fun x => m ω (t x)) - c₀)) :=
    fun ω => by ring
  simp_rw [e2]
  rw [integral_sub (hi (fun R => Φ R + B) (hΦ.add_const B) (B + B) fun R =>
      (abs_add_le _ _).trans (add_le_add (hB R) (abs_of_nonneg hB0).le))
    (hi (fun _ => B) measurable_const B fun _ => (abs_of_nonneg hB0).le)]
  refine (abs_sub _ _).trans ((add_le_add k1 k2).trans_eq ?_)
  ring

/-- The scalar coefficient at the overlap of `i` and `j`. -/
theorem tmom_piece_coef (h : OneTypeMag P (rowArr R a) m Q) (hA : MeasurableSet A)
    (hAt : A ⊆ pairSet Q r₀ ρ η (s ^ 2 / 2) i j k t) (hB : ∀ R, |Φ R| ≤ B)
    (hρ : ∀ r, |r - r₀| < ρ → |c r - c r₀| < δ) :
    |∫ ω, pieceInd (rowArr R a) A ω * (Φ (R ω) * (c r₀ - c (rowArr R a ω i j))) ∂P| ≤
      B * (δ * ∫ ω, pieceInd (rowArr R a) A ω ∂P) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine (tmom_abs_piece_le (V := fun _ => B * δ) (tmom_integrable_piece h.measS hA (C := |B * δ|)
    measurable_const (ae_of_all _ fun _ => le_rfl)) fun ω hω => ?_).trans_eq ?_
  · rw [abs_mul, abs_sub_comm (c r₀)]
    exact mul_le_mul (hB _) (hρ _ (hAt hω).2.1).le (abs_nonneg _) hB0
  · rw [integral_mul_const]
    ring

omit [IsProbabilityMeasure P] in
theorem tmom_integral_three {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂P = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P := by
  have h4 : Integrable (fun ω => f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h4 h₃, integral_add h₁ h₂]

/-- **The estimate on one piece.** -/
theorem tmom_pairs_piece (h : OneTypeMag P (rowArr R a) m Q) (hR : Measurable R)
    (hc : Continuous c) (hcb : ∃ C, ∀ r, |c r| ≤ C) (hp : p ≤ k) (hq : q ≤ k)
    (hA : MeasurableSet A) (hAt : A ⊆ pairSet Q r₀ ρ η (s ^ 2 / 2) i j k t)
    (htwo : TwoGroupBound P R a m Q k p q (c r₀) r₀ δ η) (hs : 0 < s)
    (hsk : (2 * k : ℕ) * s ≤ δ) (hρ : ∀ r, |r - r₀| < ρ → |c r - c r₀| < δ)
    (hΦ : Measurable Φ) (hB : ∀ R, |Φ R| ≤ B) :
    |∫ ω in rowArr R a ⁻¹' A, Φ (R ω) * (m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j)) ∂P| ≤
      5 * B * δ * P.real (rowArr R a ⁻¹' A) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hδ : 0 ≤ δ := (by positivity : (0 : ℝ) ≤ (2 * k : ℕ) * s).trans hsk
  rcases A.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  obtain ⟨⟨ht, hne⟩, -⟩ := hAt hS₀
  obtain ⟨C, hC⟩ := hcb
  rw [← integral_pieceInd_mul h.measS hA, ← integral_pieceInd h.measS hA]
  have hI : 0 ≤ ∫ ω, pieceInd (rowArr R a) A ω ∂P :=
    integral_nonneg fun ω => pieceInd_nonneg (S := rowArr R a) A ω
  have h1 := tmom_piece_replace (p := p) (q := q) h hA hAt hne hs hB
  have h2 := tmom_piece_group h hR hA hAt ht htwo hδ hΦ hB
  have h3 := tmom_piece_coef h hA hAt hB hρ
  have hG1 : Measurable fun ω => groupProd (k := k) p q fun x => m ω (pairLabel i j x) :=
    measurable_groupProd fun x => h.meas _
  have hG2 : Measurable fun ω => groupProd p q fun x => m ω (t x) :=
    measurable_groupProd fun x => h.meas _
  have hSm : Measurable fun ω => c (rowArr R a ω i j) :=
    hc.measurable.comp ((ArrayNorm.measurable_entry i j).comp h.measS)
  have hi {W : Ω → ℝ} (hW : Measurable W) {K : ℝ} (hK : ∀ ω, |W ω| ≤ K) :
      Integrable (fun ω => pieceInd (rowArr R a) A ω * (Φ (R ω) * W ω)) P :=
    tmom_integrable_piece h.measS hA ((hΦ.comp hR).mul hW) (C := B * K) (ae_of_all _ fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hK ω) (abs_nonneg _) hB0)
  have hg1 (ω : Ω) := groupProd_abs_le (p := p) (q := q)
    fun x : Fin 2 × Fin k => h.bound ω (pairLabel i j x)
  have hg2 (ω : Ω) := groupProd_abs_le (p := p) (q := q) fun x => h.bound ω (t x)
  have i1 := hi (hG1.sub hG2) (K := 1 + 1) fun ω => (abs_sub _ _).trans
    (add_le_add (hg1 ω) (hg2 ω))
  have i2 := hi (hG2.sub_const (c r₀)) (K := 1 + C) fun ω => (abs_sub _ _).trans
    (add_le_add (hg2 ω) (hC _))
  have i3 := hi (hSm.const_sub (c r₀)) (K := C + C) fun ω => (abs_sub _ _).trans
    (add_le_add (hC _) (hC _))
  have e1 : ∫ ω, pieceInd (rowArr R a) A ω *
      (Φ (R ω) * (m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j))) ∂P =
      (∫ ω, pieceInd (rowArr R a) A ω * (Φ (R ω) *
        (groupProd (k := k) p q (fun x => m ω (pairLabel i j x)) -
          groupProd p q fun x => m ω (t x))) ∂P) +
      (∫ ω, pieceInd (rowArr R a) A ω *
        (Φ (R ω) * (groupProd p q (fun x => m ω (t x)) - c r₀)) ∂P) +
      ∫ ω, pieceInd (rowArr R a) A ω * (Φ (R ω) * (c r₀ - c (rowArr R a ω i j))) ∂P := by
    refine Eq.trans ?_ (tmom_integral_three i1 i2 i3)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [groupProd_label hp hq]
    ring
  rw [e1]
  have h4 : B * ((2 * k : ℕ) * (s * ∫ ω, pieceInd (rowArr R a) A ω ∂P)) ≤
      B * (δ * ∫ ω, pieceInd (rowArr R a) A ω ∂P) := by
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsk hI
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (h1.trans h4) h2) h3).trans_eq ?_)
  ring

/-! ## The moments -/

/-- Almost surely one of finitely many levels `r₀` and near labels `t` fit. -/
theorem tmom_exists_pairSet {S : Arr} {F : Finset ℝ} {ρ' η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hη : ∀ r₀ ∈ F, 0 < η' r₀)
    (hF : ∃ r₀ ∈ F, |S i j - r₀| < min (ρ' r₀) (η' r₀ / 2))
    (hnear : ∀ θ, 0 < θ → ∃ t, NearGroups Q θ i j k S t) :
    ∃ y : F × (Fin 2 × Fin k → ℕ), S ∈ pairSet Q y.1 (ρ' y.1) (η' y.1) ε i j k y.2 := by
  obtain ⟨r₀, hr₀, hlt⟩ := hF
  have hη0 := hη r₀ hr₀
  obtain ⟨t, ht⟩ := hnear (min ε (η' r₀ / 2)) (lt_min hε (half_pos hη0))
  have h1 := min_le_left ε (η' r₀ / 2)
  have h2 := min_le_right ε (η' r₀ / 2)
  have h3 := hlt.trans_le (min_le_right _ _)
  refine ⟨(⟨r₀, hr₀⟩, t), ⟨ht.inj, ht.ne⟩, hlt.trans_le (min_le_left _ _), fun l => ?_, fun l => ?_,
    fun g l l' hl => ?_, fun l l' => ?_⟩
  · linarith [ht.left l]
  · linarith [ht.right l]
  · exact (ht.within g l l' hl).trans_le (by linarith)
  · have h4 := ht.across l l'
    have h5 := abs_sub_le (S (t (0, l)) (t (1, l'))) (S i j) r₀
    change |S (t (0, l)) (t (1, l')) - r₀| < η' r₀
    linarith

/-- The estimate with a small number `δ`. -/
theorem tmom_pairs_le (h : OneTypeMag P (rowArr R a) m Q) (hR : Measurable R)
    (hc : Continuous c) (hcb : ∃ C, ∀ r, |c r| ≤ C) (hp : p ≤ k) (hq : q ≤ k)
    (hS : ∀ᵐ ω ∂P, |rowArr R a ω i j| ≤ Q)
    (hnear : ∀ᵐ ω ∂P, ∀ θ, 0 < θ → ∃ t, NearGroups Q θ i j k (rowArr R a ω) t)
    (htwo : ∀ r₀ ∈ Set.Icc (-Q) Q, ∀ δ : ℝ, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ TwoGroupBound P R a m Q k p q (c r₀) r₀ δ η)
    (hΦ : Measurable Φ) (hB : ∀ R, |Φ R| ≤ B) (hδ : 0 < δ) :
    |∫ ω, Φ (R ω) * (m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j)) ∂P| ≤ 5 * B * δ := by
  choose! η' hη' H using fun r₀ hr₀ => htwo r₀ hr₀ δ hδ
  choose ρ' hρ' Hρ using fun r₀ => Metric.continuousAt_iff.1 (hc.continuousAt (x := r₀)) δ hδ
  obtain ⟨F, hF, hcov⟩ := isCompact_Icc.elim_nhds_subcover (s := Set.Icc (-Q) Q)
    (fun r₀ => Metric.ball r₀ (min (ρ' r₀) (η' r₀ / 2)))
    fun r₀ hr₀ => Metric.ball_mem_nhds _ (lt_min (hρ' r₀) (half_pos (hη' r₀ hr₀)))
  have hs : 0 < δ / ((2 * k : ℕ) + 1) := by positivity
  have hsk : (2 * k : ℕ) * (δ / ((2 * k : ℕ) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, hC⟩ := hcb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm : Measurable fun ω => m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j) :=
    (((h.meas i).pow_const p).mul ((h.meas j).pow_const q)).sub
      (hc.measurable.comp ((ArrayNorm.measurable_entry i j).comp h.measS))
  have hpow (ω : Ω) (n l : ℕ) : |m ω n ^ l| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h.bound ω n)
  have hint : Integrable (fun ω => Φ (R ω) * (m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j))) P := by
    refine Integrable.of_bound ((hΦ.comp hR).mul hm).aestronglyMeasurable (B * (1 + C))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hB _) ((abs_sub _ _).trans (add_le_add ?_ (hC _))) (abs_nonneg _) hB0
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hpow ω i p)).trans (hpow ω j q)
  refine tmom_abs_integral_le_of_cover h.measS
    (g := fun y : F × (Fin 2 × Fin k → ℕ) => pairSet Q y.1 (ρ' y.1) (η' y.1)
      ((δ / ((2 * k : ℕ) + 1)) ^ 2 / 2) i j k y.2)
    (fun y => measurableSet_pairSet _ _ _ _ _ _ _ _ _) ?_ hint fun y A hAy hA =>
      tmom_pairs_piece h hR hc ⟨C, hC⟩ hp hq hA hAy (H _ (hF _ y.1.2)) hs hsk
        (fun r hr => Hρ _ hr) hΦ hB
  filter_upwards [hS, hnear] with ω h1 h2
  refine tmom_exists_pairSet (by positivity) (fun r₀ hr₀ => hη' r₀ (hF r₀ hr₀)) ?_ h2
  obtain ⟨r₀, hr₀, hlt⟩ := Set.mem_iUnion₂.1 (hcov (abs_le.1 h1))
  exact ⟨r₀, hr₀, hlt⟩

/-- **The mixed moments of two magnetizations.** -/
theorem tmom_pairs_abs (h : OneTypeMag P (rowArr R a) m Q) (hR : Measurable R)
    (hc : Continuous c) (hcb : ∃ C, ∀ r, |c r| ≤ C) (hp : p ≤ k) (hq : q ≤ k)
    (hS : ∀ᵐ ω ∂P, |rowArr R a ω i j| ≤ Q)
    (hnear : ∀ᵐ ω ∂P, ∀ θ, 0 < θ → ∃ t, NearGroups Q θ i j k (rowArr R a ω) t)
    (htwo : ∀ r₀ ∈ Set.Icc (-Q) Q, ∀ δ : ℝ, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ TwoGroupBound P R a m Q k p q (c r₀) r₀ δ η)
    (hΦ : Measurable Φ) (hB : ∀ R, |Φ R| ≤ B) :
    ∫ ω, Φ (R ω) * (m ω i ^ p * m ω j ^ q - c (rowArr R a ω i j)) ∂P = 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  refine (tmom_pairs_le h hR hc hcb hp hq hS hnear htwo hΦ hB
    (δ := ε / (5 * B + 1)) (by positivity)).trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Abstract

end KacSpinGlass.Limit
