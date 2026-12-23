-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.General.TheoremAEnd
public import Mathlib.Basic.Sign.Basic

/-!
# Theorem C.1, Step 5: the algebra

Objects, as on paper, after conditioning on the overlaps of the first `n` replicas:

* `T : Fin n → Fin n → ℝ`: the overlap matrix, `T i i = K`;
* `P`: the conditional law of the new row `ω = (T_{1,n+1}, …, T_{n,n+1})`;
* `ρ`: a probability measure on `[0, K]`, and `A` a function with `A K = 0`;
* `C`: one of the functions `C_f`.

`OverlapIdentity` is (6.17). The diagonal identity (6.18) is derived from it.
The main result is `step5_identity`: `∫_{(r,K]} (t - r) C(t) dη = c C(r)`, with
`η = n Π_i - ρ - ∑_{l ≠ i} δ_{|T i l|}`, `r = |T i j|`, and `c = step5Const …` free of `C`.
-/

@[expose] public section

namespace KacSpinGlass.General

open MeasureTheory Filter Topology Set

/-- Three numbers form an ultrametric triple: none of them is a strict unique minimum. -/
def Ultra (r x y : ℝ) : Prop := min x y ≤ r ∧ min r y ≤ x ∧ min r x ≤ y

/-- **The pointwise identity of Step 5**, with the cases `x > r`, `x < r`, `x = r`. -/
theorem ultra_identity {r x y : ℝ} (h : Ultra r x y) (C : ℝ → ℝ) :
    (x - y) * C x = max (x - r) 0 * C x - (if x = r then y - r else 0) * C r := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy x r with hx | hx | hx
  · have hy : y = x := by
      refine le_antisymm ?_ (by rwa [min_eq_right hx.le] at h3)
      rcases min_le_iff.1 h2 with h | h
      exacts [absurd h (not_le.2 hx), h]
    rw [hy, max_eq_right (by linarith), ite_eq_right hx.ne]
    ring
  · subst hx
    simp only [sub_self, max_self, ite_true]
    ring
  · have hy : y = r := by
      refine le_antisymm ?_ (by rwa [min_eq_left hx.le] at h3)
      rcases min_le_iff.1 h1 with h | h
      exacts [absurd h (not_le.2 hx), h]
    rw [hy, max_eq_left (by linarith), ite_eq_right hx.ne']
    ring

/-- The odd extension `H_f(t) = sgn(t) C(|t|)`. -/
noncomputable def oddExt (C : ℝ → ℝ) (t : ℝ) : ℝ := (SignType.sign t : ℝ) * C |t|

/-- `(𝒦 C)(r) = A(r) C(r) + r C(K) - ∫ min(r, t) C(t) ρ(dt)`. -/
noncomputable def scalarK (K : ℝ) (A : ℝ → ℝ) (ρ : Measure ℝ) (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  A r * C r + r * C K - ∫ t, min r t * C t ∂ρ

/-- The overlap identities (6.17), for all pairs of labels, under the conditional law `P`. -/
def OverlapIdentity {n : ℕ} (K : ℝ) (A : ℝ → ℝ) (ρ : Measure ℝ) (T : Fin n → Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (C : ℝ → ℝ) : Prop :=
  ∀ i j, n * ∫ ω, ω i * oddExt C (ω j) ∂P
    = ∑ l, T i l * oddExt C (T j l) - (SignType.sign (T i j) : ℝ) * scalarK K A ρ C |T i j|

/-- What Steps 3 and 4 give for the old overlaps and for the new row. -/
structure RowGeometry {n : ℕ} (K : ℝ) (ρ : Measure ℝ) (T : Fin n → Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) : Prop where
  symm : ∀ i j, T i j = T j i
  diag : ∀ i, T i i = K
  abs_le : ∀ i j, |T i j| ≤ K
  rho_mem : ∀ᵐ t ∂ρ, t ∈ Icc 0 K
  new_abs_le : ∀ᵐ ω ∂P, ∀ i, |ω i| ≤ K
  sign_old : ∀ i j l, T i j ≠ 0 →
    SignType.sign (T j l) = SignType.sign (T i j) * SignType.sign (T i l)
  sign_new : ∀ᵐ ω ∂P, ∀ i j, T i j ≠ 0 →
    SignType.sign (ω j) = SignType.sign (T i j) * SignType.sign (ω i)
  ultra_old : ∀ i j l, Ultra |T i j| |T i l| |T j l|
  ultra_new : ∀ᵐ ω ∂P, ∀ i j, Ultra |T i j| |ω i| |ω j|

/-- The constant of Step 5. It does not contain `C`. -/
noncomputable def step5Const {n : ℕ} (K : ℝ) (A : ℝ → ℝ) (T : Fin n → Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (i j : Fin n) : ℝ :=
  n * ∫ ω, (if |ω i| = |T i j| then |ω j| - |T i j| else 0) ∂P - (K - |T i j| - A |T i j|)
    - ∑ l ∈ (Finset.univ.erase i).erase j, if |T i l| = |T i j| then |T j l| - |T i j| else 0

theorem self_mul_oddExt (C : ℝ → ℝ) (t : ℝ) : t * oddExt C t = |t| * C |t| := by
  rw [oddExt, ← mul_assoc, self_mul_sign]

/-- The sign rule turns `sgn(s) b H(a)` into `|b| C(|a|)`. -/
theorem sign_mul_mul_oddExt {s a b : ℝ}
    (h : SignType.sign b = SignType.sign s * SignType.sign a) (C : ℝ → ℝ) :
    (SignType.sign s : ℝ) * (b * oddExt C a) = |b| * C |a| := by
  have h' : (SignType.sign b : ℝ) = SignType.sign s * SignType.sign a := by
    rw [h, SignType.coe_mul]
  calc (SignType.sign s : ℝ) * (b * oddExt C a)
      = b * ((SignType.sign s : ℝ) * SignType.sign a) * C |a| := by rw [oddExt]; ring
    _ = |b| * C |a| := by rw [← h', self_mul_sign]

section Identities

variable {n : ℕ} {K : ℝ} {A : ℝ → ℝ} {ρ : Measure ℝ} {T : Fin n → Fin n → ℝ}
  {P : Measure (Fin n → ℝ)} {C : ℝ → ℝ}

/-- (6.18), derived from (6.17) with `i = j` and `A K = 0`. -/
theorem diagonal_identity (hK : 0 < K) (hA : A K = 0) (hgeo : RowGeometry K ρ T P)
    (hid : OverlapIdentity K A ρ T P C) (i : Fin n) :
    n * ∫ ω, |ω i| * C |ω i| ∂P
      = ∫ t, t * C t ∂ρ + ∑ l ∈ Finset.univ.erase i, |T i l| * C |T i l| := by
  have h := hid i i
  simp only [self_mul_oddExt] at h
  have hmin : ∫ t, min K t * C t ∂ρ = ∫ t, t * C t ∂ρ :=
    integral_congr_ae (hgeo.rho_mem.mono fun t ht => by simp only [min_eq_right ht.2])
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hgeo.diag i, abs_of_pos hK, sign_pos hK,
    scalarK, hA, hmin]
  simp only [SignType.coe_one]
  ring

/-- The cross identity of Step 5: (6.17) for `(j, i)`, multiplied by `sgn T_ij`. -/
theorem cross_identity (hK : 0 < K) (hgeo : RowGeometry K ρ T P)
    (hid : OverlapIdentity K A ρ T P C) {i j : Fin n} (hij : i ≠ j) (hT : T i j ≠ 0) :
    n * ∫ ω, |ω j| * C |ω i| ∂P
      = (K - A |T i j|) * C |T i j| + ∫ t, min |T i j| t * C t ∂ρ
        + ∑ l ∈ (Finset.univ.erase i).erase j, |T j l| * C |T i l| := by
  have hss : (SignType.sign (T i j) : ℝ) * SignType.sign (T i j) = 1 := by
    rcases lt_or_gt_of_ne hT with h | h <;> simp [h]
  have hleft : ∫ ω, |ω j| * C |ω i| ∂P
      = (SignType.sign (T i j) : ℝ) * ∫ ω, ω j * oddExt C (ω i) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hgeo.sign_new.mono fun ω hω => ?_)
    exact (sign_mul_mul_oddExt (hω i j hT) C).symm
  have hsum : (SignType.sign (T i j) : ℝ) * ∑ l, T j l * oddExt C (T i l)
      = ∑ l, |T j l| * C |T i l| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => sign_mul_mul_oddExt (hgeo.sign_old i j l hT) C
  have hsplit : ∑ l, |T j l| * C |T i l| = |T i j| * C K + (K * C |T i j|
      + ∑ l ∈ (Finset.univ.erase i).erase j, |T j l| * C |T i l|) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      hgeo.diag i, hgeo.diag j, hgeo.symm j i, abs_of_pos hK]
  have h := hid j i
  rw [hgeo.symm j i] at h
  calc n * ∫ ω, |ω j| * C |ω i| ∂P
      = (SignType.sign (T i j) : ℝ) * (n * ∫ ω, ω j * oddExt C (ω i) ∂P) := by rw [hleft]; ring
    _ = (SignType.sign (T i j) : ℝ) * ∑ l, T j l * oddExt C (T i l)
          - ((SignType.sign (T i j) : ℝ) * SignType.sign (T i j)) * scalarK K A ρ C |T i j| := by
        rw [h]; ring
    _ = _ := by rw [hsum, hss, hsplit, scalarK]; ring

/-- A continuous function of `|ω i|` is integrable under `P`. -/
theorem integrable_comp_abs [IsFiniteMeasure P] (hbd : ∀ᵐ ω ∂P, ∀ i, |ω i| ≤ K)
    (hC : ContinuousOn C (Icc 0 K)) (i : Fin n) : Integrable (fun ω => C |ω i|) P := by
  have hm : Measurable fun ω : Fin n → ℝ => |ω i| := continuous_abs.measurable.comp
      (measurable_pi_apply i)
  have hs : ∀ᵐ t ∂P.map (fun ω => |ω i|), t ∈ Icc 0 K :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).2 (hbd.mono fun ω hω => ⟨abs_nonneg _, hω i⟩)
  exact (integrable_of_continuousOn_Icc hs hC).comp_measurable hm

/-- **Theorem C.1, Step 5, equation (7).** With `r = |T i j| > 0`,
`n ∫ (|ω i| - r)⁺ C dP - ∫ (t - r)⁺ C dρ - ∑_{l ≠ i} (|T i l| - r)⁺ C(|T i l|) = c C(r)`. -/
theorem step5_identity [IsFiniteMeasure ρ] [IsFiniteMeasure P] (hK : 0 < K) (hA : A K = 0)
    (hgeo : RowGeometry K ρ T P) (hC : ContinuousOn C (Icc 0 K))
    (hid : OverlapIdentity K A ρ T P C) {i j : Fin n} (hij : i ≠ j) (hT : T i j ≠ 0) :
    n * ∫ ω, max (|ω i| - |T i j|) 0 * C |ω i| ∂P - ∫ t, max (t - |T i j|) 0 * C t ∂ρ
        - ∑ l ∈ Finset.univ.erase i, max (|T i l| - |T i j|) 0 * C |T i l|
      = step5Const K A T P i j * C |T i j| := by
  set r := |T i j| with hr
  have hmabs : ∀ l : Fin n, Measurable fun ω : Fin n → ℝ => |ω l| := fun l =>
    continuous_abs.measurable.comp (measurable_pi_apply l)
  have hCi : Integrable (fun ω => C |ω i|) P := integrable_comp_abs hgeo.new_abs_le hC i
  have hmul : ∀ l : Fin n, Integrable (fun ω => |ω l| * C |ω i|) P := fun l =>
    hCi.bdd_mul (c := K) (hmabs l).aestronglyMeasurable
      (hgeo.new_abs_le.mono fun ω hω => by simpa using hω l)
  have hind : Integrable (fun ω : Fin n → ℝ => if |ω i| = r then |ω j| - r else 0) P := by
    refine Integrable.of_bound (C := K + r) ?_ ?_
    · exact (Measurable.ite (measurableSet_eq_fun (hmabs i) measurable_const)
        ((hmabs j).sub_const r) measurable_const).aestronglyMeasurable
    · filter_upwards [hgeo.new_abs_le] with ω hω
      have h0 : 0 ≤ r := abs_nonneg _
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hω j, abs_nonneg (ω j)]
      · simpa using add_nonneg hK.le h0
  -- the new row
  have hnew : ∫ ω, max (|ω i| - r) 0 * C |ω i| ∂P
      = ∫ ω, |ω i| * C |ω i| ∂P - ∫ ω, |ω j| * C |ω i| ∂P
        + (∫ ω, (if |ω i| = r then |ω j| - r else 0) ∂P) * C r := by
    have hs : Integrable (fun ω => |ω i| * C |ω i| - |ω j| * C |ω i|) P := (hmul i).sub (hmul j)
    rw [← integral_sub (hmul i) (hmul j), ← integral_mul_const,
      ← integral_add hs (hind.mul_const _)]
    refine integral_congr_ae (hgeo.ultra_new.mono fun ω hω => ?_)
    have h := ultra_identity (hω i j) C
    simp only
    linarith
  -- the scalar measure
  have hCρ : ∀ {g : ℝ → ℝ}, Continuous g → Integrable (fun t => g t * C t) ρ := fun hg =>
    integrable_of_continuousOn_Icc hgeo.rho_mem (hg.continuousOn.mul hC)
  have hrho : ∫ t, max (t - r) 0 * C t ∂ρ = ∫ t, t * C t ∂ρ - ∫ t, min r t * C t ∂ρ := by
    have h1 : Integrable (fun t => t * C t) ρ := hCρ continuous_id
    have h2 : Integrable (fun t => min r t * C t) ρ := hCρ (continuous_const.min continuous_id)
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rcases le_total r t with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  -- the old overlaps
  have hold : ∑ l ∈ (Finset.univ.erase i).erase j, max (|T i l| - r) 0 * C |T i l|
      = ∑ l ∈ (Finset.univ.erase i).erase j, |T i l| * C |T i l|
        - ∑ l ∈ (Finset.univ.erase i).erase j, |T j l| * C |T i l|
        + (∑ l ∈ (Finset.univ.erase i).erase j,
            if |T i l| = r then |T j l| - r else 0) * C r := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := ultra_identity (hgeo.ultra_old i j l) C
    linarith
  have hd := diagonal_identity hK hA hgeo hid i
  have hc := cross_identity hK hgeo hid hij hT
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hd
  rw [← Finset.add_sum_erase _ _ hmem, hnew, hrho, hold, step5Const]
  simp only [← hr, sub_self, max_self, zero_mul, zero_add] at hd hc ⊢
  linear_combination hd - hc

end Identities

end KacSpinGlass.General
