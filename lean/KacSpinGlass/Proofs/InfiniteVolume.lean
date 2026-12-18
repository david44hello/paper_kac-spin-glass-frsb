-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.SKLimit
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Defs.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ZMod.Basic

/-!
# Infinite-volume-first limits

For each real range `R` let `Γ_R` be the limit, along a sequence of torus sizes `L_k(R) → ∞`, of
a local statistic of the Kac Gibbs measures tested on windows of `ℤ^d`. If the statistic converges
to `λ` along every admissible joint sequence `(L_n, R_n)` with `R_n → ∞` and
`L_n / R_n^{1+c} → ∞`, then `Γ_R → λ` as `R → ∞`.

The proof is a diagonal selection. By the sequential characterization of limits at infinity it
suffices to treat a sequence `R_n → ∞`; since the hypotheses on `L_k(R)`, `Γ_R` and the windows
hold for all large `R`, they hold at `R_n` for all large `n`, and passing to a tail of the
sequence we may assume they hold at every `R_n`. For each `n` choose `k_n` so that the finite-volume
statistic at `(L_{k_n}(R_n), R_n)` is within `1/(n+1)` of `Γ_{R_n}` and `L_{k_n}(R_n)` is large:
at least `(n+1)|R_n^{1+c}|` (so that `L_n / R_n^{1+c} → ∞`), larger than the common cube side
(so that reduction modulo `L` is injective on the common cube), or at least the window side. The
integer windows reduce to torus cubes inside the reduction of the common integer cube. The
finite-volume convergence along this sequence and the triangle inequality give `Γ_{R_n} → λ`.

Each corollary is stated with the finite-volume theorem along every admissible sequence as an
explicit hypothesis `h`, with all model hypotheses fixed.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Diagonal selection -/

/-- **Diagonal selection** along a sequence on which the hypotheses hold at every term: if
`Lk (R n) → ∞` and `F (R n) k → Γ (R n)` as `k → ∞` for every `n`, and `F (R n) (k n) → lim`
whenever `Lk (R n) (k n)` dominates a prescribed size `bound (R n) n`, then `Γ (R n) → lim`. -/
theorem infvol_diagonal_seq {Lk : ℝ → ℕ → ℕ} (F : ℝ → ℕ → ℝ) (Γ : ℝ → ℝ) (R : ℕ → ℝ)
    (hLk : ∀ n, Tendsto (Lk (R n)) atTop atTop) (hΓ : ∀ n, Tendsto (F (R n)) atTop (𝓝 (Γ (R n))))
    (bound : ℝ → ℕ → ℕ) (lim : ℝ)
    (hseq : ∀ k : ℕ → ℕ, (∀ n, bound (R n) n ≤ Lk (R n) (k n)) →
        Tendsto (fun n => F (R n) (k n)) atTop (𝓝 lim)) :
    Tendsto (fun n => Γ (R n)) atTop (𝓝 lim) := by
  have hex : ∀ n : ℕ, ∃ k, bound (R n) n ≤ Lk (R n) k ∧
      dist (F (R n) k) (Γ (R n)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (((hLk n).eventually_ge_atTop (bound (R n) n)).and
      ((hΓ n).eventually (Metric.ball_mem_nhds (Γ (R n)) hpos))).exists
  choose k hk using hex
  refine (hseq k fun n => (hk n).1).congr_dist ?_
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hk n).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Diagonal selection.** Let `F R k → Γ R` as `k → ∞` along torus sizes `Lk R k → ∞`, and let
`P R` hold, for all large real `R`. If `F (R n) (k n) → lim` whenever `R n → ∞`, `P (R n)` holds
for every `n`, and `Lk (R n) (k n)` dominates a prescribed size `bound (R n) n`, then `Γ R → lim`
as `R → ∞`. -/
theorem infvol_diagonal {Lk : ℝ → ℕ → ℕ} (hLk : ∀ᶠ R in atTop, Tendsto (Lk R) atTop atTop)
    (F : ℝ → ℕ → ℝ) (Γ : ℝ → ℝ) (hΓ : ∀ᶠ R in atTop, Tendsto (F R) atTop (𝓝 (Γ R)))
    (P : ℝ → Prop) (hP : ∀ᶠ R in atTop, P R) (bound : ℝ → ℕ → ℕ) (lim : ℝ)
    (hseq : ∀ (R : ℕ → ℝ) (k : ℕ → ℕ), Tendsto R atTop atTop → (∀ n, P (R n)) →
      (∀ n, bound (R n) n ≤ Lk (R n) (k n)) →
        Tendsto (fun n => F (R n) (k n)) atTop (𝓝 lim)) :
    Tendsto Γ atTop (𝓝 lim) := by
  rw [tendsto_iff_seq_tendsto]
  intro R hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually (hLk.and (hΓ.and hP)))
  have hgood : ∀ n, Tendsto (Lk (R (n + N))) atTop atTop ∧
      Tendsto (F (R (n + N))) atTop (𝓝 (Γ (R (n + N)))) ∧ P (R (n + N)) :=
    fun n => hN (n + N) (Nat.le_add_left N n)
  have hR' : Tendsto (fun n => R (n + N)) atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  rw [← tendsto_add_atTop_iff_nat N]
  exact infvol_diagonal_seq F Γ (fun n => R (n + N)) (fun n => (hgood n).1) (fun n => (hgood n).2.1)
    bound lim fun k hk => hseq _ k hR' (fun n => (hgood n).2.2) hk

/-- If `L_n ≥ (n+1) |R_n^{1+c}|` and `R_n → ∞`, then `L_n / R_n^{1+c} → ∞`. -/
theorem infvol_ratio_tendsto (c : ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (L : ℕ → ℕ)
    (hL : ∀ n : ℕ, ((n : ℝ) + 1) * |R n ^ (1 + c)| ≤ L n) :
    Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  have hpos : 0 < R n ^ (1 + c) := Real.rpow_pos_of_pos (by linarith) _
  rw [le_div_iff₀ hpos]
  have h1 := hL n
  rwa [abs_of_pos hpos] at h1

/-- A size `L ≥ ⌈(n + 1 + |X|) |Y|⌉ + 1` dominates `(n+1)|Y|` and exceeds `X Y`. -/
theorem infvol_bound_ratio {X Y : ℝ} {n L : ℕ} (hL : ⌈((n : ℝ) + 1 + |X|) * |Y|⌉₊ + 1 ≤ L) :
    ((n : ℝ) + 1) * |Y| ≤ L ∧ X * Y < L := by
  have h1 := Nat.le_ceil (((n : ℝ) + 1 + |X|) * |Y|)
  have h2 : ((⌈((n : ℝ) + 1 + |X|) * |Y|⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  push_cast at h2
  have h3 : ((n : ℝ) + 1 + |X|) * |Y| = ((n : ℝ) + 1) * |Y| + |X| * |Y| := by ring
  have h4 : 0 ≤ |X| * |Y| := by positivity
  have h5 : 0 ≤ ((n : ℝ) + 1) * |Y| := by positivity
  have h6 : X * Y ≤ |X| * |Y| := by rw [← abs_mul]; exact le_abs_self _
  constructor <;> linarith

/-! ## Integer windows on the torus -/

/-- The reduction modulo `L` of the integer cube `z + {0, …, s-1}^d` lies in the reduction of the
cube `z₀ + {0, …, ⌊X⌋-1}^d` when `z₀ ≤ z` and `z + s ≤ z₀ + X` coordinatewise. -/
theorem infvol_cube_subset {d L : ℕ} (z₀ z : Fin d → ℤ) (s : ℕ) (X : ℝ)
    (hlo : ∀ i, z₀ i ≤ z i) (hhi : ∀ i, (z i : ℝ) + s ≤ z₀ i + X) :
    cube (reduceMod d L z) s ⊆ cube (reduceMod d L z₀) ⌊X⌋₊ := by
  intro w hw
  simp only [cube, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨y, rfl⟩ := hw
  have hnat : ∀ i, ((z i - z₀ i).toNat : ℤ) = z i - z₀ i :=
    fun i => Int.toNat_of_nonneg (by linarith [hlo i])
  have hoff : ∀ i, (z i - z₀ i).toNat + s ≤ ⌊X⌋₊ := by
    intro i
    apply Nat.le_floor
    have h1 : (((z i - z₀ i).toNat : ℕ) : ℝ) = (z i : ℝ) - z₀ i := by
      have h2 := congrArg (fun t : ℤ => (t : ℝ)) (hnat i)
      push_cast at h2
      exact h2
    push_cast
    rw [h1]
    linarith [hhi i]
  refine ⟨fun i => ⟨(z i - z₀ i).toNat + y i, ?_⟩, ?_⟩
  · have h1 := (y i).2
    have h2 := hoff i
    omega
  · funext i
    simp only [reduceMod, Pi.add_apply, Nat.cast_add]
    have h3 : (((z i - z₀ i).toNat : ℕ) : ZMod L) = (z i : ZMod L) - z₀ i := by
      rw [← Int.cast_natCast, hnat i]
      push_cast
      ring
    rw [h3]
    ring

/-- The reduction modulo `L` of an integer site `a` with `z₀ ≤ a` and `a + 1 ≤ z₀ + X`
coordinatewise lies in the reduction of the cube `z₀ + {0, …, ⌊X⌋-1}^d`. -/
theorem infvol_mem_cube {d L : ℕ} (z₀ a : Fin d → ℤ) (X : ℝ)
    (hlo : ∀ i, z₀ i ≤ a i) (hhi : ∀ i, (a i : ℝ) + 1 ≤ z₀ i + X) :
    reduceMod d L a ∈ cube (reduceMod d L z₀) ⌊X⌋₊ := by
  apply infvol_cube_subset z₀ a 1 X hlo (fun i => by rw [Nat.cast_one]; exact hhi i)
  simp only [cube, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun _ => 0, by funext i; simp⟩

/-- Reduction modulo `L` is injective on integer sites `a` with `z₀ ≤ a` and `a + 1 ≤ z₀ + X`
coordinatewise when `X < L`. -/
theorem infvol_reduceMod_injOn {d L : ℕ} (z₀ a b : Fin d → ℤ) (X : ℝ) (hXL : X < L)
    (hla : ∀ i, z₀ i ≤ a i) (hha : ∀ i, (a i : ℝ) + 1 ≤ z₀ i + X)
    (hlb : ∀ i, z₀ i ≤ b i) (hhb : ∀ i, (b i : ℝ) + 1 ≤ z₀ i + X)
    (h : reduceMod d L a = reduceMod d L b) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [reduceMod] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have hra : (z₀ i : ℝ) ≤ a i := by exact_mod_cast hla i
  have hrb : (z₀ i : ℝ) ≤ b i := by exact_mod_cast hlb i
  have h1 : ((b i - a i : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
    push_cast
    linarith [hhb i]
  have h2 : ((a i - b i : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
    push_cast
    linarith [hha i]
  have habs : |b i - a i| < (L : ℤ) :=
    abs_sub_lt_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd hi habs
  linarith

/-! ## Corollary 1.5 -/

set_option linter.unusedVariables false in
/-- **Corollary 1.5** for overlap arrays, given Theorem 1.2(b) along every admissible sequence
(hypothesis `h`). -/
theorem cor_1_5_a_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (hSK : SKArrayConvergence β) (hid : ArrayIdentification β q2 Cons)
    (Lk : ℝ → ℕ → ℕ) [∀ R k, NeZero (Lk R k)] (hLk : ∀ᶠ R in atTop, Tendsto (Lk R) atTop atTop)
    {p : ℕ} (z : ℝ → Fin p → Fin d → ℤ) (s : ℝ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun R => s R j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ, ∀ j i, z₀ i ≤ z R j i ∧
      (z R j i : ℝ) + s R j ≤ z₀ i + A₀ * R ^ (1 + c))
    (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Fin r → (Fin p → ι → ι → ℝ) → ℝ)
    (hT : ∀ j, Continuous (T j)) (Γ : ℝ → ℝ)
    (hΓ : ∀ᶠ R in atTop, Tendsto (fun k => kacQuenchedMoment (kacProfile K R (Lk R k)) β r ι fun j σ =>
        T j fun i => overlapMatrix (cube (reduceMod d (Lk R k) (z R i)) (s R i)) σ) atTop
      (𝓝 (Γ R)))
    (h : ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop →
      ∀ (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ),
      (∀ j, Tendsto (fun n => s n j) atTop atTop) → ∀ (A₀ : ℝ),
      (∀ n, ∃ x₀ : Torus d (L n), ∀ j, cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) →
      Tendsto (fun n => kacQuenchedMoment (kacProfile K (R n) (L n)) β r ι fun j σ =>
        T j fun i => overlapMatrix (cube (x n i) (s n i)) σ) atTop
        (𝓝 (skQuenchedLimit β r ι fun j Q => T j fun _ => Q))) :
    Tendsto Γ atTop (𝓝 (skQuenchedLimit β r ι fun j Q => T j fun _ => Q)) := by
  refine infvol_diagonal hLk _ Γ hΓ _ hdiam (fun R n => ⌈((n : ℝ) + 1) * |R ^ (1 + c)|⌉₊) _ ?_
  intro R k hR hgood hk
  refine h (fun n => Lk (R n) (k n)) R hR
    (infvol_ratio_tendsto c hR (fun n => Lk (R n) (k n))
      fun n => (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk n)))
    (fun n i => reduceMod d (Lk (R n) (k n)) (z (R n) i)) (fun n => s (R n))
    (fun j => (hs j).comp hR) A₀ ?_
  intro n
  obtain ⟨z₀, hz₀⟩ := hgood n
  exact ⟨reduceMod d _ z₀, fun j => infvol_cube_subset z₀ (z (R n) j) (s (R n) j) _
    (fun i => (hz₀ j i).1) (fun i => (hz₀ j i).2)⟩

set_option linter.unusedVariables false in
/-- **Corollary 1.5** for quenched spin laws, given Theorem 1.3(a) along every admissible
sequence (hypothesis `h`). -/
theorem cor_1_5_b_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (law : SpinLaw) (hid : SpinIdentification β q2 Cons law)
    (Lk : ℝ → ℕ → ℕ) [∀ R k, NeZero (Lk R k)] (hLk : ∀ᶠ R in atTop, Tendsto (Lk R) atTop atTop)
    {m : ℕ} (A : ℝ → Fin m → Fin d → ℤ) (hA : ∀ᶠ R in atTop, Function.Injective (A R))
    (z : ℝ → Fin d → ℤ) (s : ℝ → ℕ) (hs : Tendsto s atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ᶠ R in atTop, ∃ z₀ : Fin d → ℤ, ∀ i, z₀ i ≤ z R i ∧
      (z R i : ℝ) + s R ≤ z₀ i + A₀ * R ^ (1 + c) ∧
      ∀ r, z₀ i ≤ A R r i ∧ (A R r i : ℝ) + 1 ≤ z₀ i + A₀ * R ^ (1 + c))
    (a b : ℕ) (e : Fin a → Fin m → Bool) (T : (Fin b → Fin b → ℝ) → ℝ) (hT : Continuous T)
    (Γ : ℝ → ℝ)
    (hΓ : ∀ᶠ R in atTop, Tendsto (fun k => kacMoment (kacProfile K R (Lk R k)) β (Fin a ⊕ Fin b)
        fun σ => spinPattern (fun r => reduceMod d (Lk R k) (A R r)) e (fun i => σ (Sum.inl i)) *
          T (overlapMatrix (cube (reduceMod d (Lk R k) (z R)) (s R)) fun j => σ (Sum.inr j)))
      atTop (𝓝 (Γ R)))
    (h : ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop →
      ∀ (A : ∀ n, Fin m → Torus d (L n)), (∀ n, Function.Injective (A n)) →
      ∀ (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (A₀ : ℝ),
      (∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
        ∀ r, A n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) →
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
          spinPattern (A n) e (fun i => σ (Sum.inl i)) *
            T (overlapMatrix (cube (x n) (s n)) fun j => σ (Sum.inr j))) atTop
        (𝓝 (law m a b e T))) :
    Tendsto Γ atTop (𝓝 (law m a b e T)) := by
  refine infvol_diagonal hLk _ Γ hΓ _ (hA.and hdiam)
    (fun R n => ⌈((n : ℝ) + 1 + |A₀|) * |R ^ (1 + c)|⌉₊ + 1) _ ?_
  intro R k hR hgood hk
  have hb : ∀ n : ℕ, ((n : ℝ) + 1) * |R n ^ (1 + c)| ≤ Lk (R n) (k n) ∧
      A₀ * R n ^ (1 + c) < Lk (R n) (k n) := fun n => infvol_bound_ratio (hk n)
  refine h (fun n => Lk (R n) (k n)) R hR
    (infvol_ratio_tendsto c hR (fun n => Lk (R n) (k n)) fun n => (hb n).1)
    (fun n r => reduceMod d (Lk (R n) (k n)) (A (R n) r)) ?_
    (fun n => reduceMod d (Lk (R n) (k n)) (z (R n))) (fun n => s (R n)) (hs.comp hR) A₀ ?_
  · intro n r r' hrr
    obtain ⟨hinj, z₀, hz₀⟩ := hgood n
    exact hinj (infvol_reduceMod_injOn z₀ _ _ _ (hb n).2
      (fun i => ((hz₀ i).2.2 r).1) (fun i => ((hz₀ i).2.2 r).2)
      (fun i => ((hz₀ i).2.2 r').1) (fun i => ((hz₀ i).2.2 r').2) hrr)
  · intro n
    obtain ⟨-, z₀, hz₀⟩ := hgood n
    exact ⟨reduceMod d _ z₀,
      infvol_cube_subset z₀ (z (R n)) (s (R n)) _ (fun i => (hz₀ i).1) (fun i => (hz₀ i).2.1),
      fun r => infvol_mem_cube z₀ (A (R n) r) _ (fun i => ((hz₀ i).2.2 r).1)
        (fun i => ((hz₀ i).2.2 r).2)⟩

set_option linter.unusedVariables false in
/-- **Corollary 1.5** for temperature chaos, given Theorem 1.4 along every admissible sequence
(hypothesis `h`). -/
theorem cor_1_5_c_proof {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) (hne : β₁ ≠ β₂)
    {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
    (C₁ C₂ : ℝ) (hAL₁ : ALFiniteSizeBound β₁ (skLimit β₁) C₁)
    (hAL₂ : ALFiniteSizeBound β₂ (skLimit β₂) C₂)
    (q2₁ q2₂ : ℝ) (hq2₁ : HasDerivAt skLimit (β₁ / 2 * (1 - q2₁)) β₁)
    (hq2₂ : HasDerivAt skLimit (β₂ / 2 * (1 - q2₂)) β₂) (Cons₁ Cons₂ : Set Construction)
    (hdev₁ : SKDeviationBound β₁ Cons₁) (hdev₂ : SKDeviationBound β₂ Cons₂)
    (hid : ChaosIdentification β₁ β₂ q2₁ q2₂ Cons₁ Cons₂)
    (Lk : ℝ → ℕ → ℕ) [∀ R k, NeZero (Lk R k)] (hLk : ∀ᶠ R in atTop, Tendsto (Lk R) atTop atTop)
    (z : ℝ → Fin d → ℤ) (s : ℝ → ℕ) (hs : Tendsto s atTop atTop) (Γ : ℝ → ℝ)
    (hΓ : ∀ᶠ R in atTop, Tendsto (fun k => kacCrossMoment (kacProfile K R (Lk R k)) β₁ β₂ fun σ τ =>
        overlap (cube (reduceMod d (Lk R k) (z R)) (s R)) σ τ ^ 2) atTop (𝓝 (Γ R)))
    (h : ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop →
      ∀ (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ), Tendsto s atTop atTop → (∀ n, s n ≤ L n) →
      Tendsto (fun n => kacCrossMoment (kacProfile K (R n) (L n)) β₁ β₂ fun σ τ =>
        overlap (cube (x n) (s n)) σ τ ^ 2) atTop (𝓝 0)) :
    Tendsto Γ atTop (𝓝 0) := by
  refine infvol_diagonal hLk _ Γ hΓ (fun _ => True) (Eventually.of_forall fun _ => trivial)
    (fun R n => ⌈((n : ℝ) + 1) * |R ^ (1 + c)|⌉₊ + s R) _ ?_
  intro R k hR _ hk
  exact h (fun n => Lk (R n) (k n)) R hR
    (infvol_ratio_tendsto c hR (fun n => Lk (R n) (k n))
      fun n => (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_self_add.trans (hk n))))
    (fun n => reduceMod d (Lk (R n) (k n)) (z (R n))) (fun n => s (R n)) (hs.comp hR)
    (fun n => le_add_self.trans (hk n))

end KacSpinGlass
