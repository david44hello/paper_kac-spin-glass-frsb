-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Defs.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Quenched overlap moments and fixed-site spin laws

Conditionally on the disorder, disjoint blocks of replicas are independent. For the Gibbs
average over replicas indexed by `Fin r × ι` this is the finite identity
`⟨∏_j f_j(σ^{(j,·)})⟩ = ∏_j ⟨f_j⟩`, so every quenched moment `E[∏_j ⟨T_j⟩]` is an annealed
moment `E⟨∏_j T_j(R|_{block j})⟩` over the product replica set, both for the Kac model and for the
SK model. Hence the quenched law of Theorem 1.2(b) follows from the overlap-array convergence of
Theorem 1.2(a) applied to the product test, and the variance limit (7) follows from the cases
`r = 2` and `r = 1`.

For Theorem 1.3(b), the reductions of a fixed finite list of distinct sites of `ℤ^d` are distinct
on the torus once `L` exceeds twice their sup norm, and they lie in a fixed cube; Theorem 1.3(a)
with no overlap replicas then gives the infinite-volume spin moments. The sequences are modified
on finitely many terms so that the hypotheses of Theorem 1.3(a) hold for every `n`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Replica blocks -/

/-- Disjoint replica blocks are independent under the Gibbs measure:
`⟨∏_j f_j(σ^{(j,·)})⟩ = ∏_j ⟨f_j⟩` for replicas indexed by `Fin r × ι`. -/
theorem quenched_gibbsAvg_prod {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (f : Fin r → (ι → S → Bool) → ℝ) :
    gibbsAvg H (Fin r × ι) (fun σ => ∏ j, f j (fun a => σ (j, a))) =
      ∏ j, gibbsAvg H ι (f j) := by
  unfold gibbsAvg
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  · rw [Fintype.prod_sum]
    rw [← (Equiv.curry (Fin r) ι (S → Bool)).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun τ => ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    rfl
  · simp [Fintype.card_prod]

/-- A quenched Kac moment is an annealed Kac moment over the product replica set. -/
theorem quenched_kacQuenchedMoment_eq {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Λ → Bool) → ℝ) :
    kacQuenchedMoment J β r ι f =
      kacMoment J β (Fin r × ι) (fun σ => ∏ j, f j (fun a => σ (j, a))) := by
  unfold kacQuenchedMoment kacMoment
  congr 1
  funext g
  exact (quenched_gibbsAvg_prod _ r ι f).symm

/-- A quenched SK moment is an annealed SK moment over the product replica set. -/
theorem quenched_skQuenchedMoment_eq (N : ℕ) (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin r → (ι → Fin N → Bool) → ℝ) :
    skQuenchedMoment N β r ι f =
      skMoment N β (Fin r × ι) (fun σ => ∏ j, f j (fun a => σ (j, a))) := by
  unfold skQuenchedMoment skMoment
  congr 1
  funext g
  exact (quenched_gibbsAvg_prod _ r ι f).symm

/-- The quenched SK overlap limit is the overlap-array limit of the product test. -/
theorem quenched_skQuenchedLimit_eq (β : ℝ) (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : Fin r → (ι → ι → ℝ) → ℝ) :
    skQuenchedLimit β r ι T =
      skArrayLimit β (Fin r × ι) (fun Q => ∏ j, T j (fun a b => Q (j, a) (j, b))) := by
  unfold skQuenchedLimit skArrayLimit
  congr 1
  funext N
  rw [quenched_skQuenchedMoment_eq]
  rfl

/-- A quenched Kac moment with a single factor is the annealed moment. -/
theorem quenched_kacQuenchedMoment_one {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin 1 → (ι → Λ → Bool) → ℝ) :
    kacQuenchedMoment J β 1 ι f = kacMoment J β ι (f 0) := by
  unfold kacQuenchedMoment kacMoment
  simp only [Fin.prod_univ_one]

/-- A quenched SK moment with a single factor is the annealed moment. -/
theorem quenched_skQuenchedMoment_one (N : ℕ) (β : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : Fin 1 → (ι → Fin N → Bool) → ℝ) :
    skQuenchedMoment N β 1 ι f = skMoment N β ι (f 0) := by
  unfold skQuenchedMoment skMoment
  simp only [Fin.prod_univ_one]

/-- Adjoining an empty set of replicas does not change a Gibbs average. -/
theorem quenched_gibbsAvg_sumEmpty {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (f : (ι → S → Bool) → ℝ) :
    gibbsAvg H (ι ⊕ κ) (fun σ => f (fun a => σ (Sum.inl a))) = gibbsAvg H ι f := by
  unfold gibbsAvg
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι := by simp
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv ((Equiv.sumEmpty ι κ).arrowCongr (Equiv.refl _)) _ _
    fun σ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

/-- Adjoining an empty set of replicas does not change a Kac moment. -/
theorem quenched_kacMoment_sumEmpty {Λ : Type} [AddGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J : Λ → ℝ) (β : ℝ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [IsEmpty κ] (f : (ι → Λ → Bool) → ℝ) :
    kacMoment J β (ι ⊕ κ) (fun σ => f (fun a => σ (Sum.inl a))) = kacMoment J β ι f := by
  unfold kacMoment
  congr 1
  funext g
  exact quenched_gibbsAvg_sumEmpty _ ι κ f

/-! ## Cubes and reduced sites -/

/-- Cubes with a common corner are nested by side length. -/
theorem quenched_cube_mono {d L : ℕ} (x₀ : Torus d L) {s t : ℕ} (hst : s ≤ t) :
    cube x₀ s ⊆ cube x₀ t := by
  intro z hz
  unfold cube at hz ⊢
  rw [Finset.mem_image] at hz ⊢
  obtain ⟨y, -, rfl⟩ := hz
  exact ⟨fun i => Fin.castLE hst (y i), Finset.mem_univ _, rfl⟩

/-- A finite list of integer points has a uniform sup-norm bound. -/
theorem quenched_bound {m d : ℕ} (A : Fin m → Fin d → ℤ) : ∃ B : ℕ, ∀ r i, |A r i| ≤ B := by
  refine ⟨∑ r, ∑ i, (A r i).natAbs, fun r i => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.single_le_sum (f := fun i => (A r i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun r => ∑ i, (A r i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))

/-- Distinct integer points of sup norm at most `B` stay distinct modulo `L > 2B`. -/
theorem quenched_reduceMod_injective {m d : ℕ} (A : Fin m → Fin d → ℤ) (hA : Function.Injective A)
    (B : ℕ) (hB : ∀ r i, |A r i| ≤ B) (L : ℕ) (hL : 2 * B < L) :
    Function.Injective fun r => reduceMod d L (A r) := by
  intro r r' h
  apply hA
  funext i
  have hi := congrFun h i
  simp only [reduceMod] at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have h1 := abs_le.mp (hB r i)
  have h2 := abs_le.mp (hB r' i)
  have hL' : (2 * B : ℤ) < L := by exact_mod_cast hL
  have h0 := Int.eq_zero_of_abs_lt_dvd hi (abs_lt.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- An integer point of sup norm at most `B` reduces into the cube of side `S ≥ 2B + 1` cornered
at the reduction of `(-B, …, -B)`. -/
theorem quenched_mem_cube {d : ℕ} (L : ℕ) (A : Fin d → ℤ) (B S : ℕ) (hB : ∀ i, |A i| ≤ B)
    (hS : 2 * B + 1 ≤ S) :
    reduceMod d L A ∈ cube (reduceMod d L fun _ => -(B : ℤ)) S := by
  unfold cube
  rw [Finset.mem_image]
  have hnn : ∀ i, 0 ≤ A i + B := fun i => by linarith [(abs_le.mp (hB i)).1]
  have hlt : ∀ i, (A i + B).toNat < S := fun i => by
    have := (abs_le.mp (hB i)).2
    omega
  refine ⟨fun i => ⟨(A i + B).toNat, hlt i⟩, Finset.mem_univ _, ?_⟩
  funext i
  have h0 : (((A i + B).toNat : ℕ) : ℤ) = A i + B := Int.toNat_of_nonneg (hnn i)
  simp only [reduceMod, Pi.add_apply]
  rw [← Int.cast_natCast (R := ZMod L), h0]
  push_cast
  ring

/-! ## Theorem 1.2(b) -/

/-- **Theorem 1.2(b)** from Theorem 1.2(a): the quenched moments `E[∏_j ⟨T_j⟩]` are the
overlap-array moments of the product test `∏_j T_j(R|_{block j})` over replicas `Fin r × ι`. -/
theorem thm_1_2_b_proof
    (h12a : ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
      (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
      (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
      (q2 : ℝ) (_hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
      (_hdev : SKDeviationBound β Cons)
      (_hSK : SKArrayConvergence β) (_hid : ArrayIdentification β q2 Cons)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
      (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
      {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
      (_hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
      (_hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ j,
        cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
      (ι : Type) [Fintype ι] [DecidableEq ι] (T : (Fin p → ι → ι → ℝ) → ℝ)
      (_hT : Continuous T),
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β ι fun σ =>
          T fun j => overlapMatrix (cube (x n j) (s n j)) σ) atTop
        (𝓝 (skArrayLimit β ι fun Q => T fun _ => Q)))
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (hSK : SKArrayConvergence β) (hid : ArrayIdentification β q2 Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
    (hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ j,
      cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
    (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Fin r → (Fin p → ι → ι → ℝ) → ℝ)
    (hT : ∀ j, Continuous (T j)) :
    Tendsto (fun n => kacQuenchedMoment (kacProfile K (R n) (L n)) β r ι fun j σ =>
        T j fun i => overlapMatrix (cube (x n i) (s n i)) σ) atTop
      (𝓝 (skQuenchedLimit β r ι fun j Q => T j fun _ => Q)) := by
  have hT' : Continuous (fun Q : Fin p → Fin r × ι → Fin r × ι → ℝ =>
      ∏ j, T j fun i a b => Q i (j, a) (j, b)) := by
    refine continuous_finsetProd _ fun j _ => (hT j).comp ?_
    fun_prop
  have h := h12a hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev hSK hid L R hR hLR x s hs A₀ hdiam
    (Fin r × ι) _ hT'
  rw [quenched_skQuenchedLimit_eq]
  refine h.congr fun n => ?_
  rw [quenched_kacQuenchedMoment_eq]
  rfl

/-! ## The variance (7) -/

/-- **Theorem 1.2(b)**, (7), from the quenched convergence of Theorem 1.2(b): with one window, the
cases `r = 2` and `r = 1` identify the limits of `E[⟨ψ⟩²]` and `E⟨ψ⟩` as `v₂` and `v₁`, whence
the variance of the Gibbs average converges to `v₂ - v₁²`. -/
theorem thm_1_2_b_variance_proof
    (h12b : ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
      (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
      (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
      (q2 : ℝ) (_hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
      (_hdev : SKDeviationBound β Cons)
      (_hSK : SKArrayConvergence β) (_hid : ArrayIdentification β q2 Cons)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
      (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
      {p : ℕ} (x : ∀ n, Fin p → Torus d (L n)) (s : ℕ → Fin p → ℕ)
      (_hs : ∀ j, Tendsto (fun n => s n j) atTop atTop) (A₀ : ℝ)
      (_hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ j,
        cube (x n j) (s n j) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
      (r : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Fin r → (Fin p → ι → ι → ℝ) → ℝ)
      (_hT : ∀ j, Continuous (T j)),
      Tendsto (fun n => kacQuenchedMoment (kacProfile K (R n) (L n)) β r ι fun j σ =>
          T j fun i => overlapMatrix (cube (x n i) (s n i)) σ) atTop
        (𝓝 (skQuenchedLimit β r ι fun j Q => T j fun _ => Q)))
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (hSK : SKArrayConvergence β) (hid : ArrayIdentification β q2 Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (A₀ : ℝ)
    (hsA : ∀ n, (s n : ℝ) ≤ A₀ * R n ^ (1 + c))
    (μβ : Measure ℝ) [IsProbabilityMeasure μβ] (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (v₁ v₂ : ℝ)
    (hv₁ : Tendsto (fun N : ℕ =>
      skMoment N β (Fin 2) (fun σ => ψ |overlap Finset.univ (σ 0) (σ 1)|)) atTop (𝓝 v₁))
    (hv₂ : Tendsto (fun N : ℕ =>
      skQuenchedMoment N β 2 (Fin 2) (fun _ σ => ψ |overlap Finset.univ (σ 0) (σ 1)|)) atTop
      (𝓝 v₂))
    (hvar : v₂ - v₁ ^ 2 = 1 / 3 * variance ψ μβ) :
    Tendsto (fun n =>
        kacQuenchedMoment (kacProfile K (R n) (L n)) β 2 (Fin 2)
            (fun _ σ => ψ |overlap (cube (x n) (s n)) (σ 0) (σ 1)|) -
          kacMoment (kacProfile K (R n) (L n)) β (Fin 2)
            (fun σ => ψ |overlap (cube (x n) (s n)) (σ 0) (σ 1)|) ^ 2) atTop
      (𝓝 (1 / 3 * variance ψ μβ)) := by
  have hdiam : ∀ n, ∃ x₀ : Torus d (L n), ∀ _j : Fin 1,
      cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ :=
    fun n => ⟨x n, fun _ => quenched_cube_mono (x n) (Nat.le_floor (hsA n))⟩
  have hs' : ∀ _j : Fin 1, Tendsto (fun n => s n) atTop atTop := fun _ => hs
  have hcont : Continuous (fun Q : Fin 1 → Fin 2 → Fin 2 → ℝ => ψ |Q 0 0 1|) := by fun_prop
  have h2 := h12b hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev hSK hid L R hR hLR
    (fun n _ => x n) (fun n _ => s n) hs' A₀ hdiam 2 (Fin 2) (fun _ Q => ψ |Q 0 0 1|)
    (fun _ => hcont)
  have h1 := h12b hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev hSK hid L R hR hLR
    (fun n _ => x n) (fun n _ => s n) hs' A₀ hdiam 1 (Fin 2) (fun _ Q => ψ |Q 0 0 1|)
    (fun _ => hcont)
  have e2 : skQuenchedLimit β 2 (Fin 2) (fun _ Q => ψ |Q 0 1|) = v₂ := hv₂.limUnder_eq
  have e1 : skQuenchedLimit β 1 (Fin 2) (fun _ Q => ψ |Q 0 1|) = v₁ := by
    unfold skQuenchedLimit
    simp only [quenched_skQuenchedMoment_one]
    exact hv₁.limUnder_eq
  simp only [quenched_kacQuenchedMoment_one] at h1
  rw [← hvar]
  refine Tendsto.sub ?_ (Tendsto.pow ?_ 2)
  · rw [← e2]; exact h2
  · rw [← e1]; exact h1

/-! ## Theorem 1.3(b) -/

/-- Kac moments of the spin pattern at reduced sites depend only on the side length. -/
theorem quenched_moment_congr {d : ℕ} (K : (Fin d → ℝ) → ℝ) (ρ β : ℝ) {m : ℕ}
    (A : Fin m → Fin d → ℤ) (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → Fin m → Bool)
    {ℓ₁ ℓ₂ : ℕ} [NeZero ℓ₁] [NeZero ℓ₂] (h : ℓ₁ = ℓ₂) :
    kacMoment (kacProfile K ρ ℓ₁) β ι (spinPattern (fun r => reduceMod d ℓ₁ (A r)) e) =
      kacMoment (kacProfile K ρ ℓ₂) β ι (spinPattern (fun r => reduceMod d ℓ₂ (A r)) e) := by
  subst h
  rfl

/-- **Theorem 1.3(b)** from Theorem 1.3(a): apply Theorem 1.3(a) with no overlap replicas, the
reduced sites, and a window equal to a common cube of side `⌊(2B+1) R_n^{1+c}⌋₊` containing them,
after modifying `L_n` and `R_n` on finitely many terms. -/
theorem thm_1_3_b_proof
    (h13a : ∀ {d : ℕ} (_hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
      (_hK : Admissible d K rK) {β : ℝ} (_hβ : 1 < β) {c : ℝ} (_hc : 0 < c)
      (_hca : c < rateExponent d / 12) (Cβ : ℝ) (_hAL : ALFiniteSizeBound β (skLimit β) Cβ)
      (q2 : ℝ) (_hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
      (_hdev : SKDeviationBound β Cons)
      (law : SpinLaw) (_hid : SpinIdentification β q2 Cons law)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_hR : Tendsto R atTop atTop)
      (_hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
      {m : ℕ} (A : ∀ n, Fin m → Torus d (L n)) (_hA : ∀ n, Function.Injective (A n))
      (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ) (_hs : Tendsto s atTop atTop) (A₀ : ℝ)
      (_hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
        ∀ r, A n r ∈ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊)
      (a b : ℕ) (e : Fin a → Fin m → Bool) (T : (Fin b → Fin b → ℝ) → ℝ) (_hT : Continuous T),
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a ⊕ Fin b) fun σ =>
          spinPattern (A n) e (fun i => σ (Sum.inl i)) *
            T (overlapMatrix (cube (x n) (s n)) fun j => σ (Sum.inr j))) atTop
        (𝓝 (law m a b e T)))
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (law : SpinLaw) (hid : SpinIdentification β q2 Cons law)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    {m : ℕ} (A : Fin m → Fin d → ℤ) (hA : Function.Injective A)
    (a : ℕ) (e : Fin a → Fin m → Bool) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin a)
        (spinPattern (fun r => reduceMod d (L n) (A r)) e)) atTop
      (𝓝 (law m a 0 e fun _ => 1)) := by
  obtain ⟨B, hB⟩ := quenched_bound A
  -- the modified sequences
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ → ℕ, ∀ n, L' n = max (L n) (2 * B + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℕ → ℝ, ∀ n, R' n = max (R n) 1 := ⟨_, fun _ => rfl⟩
  have hL'B : ∀ n, 2 * B + 1 ≤ L' n := fun n => by rw [hL']; exact le_max_right _ _
  have : ∀ n, NeZero (L' n) := fun n => ⟨by have := hL'B n; omega⟩
  have hR'1 : ∀ n, 1 ≤ R' n := fun n => by rw [hR']; exact le_max_right _ _
  -- they agree with the given sequences eventually
  have hev : ∀ᶠ n in atTop, L' n = L n ∧ R' n = R n := by
    filter_upwards [hR.eventually_ge_atTop 1,
      hLR.eventually_ge_atTop ((2 * B + 1 : ℕ) : ℝ)] with n hn1 hnL
    have hpow : 1 ≤ R n ^ (1 + c) := Real.one_le_rpow hn1 (by linarith)
    have hLn : ((2 * B + 1 : ℕ) : ℝ) ≤ L n :=
      hnL.trans (div_le_self (Nat.cast_nonneg _) hpow)
    have hLn' : 2 * B + 1 ≤ L n := by exact_mod_cast hLn
    exact ⟨by rw [hL']; exact max_eq_left hLn', by rw [hR']; exact max_eq_left hn1⟩
  have hRt : Tendsto R' atTop atTop :=
    tendsto_atTop_mono (fun n => by rw [hR']; exact le_max_left _ _) hR
  have hLRt : Tendsto (fun n => (L' n : ℝ) / R' n ^ (1 + c)) atTop atTop :=
    hLR.congr' (hev.mono fun n hn => by simp only [hn.1, hn.2])
  -- the window: a cube of side `⌊(2B+1) R'^{1+c}⌋₊` containing all the reduced sites
  set A₀ : ℝ := ((2 * B + 1 : ℕ) : ℝ) with hA₀
  have hA₀pos : 0 < A₀ := by rw [hA₀]; positivity
  have hfloor : ∀ n, 2 * B + 1 ≤ ⌊A₀ * R' n ^ (1 + c)⌋₊ := fun n =>
    Nat.le_floor (le_mul_of_one_le_right hA₀pos.le
      (Real.one_le_rpow (hR'1 n) (by linarith)))
  have hS : Tendsto (fun n => ⌊A₀ * R' n ^ (1 + c)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (((tendsto_rpow_atTop (by linarith)).comp hRt).const_mul_atTop hA₀pos)
  have hinj : ∀ n, Function.Injective fun r => reduceMod d (L' n) (A r) := fun n =>
    quenched_reduceMod_injective A hA B hB (L' n) (by have := hL'B n; omega)
  have hdiam : ∀ n, ∃ x₀ : Torus d (L' n),
      cube (reduceMod d (L' n) fun _ => -(B : ℤ)) ⌊A₀ * R' n ^ (1 + c)⌋₊ ⊆
        cube x₀ ⌊A₀ * R' n ^ (1 + c)⌋₊ ∧
      ∀ r, reduceMod d (L' n) (A r) ∈ cube x₀ ⌊A₀ * R' n ^ (1 + c)⌋₊ := fun n =>
    ⟨_, subset_rfl, fun r => quenched_mem_cube (L' n) (A r) B _ (hB r) (hfloor n)⟩
  have h := h13a hd hK hβ hc hca Cβ hAL q2 hq2 Cons hdev law hid L' R' hRt hLRt
    (fun n r => reduceMod d (L' n) (A r)) hinj (fun n => reduceMod d (L' n) fun _ => -(B : ℤ))
    (fun n => ⌊A₀ * R' n ^ (1 + c)⌋₊) hS A₀ hdiam a 0 e (fun _ => 1) continuous_const
  have h' : Tendsto (fun n => kacMoment (kacProfile K (R' n) (L' n)) β (Fin a)
      (spinPattern (fun r => reduceMod d (L' n) (A r)) e)) atTop
      (𝓝 (law m a 0 e fun _ => 1)) := by
    refine h.congr fun n => ?_
    simp only [mul_one]
    exact quenched_kacMoment_sumEmpty _ β (Fin a) (Fin 0)
      (spinPattern (fun r => reduceMod d (L' n) (A r)) e)
  refine h'.congr' (hev.mono fun n hn => ?_)
  rw [hn.2]
  exact quenched_moment_congr K (R n) β A (Fin a) e hn.1

end KacSpinGlass
