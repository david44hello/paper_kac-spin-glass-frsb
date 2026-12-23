-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Identification
public import KacSpinGlass.Proofs.ChaosTiling
public import KacSpinGlass.Proofs.Analysis
public import KacSpinGlass.Proofs.Oscillation
public import KacSpinGlass.Proofs.PressureInterpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zero-field local temperature chaos

Along `R_n → ∞`, `L_n / R_n^{1+c} → ∞`, let `t_n = min(⌊√s_n⌋, ⌊√R_n⌋)` and `D_n` the cube of side
`t_n` at the origin.

1. At each temperature the Kac systems satisfy the finite-volume inputs on `D_n`: the energy
   identity, cavity synchronization and deviation suppression on the macroblock of side
   `⌊R_n^{1+c}⌋` transfer to `D_n ⊂ D_0` through the synchronization of local monomials.
2. The coupling profile is flat across `D_n`: `∑_y |J(w-y) - J(x-y)| ≤ ω_{t_n}(J) ≤ C t_n / R_n`.
3. The identification step then gives `E⟨R_{D_n}(σ, τ)²⟩ → 0`.
4. A window of side `s_n` is tiled by translates of `D_n`; by Jensen's inequality and translation
   invariance, `E⟨R_{C_n}²⟩ ≤ 2 E⟨R_{D_n}²⟩ + 8 (d t_n / s_n)² → 0`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Elementary limits -/

/-- If `u_n → q`, `v_n → 0` and `|w_n - u_n| ≤ ε + v_n/ε` for every `ε > 0`, then `w_n → q`. -/
theorem chaos_tendsto_of_close {u v w : ℕ → ℝ} {q : ℝ} (hu : Tendsto u atTop (𝓝 q))
    (hv : Tendsto v atTop (𝓝 0)) (h : ∀ ε : ℝ, 0 < ε → ∀ n, |w n - u n| ≤ ε + v n / ε) :
    Tendsto w atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop] at hu hv ⊢
  intro e he
  obtain ⟨N1, hN1⟩ := hu (e / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := hv (e ^ 2 / 9) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_of_max_le_left hn)
  have h2 := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 := h (e / 3) (by positivity) n
  have h4 : v n / (e / 3) < e / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (abs_lt.mp h2).2
    rw [sub_zero] at this
    nlinarith
  calc |w n - q| ≤ |w n - u n| + |u n - q| := abs_sub_le _ _ _
    _ < e := by linarith

/-! ## Deviation events on nested windows -/

theorem chaos_deviation_nonneg {S : Type} (D : Finset S) (κ : Construction) (η δ : ℝ)
    (σ : Fin κ.ℓ → S → Bool) : 0 ≤ deviation D κ η δ σ := by
  unfold deviation
  split_ifs <;> norm_num

theorem chaos_one_le_inv_mul_sq {η u : ℝ} (hη : 0 < η) (h : η ≤ |u|) : 1 ≤ (η ^ 2)⁻¹ * u ^ 2 := by
  rw [inv_mul_eq_div, one_le_div (by positivity)]
  calc η ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ hη.le h 2
    _ = u ^ 2 := sq_abs u

/-- `E_D(η, δ) ⊆ E_{D'}(2η, δ/2) ∪ {some overlap moved by ≥ η} ∪ {the monomial average moved by
≥ δ/2}`, with Markov's inequality for the last two events. -/
theorem chaos_deviation_le {S : Type} (D D' : Finset S) (κ : Construction) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (σ : Fin κ.ℓ → S → Bool) :
    deviation D κ η δ σ ≤ deviation D' κ (2 * η) (δ / 2) σ +
      ∑ a, ∑ b, (η ^ 2)⁻¹ * (overlap D (σ a) (σ b) - overlap D' (σ a) (σ b)) ^ 2 +
      ((δ / 2) ^ 2)⁻¹ * (monomialAvg D κ σ - monomialAvg D' κ σ) ^ 2 := by
  set Rd := fun a b => overlap D (σ a) (σ b) - overlap D' (σ a) (σ b) with hRd
  have hterm : ∀ a b, 0 ≤ (η ^ 2)⁻¹ * Rd a b ^ 2 := fun a b => by positivity
  have hsum : 0 ≤ ∑ a, ∑ b, (η ^ 2)⁻¹ * Rd a b ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm a b
  have hlast : 0 ≤ ((δ / 2) ^ 2)⁻¹ * (monomialAvg D κ σ - monomialAvg D' κ σ) ^ 2 := by
    positivity
  have hdev' := chaos_deviation_nonneg D' κ (2 * η) (δ / 2) σ
  by_cases hE : (∀ a b : Fin κ.ℓ, a < b → |overlap D (σ a) (σ b) - κ.M a b| < η) ∧
      δ < |monomialAvg D κ σ - κ.c|
  · have hval : deviation D κ η δ σ = 1 := by
      unfold deviation
      exact ite_eq_left_of_eq_true 1 0 (eq_true hE)
    rw [hval]
    by_cases hR : ∃ a b, η ≤ |Rd a b|
    · obtain ⟨a, b, hab⟩ := hR
      have h1 := chaos_one_le_inv_mul_sq hη hab
      have h2 : (η ^ 2)⁻¹ * Rd a b ^ 2 ≤ ∑ a, ∑ b, (η ^ 2)⁻¹ * Rd a b ^ 2 :=
        (Finset.single_le_sum (f := fun b => (η ^ 2)⁻¹ * Rd a b ^ 2)
          (fun b _ => hterm a b) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, (η ^ 2)⁻¹ * Rd a b ^ 2)
            (fun a _ => Finset.sum_nonneg fun b _ => hterm a b) (Finset.mem_univ a))
      linarith
    · push Not at hR
      by_cases hA : δ / 2 ≤ |monomialAvg D κ σ - monomialAvg D' κ σ|
      · have h1 := chaos_one_le_inv_mul_sq (by positivity : (0 : ℝ) < δ / 2) hA
        linarith
      · push Not at hA
        have hE' : (∀ a b : Fin κ.ℓ, a < b → |overlap D' (σ a) (σ b) - κ.M a b| < 2 * η) ∧
            δ / 2 < |monomialAvg D' κ σ - κ.c| := by
          constructor
          · intro a b hab
            have h1 := hE.1 a b hab
            have h2 := hR a b
            rw [hRd, abs_sub_comm] at h2
            calc |overlap D' (σ a) (σ b) - κ.M a b|
                ≤ |overlap D' (σ a) (σ b) - overlap D (σ a) (σ b)| +
                    |overlap D (σ a) (σ b) - κ.M a b| := abs_sub_le _ _ _
              _ < 2 * η := by linarith
          · have h1 := hE.2
            have h2 := abs_sub_le (monomialAvg D κ σ) (monomialAvg D' κ σ) κ.c
            linarith
        have hval' : deviation D' κ (2 * η) (δ / 2) σ = 1 := by
          unfold deviation
          exact ite_eq_left_of_eq_true 1 0 (eq_true hE')
        linarith
  · have hval : deviation D κ η δ σ = 0 := by
      unfold deviation
      exact ite_eq_right_of_eq_false 1 0 (eq_false hE)
    rw [hval]
    linarith

/-! ## The finite-volume inputs on small cubes -/

section Inputs

variable {d : ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]

/-- The finite-volume inputs on the cubes `D_n` of side `t_n` from those on the macroblocks of
side `W_n ≥ t_n`, given the synchronization of local monomials between the two windows. -/
theorem chaos_localInputs (hd : 1 ≤ d) (J : ∀ n, Torus d (L n) → ℝ) {β q2 : ℝ}
    {Cons : Set Construction} (t W : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (htW : ∀ n, t n ≤ W n) (htL : ∀ n, t n ≤ L n)
    (hprof : ∀ᶠ n in atTop, IsCouplingProfile (J n) ∧ IsPosSemidefKernel (J n))
    (hrange : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, J n z ≤ ε)
    (hW : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube 0 (W n),
      kacMoment (J n) β (Fin 2) (fun σ =>
        (jOverlap (J n) (σ 0) (σ 1) x - overlap (cube 0 (W n)) (σ 0) (σ 1)) ^ 2) ≤ ε)
    (h34 : ∀ {k : ℕ} (f : (Fin k → Bool) → ℝ), (∀ v, |f v| ≤ 1) →
      Tendsto (fun n => kacMoment (J n) β (Fin k) fun σ =>
        (siteAvg (cube 0 (t n)) f σ - siteAvg (cube 0 (W n)) f σ) ^ 2) atTop (𝓝 0))
    (h41 : ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      Tendsto (fun n => kacMoment (J n) β (Fin κ.ℓ) (deviation (cube 0 (W n)) κ η δ)) atTop
        (𝓝 0))
    (h42 : Tendsto (fun n => kacMoment (J n) β (Fin 2) fun σ =>
      overlap (cube 0 (W n)) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2)) :
    LocalInputs β q2 Cons J (fun n => cube 0 (t n)) := by
  have hpair : ∀ {k : ℕ} (a b : Fin k), Tendsto (fun n => kacMoment (J n) β (Fin k) fun σ =>
      (overlap (cube 0 (t n)) (σ a) (σ b) - overlap (cube 0 (W n)) (σ a) (σ b)) ^ 2) atTop
      (𝓝 0) := fun a b => h34 (fun v => spin (v a) * spin (v b)) fun _ => chaos_abs_spin_mul_le _ _
  refine ⟨hprof, hrange, ?_, ?_, ?_, ?_⟩
  · -- window
    have hpow : Tendsto (fun n => ((t n : ℝ)) ^ d) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp (tendsto_natCast_atTop_atTop.comp ht)
    refine hpow.congr fun n => ?_
    simp only [chaos_card_cube 0 (htL n)]
    push_cast
    rfl
  · -- energy
    refine chaos_tendsto_of_close h42 (hpair (k := 2) 0 1) fun ε hε n => ?_
    exact chaos_km_sq_sub_le (J n) β (Fin 2) _ _ (fun σ => chaos_abs_overlap_le _ _ _)
      (fun σ => chaos_abs_overlap_le _ _ _) hε
  · -- cavity
    intro ε hε
    filter_upwards [hW (ε / 4) (by positivity),
      (hpair (k := 2) 0 1).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4
          by positivity))] with n hn hn2
    intro x hx
    have hxW : x ∈ cube 0 (W n) := chaos_cube_subset (htW n) hx
    have h1 := hn x hxW
    have hpt : ∀ σ : Fin 2 → Torus d (L n) → Bool,
        (∑ y, J n (x - y) * (spin (σ 0 y) * spin (σ 1 y)) - overlap (cube 0 (t n)) (σ 0) (σ 1)) ^ 2
          ≤ 2 * (jOverlap (J n) (σ 0) (σ 1) x - overlap (cube 0 (W n)) (σ 0) (σ 1)) ^ 2 +
            2 * (overlap (cube 0 (t n)) (σ 0) (σ 1) - overlap (cube 0 (W n)) (σ 0) (σ 1)) ^ 2 := by
      intro σ
      have e : ∑ y, J n (x - y) * (spin (σ 0 y) * spin (σ 1 y)) = jOverlap (J n) (σ 0) (σ 1) x :=
        rfl
      rw [e]
      nlinarith [sq_nonneg (jOverlap (J n) (σ 0) (σ 1) x - overlap (cube 0 (W n)) (σ 0) (σ 1) +
        (overlap (cube 0 (t n)) (σ 0) (σ 1) - overlap (cube 0 (W n)) (σ 0) (σ 1)))]
    refine (chaos_km_mono (J n) β (Fin 2) hpt).trans ?_
    rw [chaos_km_add, chaos_km_const_mul, chaos_km_const_mul]
    linarith
  · -- deviation
    intro κ hκ δ hδ
    obtain ⟨η₀, hη₀, hdev⟩ := h41 κ hκ (δ / 2) (by positivity)
    refine ⟨η₀ / 2, by positivity, fun η hη => ?_⟩
    have hη0 : 0 < η := hη.1
    have hD0 := hdev (2 * η) ⟨by linarith, by linarith [hη.2]⟩
    set M : ℝ := ∑ v, |κ.P0 v| + 1 with hMdef
    have hM : 0 < M := by positivity
    have hfM : ∀ v, |κ.P0 v / M| ≤ 1 := by
      intro v
      rw [abs_div, abs_of_pos hM, div_le_one hM]
      have := Finset.single_le_sum (f := fun v => |κ.P0 v|) (fun v _ => abs_nonneg _)
        (Finset.mem_univ v)
      linarith
    have hmono : Tendsto (fun n => kacMoment (J n) β (Fin κ.ℓ) fun σ =>
        (monomialAvg (cube 0 (t n)) κ σ - monomialAvg (cube 0 (W n)) κ σ) ^ 2) atTop (𝓝 0) := by
      have h := (h34 (fun v => κ.P0 v / M) hfM).const_mul (M ^ 2)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      rw [← chaos_km_const_mul]
      congr 1
      funext σ
      unfold siteAvg monomialAvg
      simp only [← Finset.sum_div]
      field_simp
    have hlim : Tendsto (fun n =>
        kacMoment (J n) β (Fin κ.ℓ) (deviation (cube 0 (W n)) κ (2 * η) (δ / 2)) +
        ∑ a, ∑ b, (η ^ 2)⁻¹ * kacMoment (J n) β (Fin κ.ℓ) (fun σ =>
          (overlap (cube 0 (t n)) (σ a) (σ b) - overlap (cube 0 (W n)) (σ a) (σ b)) ^ 2) +
        ((δ / 2) ^ 2)⁻¹ * kacMoment (J n) β (Fin κ.ℓ) (fun σ =>
          (monomialAvg (cube 0 (t n)) κ σ - monomialAvg (cube 0 (W n)) κ σ) ^ 2)) atTop
        (𝓝 0) := by
      have hs : Tendsto (fun n => ∑ a, ∑ b, (η ^ 2)⁻¹ * kacMoment (J n) β (Fin κ.ℓ) (fun σ =>
          (overlap (cube 0 (t n)) (σ a) (σ b) - overlap (cube 0 (W n)) (σ a) (σ b)) ^ 2))
          atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Fin κ.ℓ)) fun a _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin κ.ℓ)) fun b _ =>
            (hpair a b).const_mul (η ^ 2)⁻¹
        simpa using this
      simpa using (hD0.add hs).add (hmono.const_mul ((δ / 2) ^ 2)⁻¹)
    refine squeeze_zero (fun n => chaos_km_nonneg _ _ _ fun σ => chaos_deviation_nonneg _ _ _ _ σ)
      (fun n => ?_) hlim
    refine (chaos_km_mono (J n) β (Fin κ.ℓ) fun σ =>
      chaos_deviation_le (cube 0 (t n)) (cube 0 (W n)) κ hη0 hδ σ).trans_eq ?_
    rw [chaos_km_add, chaos_km_add, chaos_km_const_mul, chaos_km_sum]
    simp only [chaos_km_sum, chaos_km_const_mul]

end Inputs

/-! ## Oscillation, smallness and flatness of a coupling profile -/

section Profile

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
theorem chaos_oscTorus_nonneg (J : Torus d L → ℝ) (ρ : ℕ) (x : Torus d L) : 0 ≤ oscTorus J ρ x :=
  (abs_nonneg _).trans
    (Finset.le_sup' (fun z => |J (x + reduceMod d L z) - J x|) (zero_mem_latticeBox d ρ))

theorem chaos_omegaTorus_nonneg (J : Torus d L → ℝ) (ρ : ℕ) : 0 ≤ omegaTorus J ρ :=
  Finset.sum_nonneg fun x _ => chaos_oscTorus_nonneg J ρ x

omit [NeZero L] in
theorem chaos_osc_le (J : Torus d L → ℝ) {ρ : ℕ} (x : Torus d L) {z : Fin d → ℤ}
    (hz : z ∈ latticeBox d ρ) : |J (x + reduceMod d L z) - J x| ≤ oscTorus J ρ x :=
  Finset.le_sup' (fun z => |J (x + reduceMod d L z) - J x|) hz

theorem chaos_oscTorus_le_omega (J : Torus d L → ℝ) (ρ : ℕ) (x : Torus d L) :
    oscTorus J ρ x ≤ omegaTorus J ρ :=
  Finset.single_le_sum (f := fun x => oscTorus J ρ x) (fun y _ => chaos_oscTorus_nonneg J ρ y)
    (Finset.mem_univ x)

omit [NeZero L] in
theorem chaos_reduceMod_natCast {ρ : ℕ} (a : Fin d → Fin ρ) :
    reduceMod d L (fun i => ((a i : ℕ) : ℤ)) = fun i => ((a i : ℕ) : ZMod L) := by
  funext i
  simp [reduceMod]

theorem chaos_natCast_mem_latticeBox {ρ : ℕ} (a : Fin d → Fin ρ) :
    (fun i => ((a i : ℕ) : ℤ)) ∈ latticeBox d ρ := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have := (a i).2
  constructor <;> omega

/-- A coupling profile is small when its oscillation is small: `J(x) ≤ ρ^{-d} + ω_ρ(J)` for
`1 ≤ ρ ≤ L`. -/
theorem chaos_profile_le (J : Torus d L → ℝ) (hJ : IsCouplingProfile J) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (hρL : ρ ≤ L) (x : Torus d L) : J x ≤ ((ρ : ℝ) ^ d)⁻¹ + omegaTorus J ρ := by
  have hpt : ∀ a : Fin d → Fin ρ,
      J x ≤ J (x + fun i => ((a i : ℕ) : ZMod L)) + omegaTorus J ρ := by
    intro a
    have h1 := chaos_osc_le J x (chaos_natCast_mem_latticeBox a)
    rw [chaos_reduceMod_natCast] at h1
    have h2 := chaos_oscTorus_le_omega J ρ x
    have h3 := neg_abs_le (J (x + fun i => ((a i : ℕ) : ZMod L)) - J x)
    linarith
  have hpos : (0 : ℝ) < (ρ : ℝ) ^ d := pow_pos (by exact_mod_cast hρ) d
  have hsum : ((ρ : ℝ) ^ d) * J x ≤ 1 + ((ρ : ℝ) ^ d) * omegaTorus J ρ := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin d → Fin ρ))) => hpt a
    rw [Finset.sum_add_distrib, ← chaos_sum_cube x hρL] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : ∑ u ∈ cube x ρ, J u ≤ ∑ u, J u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hJ.1 u
    rw [hJ.2.2] at h2
    push_cast at h1
    linarith
  have h : J x ≤ (1 + (ρ : ℝ) ^ d * omegaTorus J ρ) / (ρ : ℝ) ^ d := by
    rw [le_div_iff₀ hpos]
    linarith
  rwa [add_div, mul_div_cancel_left₀ _ hpos.ne', one_div] at h

/-- Flatness across a cube: `∑_y |J(w-y) - J(x-y)| ≤ ω_t(J)` for `w, x` in a cube of side `t`. -/
theorem chaos_flat (J : Torus d L → ℝ) {t : ℕ} {w x : Torus d L} (hw : w ∈ cube 0 t)
    (hx : x ∈ cube 0 t) : ∑ y, |J (w - y) - J (x - y)| ≤ omegaTorus J t := by
  simp only [cube, Finset.mem_image, Finset.mem_univ, true_and] at hw hx
  obtain ⟨a, rfl⟩ := hw
  obtain ⟨b, rfl⟩ := hx
  set z : Fin d → ℤ := fun i => ((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ) with hzdef
  have hz : z ∈ latticeBox d t := by
    simp only [hzdef, latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := (a i).2
    have := (b i).2
    constructor <;> omega
  have hred : reduceMod d L z =
      (fun i => ((a i : ℕ) : ZMod L)) - fun i => ((b i : ℕ) : ZMod L) := by
    funext i
    simp [hzdef, reduceMod]
  have hpt : ∀ y, |J ((0 + fun i => ((a i : ℕ) : ZMod L)) - y) -
      J ((0 + fun i => ((b i : ℕ) : ZMod L)) - y)| ≤
        oscTorus J t ((0 + fun i => ((b i : ℕ) : ZMod L)) - y) := by
    intro y
    have h := chaos_osc_le J ((0 + fun i => ((b i : ℕ) : ZMod L)) - y) hz
    rw [hred] at h
    have e : (0 + fun i => ((a i : ℕ) : ZMod L)) - y = (0 + fun i => ((b i : ℕ) : ZMod L)) - y +
        ((fun i => ((a i : ℕ) : ZMod L)) - fun i => ((b i : ℕ) : ZMod L)) := by abel
    rw [e]
    exact h
  calc _ ≤ ∑ y, oscTorus J t ((0 + fun i => ((b i : ℕ) : ZMod L)) - y) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ u, oscTorus J t u := Fintype.sum_equiv (Equiv.subLeft _) _ _ fun y => rfl
    _ = omegaTorus J t := rfl

end Profile

/-! ## The Kac profile along the sequence -/

section KacSequence

variable {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}

theorem chaos_kac_profile (hK : Admissible d K rK) (L : ℕ → ℕ) [∀ n, NeZero (L n)] {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, IsCouplingProfile (kacProfile K (R n) (L n)) ∧
      IsPosSemidefKernel (kacProfile K (R n) (L n)) := by
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  obtain ⟨hZ, hpsd, _⟩ := lemma_2_1_psd_proof hK hn (L n)
  exact ⟨sec_1_1_kacProfile_coupling_proof hK hn ((pow_pos hn d).trans_le hZ) (L n), hpsd⟩

/-- `ω_{t_n}(J_{R_n, L_n}) → 0` when `t_n ≤ √R_n`, by the oscillation bound for the Kac profile. -/
theorem chaos_kac_omega (hK : Admissible d K rK) (L : ℕ → ℕ) [∀ n, NeZero (L n)] {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (t : ℕ → ℕ) (htR : ∀ n, (t n : ℝ) ≤ √(R n)) :
    Tendsto (fun n => omegaTorus (kacProfile K (R n) (L n)) (t n)) atTop (𝓝 0) := by
  obtain ⟨Lip, hLip⟩ := hK.exists_lipschitz
  set C : ℝ := 2 * (2 * rK + 3) ^ d * Lip with hC
  have hlim : Tendsto (fun n => |C| * (√(R n))⁻¹) atTop (𝓝 0) := by
    have := ((Real.tendsto_sqrt_atTop.comp hR).inv_tendsto_atTop).const_mul |C|
    rw [mul_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun n => chaos_omegaTorus_nonneg _ _) ?_ hlim
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  have hR0 : 0 < R n := by linarith
  obtain ⟨hZ, -, -⟩ := lemma_2_1_psd_proof hK hR0 (L n)
  have hZ' : R n ^ d / 2 ≤ latticeMass K (R n) := by
    have := pow_nonneg hR0.le d
    linarith
  have hsq : √(R n) ≤ R n :=
    (Real.sqrt_le_sqrt (by nlinarith : R n ≤ R n ^ 2)).trans_eq (Real.sqrt_sq hR0.le)
  obtain ⟨h1, h2⟩ := lemma_2_5_proof hK Lip hLip hn hZ' (t n) ((htR n).trans hsq) (L n)
  calc omegaTorus (kacProfile K (R n) (L n)) (t n) ≤ C * (t n) / R n := h1.trans h2
    _ ≤ |C| * (t n) / R n := by gcongr; exact le_abs_self C
    _ ≤ |C| * √(R n) / R n := by gcongr; exact htR n
    _ = |C| * (√(R n))⁻¹ := by rw [mul_div_assoc, Real.sqrt_div_self', one_div]

end KacSequence

/-! ## Windows of arbitrary side at two temperatures -/

section Windows

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
theorem chaos_tile_overlap_sq_le {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) (hsL : s ≤ L)
    (σ τ : Torus d L → Bool) :
    overlap (cube 0 s) σ τ ^ 2 ≤
      2 * ((((s / t : ℕ) : ℝ) ^ d)⁻¹ * ∑ j : Fin d → Fin (s / t),
        overlap (cube (fun i => ((t * (j i : ℕ) : ℕ) : ZMod L)) t) σ τ ^ 2) +
      8 * ((d : ℝ) * t / s) ^ 2 :=
  chaos_tile_sq_le ht hts hsL _ fun _ => chaos_abs_spin_mul_le _ _

theorem chaos_kc_translate_cube (J : Torus d L → ℝ) (β₁ β₂ : ℝ)
    (hT : ∀ (f : (Torus d L → Bool) → (Torus d L → Bool) → ℝ) (v : Torus d L),
      kacCrossMoment J β₁ β₂ (fun σ τ => f (fun x => σ (x + v)) (fun x => τ (x + v))) =
        kacCrossMoment J β₁ β₂ f)
    (v : Torus d L) (s : ℕ) :
    kacCrossMoment J β₁ β₂ (fun σ τ => overlap (cube v s) σ τ ^ 2) =
      kacCrossMoment J β₁ β₂ (fun σ τ => overlap (cube 0 s) σ τ ^ 2) := by
  rw [← hT (fun σ τ => overlap (cube 0 s) σ τ ^ 2) v]
  simp only [chaos_overlap_translate v s]

/-- `E⟨R_C(σ,τ)²⟩ ≤ 2 E⟨R_D(σ,τ)²⟩ + 8 (d t / s)²` for a cube `C` of side `s` and the cube `D` of
side `t` at the origin, by tiling, Jensen's inequality and translation invariance. -/
theorem chaos_cross_window_le (J : Torus d L → ℝ) (β₁ β₂ : ℝ)
    (hT : ∀ (f : (Torus d L → Bool) → (Torus d L → Bool) → ℝ) (v : Torus d L),
      kacCrossMoment J β₁ β₂ (fun σ τ => f (fun x => σ (x + v)) (fun x => τ (x + v))) =
        kacCrossMoment J β₁ β₂ f)
    {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) (hsL : s ≤ L) (x : Torus d L) :
    kacCrossMoment J β₁ β₂ (fun σ τ => overlap (cube x s) σ τ ^ 2) ≤
      2 * kacCrossMoment J β₁ β₂ (fun σ τ => overlap (cube 0 t) σ τ ^ 2) +
        8 * ((d : ℝ) * t / s) ^ 2 := by
  rw [chaos_kc_translate_cube J β₁ β₂ hT x s]
  have hp : (0 : ℝ) < ((s / t : ℕ) : ℝ) ^ d :=
    pow_pos (by exact_mod_cast Nat.div_pos hts (by omega)) d
  refine (chaos_kc_mono J β₁ β₂ fun σ τ => chaos_tile_overlap_sq_le ht hts hsL σ τ).trans_eq ?_
  rw [chaos_kc_add, chaos_kc_const_mul, chaos_kc_const_mul, chaos_kc_sum, chaos_kc_const]
  simp only [chaos_kc_translate_cube J β₁ β₂ hT _ t, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [inv_mul_cancel_left₀ hp.ne']

end Windows

/-! ## Zero-field local temperature chaos -/

/-- **Zero-field local temperature chaos**, from the translation invariance of the
two-temperature Gibbs averages and the single-temperature inputs: super-range synchronization on
macroblocks (`hW`), synchronization of local monomials (`h34`), macroblock deviation suppression
(`h41`) and the energy identity (`h42`). The distinctness `β₁ ≠ β₂` enters only through the
identification step `hid`. -/
theorem thm_1_4_proof
    (hTc : ∀ {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ) (β₁ β₂ : ℝ)
      (f : (Λ → Bool) → (Λ → Bool) → ℝ) (v : Λ),
      kacCrossMoment J β₁ β₂ (fun σ τ => f (fun x => σ (x + v)) (fun x => τ (x + v))) =
        kacCrossMoment J β₁ β₂ f)
    (hW : ∀ {d : ℕ} (_ : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (_ : Admissible d K rK) {β : ℝ}
      (_ : 1 < β) {c : ℝ} (_ : 0 < c) (_ : c < rateExponent d / 12) (Cβ : ℝ)
      (_ : ALFiniteSizeBound β (skLimit β) Cβ) (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ)
      (_ : Tendsto R atTop atTop)
      (_ : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_ : 0 < A₀)
      (x₀ : ∀ n, Torus d (L n)),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊,
        kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
          (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
            overlap (cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε)
    (h34 : ∀ {d : ℕ} (_ : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (_ : Admissible d K rK) {β : ℝ}
      (_ : 1 < β) {c : ℝ} (_ : 0 < c) (_ : c < rateExponent d / 12) (Cβ : ℝ)
      (_ : ALFiniteSizeBound β (skLimit β) Cβ)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_ : Tendsto R atTop atTop)
      (_ : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ)
      {k : ℕ} (f : (Fin k → Bool) → ℝ) (_ : ∀ v, |f v| ≤ 1)
      (x x' : ∀ n, Torus d (L n)) (s s' : ℕ → ℕ) (_ : Tendsto s atTop atTop)
      (_ : Tendsto s' atTop atTop)
      (_ : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
        cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊),
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
        (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0))
    (h41 : ∀ {d : ℕ} (_ : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (_ : Admissible d K rK) {β : ℝ}
      (_ : 1 < β) {c : ℝ} (_ : 0 < c) (_ : c < rateExponent d / 12) (Cβ : ℝ)
      (_ : ALFiniteSizeBound β (skLimit β) Cβ)
      (Cons : Set Construction) (_ : SKDeviationBound β Cons)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_ : Tendsto R atTop atTop)
      (_ : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_ : 0 < A₀),
      ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
        Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
          (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ)) atTop (𝓝 0))
    (h42 : ∀ {d : ℕ} (_ : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (_ : Admissible d K rK) {β : ℝ}
      (_ : 1 < β) {c : ℝ} (_ : 0 < c) (_ : c < rateExponent d / 12) (Cβ : ℝ)
      (_ : ALFiniteSizeBound β (skLimit β) Cβ)
      (q2 : ℝ) (_ : HasDerivAt skLimit (β / 2 * (1 - q2)) β)
      (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (_ : Tendsto R atTop atTop)
      (_ : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (_ : 0 < A₀),
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2) fun σ =>
        overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2))
    {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) (hne : β₁ ≠ β₂)
    {c : ℝ} (hc : 0 < c) (hca : c < rateExponent d / 12)
    (C₁ C₂ : ℝ) (hAL₁ : ALFiniteSizeBound β₁ (skLimit β₁) C₁)
    (hAL₂ : ALFiniteSizeBound β₂ (skLimit β₂) C₂)
    (q2₁ q2₂ : ℝ) (hq2₁ : HasDerivAt skLimit (β₁ / 2 * (1 - q2₁)) β₁)
    (hq2₂ : HasDerivAt skLimit (β₂ / 2 * (1 - q2₂)) β₂) (Cons₁ Cons₂ : Set Construction)
    (hdev₁ : SKDeviationBound β₁ Cons₁) (hdev₂ : SKDeviationBound β₂ Cons₂)
    (hid : ChaosIdentification β₁ β₂ q2₁ q2₂ Cons₁ Cons₂)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop)
    (x : ∀ n, Torus d (L n)) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hsL : ∀ n, s n ≤ L n) :
    Tendsto (fun n => kacCrossMoment (kacProfile K (R n) (L n)) β₁ β₂ fun σ τ =>
        overlap (cube (x n) (s n)) σ τ ^ 2) atTop (𝓝 0) := by
  -- the small cubes `D_n` of side `t_n` and the macroblocks of side `W_n`
  let t : ℕ → ℕ := fun n => min ⌊√(s n : ℝ)⌋₊ ⌊√(R n)⌋₊
  let W : ℕ → ℕ := fun n => ⌊1 * R n ^ (1 + c)⌋₊
  have htR : ∀ n, (t n : ℝ) ≤ √(R n) := fun n =>
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hts : ∀ n, (t n : ℝ) ≤ √(s n : ℝ) := fun n =>
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have ht : Tendsto t atTop atTop := by
    have h1 : Tendsto (fun n => ⌊√(s n : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs))
    have h2 : Tendsto (fun n => ⌊√(R n)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp hR)
    exact tendsto_atTop.2 fun b =>
      ((tendsto_atTop.1 h1 b).and (tendsto_atTop.1 h2 b)).mono fun n h => le_min h.1 h.2
  have htsN : ∀ n, t n ≤ s n := by
    intro n
    have h1 : (t n : ℝ) ^ 2 ≤ s n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hts n) 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
    have h2 : t n ^ 2 ≤ s n := by exact_mod_cast h1
    exact (Nat.le_self_pow two_ne_zero _).trans h2
  have htL : ∀ n, t n ≤ L n := fun n => (htsN n).trans (hsL n)
  have htW : ∀ n, t n ≤ W n := by
    intro n
    by_cases hR1 : 1 ≤ R n
    · apply Nat.le_floor
      have hsq : √(R n) ≤ R n :=
        (Real.sqrt_le_sqrt (by nlinarith : R n ≤ R n ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
      have hpow : R n ≤ R n ^ (1 + c) := by
        calc R n = R n ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ R n ^ (1 + c) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      rw [one_mul]
      linarith [htR n]
    · push Not at hR1
      have h1 : (t n : ℝ) < 1 :=
        (htR n).trans_lt (by rw [Real.sqrt_lt' one_pos]; linarith)
      have h2 : t n = 0 := by
        have : t n < 1 := by exact_mod_cast h1
        omega
      rw [h2]
      exact Nat.zero_le _
  have hWt : Tendsto W atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + c)).comp hR).const_mul_atTop one_pos)
  have hrat : Tendsto (fun n => (t n : ℝ) / s n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (√(s n : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs)).inv_tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
    filter_upwards [hs.eventually_ge_atTop 1] with n hn
    have hs0 : (0 : ℝ) < s n := by exact_mod_cast hn
    calc (t n : ℝ) / s n ≤ √(s n : ℝ) / s n := div_le_div_of_nonneg_right (hts n) hs0.le
      _ = (√(s n : ℝ))⁻¹ := by rw [Real.sqrt_div_self', one_div]
  -- the coupling profile: positivity, smallness, flatness across `D_n`
  have hprof := chaos_kac_profile hK L hR
  have hω := chaos_kac_omega hK L hR t htR
  have hrange : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, kacProfile K (R n) (L n) z ≤ ε := by
    intro ε hε
    have h1 : Tendsto (fun n => ((t n : ℝ) ^ d)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by omega)).comp (tendsto_natCast_atTop_atTop.comp ht)).inv_tendsto_atTop
    have h2 := h1.add hω
    rw [add_zero] at h2
    filter_upwards [hprof, ht.eventually_ge_atTop 1, h2.eventually (gt_mem_nhds hε)]
      with n hn ht1 hn3
    intro z
    exact (chaos_profile_le _ hn.1 ht1 (htL n) z).trans hn3.le
  have hflat : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ cube 0 (t n), ∀ y ∈ cube 0 (t n),
      ∑ z, |kacProfile K (R n) (L n) (w - z) - kacProfile K (R n) (L n) (y - z)| ≤ ε := by
    intro ε hε
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn w hw y hy
    exact (chaos_flat _ hw hy).trans hn.le
  -- the finite-volume inputs on `D_n` at each temperature
  have LI : ∀ {β : ℝ} (_ : 1 < β) (Cβ : ℝ) (_ : ALFiniteSizeBound β (skLimit β) Cβ) (q2 : ℝ)
      (_ : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
      (_ : SKDeviationBound β Cons),
      LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n)) (fun n => cube 0 (t n)) := by
    intro β hβ Cβ hAL q2 hq2 Cons hdev
    exact chaos_localInputs hd (fun n => kacProfile K (R n) (L n)) t W ht htW htL hprof hrange
      (hW hd hK hβ hc hca Cβ hAL L R hR hLR 1 one_pos fun _ => 0)
      (fun f hf => h34 hd hK hβ hc hca Cβ hAL L R hR hLR 1 f hf (fun _ => 0) (fun _ => 0)
        t W ht hWt fun n => ⟨0, chaos_cube_subset (htW n), subset_rfl⟩)
      (h41 hd hK hβ hc hca Cβ hAL Cons hdev L R hR hLR 1 one_pos)
      (h42 hd hK hβ hc hca Cβ hAL q2 hq2 L R hR hLR 1 one_pos)
  -- the identification step on `D_n`
  have hD := hid (fun n => Torus d (L n)) (fun n => kacProfile K (R n) (L n))
    (fun n => cube 0 (t n)) (LI hβ₁ C₁ hAL₁ q2₁ hq2₁ Cons₁ hdev₁)
    (LI hβ₂ C₂ hAL₂ q2₂ hq2₂ Cons₂ hdev₂) hflat
  -- windows of side `s_n`
  have h8t : Tendsto (fun n => 8 * ((d : ℝ) * t n / s n) ^ 2) atTop (𝓝 0) := by
    have h := ((hrat.const_mul (d : ℝ)).pow 2).const_mul 8
    rw [mul_zero, zero_pow two_ne_zero, mul_zero] at h
    refine h.congr fun n => ?_
    ring
  have hlim := (hD.const_mul 2).add h8t
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => chaos_kc_nonneg _ _ _ fun σ τ => sq_nonneg _)
    ?_ hlim
  filter_upwards [ht.eventually_ge_atTop 1] with n hn
  have hT := fun f v => hTc (kacProfile K (R n) (L n)) β₁ β₂ f v
  have h := chaos_cross_window_le (kacProfile K (R n) (L n)) β₁ β₂ hT hn (htsN n) (hsL n) (x n)
  exact h

end KacSpinGlass
