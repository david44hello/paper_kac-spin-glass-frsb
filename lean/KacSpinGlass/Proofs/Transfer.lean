-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferCover

/-!
# Suppression of deviations on a regular macroblock

The joint partition function is tilted by the number of deviating
blocks times the SK exponential rate and the block volume. The resulting
estimate uses the pressure convergence and the large-window cavity
bound. No concentration bound on a constrained partition function is
needed.
-/

@[expose] public section

namespace KacSpinGlass
open Filter Topology

namespace Transfer
open Spatial

/-- The choice of the error tolerance precedes the choice of construction. -/
theorem uniform {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) {Cβ : ℝ} (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (ℓ : ℕ) (C c₀ : ℝ) (hc₀ : 0 < c₀) (M₀ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ κ : Construction, κ.ℓ = ℓ → ∀ η δ : ℝ,
      (∀ N : ℕ, M₀ ≤ N →
        skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C * Real.exp (-(c₀ * N))) →
      loss (kacProfile K (R n) (L n)) β κ η δ ⌊A₀ * R n ^ (1+c)⌋₊ < ε := by
  let W := fun n => ⌊A₀ * R n ^ (1+c)⌋₊
  obtain ⟨hWR, hw, hb⟩ := macro_scale hc hA₀ hR hLR
  have hwide : Tendsto (fun n => (W n : ℝ)) atTop atTop := width_limit hR hWR
  have hr := Oscillation_rK_nonneg hK
    ((pow_pos (zero_lt_one : (0 : ℝ) < 1) d).trans_le
      (TorusPositivity_mass_ge lemma_2_1_poisson_summation_proof hK zero_lt_one))
  have hratio := width_ratio hLR hb
  intro ε hε
  let D := budget ℓ β C (skLimit β)
  have hD : 0 ≤ D := by unfold D budget; positivity
  let u := min (1/2 : ℝ) (c₀ / 2 * ε / (D + 1))
  have hu : 0 < u := by unfold u; positivity
  have hsmall : D * u < c₀ / 2 * ε := by
    have h := (le_div_iff₀ (by positivity : 0 < D+1)).mp
      (show u ≤ c₀ / 2 * ε / (D+1) from min_le_right _ _)
    linarith
  obtain ⟨R₁, h₁, hpressure⟩ := theorem_1_1_a_convergence_proof hd hK β u hu
  have hcores := cover_errors hd hwide hratio hu
  have hstrip := (strip_limit hR hWR hr d).eventually (gt_mem_nhds hu)
  have hsync := macro_cavity hd hK hβ hAL hca hR hWR hw hb (u ^ 2) (by positivity)
  filter_upwards [hR.eventually (eventually_ge_atTop R₁), range_side hR hc hLR,
    hwide.eventually (eventually_gt_atTop 0), hwide.eventually (eventually_ge_atTop (M₀ : ℝ)),
    hw, hcores, hstrip, hsync] with n hn hL hW hM hl herr hs hcov κ hk η δ hsk
  have hv : 0 < W n := Nat.cast_pos.mp hW
  have hm : M₀ ≤ W n ^ d := (Nat.cast_le.mp hM).trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  obtain ⟨r, e, he⟩ := pack d hv (Nat.div_mul_le_self (L n) (W n))
  obtain ⟨hres, hcount⟩ := herr r e
  have hclose : Close (kacProfile K (R n) (L n)) (W n) β u := by
    intro o x hx
    rw [← moment_pair]
    exact hcov o x hx
  have hf := finite e hK (zero_lt_one.trans_le (h₁.trans hn)) hv hl he hu
    (min_le_left _ _) hres hcount hs.le hclose (hpressure _ hn _ hL).2 κ η δ C c₀ hc₀ (hsk _ hm)
  rw [hk] at hf
  exact lt_of_mul_lt_mul_left (hf.trans_lt hsmall) (by positivity)

theorem suppress {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) {Cβ : ℝ} (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (κ : Construction) (η δ C c₀ : ℝ) (hc₀ : 0 < c₀) (M₀ : ℕ)
    (hsk : ∀ N : ℕ, M₀ ≤ N →
      skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C * Real.exp (-(c₀ * N))) :
    Tendsto (fun n => loss (kacProfile K (R n) (L n)) β κ η δ ⌊A₀ * R n ^ (1+c)⌋₊)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform hd hK hβ hc hca hAL L R hR hLR A₀ hA₀ κ.ℓ C c₀ hc₀ M₀ ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (loss_nn _ _ _ _ _ _)]
  exact hn κ rfl η δ hsk

end Transfer

/-- Macroblock deviation bound using the SK estimate and the SK pressure rate input. -/
theorem lemma_4_1_transfer {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (Cons : Set Construction) (hdev : SKDeviationBound β Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ)) atTop (𝓝 0) := by
  intro κ hκ δ hδ
  obtain ⟨η₀, hη₀, C, c₀, hc₀, M₀, hsk⟩ := hdev κ hκ δ hδ
  exact ⟨η₀, hη₀, fun η hη => Transfer.suppress hd hK hβ hc hca hAL L R hR hLR A₀ hA₀
    κ η δ C c₀ hc₀ M₀ (hsk η hη)⟩

/-- Lemma 4.1, uniform form. The common constants in the SK deviation
estimate are those of Aronow–Lopatto, Lemma 3.4, (3.14), for fixed replica
count and accuracy. The convergence threshold works simultaneously for
all constructions with that count and all tolerances in the interval. -/
theorem lemma_4_1_uniform {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) {Cβ : ℝ} (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (Cons : Set Construction) (ℓ : ℕ) (δ η₀ C c₀ : ℝ) (hc₀ : 0 < c₀) (M₀ : ℕ)
    (hsk : ∀ κ ∈ Cons, κ.ℓ = ℓ → ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ N : ℕ, M₀ ≤ N →
      skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C * Real.exp (-(c₀ * N))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ κ ∈ Cons, κ.ℓ = ℓ → ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1+c)⌋₊) κ η δ) < ε := by
  intro ε hε
  filter_upwards [Transfer.uniform hd hK hβ hc hca hAL L R hR hLR A₀ hA₀ ℓ C c₀ hc₀ M₀ ε hε]
    with n hn κ hκ hk η hη
  exact hn κ hk η δ (hsk κ hκ hk η hη)

end KacSpinGlass
