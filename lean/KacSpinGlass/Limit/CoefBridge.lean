-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.Diffusion
public import KacSpinGlass.Limit.ScalarFromParisi
public import KacSpinGlass.Limit.CoefCont

/-!
# The scalar input for the coefficients of the Parisi diffusion

The coefficients `coefOne`, `coefTwo` of the solution of the diffusion equation agree with their
density forms, so the cited facts about them give the scalar input of the identification.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open KacSpinGlass.General
open scoped NNReal

variable {β Q : ℝ} {μ : Measure ℝ}

/-- The scalar input depends on the coefficients only in the admissible range. -/
theorem ScalarInput.congr {c₁ c₁' : ℕ → ℝ → ℝ} {c₂ c₂' : ℕ → ℕ → ℝ → ℝ → ℝ}
    {nu : ℝ → Measure ℝ} {pair : ℝ → ℝ → Measure (ℝ × ℝ)} {C : ℝ → ℝ → ℝ → ℝ}
    (h : ScalarInput β Q μ c₁ c₂ nu pair C) (h₁ : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1, c₁ a q = c₁' a q)
    (h₂ : ∀ a b r S, |r| ≤ S → S ≤ 1 → c₂ a b r S = c₂' a b r S) :
    ScalarInput β Q μ c₁' c₂' nu pair C := by
  have hQ : ∀ S ∈ Icc Q 1, S ∈ Icc (0 : ℝ) 1 := fun S hS => ⟨h.top_mem.1.le.trans hS.1, hS.2⟩
  exact
  { beta_pos := h.beta_pos
    top_mem := h.top_mem
    prob := h.prob
    supp := h.supp
    nu_prob := h.nu_prob
    nu_mem := h.nu_mem
    nu_moment := fun a ha q hq => (h.nu_moment a ha q hq).trans (h₁ a q hq)
    nu_artanh := h.nu_artanh
    radial_lt := h.radial_lt
    radial_eq := h.radial_eq
    countable_fixed := h.countable_fixed.mono fun S hS => by
      obtain ⟨hS1, hS2⟩ := hS
      exact ⟨hS1, (h₁ 2 S (hQ S hS1)).trans hS2⟩
    pair_prob := h.pair_prob
    pair_moment := fun S hS r hr a b hab =>
      (h.pair_moment S hS r hr a b hab).trans (h₂ a b r S hr hS.2)
    pair_fst := fun S hS r hr a ha => (h.pair_fst S hS r hr a ha).trans (h₁ a S (hQ S hS))
    pair_diag := h.pair_diag
    pair_exp := h.pair_exp
    cross := h.cross
    crossW := h.crossW
    top_pos := h.top_pos
    family := h.family
    theoremA := h.theoremA
    cont_theta := h.cont_theta }

variable {φ u V φ₃ : ℝ → ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {X : ℝ → ℝ → ℝ → Ω → ℝ}

theorem measurable_u {K : ℝ} {ρ : Measure ℝ} (sol : ParisiSolution K ρ φ u V φ₃) {t : ℝ}
    (ht : t ∈ Icc 0 K) : Measurable (u t) :=
  (continuous_iff_continuousAt.2 fun x => (sol.deriv_u t ht x).continuousAt).measurable

theorem measurable_artanh : Measurable Real.artanh := by
  unfold Real.artanh
  fun_prop

theorem covMeasure_ae_mem (hμ : ∀ᵐ q ∂μ, q ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂covMeasure β μ, t ∈ Icc 0 (β ^ 2) := by
  refine (ae_map_iff (p := fun t => t ∈ Icc 0 (β ^ 2)) (by fun_prop) measurableSet_Icc).2 ?_
  filter_upwards [hμ] with q hq
  exact ⟨mul_nonneg (sq_nonneg β) hq.1, mul_le_of_le_one_right (sq_nonneg β) hq.2⟩

section Bridge

variable (hβ : 0 < β) (hμ : IsParisiMeasure β μ φ u V φ₃) (hX : IsParisiDiffusionOf β μ u P B X)
include hβ hμ hX

/-- The expectation of a function of the diffusion started at `(r, x)`, in density form. -/
theorem flow_integral {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ β ^ 2) (x : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) : ∫ ω, g (X r x t ω) ∂P = diffE (covTime β μ) φ P B r x t g := by
  have hp := hμ.prob
  have hρ : IsProbabilityMeasure (covMeasure β μ) := (Measure.isProbabilityMeasure_map_iff
      (by fun_prop)).2 hp
  exact integral_flow_eq_diffE hX.brownian (pow_pos hβ 2) (covMeasure_ae_mem hμ.supp) hμ.sol hX.flow
    hr hrt ht x hg

theorem coefOne_eq (a : ℕ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    coefOne β u P X a q = densOne β (covTime β μ) φ u P B a q := by
  have h0 : 0 ≤ β ^ 2 * q := mul_nonneg (sq_nonneg β) hq.1
  have h1 : β ^ 2 * q ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) hq.2
  exact flow_integral hβ hμ hX le_rfl h0 h1 0
    (g := fun y => u (β ^ 2 * q) y ^ a) ((measurable_u hμ.sol ⟨h0, h1⟩).pow_const a)

theorem coefTwo_eq (a b : ℕ) {r S : ℝ} (hr : |r| ≤ S) (hS : S ≤ 1) :
    coefTwo β u P X a b r S = densTwo β (covTime β μ) φ u P B a b r S := by
  have hp := hμ.prob
  have hρ : IsProbabilityMeasure (covMeasure β μ) := (Measure.isProbabilityMeasure_map_iff
      (by fun_prop)).2 hp
  have h0 : 0 ≤ β ^ 2 * |r| := mul_nonneg (sq_nonneg β) (abs_nonneg r)
  have h1 : β ^ 2 * |r| ≤ β ^ 2 * S := mul_le_mul_of_nonneg_left hr (sq_nonneg β)
  have h2 : β ^ 2 * S ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) hS
  have hS' : β ^ 2 * S ∈ Icc 0 (β ^ 2) := ⟨h0.trans h1, h2⟩
  have hgm : ∀ c : ℕ, Measurable fun z => u (β ^ 2 * S) z ^ c := fun c =>
    (measurable_u hμ.sol hS').pow_const c
  have hin : ∀ (c : ℕ) (y : ℝ), ∫ ω', u (β ^ 2 * S) (X (β ^ 2 * |r|) y (β ^ 2 * S) ω') ^ c ∂P
      = diffE (covTime β μ) φ P B (β ^ 2 * |r|) y (β ^ 2 * S) fun z => u (β ^ 2 * S) z ^ c :=
    fun c y => flow_integral hβ hμ hX h0 h1 h2 y (hgm c)
  have hm : ∀ c : ℕ, Measurable fun y => diffE (covTime β μ) φ P B (β ^ 2 * |r|) y (β ^ 2 * S)
      fun z => u (β ^ 2 * S) z ^ c := fun c =>
    measurable_diffE hX.brownian (pow_pos hβ 2) (covMeasure_ae_mem hμ.supp) hμ.sol h0 h1 h2 (hgm c)
  unfold coefTwo densTwo
  simp only [hin]
  rw [flow_integral hβ hμ hX le_rfl h0 (h1.trans h2) 0
    (g := fun y => diffE (covTime β μ) φ P B (β ^ 2 * |r|) y (β ^ 2 * S)
        (fun z => u (β ^ 2 * S) z ^ a) *
      diffE (covTime β μ) φ P B (β ^ 2 * |r|) y (β ^ 2 * S) fun z => u (β ^ 2 * S) z ^ b)
    ((hm a).mul (hm b))]

/-- **The scalar input for the real coefficients.** -/
theorem exists_scalarInput_flow (h53 : ALLemma53 β μ u P X) (h54 : ALProp54 μ (coefOne β u P X))
    (hsupp : LopattoSupport μ) :
    ∃ nu pair C, ScalarInput β (topPoint μ) μ (coefOne β u P X) (coefTwo β u P X) nu pair C := by
  have hp := hμ.prob
  have hQ := hsupp.1
  have hart : ∀ q ∈ Icc (0 : ℝ) 1,
      ∫ ω, u (β ^ 2 * q) (X 0 0 (β ^ 2 * q) ω) * Real.artanh (u (β ^ 2 * q) (X 0 0 (β ^ 2 * q) ω))
          ∂P
        = diffE (covTime β μ) φ P B 0 0 (β ^ 2 * q)
          fun y => u (β ^ 2 * q) y * Real.artanh (u (β ^ 2 * q) y) := by
    intro q hq
    have h0 : 0 ≤ β ^ 2 * q := mul_nonneg (sq_nonneg β) hq.1
    have h1 : β ^ 2 * q ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) hq.2
    have hu := measurable_u hμ.sol ⟨h0, h1⟩
    exact flow_integral hβ hμ hX le_rfl h0 h1 0
      (g := fun y => u (β ^ 2 * q) y * Real.artanh (u (β ^ 2 * q) y))
      (hu.mul (measurable_artanh.comp hu))
  have hae : ∀ᵐ t ∂μ, t ∈ Icc 0 (topPoint μ) := by
    rw [← hsupp.2]
    exact Measure.support_mem_ae
  obtain ⟨nu, pair, C, h⟩ := exists_scalarInput hβ ⟨hQ.1, hQ.2.le⟩ hae hμ.sol hX.brownian
    (fun q hq => by
      rw [← hart q ⟨hq.1, hq.2.le.trans hQ.2.le⟩]
      exact h53.1 q hq)
    (fun q hq => by
      rw [← hart q ⟨hQ.1.le.trans hq.1, hq.2⟩]
      exact h53.2 q hq)
    (h54.mono fun s hs => by
      obtain ⟨hs1, hs2⟩ := hs
      exact ⟨hs1, (coefOne_eq hβ hμ hX 2 ⟨hQ.1.le.trans hs1.1.le, hs1.2.le⟩).trans hs2⟩)
  exact ⟨nu, pair, C, h.congr (fun a q hq => (coefOne_eq hβ hμ hX a hq).symm)
    fun a b r S hr hS => (coefTwo_eq hβ hμ hX a b hr hS).symm⟩

end Bridge

end KacSpinGlass.Limit
