-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Parisi

/-!
# Consequences of Lopatto's theorem

The support of `μ_β` is `[0, q_β]`, `μ_β` has no atom at `0`, and it is not a point mass.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory Set

variable {μ : Measure ℝ}

theorem LopattoTheorem.lopattoSupport (h : LopattoTheorem μ) : LopattoSupport μ := by
  obtain ⟨q, hq, -, -, -, -, -, -, hsupp⟩ := h
  have htop : topPoint μ = q := by rw [topPoint, hsupp, csSup_Icc hq.1.le]
  exact ⟨htop ▸ hq, htop ▸ hsupp⟩

/-- The absolutely continuous part has no atoms. -/
theorem density_part_singleton (q : ℝ) (ρ : ℝ → ℝ) (a : ℝ) :
    ((volume.restrict (Ico 0 q)).withDensity fun s => ENNReal.ofReal (ρ s)) {a} = 0 :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
    Real.volume_singleton

theorem LopattoTheorem.no_atom_zero (h : LopattoTheorem μ) : μ {0} = 0 := by
  obtain ⟨q, hq, c, -, ρ, -, -, hμ, -⟩ := h
  rw [hμ, Measure.add_apply, density_part_singleton, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_notMem (by simpa using hq.1.ne'), smul_zero, zero_add]

theorem LopattoTheorem.ne_dirac (h : LopattoTheorem μ) (a : ℝ) : μ ≠ Measure.dirac a := by
  obtain ⟨q, -, c, hc, ρ, -, -, hμ, -⟩ := h
  intro ha
  have h1 : μ {q} = ENNReal.ofReal c := by
    rw [hμ, Measure.add_apply, density_part_singleton, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (mem_singleton q)]
    simp
  rw [ha, Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
  by_cases haq : a ∈ ({q} : Set ℝ)
  · rw [indicator_of_mem haq, Pi.one_apply] at h1
    have := (ENNReal.ofReal_lt_one.2 hc.2).ne
    exact this h1.symm
  · rw [indicator_of_notMem haq] at h1
    exact (ENNReal.ofReal_pos.2 hc.1).ne h1

end KacSpinGlass
