-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Kac
public import Mathlib.Tactic.Linarith

/-!
# Rectangular partition of a discrete torus

Each one-dimensional interval contains a full run of length `ℓ`. Remainders are
merged into the final interval, so shifts between two differences of sites in
the same pair of blocks still fit inside the integer box of radius `4ℓ`.
-/

@[expose] public section

namespace KacSpinGlass
open MeasureTheory ProbabilityTheory

namespace Block

variable {d L ℓ : ℕ} [NeZero L]

omit [NeZero L] in
private theorem interval (hℓ : 0 < ℓ) (a : ℕ) (ha : a < L) :
    let k := min (a / ℓ) (L / ℓ - 1)
    k * ℓ ≤ a ∧ a < k * ℓ + 2 * ℓ := by
  dsimp only
  constructor
  · exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  · have hk : a / ℓ < min (a / ℓ) (L / ℓ - 1) + 2 := by
      have : a / ℓ ≤ L / ℓ := Nat.div_le_div_right (Nat.le_of_lt ha)
      omega
    rw [Nat.div_lt_iff_lt_mul hℓ] at hk
    rwa [Nat.add_mul] at hk

/-- Any pair of sites from each of two blocks gives a displacement within
`ρ` of that of any other pair from those blocks. -/
def Near {B : Type} (n : B → ℕ) (e : (Σ b, Fin (n b)) ≃ Torus d L) (ρ : ℕ) : Prop :=
  ∀ b c (i i' : Fin (n b)) (j j' : Fin (n c)),
    ∃ z ∈ latticeBox d ρ, e ⟨b, i'⟩ - e ⟨c, j'⟩ =
      (e ⟨b, i⟩ - e ⟨c, j⟩) + reduceMod d L z

theorem partition (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) (d : ℕ) :
    ∃ (n : (Fin d → Fin (L / ℓ)) → ℕ) (e : (Σ b, Fin (n b)) ≃ Torus d L),
      (∀ b, ℓ ^ d ≤ n b) ∧ Near n e (4 * ℓ) := by
  let B := Fin d → Fin (L / ℓ)
  have hpos : 0 < L / ℓ := Nat.div_pos hℓL hℓ
  let label : Torus d L → B := fun x t =>
    ⟨min ((x t).val / ℓ) (L / ℓ - 1), by omega⟩
  let cell := fun b : B => {x : Torus d L // label x = b}
  let n : B → ℕ := fun b => Fintype.card (cell b)
  let ord : ∀ b : B, Fin (n b) ≃ cell b := fun b => (Fintype.equivFin (cell b)).symm
  let e := (Equiv.sigmaCongrRight ord).trans (Equiv.sigmaFiberEquiv label)
  refine ⟨n, e, ?_, ?_⟩
  · intro b
    let x : (Fin d → Fin ℓ) → Torus d L :=
      fun v t => (((b t).val * ℓ + (v t).val : ℕ) : ZMod L)
    have xval (v : Fin d → Fin ℓ) (t : Fin d) :
        (x v t).val = (b t).val * ℓ + (v t).val := by
      apply ZMod.val_natCast_of_lt
      calc
        _ < (b t).val * ℓ + ℓ := Nat.add_lt_add_left (v t).isLt _
        _ = ((b t).val + 1) * ℓ := (Nat.succ_mul _ _).symm
        _ ≤ (L / ℓ) * ℓ := Nat.mul_le_mul_right _ (b t).isLt
        _ ≤ L := Nat.div_mul_le_self _ _
    have xmem (v : Fin d → Fin ℓ) : label (x v) = b := by
      funext t
      apply Fin.ext
      change min ((x v t).val / ℓ) (L / ℓ - 1) = (b t).val
      have hv : ((b t).val * ℓ + (v t).val) / ℓ = (b t).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (v t).isLt, Nat.add_zero]
      rw [xval, hv, min_eq_left (by have := (b t).isLt; omega)]
    have hinj : Function.Injective (fun v => (⟨x v, xmem v⟩ : cell b)) := by
      intro v w hvw
      funext t
      apply Fin.ext
      have h := congrArg (fun y : cell b => (y.val t).val) hvw
      change (x v t).val = (x w t).val at h
      rwa [xval, xval, Nat.add_left_cancel_iff] at h
    simpa [n, Fintype.card_fun] using Fintype.card_le_of_injective _ hinj
  · have bound (b : B) (i : Fin (n b)) (t : Fin d) :
        (b t).val * ℓ ≤ (e ⟨b, i⟩ t).val ∧
        (e ⟨b, i⟩ t).val < (b t).val * ℓ + 2 * ℓ := by
      have h : label (e ⟨b, i⟩) = b := (ord b i).property
      have ht := congrArg (fun k : B => (k t).val) h
      change min ((e ⟨b, i⟩ t).val / ℓ) (L / ℓ - 1) = (b t).val at ht
      rw [← ht]
      exact interval hℓ _ (ZMod.val_lt _)
    intro b c i i' j j'
    let z : Fin d → ℤ := fun t =>
      ((e ⟨b, i'⟩ t).val : ℤ) - (e ⟨c, j'⟩ t).val -
      ((e ⟨b, i⟩ t).val - (e ⟨c, j⟩ t).val : ℤ)
    refine ⟨z, ?_, ?_⟩
    · rw [latticeBox, Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_Icc]
      dsimp only [z]
      have := bound b i t
      have := bound b i' t
      have := bound c j t
      have := bound c j' t
      omega
    · funext t
      simp [z, reduceMod, add_sub_cancel]

end Block
end KacSpinGlass
