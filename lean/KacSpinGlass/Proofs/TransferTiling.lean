-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferBlocks

/-!
# Packing the torus by regular cubes with an explicit complement
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open Spatial

variable {Λ B T : Type} {V : ℕ} [Fintype Λ] [Fintype B] [Fintype T]
    (e : Layout Λ B T V)

theorem sites (f : Λ → ℝ) :
    ∑ x, f x = (∑ b, ∑ i, f (loc e b i)) + ∑ t, f (e (.inr t)) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

include e in
theorem size :
    (Fintype.card Λ : ℝ) = (Fintype.card B : ℝ) * V + (Fintype.card T : ℝ) := by
  simpa using sites e (fun _ => 1)

variable {d L W m : ℕ}

def corner (W : ℕ) (b : Fin d → Fin m) : Torus d L :=
  fun i => ((b i).val * W : ℕ)

private def pt (L W : ℕ) (b : Fin d → Fin m) (v : Fin d → Fin W) : Torus d L :=
  corner W b + fun i => ((v i).val : ZMod L)

omit [Fintype B] [Fintype T] in
private theorem inj [NeZero L] (hW : 0 < W) (hm : m * W ≤ L) :
    Function.Injective (fun p : (Fin d → Fin m) × (Fin d → Fin W) => pt L W p.1 p.2) := by
  have hval (b : Fin d → Fin m) (v : Fin d → Fin W) (i) :
      (pt L W b v i).val = (b i).val * W + (v i).val := by
    simp only [pt, corner, Pi.add_apply, ← Nat.cast_add]
    apply ZMod.val_natCast_of_lt
    exact (Nat.add_lt_add_left (v i).isLt _).trans_le
      ((Nat.succ_mul _ _).symm.trans_le ((Nat.mul_le_mul_right _ (b i).isLt).trans hm))
  rintro ⟨b,v⟩ ⟨c,w⟩ he
  have h (i) : (b i).val * W + (v i).val = (c i).val * W + (w i).val :=
    (hval _ _ i).symm.trans ((congrArg (fun x : Torus d L => (x i).val) he).trans (hval _ _ i))
  have hdiv (a : ℕ) (u : Fin W) : (a * W + u.val) / W = a := by
    rw [Nat.mul_comm a, Nat.mul_add_div hW, Nat.div_eq_of_lt u.isLt, add_zero]
  have hb : b = c := by
    funext i
    apply Fin.ext
    simpa only [hdiv] using congrArg (fun n => n / W) (h i)
  subst c
  congr 1
  exact funext fun i => Fin.ext (Nat.add_left_cancel (h i))

/-- The `Fin V` indexing enumerates the cube exactly. -/
def Regular (e : Layout (Torus d L) B T V) (W : ℕ) : Prop :=
  ∀ b, ∃ o : Torus d L, ∀ f : Torus d L → ℝ, ∑ i, f (loc e b i) = ∑ x ∈ cube o W, f x

theorem pack [NeZero L] (d : ℕ) (hW : 0 < W) (hm : m * W ≤ L) :
    ∃ r : ℕ, ∃ e : Layout (Torus d L) (Fin d → Fin m) (Fin r) (W ^ d), Regular e W := by
  classical
  let B := Fin d → Fin m
  let V := W ^ d
  let p : Fin V ≃ (Fin d → Fin W) := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin d → Fin W) = V by simp [V])).symm
  let j := fun x : B × Fin V => pt L W x.1 (p x.2)
  have hj : Function.Injective j := by
    intro x y he
    have h := inj (d := d) hW hm (a₁ := (x.1, p x.2)) (a₂ := (y.1, p y.2)) he
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Prod.ext hx (p.injective hy)
  let _ : DecidablePred (Set.range j) := fun x => Classical.propDecidable _
  let T := {x : Torus d L // x ∉ Set.range j}
  let e : Layout (Torus d L) B (Fin (Fintype.card T)) V :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Fintype.equivFin T).symm).trans
      (Equiv.sumCompl (Set.range j))
  refine ⟨_, e, fun b => ⟨corner W b, fun f => ?_⟩⟩
  have hi : Function.Injective (pt L W b) := by
    intro v w hvw
    exact congrArg Prod.snd (inj (d := d) hW hm (a₁ := (b,v)) (a₂ := (b,w)) hvw)
  change _ = ∑ y ∈ Finset.univ.image (pt L W b), f y
  rw [Finset.sum_image hi.injOn]
  exact Equiv.sum_comp p (fun v => f (pt L W b v))

end KacSpinGlass.Transfer
