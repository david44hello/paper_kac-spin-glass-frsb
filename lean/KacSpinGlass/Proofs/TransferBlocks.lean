-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.TransferReplica

/-!
# Exact factorization over disjoint blocks and the residual sites
-/

@[expose] public section

namespace KacSpinGlass.Transfer

open MeasureTheory Spatial

variable {Λ B T : Type} {V k : ℕ}
    [Fintype Λ] [DecidableEq Λ] [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

/-- The blocks and the unused sites partition the system. -/
abbrev Layout (Λ B T : Type) (V : ℕ) := ((B × Fin V) ⊕ T) ≃ Λ

variable (e : Layout Λ B T V)

def loc (b : B) (i : Fin V) := e (.inl (b,i))

def restrictTuple (s : Tuple Λ k) (b : B) : Tuple (Fin V) k :=
  fun i j => s i (loc e b j)

def decompose (k : ℕ) : Tuple Λ k ≃ ((B → Tuple (Fin V) k) × Tuple T k) where
  toFun s := (restrictTuple e s, fun i t => s i (e (.inr t)))
  invFun q i x := Sum.elim (fun p => q.1 p.1 i p.2) (q.2 i) (e.symm x)
  left_inv s := by
    ext i x
    obtain ⟨p, rfl⟩ := e.surjective x
    cases p <;> simp [restrictTuple, loc]
  right_inv q := by
    apply Prod.ext
    · ext b i j; simp [restrictTuple, loc]
    · ext i t; simp

noncomputable def block (β : ℝ) (σ : Λ → Bool) (p : B × SKPairs V) :=
  skCoeff V β (fun i => σ (loc e p.1 i)) p.2

noncomputable def potential (F : Tuple (Fin V) k → ℝ) (s : Tuple Λ k) :=
  ∑ b, F (restrictTuple e s b)

omit [Fintype Λ] [DecidableEq Λ] [DecidableEq B] [Fintype T] [DecidableEq T] in
private theorem split_ham (β : ℝ) (F : Tuple (Fin V) k → ℝ) (g : B × SKPairs V → ℝ)
    (s : Tuple Λ k) :
    ham (replicas (block e β) k) (potential e F) g s =
      ∑ b, ham (replicas (skCoeff V β) k) F (fun p => g (b,p)) (restrictTuple e s b) := by
  simp only [ham, potential, Fintype.sum_prod_type, Finset.sum_add_distrib]
  rfl

private theorem log_split (β : ℝ) (F : Tuple (Fin V) k → ℝ) (g : B × SKPairs V → ℝ) :
    logPart (replicas (block e β) k) (potential e F) g =
      (Fintype.card T : ℝ) * k * Real.log 2 +
      ∑ b, logPart (replicas (skCoeff V β) k) F (fun p => g (b,p)) := by
  let w := fun b (s : Tuple (Fin V) k) =>
    Real.exp (ham (replicas (skCoeff V β) k) F (fun p => g (b,p)) s)
  have hf : Z (ham (replicas (block e β) k) (potential e F) g) =
      (Fintype.card (Tuple T k) : ℝ) * ∏ b, ∑ s, w b s := by
    unfold Z
    simp only [split_ham, Real.exp_sum]
    rw [Fintype.prod_sum w]
    let h := fun p : (B → Tuple (Fin V) k) × Tuple T k => ∏ b, w b (p.1 b)
    refine (Equiv.sum_comp (decompose e k) h).trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp (b) : 0 < ∑ s, w b s := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold logPart
  rw [hf, Real.log_mul (by positivity) (Finset.prod_pos (fun b _ => hp b)).ne',
    Real.log_prod (fun b _ => (hp b).ne')]
  congr 1
  simp only [Tuple, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow]
  ring

theorem energy_split (β : ℝ) (F : Tuple (Fin V) k → ℝ) :
    energy (replicas (block e β) k) (potential e F) =
      (Fintype.card T : ℝ) * k * Real.log 2 +
      Fintype.card B * energy (replicas (skCoeff V β) k) F := by
  have : IsProbabilityMeasure (stdGaussian (B × SKPairs V)) := by unfold stdGaussian; infer_instance
  let f := logPart (replicas (skCoeff V β) k) F
  let π := fun b (g : B × SKPairs V → ℝ) (p : SKPairs V) => g (b,p)
  have hp (b) : MeasurePreserving (π b) (stdGaussian (B × SKPairs V)) (stdGaussian (SKPairs V)) :=
    Block.disorder_map (Prod.mk b) (by intro x y h; simpa using h)
  have hi : Integrable f (stdGaussian (SKPairs V)) := log_int _ _
  have hi' (b) : Integrable (fun g => f (π b g)) (stdGaussian (B × SKPairs V)) :=
    ((hp b).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (b) : (∫ g, f (π b g) ∂stdGaussian (B × SKPairs V)) = ∫ g, f g ∂stdGaussian
      (SKPairs V) := by
    have hm := hi.aestronglyMeasurable
    rw [← (hp b).map_eq] at hm ⊢
    exact (integral_map (hp b).measurable.aemeasurable hm).symm
  unfold energy
  simp_rw [log_split]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun b _ => hi' b),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun b _ => hi' b)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

omit [Fintype Λ] [DecidableEq Λ] [DecidableEq B] [Fintype T] [DecidableEq T] in
theorem cov_block (β : ℝ) (hV : 0 < V) (σ τ : Λ → Bool) :
    hamCov (block e β) σ τ =
      β ^ 2 / 2 * ((∑ b, (V : ℝ)⁻¹ *
        (∑ i, spin (σ (loc e b i)) * spin (τ (loc e b i))) ^ 2) - Fintype.card B) := by
  rw [hamCov, Fintype.sum_prod_type]
  have h (b : B) :
      (∑ p, block e β σ (b,p) * block e β τ (b,p)) = β ^ 2 / 2 *
        ((V : ℝ)⁻¹ * (∑ i, spin (σ (loc e b i)) * spin (τ (loc e b i))) ^ 2 - 1) := by
    rw [show (∑ p, block e β σ (b,p) * block e β τ (b,p)) =
      hamCov (skCoeff V β) (fun i => σ (loc e b i)) (fun i => τ (loc e b i)) from rfl,
      upperComparison_skCov_sq]
    field_simp
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

end KacSpinGlass.Transfer
