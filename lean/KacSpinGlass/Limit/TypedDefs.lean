-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.BondDefs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Replicas at two inverse temperatures with common disorder: definitions

A *type* is a Boolean, `β a` is the inverse temperature of the type `a`, a *label* `(a, i)` is the
`i`-th replica of type `a`. There are two overlap arrays of all labels:

* `X`: the overlap weighted with the interaction, `∑_y J (x - y) σ_y τ_y` at one site `x`, which is
  the covariance of the cavity field;
* `U`: the overlap in the window `D`, which is the correlation of the spins at a uniform site of
  `D`.

`typedMoment` is the disorder average of the Gibbs average of replicas with their own inverse
temperatures. `IsTypedLimit` says that along a sequence of systems the joint moments of both arrays
and of the spins at a uniform site of the window converge to those of a pair of random laws `G a` on
`E × E` (the first coordinate carries `X` and the field, the second one `U`), reweighted with a
common Gaussian field. `TwoTemp` collects what is used of the limit: it speaks only about the two
arrays and the conditional means `M` of the spins.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! ## Finite volume -/

section Finite

/-- `⟨f⟩` for independent replicas `σ^i` with the Hamiltonians `H i`. -/
noncomputable def typedAvg {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (H : ι → (S → Bool) → ℝ) (f : (ι → S → Bool) → ℝ) : ℝ :=
  (∑ σ : ι → S → Bool, (∏ i, Real.exp (H i (σ i))) * f σ) / ∏ i, ∑ σ, Real.exp (H i σ)

/-- `E⟨f⟩` for replicas with inverse temperatures `b i` and common disorder. -/
noncomputable def typedMoment {Λ ι : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] [DecidableEq ι]
    (W : Λ → Λ → ℝ) (b : ι → ℝ) (f : (ι → Λ → Bool) → ℝ) : ℝ :=
  ∫ g, typedAvg (fun i => gaussHam (bondCoeff W (b i)) g) f ∂(stdGaussian (Λ × Λ))

/-- The overlaps of a family of replicas, weighted with the interaction at the site `x`. -/
noncomputable def fieldMatrix {Λ ι : Type} [AddGroup Λ] [Fintype Λ] (J : Λ → ℝ) (x : Λ)
    (σ : ι → Λ → Bool) : ι → ι → ℝ :=
  fun i j => jOverlap J (σ i) (σ j) x

end Finite

/-! ## Typed arrays -/

section Arrays

/-- A label: a type and a number. -/
abbrev TLabel : Type := Bool × ℕ

/-- An array indexed by labels of both types. -/
abbrev TArr : Type := TLabel → TLabel → ℝ

/-- The block of the labels `(a, i)`, `i < n`. -/
def tblock (n : ℕ) (R : TArr) : Bool × Fin n → Bool × Fin n → ℝ :=
  fun l l' => R (l.1, l.2) (l'.1, l'.2)

/-- The array of the labels of type `a`. -/
def sameType (a : Bool) (R : TArr) : Arr := fun i j => R (a, i) (a, j)

/-- The labels of each type permuted separately. -/
def tperm (s : Bool → Equiv.Perm ℕ) (l : TLabel) : TLabel := (l.1, s l.1 l.2)

/-- The sample of a label: each entry of the sequence is a pair, one sample for each type. -/
def tsample {V : Type*} (v : ℕ → V × V) (l : TLabel) : V := if l.1 then (v l.2).2 else (v l.2).1

/-- The Gram array of the images of the samples under `f`, with diagonal `1`. -/
noncomputable def tgram {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E)
    (v : ℕ → V × V) : TArr :=
  fun l l' => if l = l' then 1 else ⟪f (tsample v l), f (tsample v l')⟫

end Arrays

/-! ## The typed limit system -/

section System

variable {Ω₀ Γ V E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

open Classical in
/-- The law with the density `w / ∫ w dG`, where `w` is integrable, and `G` otherwise. -/
noncomputable def tiltBy (G : Measure V) (w : V → ℝ) : Measure V :=
  if Integrable w G then G.withDensity fun v => ENNReal.ofReal (w v / ∫ v', w v' ∂G) else G

/-- The weight `exp (β² (1 - ‖v‖²) / 2) cosh (β z(v))` of the first coordinate `v`. -/
noncomputable def typedWeight (β : ℝ) (z : E → Γ → ℝ) (g : Γ) (w : E × E) : ℝ :=
  radial β w.1 * Real.cosh (β * z w.1 g)

/-- `Ĝ a` for the field `z` and the inverse temperature `β`, at the environment `(ω, g)`. -/
noncomputable def typedTilt (G : Kernel Ω₀ (E × E)) (β : ℝ) (z : E → Γ → ℝ) (q : Ω₀ × Γ) :
    Measure (E × E) :=
  tiltBy (G q.1) (typedWeight β z q.2)

/-- The value of an observable `f` of the environment and of the samples of all labels: the
environment `ω` and the field are drawn first, then the samples of the labels of type `a` are
i.i.d. from `Ĝ a`. -/
noncomputable def typedMean (β : Bool → ℝ) (G : Bool → Kernel Ω₀ (E × E)) (Q₀ : Measure Ω₀)
    (γ : Measure Γ) (z : E → Γ → ℝ) (f : (Ω₀ × Γ) → (ℕ → (E × E) × (E × E)) → ℝ) : ℝ :=
  ∫ q, ∫ v, f q v ∂(Measure.infinitePi fun _ : ℕ =>
      (typedTilt (G false) (β false) z q).prod (typedTilt (G true) (β true) z q))
    ∂(Q₀.prod γ)

/-- The conditional mean of the spin of the label `l`. -/
noncomputable def typedMag (β : Bool → ℝ) (z : E → Γ → ℝ) (q : Ω₀ × Γ)
    (v : ℕ → (E × E) × (E × E)) (l : TLabel) : ℝ :=
  Real.tanh (β l.1 * z (tsample v l).1 q.2)

variable {Λ : ℕ → Type} [∀ k, AddCommGroup (Λ k)] [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]

/-- The finite-volume moment: a function `T` of both arrays of the labels `(a, i)`, `i < n`, times
the spins of the labels in `A` at a uniform site of the window. -/
noncomputable def typedWindow (β : Bool → ℝ) (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k))
    (x : ∀ k, Λ k) (n : ℕ) (A : Finset (Bool × Fin n))
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ((D k).card : ℝ)⁻¹ * ∑ w ∈ D k, typedMoment (fun y y' => J k (y - y'))
    (fun l : Bool × Fin n => β l.1) fun σ =>
      T (fieldMatrix (J k) (x k) σ, overlapMatrix (D k) σ) * ∏ l ∈ A, spin (σ l w)

/-- The systems converge to the typed limit system of `(G, z)`. -/
def IsTypedLimit (β : Bool → ℝ) (J : ∀ k, Λ k → ℝ) (D : ∀ k, Finset (Λ k)) (x : ∀ k, Λ k)
    (G : Bool → Kernel Ω₀ (E × E)) (Q₀ : Measure Ω₀) (γ : Measure Γ) (z : E → Γ → ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Bool × Fin n))
    (T : (Bool × Fin n → Bool × Fin n → ℝ) × (Bool × Fin n → Bool × Fin n → ℝ) → ℝ),
    Continuous T →
    Tendsto (typedWindow β J D x n A T) atTop (𝓝 (typedMean β G Q₀ γ z fun q v =>
      T (tblock n (tgram Prod.fst v), tblock n (tgram Prod.snd v)) *
        ∏ l ∈ A, typedMag β z q v (l.1, l.2)))

end System

/-! ## What is used of the limit -/

section TwoTemp

/-- `X` with the diagonal `Q a` in place of `1`. -/
noncomputable def diagQ (Q : Bool → ℝ) (R : TArr) : TArr :=
  fun l l' => if l = l' then Q l.1 else R l l'

/-- `F` depends only on the entries of both arrays with labels in `I`. -/
def OnBlock (I : Finset TLabel) (F : TArr × TArr → ℝ) : Prop :=
  ∀ R R' : TArr × TArr, (∀ l ∈ I, ∀ l' ∈ I, R.1 l l' = R'.1 l l' ∧ R.2 l l' = R'.2 l l') →
    F R = F R'

/-- A positive semidefinite typed array. -/
def IsTKer (R : TArr) : Prop :=
  ∀ (I : Finset TLabel) (c : TLabel → ℝ), 0 ≤ ∑ l ∈ I, ∑ l' ∈ I, c l * c l' * R l l'

/-- **The limit of two systems with common disorder**: `X, U` are the two typed overlap arrays,
`M l` is the conditional mean of the spin of the label `l`, `Y l = artanh (M l)` its field, `μ a`
the Parisi measure, `Q a` its largest support point, `c₁` the scalar moments of one
magnetization. -/
structure TwoTemp (β : Bool → ℝ) (μ : Bool → Measure ℝ) (Q : Bool → ℝ) (c₁ : Bool → ℕ → ℝ → ℝ)
    {S : Type*} [MeasurableSpace S] (P : Measure S)
    (X U : S → TArr) (M : S → TLabel → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  measX : Measurable X
  measU : Measurable U
  measM : Measurable M
  symmX : ∀ s l l', X s l l' = X s l' l
  symmU : ∀ s l l', U s l l' = U s l' l
  diagX : ∀ s l, X s l l = 1
  diagU : ∀ s l, U s l l = 1
  kerX : ∀ᵐ s ∂P, IsTKer (X s)
  kerU : ∀ᵐ s ∂P, IsTKer (U s)
  bound : ∀ s l, |M s l| < 1
  /-- Exponential moments of the fields. -/
  expY : ∀ c : ℝ, ∀ I : Finset TLabel,
    Integrable (fun s => Real.exp (c * ∑ l ∈ I, |Real.artanh (M s l)|)) P
  /-- The labels of each type may be permuted. -/
  exch : ∀ σ : Bool → Equiv.Perm ℕ,
    P.map (fun s => ((fun l l' => X s (tperm σ l) (tperm σ l'), fun l l' =>
      U s (tperm σ l) (tperm σ l')), fun l => M s (tperm σ l))) = P.map fun s => ((X s, U s), M s)
  /-- One label may be flipped. -/
  flip : ∀ l₀ : TLabel, ∀ e : TLabel → ℝ, (∀ l, e l = if l = l₀ then -1 else 1) →
    P.map (fun s => ((fun l l' => e l * e l' * X s l l', fun l l' => e l * e l' * U s l l'),
      fun l => e l * M s l)) = P.map fun s => ((X s, U s), M s)
  /-- For equal types the two arrays agree, and they have the cascade law. -/
  same : ∀ᵐ s ∂P, ∀ a i j, U s (a, i) (a, j) = X s (a, i) (a, j)
  exchArr : ∀ a, IsExchArray 1 P fun s => sameType a (X s)
  cascade : ∀ a, HasCascadeLaw P (fun s => sameType a (X s)) (μ a)
  /-- The correlation of two spins is the entry of `U`. -/
  site : ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) → ∀ l l' : TLabel, l ≠ l' →
    ∫ s, Φ (X s, U s) * (M s l * M s l') ∂P = ∫ s, Φ (X s, U s) * U s l l' ∂P
  /-- The conditional second moment of a magnetization. -/
  square : ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) → ∀ l : TLabel,
    ∫ s, Φ (X s, U s) * M s l ^ 2 ∂P = ∫ s, Φ (X s, U s) * Q l.1 ∂P
  /-- The conditional moments of two magnetizations of the same type, given both arrays, are
  functions of the overlap of the two labels. -/
  pairs : ∀ (a : Bool) (p q : ℕ), ∃ k : ℝ → ℝ, Measurable k ∧ (∃ B, ∀ r, |k r| ≤ B) ∧
    ∀ Φ : TArr × TArr → ℝ, Measurable Φ → (∃ B, ∀ R, |Φ R| ≤ B) → ∀ i j : ℕ, i ≠ j →
      ∫ s, Φ (X s, U s) * (M s (a, i) ^ p * M s (a, j) ^ q) ∂P
        = ∫ s, Φ (X s, U s) * k (X s (a, i) (a, j)) ∂P
  /-- One group of labels of the same type with mutual overlaps close to `q`, after orientation. -/
  group : ∀ (a : Bool) (k : ℕ), 1 ≤ k → ∀ q ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (t : Fin k → ℕ), Function.Injective t → ∀ e : Fin k → Bool, ∀ Φ : TArr × TArr → ℝ,
      Measurable Φ → (∃ B, ∀ R, Φ R ≤ B) → (∀ R, 0 ≤ Φ R) →
      (∀ R, Φ R ≠ 0 → ∀ i j, i ≠ j →
        |spin (e i) * spin (e j) * R.1 (a, t i) (a, t j) - q| < η) →
      |∫ s, Φ (X s, U s) * ((∏ i, spin (e i) * M s (a, t i)) - c₁ a k q) ∂P|
        ≤ δ * ∫ s, Φ (X s, U s) ∂P
  /-- Gaussian integration by parts for the field of the label `l₀ ∈ I`. `N b` is the number of a
  further label of type `b`. -/
  ibp : ∀ (I : Finset TLabel) (l₀ : TLabel), l₀ ∈ I → ∀ N : Bool → ℕ, (∀ b, (b, N b) ∉ I) →
    ∀ F : TArr × TArr → ℝ, Measurable F → (∃ B, ∀ R, |F R| ≤ B) → OnBlock I F →
    ∀ g : (I → ℝ) → ℝ, ContDiff ℝ 1 g →
      (∃ C c : ℝ, ∀ y, |g y| + ‖fderiv ℝ g y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) →
      ∫ s, F (X s, U s) * (Real.artanh (M s l₀) * g fun l => Real.artanh (M s l)) ∂P
        = ∫ s, F (X s, U s) *
          ((∑ l : I, β l₀.1 * β l.1.1 * diagQ Q (X s) l₀ l *
              (fderiv ℝ g (fun l => Real.artanh (M s l)) (Pi.single l 1)
                + g (fun l => Real.artanh (M s l)) * M s l))
            - g (fun l => Real.artanh (M s l)) * ∑ b : Bool,
                ((I.filter fun l => l.1 = b).card : ℝ) *
                (β l₀.1 * β b * X s l₀ (b, N b) * M s (b, N b))) ∂P

end TwoTemp

end KacSpinGlass.Limit
