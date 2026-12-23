-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Defs.Model
public import KacSpinGlass.Defs.Kac
public import KacSpinGlass.Defs.Gradient
public import KacSpinGlass.Defs.SKLimit
public import KacSpinGlass.Defs.Spatial
public import KacSpinGlass.Defs.Local
public import KacSpinGlass.Defs.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import KacSpinGlass.Proofs.Analysis
public import KacSpinGlass.Proofs.Exponents
public import KacSpinGlass.Proofs.FiniteAlgebra
public import KacSpinGlass.Proofs.Oscillation
public import KacSpinGlass.Proofs.UpperComparison
public import KacSpinGlass.Proofs.Autocorrelation
public import KacSpinGlass.Proofs.LowerComparison
public import KacSpinGlass.Proofs.TorusPositivity
public import KacSpinGlass.Proofs.PressureRate
public import KacSpinGlass.Proofs.PressureInterpolation
public import KacSpinGlass.Proofs.Interpolation
public import KacSpinGlass.Proofs.Gradient
public import KacSpinGlass.Proofs.Poisson
public import KacSpinGlass.Proofs.Thermodynamic
public import KacSpinGlass.Proofs.FourierMass
public import KacSpinGlass.Proofs.Spatial
public import KacSpinGlass.Proofs.CavitySync
public import KacSpinGlass.Proofs.Translation
public import KacSpinGlass.Proofs.Quenched
public import KacSpinGlass.Proofs.InfiniteVolume
public import KacSpinGlass.Proofs.EnergyIdentity
public import KacSpinGlass.Proofs.SwapSync
public import KacSpinGlass.Proofs.Assembly
public import KacSpinGlass.Proofs.SKLimit

/-!
# Theorem 1.1 and the estimates of Sections 2 to 4

One theorem per claim, with the number of the paper. Theorems 1.2 to 1.4 and Corollary 1.5 are in
the other files of this folder. The Gaussian interpolation identity (11), the Poisson summation
formula, the existence of the SK limit `P_β = lim_N p_{N,β}` and Guerra's bound `p_{N,β} ≤ P_β` at
that limit are proved here.

Theorems of other authors are explicit hypotheses: `ALFiniteSizeBound` (Aronow–Lopatto, the
`N^{-7/10}` bound, Theorem 1.1), the derivative of `P_β` (Aronow–Lopatto, *Overlap structure of
mixed even p-spin models*, Lemma B.1 and Corollary B.2), `SKDeviationBound` (ibid., Lemma 3.4), and
`GuerraBound` where a statement is made for a general `P`.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

/-! ## Section 1 -/

/-- Theorem 1.1 (the exponent): `a(d) = 7d/(7d+10) ≥ 7/17` for every `d ≥ 1`. -/
theorem theorem_1_1_exponent {d : ℕ} (hd : 1 ≤ d) : (7 / 17 : ℝ) ≤ rateExponent d :=
  theorem_1_1_rate_exponent_ge_proof hd

/-- Theorem 1.2 (the exponent): `c = 1/100` satisfies `0 < c < a(d)/12` in every dimension. -/
theorem thm_1_2_c_hundredth {d : ℕ} (hd : 1 ≤ d) :
    (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) < rateExponent d / 12 :=
  thm_1_2_c_hundredth_proof hd

/-- Section 1.1: for an admissible `K` and `Z_R > 0`, the periodized profile satisfies
`J ≥ 0`, `J(-x) = J(x)` and `∑_x J(x) = 1` for every `L ≥ 1`. -/
theorem sec_1_1_kacProfile_coupling {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (hZ : 0 < latticeMass K R) (L : ℕ)
    [NeZero L] : IsCouplingProfile (kacProfile K R L) :=
  sec_1_1_kacProfile_coupling_proof hK hR hZ L

/-- Section 1.1 (autocorrelations are admissible): for a smooth nonnegative `φ` supported in
`{|x|_∞ ≤ rφ}` with `∫ φ = 1`, the autocorrelation `K = φ * φ̃`, `K(x) = ∫ φ(y) φ(y - x) dy`,
is an admissible profile supported in `{|x|_∞ ≤ 2 rφ}`. -/
theorem sec_1_1_autocorrelation {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hnn : ∀ x, 0 ≤ φ x) (rφ : ℝ) (hsupp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ rφ) (hint : ∫ x, φ x = 1) :
    Admissible d (fun x => ∫ y, φ y * φ (y - x)) (2 * rφ) :=
  sec_1_1_autocorrelation_proof φ hφ hnn rφ hsupp hint

/-- Section 1.1 (admissible profiles exist in every dimension). -/
theorem sec_1_1_admissible_exists (d : ℕ) :
    ∃ (K : (Fin d → ℝ) → ℝ) (rK : ℝ), Admissible d K rK :=
  sec_1_1_admissible_exists_proof d

/-! ## Section 2 -/

/-- Lemma 2.1 (the normalization): `Z_R = R^d (1 + O_k(R^{-k}))` for every `k`, uniformly in
`R ≥ 1`. -/
theorem lemma_2_1_mass {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → |latticeMass K R / R ^ d - 1| ≤ C / R ^ k :=
  lemma_2_1_mass_proof hK k

/-- Lemma 2.1, proof (the Poisson summation formula, Stein–Weiss 1971, Ch. VII, Cor. 2.6), proved
for even smooth compactly supported functions on `ℝ^d` in the cosine form of `PoissonSummation`. -/
theorem lemma_2_1_poisson_summation : PoissonSummation :=
  lemma_2_1_poisson_summation_proof

/-- Lemma 2.1 (torus positivity via Poisson summation): for an admissible `K` and `R > 0`,
`Z_R ≥ R^d`, and for every `L ≥ 1` the circulant matrix `[J_{R,L}(x-y)]` is positive
semidefinite with eigenvalues at most `1`. -/
theorem lemma_2_1_psd {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {R : ℝ} (hR : 0 < R) (L : ℕ) [NeZero L] :
    R ^ d ≤ latticeMass K R ∧ IsPosSemidefKernel (kacProfile K R L) ∧
      ∀ v : Torus d L → ℝ,
        ∑ x, ∑ y, kacProfile K R L (x - y) * v x * v y ≤ ∑ x, v x ^ 2 :=
  lemma_2_1_psd_proof hK hR L

/-- Proposition 2.2 (proof, first step): for a positive semidefinite coupling profile, `J - P₀`
is positive semidefinite, where `P₀` is the projection onto constants (entries `N⁻¹`). -/
theorem prop_2_2_projection {Λ : Type} [AddCommGroup Λ] [Fintype Λ] (J : Λ → ℝ)
    (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J) (v : Λ → ℝ) :
    (∑ x, v x) ^ 2 / Fintype.card Λ ≤ ∑ x, ∑ y, J (x - y) * v x * v y :=
  prop_2_2_projection_proof J hJ hpsd v

/-- (11), the Gaussian interpolation identity (Talagrand 2011; Panchenko 2013), proved: for
independent centered Gaussian Hamiltonians `X`, `Y` on a finite configuration set,
`φ(t) = E log ∑_σ exp(√t X_σ + √(1-t) Y_σ)` is continuous on `[0,1]` and
`φ'(t) = ½ E⟨Δ(σ¹,σ¹) - Δ(σ¹,σ²)⟩_t` on `(0,1)`, `Δ = C_X - C_Y`. -/
theorem eq_11_gaussian_interpolation : GaussianInterpolation :=
  eq_11_gaussian_interpolation_proof

/-- Proposition 2.2 (exact SK upper comparison): for a positive semidefinite coupling profile
on `N` sites and every `β`, `p_L(β; J) ≤ p_{N,β} ≤ P_β`, given Guerra's bound. -/
theorem prop_2_2 {Λ : Type} [AddCommGroup Λ] [Fintype Λ]
    [DecidableEq Λ] (J : Λ → ℝ) (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J)
    (β P : ℝ) (hG : GuerraBound β P) :
    kacPressure J β ≤ skPressure (Fintype.card Λ) β ∧ skPressure (Fintype.card Λ) β ≤ P :=
  prop_2_2_proof J hJ hpsd β P hG

/-- Proposition 2.4 (proof, Schur's test): a symmetric nonnegative matrix `W` with a positive
vector `h` satisfying `W h = h` has `uᵀ W u ≤ ‖u‖²`. -/
theorem prop_2_4_schur {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (hsymm : ∀ b c, W b c = W c b)
    (hnn : ∀ b c, 0 ≤ W b c) (h : ι → ℝ) (hpos : ∀ b, 0 < h b)
    (hfix : ∀ b, ∑ c, W b c * h c = h b) (u : ι → ℝ) :
    ∑ b, ∑ c, W b c * u b * u c ≤ ∑ b, u b ^ 2 :=
  prop_2_4_schur_proof W hsymm hnn h hpos hfix u

/-- Proposition 2.4 (quantitative Franz–Toninelli lower bound): for a coupling profile `J` on
`Λ_L` (`d ≥ 1`), `β > 1` and an integer `2 ≤ ℓ ≤ L`,
`P_β - p_L(β; J) ≤ C_β ℓ^{-7d/10} + (β²/4) ω_{4ℓ}(J)`, where `C_β ≥ 0` is the constant of the
Aronow–Lopatto bound. -/
theorem prop_2_4 {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    (J : Torus d L → ℝ) (hJ : IsCouplingProfile J) {β P C : ℝ} (hβ : 1 < β) (hC : 0 ≤ C)
    (hAL : ALFiniteSizeBound β P C) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    P - kacPressure J β ≤
      C * (ℓ : ℝ) ^ (-(7 * d / 10 : ℝ)) + β ^ 2 / 4 * omegaTorus J (4 * ℓ) :=
  prop_2_4_proof hd J hJ hβ hC hAL ℓ hℓ hℓL

/-- Lemma 2.5 (oscillation of the Kac profile): for `K` supported in `{|x|_∞ ≤ rK}` with
Lipschitz constant `Lip` for `|·|_∞`, `R ≥ 1` with `Z_R ≥ R^d/2`, `ρ ≤ R` (the paper takes
`1 ≤ ρ`; integer radii suffice for its use `ρ = 4ℓ`) and `L ≥ 1`,
`ω_ρ(J_{R,L}) ≤ ω_ρ(J_R) ≤ 2(2rK+3)^d Lip ρ / R`. -/
theorem lemma_2_5 {d : ℕ} {K : (Fin d → ℝ) → ℝ} {rK : ℝ} (hK : Admissible d K rK)
    (Lip : NNReal) (hLip : LipschitzWith Lip K) {R : ℝ} (hR : 1 ≤ R)
    (hZ : R ^ d / 2 ≤ latticeMass K R) (ρ : ℕ) (hρR : (ρ : ℝ) ≤ R) (L : ℕ)
    [NeZero L] :
    omegaTorus (kacProfile K R L) ρ ≤ omegaZ (latticeProfile K R) ρ ∧
      omegaZ (latticeProfile K R) ρ ≤ 2 * (2 * rK + 3) ^ d * Lip * ρ / R :=
  lemma_2_5_proof hK Lip hLip hR hZ ρ hρR L

/-- Theorem 1.1(a), proof (the scale `ℓ = ⌈R^{10/(10+7d)}⌉`): for large `R`,
`2 ≤ ℓ ≤ R/4`, `ℓ^{-7d/10} ≤ R^{-a(d)}` and `ℓ/R ≤ 2 R^{-a(d)}`. -/
theorem theorem_1_1_a_scale {d : ℕ} (hd : 1 ≤ d) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      2 ≤ ⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) ≤ R / 4 ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) ^ (-(7 * d / 10 : ℝ)) ≤ R ^ (-rateExponent d) ∧
      (⌈R ^ (10 / (10 + 7 * d : ℝ))⌉₊ : ℝ) / R ≤ 2 * R ^ (-rateExponent d) :=
  theorem_1_1_a_scale_proof hd

/-- Section 1.1 (`P_β := lim_N p_{N,β}`): for every `β` the SK pressures converge, and
`p_{N,β} ≤ lim_N p_{N,β}` for every `N ≥ 1` (by superadditivity of `N p_{N,β}`). -/
theorem sec_1_1_sk_limit (β : ℝ) :
    Tendsto (fun N : ℕ => skPressure N β) atTop (𝓝 (skLimit β)) ∧
      ∀ N : ℕ, 1 ≤ N → skPressure N β ≤ skLimit β :=
  sec_1_1_sk_limit_proof β

/-- **Theorem 1.1(a)**, (5) (quantitative Kac free energy): for `d ≥ 1` and an admissible `K`
there is `R₁ = R₁(d, K)` such that for every `β > 1` and every constant `Cβ` of the
Aronow–Lopatto bound at `P_β = lim_N p_{N,β}` there is `C` with
`0 ≤ P_β - p_{L,R}(β) ≤ C R^{-a(d)}` for all `R ≥ R₁` and all integers `L ≥ R`. -/
theorem theorem_1_1_a {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        0 ≤ skLimit β - kacPressure (kacProfile K R L) β ∧
        skLimit β - kacPressure (kacProfile K R L) β ≤ C * R ^ (-rateExponent d) :=
  theorem_1_1_a_proof hd hK

/-- Theorem 1.1(a), qualitative form (the Franz–Toninelli convergence cited in Section 1): for
`d ≥ 1`, an admissible `K`, every `β` and every `ε > 0`, `0 ≤ P_β - p_{L,R}(β) ≤ ε` for all
large `R` and all integers `L ≥ R`, with `P_β = lim_N p_{N,β}`. -/
theorem theorem_1_1_a_convergence {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) (β : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      0 ≤ skLimit β - kacPressure (kacProfile K R L) β ∧
      skLimit β - kacPressure (kacProfile K R L) β ≤ ε :=
  theorem_1_1_a_convergence_proof hd hK β ε hε

/-! ## Section 3 -/

/-- Lemma 3.1 (first inequality of (16), periodization contraction): for nonnegative summable `f`,
`h` on `ℤ^d` and every `L ≥ 1`, `∑_x (√(Π_L f)(x) - √(Π_L h)(x))² ≤ ∑_y (√f(y) - √h(y))²`. -/
theorem lemma_3_1_periodize {d L : ℕ} [NeZero L] (f h : (Fin d → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hh : ∀ y, 0 ≤ h y) (hfs : Summable f) (hhs : Summable h) :
    ∑ x, (Real.sqrt (periodize L f x) - Real.sqrt (periodize L h x)) ^ 2 ≤
      ∑' y, (Real.sqrt (f y) - Real.sqrt (h y)) ^ 2 :=
  lemma_3_1_periodize_proof f h hf hh hfs hhs

/-- Lemma 3.1 (proof, the two square-root bounds):
`(√b - √a)² ≤ (b-a)²/a` for `a > 0`, `b ≥ 0`, and `(√b - √a)² ≤ |b - a|` for `a, b ≥ 0`. -/
theorem lemma_3_1_sqrt_bounds :
    (∀ a b : ℝ, 0 < a → 0 ≤ b → (Real.sqrt b - Real.sqrt a) ^ 2 ≤ (b - a) ^ 2 / a) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (Real.sqrt b - Real.sqrt a) ^ 2 ≤ |b - a|) :=
  lemma_3_1_sqrt_bounds_proof

/-- Lemma 3.1 (proof, Glaeser's inequality): a nonnegative `C²` function `f` on `ℝ` with
`|f''| ≤ M` (`M > 0`) satisfies `|f'(x)|² ≤ 2 M f(x)`. -/
theorem lemma_3_1_glaeser (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hnn : ∀ x, 0 ≤ f x) (M : ℝ)
    (hM : 0 < M) (hf2 : ∀ x, |deriv (deriv f) x| ≤ M) (x : ℝ) :
    deriv f x ^ 2 ≤ 2 * M * f x :=
  lemma_3_1_glaeser_proof f hf hnn M hM hf2 x

/-- Theorem 1.1(b), proof of (17) (the choice `s = R^{-5a/6}`, `u = R^{-2a/3}`): for
`0 < a ≤ 1` and `R ≥ 1`, `R^{-a}/s + s/u + u^{1/4} + R^{-1} u^{-1/4} + s ≤ 5 R^{-a/6}`. -/
theorem theorem_1_1_b_exponents {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R) :
    R ^ (-a) / R ^ (-(5 * a / 6)) + R ^ (-(5 * a / 6)) / R ^ (-(2 * a / 3)) +
        (R ^ (-(2 * a / 3))) ^ (1 / 4 : ℝ) + R⁻¹ * (R ^ (-(2 * a / 3))) ^ (-(1 / 4 : ℝ)) +
        R ^ (-(5 * a / 6)) ≤
      5 * R ^ (-(a / 6)) :=
  theorem_1_1_b_exponents_proof ha ha1 hR

/-- Proposition 3.2 (proof, telescoping): if each of `l` steps has second moment at most `ε`
(for any measure), their sum has second moment at most `l² ε`. -/
theorem prop_3_2_telescope {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : ℕ) (X : Fin l → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (ε : ℝ)
    (hε : ∀ i, ∫ w, X i w ^ 2 ∂μ ≤ ε) :
    ∫ w, (∑ i, X i w) ^ 2 ∂μ ≤ (l : ℝ) ^ 2 * ε :=
  prop_3_2_telescope_proof μ l X hX ε hε

/-- Proposition 3.2 (proof, the super-range exponent): for `c < a(d)/12` (in particular for
every `0 < c < a(d)/12`), `(R^{1+c}/R)² R^{-a(d)/6} = R^{2c - a(d)/6} → 0` as `R → ∞`. -/
theorem prop_3_2_exponent {d : ℕ} {c : ℝ}
    (hca : c < rateExponent d / 12) :
    Tendsto (fun R : ℝ => (R ^ (1 + c) / R) ^ 2 * R ^ (-(rateExponent d / 6))) atTop (𝓝 0) :=
  prop_3_2_exponent_proof hca

/-- Lemma 3.3 (proof, two-site exchange): exchanging two sites `x, y` changes the bond
variances `v_{(i,j)} = J(i-j)/2` by at most `2 ∑_z |J(z) - J(z + x - y)|` in total. -/
theorem lemma_3_3_swap {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ] (J : Λ → ℝ)
    (heven : ∀ z, J (-z) = J z) (x y : Λ) :
    ∑ i, ∑ j, |J (Equiv.swap x y i - Equiv.swap x y j) / 2 - J (i - j) / 2| ≤
      2 * ∑ z, |J z - J (z + x - y)| :=
  lemma_3_3_swap_proof J heven x y

/-- Theorem 1.1(b), proof (the pressure-to-gradient inequality): for coupling profiles `J`, `H`
on a finite abelian group with `H` positive semidefinite, any `D` and `s`, and Guerra's bound,
`(β²/4) s N⁻¹ ∑_{x,y} D(x-y) E⟨1 - q_x q_y⟩ ≤ P_β - p_L(β; J)
  + (β²/2) (∑_z |H(z) - J(z) - s D(z)| + ∑_z (√H(z) - √J(z))²)`.
For `H = J_s` and `D = A J`, this is the comparison step toward (17); the asymptotic bound
also uses the pressure, heat and Hellinger estimates. -/
theorem theorem_1_1_b_comparison {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J H D : Λ → ℝ) (hJ : IsCouplingProfile J) (hH : IsCouplingProfile H)
    (hpsd : IsPosSemidefKernel H) (β P s : ℝ) (hG : GuerraBound β P) :
    β ^ 2 / 4 * s * gradForm J D β ≤ P - kacPressure J β +
      β ^ 2 / 2 * ((∑ z, |H z - J z - s * D z|) +
        ∑ z, (Real.sqrt (H z) - Real.sqrt (J z)) ^ 2) :=
  theorem_1_1_b_comparison_proof J H D hJ hH hpsd β P s hG

/-- Proposition 2.2 at `P = P_β` (exact SK upper comparison, with Guerra's bound at the SK limit
proved here from the superadditivity of the SK free energy and Fekete's lemma): for a positive
semidefinite coupling profile `J` on `N` sites, `p_L(β; J) ≤ p_{N,β} ≤ P_β`. -/
theorem prop_2_2_at_limit {Λ : Type} [AddCommGroup Λ] [Fintype Λ]
    [DecidableEq Λ] (J : Λ → ℝ) (hJ : IsCouplingProfile J) (hpsd : IsPosSemidefKernel J)
    (β : ℝ) :
    kacPressure J β ≤ skPressure (Fintype.card Λ) β ∧
      skPressure (Fintype.card Λ) β ≤ skLimit β :=
  prop_2_2_proof J hJ hpsd β (skLimit β) (SK.limit β).2

/-- Theorem 1.1(b), proof (the pressure-to-gradient inequality) at `P = P_β`, with Guerra's bound at
the SK limit proved: for coupling profiles `J`, `H` with `H` positive semidefinite, any `D` and `s`,
`(β²/4) s N⁻¹ ∑_{x,y} D(x-y) E⟨1 - q_x q_y⟩ ≤ P_β - p_L(β; J)
  + (β²/2) (∑_z |H(z) - J(z) - s D(z)| + ∑_z (√H(z) - √J(z))²)`. -/
theorem theorem_1_1_b_comparison_at_limit {Λ : Type} [AddCommGroup Λ] [Fintype Λ] [DecidableEq Λ]
    (J H D : Λ → ℝ) (hJ : IsCouplingProfile J) (hH : IsCouplingProfile H)
    (hpsd : IsPosSemidefKernel H) (β s : ℝ) :
    β ^ 2 / 4 * s * gradForm J D β ≤ skLimit β - kacPressure J β +
      β ^ 2 / 2 * ((∑ z, |H z - J z - s * D z|) +
        ∑ z, (Real.sqrt (H z) - Real.sqrt (J z)) ^ 2) :=
  theorem_1_1_b_comparison_proof J H D hJ hH hpsd β (skLimit β) s (SK.limit β).2

/-! ## Headline results: Theorems 1.1(b)–1.4 and Corollary 1.5 -/

/-- **Theorem 1.1(b)**, (6) (spatial overlap gradient bound): for `d ≥ 1` and an admissible `K`
there is `R₁ = R₁(d, K)` such that for every `β > 1` and every constant `Cβ` of the
Aronow–Lopatto bound at `P_β = lim_N p_{N,β}` there is `C` such that for all `R ≥ R₁` and all
integers `L ≥ R` the symmetric positive semidefinite convolution square root `B = J^{1/2}` of
`J = J_{R,L}` exists and the gradient energy `E_R = E⟨(F, -A F)⟩` of `F = J^{1/2} q`, `A = R² Δ`,
equals `R² ∑_j E⟨|F(e_j) - F(0)|²⟩` and `N⁻¹ ∑_{x,y} (A J)(x-y) E⟨1 - q_x q_y⟩`, and satisfies
`E_R ≤ C R^{-a(d)/6}`. -/
theorem theorem_1_1_b {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        let J := kacProfile K R L
        ∃ B : Torus d L → ℝ, IsSpatialRoot J B ∧
          spatialEnergy J B R β = originEnergy J B R β ∧
          spatialEnergy J B R β = gradForm J (scaledLap R J) β ∧
          spatialEnergy J B R β ≤ C * R ^ (-(rateExponent d / 6)) :=
  theorem_1_1_b_proof hd hK

/-! ## Sections 3 and 4.1: synchronization, deviation suppression, energy identity -/

/-- **Proposition 3.2** (super-range synchronization, the telescoping bound): for `d ≥ 1` and an
admissible `K` there is `R₁` such that for every `β > 1` and every constant `Cβ` of the
Aronow–Lopatto bound there is `C` with
`E⟨((J q)_{x+z} - (J q)_x)²⟩ ≤ C (|z|₁ / R)² R^{-a(d)/6}` for all `R ≥ R₁`, integers `L ≥ R`,
sites `x` and displacements `z ∈ ℤ^d`. -/
theorem prop_3_2 {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ β Cβ : ℝ, 1 < β → ALFiniteSizeBound β (skLimit β) Cβ →
      ∃ C : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
        ∀ (x : Torus d L) (z : Fin d → ℤ),
          kacMoment (kacProfile K R L) β (Fin 2) (fun σ =>
            (jOverlap (kacProfile K R L) (σ 0) (σ 1) (x + reduceMod d L z) -
              jOverlap (kacProfile K R L) (σ 0) (σ 1) x) ^ 2) ≤
          C * ((∑ i, |(z i : ℝ)|) / R) ^ 2 * R ^ (-(rateExponent d / 6)) :=
  prop_3_2_proof hd hK

/-- **Proposition 3.2** (super-range synchronization, windows): for `0 < c < a(d)/12`, along any
sequence with `R_n → ∞` and `L_n / R_n^{1+c} → ∞`, on cubic windows `D_n` of side
`⌊A₀ R_n^{1+c}⌋` the window overlap and the `J`-weighted overlap agree in mean square, uniformly
over the sites of the window: `sup_{x ∈ D_n} E⟨((J q)_x - R_{D_n}(σ¹, σ²))²⟩ → 0`. -/
theorem prop_3_2_window {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (x₀ : ∀ n, Torus d (L n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊,
      kacMoment (kacProfile K (R n) (L n)) β (Fin 2) (fun σ =>
        (jOverlap (kacProfile K (R n) (L n)) (σ 0) (σ 1) x -
          overlap (cube (x₀ n) ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1)) ^ 2) ≤ ε :=
  prop_3_2_window_proof hd hK hβ hc hca Cβ hAL L R hR hLR A₀ hA₀ x₀

/-- **Proposition 3.4** (synchronization of single-temperature local monomials): under the
hypotheses of Theorem 1.2(a), for a single-site function `f` of `n` replicas with `|f| ≤ 1` and two
cubic windows with sides tending to infinity in a common cube of side at most `A₀ R_n^{1+c}`,
`E⟨|φ_C - φ_{C'}|²⟩ → 0`. -/
theorem prop_3_4 {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ)
    {k : ℕ} (f : (Fin k → Bool) → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (x x' : ∀ n, Torus d (L n)) (s s' : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hs' : Tendsto s' atTop atTop)
    (hdiam : ∀ n, ∃ x₀ : Torus d (L n), cube (x n) (s n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊ ∧
      cube (x' n) (s' n) ⊆ cube x₀ ⌊A₀ * R n ^ (1 + c)⌋₊) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin k) fun σ =>
      (siteAvg (cube (x n) (s n)) f σ - siteAvg (cube (x' n) (s' n)) f σ) ^ 2) atTop (𝓝 0) :=
  prop_3_4_proof hd hK hβ hc hca Cβ hAL L R hR hLR A₀ f hf x x' s s' hs hs' hdiam

/-- **Lemma 4.1** (macroblock deviation suppression): under the hypotheses of Theorem 1.2(a),
given Aronow–Lopatto's SK deviation bound (Lemma 3.4) for the constructions `Cons`, on the
macroblock `D_0 = {0, …, W-1}^d`, `W = ⌊A₀ R_n^{1+c}⌋`, for
every construction and `δ > 0` there is `η₀ > 0` with `E⟨1_{E_{D_0}(η, δ)}⟩ → 0` for each
`0 < η ≤ η₀`. -/
theorem lemma_4_1 {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (Cons : Set Construction) (hdev : SKDeviationBound β Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    ∀ κ ∈ Cons, ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ)) atTop (𝓝 0) :=
  lemma_4_1_transfer hd hK hβ hc hca Cβ hAL Cons hdev L R hR hLR A₀ hA₀

/-- **Lemma 4.1**, uniform form (the printed supremum over constructions and tolerances):
under the hypotheses of Theorem 1.2(a), if the zero-field SK model satisfies the deviation bound
of Aronow–Lopatto (*Overlap structure*, Lemma 3.4, (3.14)) with constants `η₀, C, c₀ > 0, M₀`
common to all constructions in `Cons` with `ℓ` replicas, then on the macroblock
`D_0 = {0, …, W-1}^d`, `W = ⌊A₀ R_n^{1+c}⌋`, eventually
`E⟨1_{E_{D_0}(η, δ)}⟩ < ε` for every such construction and every `0 < η ≤ η₀` at once. -/
theorem lemma_4_1_sup {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) {Cβ : ℝ} (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (Cons : Set Construction) (ℓ : ℕ) (δ η₀ C c₀ : ℝ) (hc₀ : 0 < c₀) (M₀ : ℕ)
    (hsk : ∀ κ ∈ Cons, κ.ℓ = ℓ → ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ N : ℕ, M₀ ≤ N →
      skMoment N β (Fin κ.ℓ) (deviation Finset.univ κ η δ) ≤ C * Real.exp (-(c₀ * N))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ κ ∈ Cons, κ.ℓ = ℓ → ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      kacMoment (kacProfile K (R n) (L n)) β (Fin κ.ℓ)
        (deviation (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) κ η δ) < ε :=
  lemma_4_1_uniform hd hK hβ hc hca hAL L R hR hLR A₀ hA₀ Cons ℓ δ η₀ C c₀ hc₀ M₀ hsk

/-- **Lemma 4.2** (second-moment energy identity): under the hypotheses of Theorem 1.2(a), if the
SK limit `P_β` has derivative `(β/2)(1 - q2)` at `β` (Aronow–Lopatto Lemma B.1 and Corollary B.2,
with `q2 = ∫ q² μ_β(dq)`), then `E⟨R_{D_0}(σ¹, σ²)²⟩ → q2` on the macroblock
`D_0 = {0, …, W-1}^d`, `W = ⌊A₀ R_n^{1+c}⌋`. -/
theorem lemma_4_2 {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    Tendsto (fun n => kacMoment (kacProfile K (R n) (L n)) β (Fin 2) fun σ =>
      overlap (cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) (σ 0) (σ 1) ^ 2) atTop (𝓝 q2) :=
  lemma_4_2_proof kacMoment_translate hd hK hβ hc hca Cβ hAL q2 hq2 L R hR hLR A₀ hA₀
      (prop_3_2_window hd hK hβ hc hca Cβ hAL L R hR hLR A₀ hA₀ fun _ => 0)

/-- **Section 4.3** (the inputs of the limit arguments hold for the Kac model): under the
hypotheses of Theorem 1.2(a), the Kac systems `J_{R_n, L_n}` with the macroblocks
`D_0 = {0, …, W-1}^d`, `W = ⌊A₀ R_n^{1+c}⌋`, satisfy `LocalInputs` (positive semidefinite coupling
profiles of vanishing maximum, growing windows, the energy identity, cavity covariance
synchronization and deviation suppression). -/
theorem sec_4_3_inputs {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} {rK : ℝ}
    (hK : Admissible d K rK) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (hca : c < rateExponent d / 12) (Cβ : ℝ) (hAL : ALFiniteSizeBound β (skLimit β) Cβ)
    (q2 : ℝ) (hq2 : HasDerivAt skLimit (β / 2 * (1 - q2)) β) (Cons : Set Construction)
    (hdev : SKDeviationBound β Cons)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n ^ (1 + c)) atTop atTop) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    LocalInputs β q2 Cons (fun n => kacProfile K (R n) (L n))
      (fun n => cube 0 ⌊A₀ * R n ^ (1 + c)⌋₊) :=
  sec_4_3_inputs_proof window_sync_closed deviation_closed energy_closed hd hK hβ hc hca Cβ hAL q2
      hq2 Cons hdev L R hR hLR A₀ hA₀

/-! ## Section 6 -/

/-- Section 6.2 (the tail bound): for nonincreasing `λ₀ ≥ λ₁ ≥ ⋯ ≥ 0` with `∑ λ_j ≤ 1`, the
tail after the first `k` terms satisfies `∑_{j ≥ k} λ_j² ≤ 1/(k+1)`. -/
theorem sec_6_2_gram_tail (lam : ℕ → ℝ) (hnn : ∀ j, 0 ≤ lam j) (hanti : Antitone lam)
    (hsum : Summable lam) (h1 : ∑' j, lam j ≤ 1) (k : ℕ) :
    ∑' j, lam (j + k) ^ 2 ≤ 1 / ((k : ℝ) + 1) :=
  sec_6_2_gram_tail_proof lam hnn hanti hsum h1 k

end KacSpinGlass
