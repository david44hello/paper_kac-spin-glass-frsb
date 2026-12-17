# What to read

This folder proves in Lean 4, with Lean's mathematical library Mathlib, the quantitative free-energy bound of Theorem 1.1(a) of the paper, for the zero-field Gaussian Kac spin glass on the periodic torus `(ℤ/Lℤ)^d`:

    0 ≤ P_β − p_{L,R}(β) ≤ C R^{−a(d)},   a(d) = 7d/(7d+10),

for every `d ≥ 1`, every admissible interaction profile `K`, every `β > 1`, every `R ≥ R₁(d, K)` and every integer `L ≥ R` (`KacSpinGlass.thm_1_1_a`), where `P_β = lim_N p_{N,β}` is the SK limit and the only result taken from the literature is the Aronow–Lopatto `N^{−7/10}` bound. Its qualitative form, `0 ≤ P_β − p_{L,R}(β) ≤ ε` for large `R`, uniformly in `L ≥ R`, is proved for every `β` with no cited result at all (`KacSpinGlass.thm_1_1_a_convergence`; the convergence that the paper cites from Franz–Toninelli). It also proves the paper's own steps toward it (Lemma 2.1, Propositions 2.2 and 2.4, Lemma 2.5, the choice of scale), the Gaussian interpolation identity (11), the Poisson summation formula and the existence of the SK limit `P_β` themselves, the pressure-to-gradient inequality behind Theorem 1.1(b), the facts of Section 1.1 about admissible profiles, and several steps of Sections 3 and 6. Two results from the literature enter as explicit hypotheses of some rows; they are listed below with their sources. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Theorem 1.1(b) is not formalized: its pressure-to-gradient inequality is proved (`KacSpinGlass.thm_1_1_b_comparison`), but it also rests on the heat-semigroup estimates (14)–(15), the second inequality of Lemma 3.1 and the identification of the gradient form with the gradient energy through the operator square root of `J`. Theorems 1.2–1.4 and Corollary 1.5 are not formalized: they rest on the cascade, cavity and two-temperature arguments of Sections 3.3–6 and on the results of Aronow–Lopatto and Lopatto cited there.

## The model in Lean

- `Defs/Model.lean`: spins `±1` (encoded by Booleans); Gaussian Hamiltonians `H_g(σ) = ∑_k a(σ,k) g_k` with independent standard Gaussian `g_k`; the expected log partition function `E log ∑_σ exp H_g(σ)`; the zero-field SK pressure `skPressure N β` with the unordered-pair Hamiltonian `β N^{−1/2} ∑_{i<j} g_{ij} σ_i σ_j`; the Kac pressure `kacPressure J β` with the ordered-pair Hamiltonian (3) `β ∑_{x,y} √(J(x−y)/2) g_{x,y} σ_x σ_y`; coupling profiles (10); positive semidefinite circulant kernels.
- `Defs/Kac.lean`: the torus `(ℤ/Lℤ)^d`; admissible profiles (Section 1.1; `|x|_∞` is Mathlib's sup norm on `Fin d → ℝ`, and for an even real `K` the Fourier transform (1) is the cosine transform); `Z_R`, `J_R` and the periodized profile `J_{R,L}` of (2), as the sum of `J_R` over all integer points that reduce to a torus point; the oscillation sums of Definition 2.3 and Lemma 2.5, over integer shifts `|z|_∞ ≤ ρ`; the exponent `a(d)`.
- `Paper/Statements.lean`: one theorem per formalized claim, named by the paper's numbering. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every claim of the paper to its theorem or says why it is not formalized.

## What is taken as given

Each of the following enters as a named proposition in `Defs/`, taken as an explicit hypothesis by exactly the theorems that use it:

1. `GuerraBound β P`: Guerra's bound `p_{N,β} ≤ P` for all `N ≥ 1`, with `P` the SK Parisi free energy (Guerra, Comm. Math. Phys. 233 (2003), Theorem 3). Used only by Proposition 2.2 and the pressure-to-gradient inequality, as printed; Theorem 1.1(a) does not need it.
2. `ALFiniteSizeBound β P C`: `P − p_{N,β} ≤ C N^{−7/10}` for all `N ≥ 2` (Aronow–Lopatto, *An `N^{−7/10}` bound for the finite-size bias of the Sherrington–Kirkpatrick free energy*, Theorem 1.1, for fixed `β > 1`). Used by Proposition 2.4 and Theorem 1.1(a).

In Theorem 1.1(a), item 2 is used at `P = P_β = lim_N p_{N,β}`, the paper's definition of `P_β`; the limit exists and `p_{N,β} ≤ P_β` (`KacSpinGlass.sec_1_1_sk_limit`, by superadditivity of `N p_{N,β}` from the interpolation identity and Fekete's lemma).

The Gaussian interpolation identity (11), which the paper cites (Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011; Panchenko, *The Sherrington–Kirkpatrick Model*, 2013), is not assumed: `GaussianInterpolation` is proved (`KacSpinGlass.eq_11_gaussian_interpolation`) from Gaussian integration by parts. Likewise the Poisson summation formula (Stein–Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, 1971, Ch. VII, Corollary 2.6), in the cosine form `PoissonSummation` for even smooth compactly supported functions on `ℝ^d`, is proved (`KacSpinGlass.lemma_2_1_poisson_summation`), with absolute convergence of the frequency side. For two independent centered Gaussian Hamiltonians `X`, `Y` on a finite configuration set, `φ(t) = E log ∑_σ exp(√t X_σ + √(1−t) Y_σ)` is continuous on `[0,1]` with `φ'(t) = ½ E⟨Δ(σ¹,σ¹) − Δ(σ¹,σ²)⟩_t` on `(0,1)`, `Δ = C_X − C_Y`.

## Where the Lean proofs differ from the printed ones

- Lemma 2.1 is proved for every `R > 0` with the direct lower bound `Z_R ≥ R^d` from the nonnegative terms of Poisson summation at frequency `0`; the asymptotic `Z_R = R^d(1 + O_k(R^{−k}))` is proved separately (`KacSpinGlass.lemma_2_1_mass`, uniformly in `R ≥ 1`). Positive semidefiniteness is derived from the nonnegative Fourier coefficients of `J_{R,L}` by finite Fourier analysis on the torus.
- Proposition 2.2 holds on every finite abelian group and for every real `β`. The comparison model is the unordered-pair SK Hamiltonian of Aronow–Lopatto, so the change of convention in the remark of Section 1.1 is not needed: additive constants cancel in `Δ(σ¹,σ¹) − Δ(σ¹,σ²)`.
- Proposition 2.4 (for `β > 1`) compares with independent unordered-pair SK models on the boxes; the block pressure is the volume-weighted mean of SK pressures by independence of the disorder across boxes, and the quadratic bound applies the stochastic contraction directly to block means.
- Lemma 2.5 is stated for an admissible `K` with a supplied Lipschitz constant and integer radii `ρ ≤ R`, which covers its use `ρ = 4ℓ` (for real `ρ ≥ 1` the oscillation equals that of `⌊ρ⌋`).
- The pressure-to-gradient inequality is stated for general coupling profiles `J`, `H` (`H` positive semidefinite), any `D` and `s`, with `N⁻¹ ∑_{x,y} D(x−y) E⟨1 − q_x q_y⟩` in place of `E⟨(q, −Dq)⟩` (equal when `∑_z D(z) = 0`); the paper applies it with `H = J_s` and `D = AJ`.
- In Proposition 3.2 and Lemma 3.3 only the displayed steps are formalized (the telescoping bound, the exponent, the two-site exchange bound); Lemma 3.1 is formalized in its first inequality and its two elementary steps (square-root bounds, Glaeser's inequality).

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files, scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md). The folder [../comparator](../comparator) runs `lake comparator`, which checks in a sandbox that the library proves exactly the statements of `Challenge.lean` using only the standard axioms: in standard mode, in `--paranoid` mode (which also checks the export with the further kernels leanchecker, leanchecker-paranoid, lean4lean, con-leche, con-ron and the bundled NanoDa), and in a separate standard run with NanoDa 0.4.32 named explicitly (see [../comparator/README.md](../comparator/README.md)).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
