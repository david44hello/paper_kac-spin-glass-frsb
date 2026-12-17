# Lean proofs: the quantitative free-energy bound for Gaussian Kac spin glasses

This folder proves in Lean 4, with Lean's mathematical library, Theorem 1.1(a) of the paper: for the zero-field Gaussian Kac spin glass on `(ℤ/Lℤ)^d` with an admissible interaction profile, `0 ≤ P_β − p_{L,R}(β) ≤ C R^{−7d/(7d+10)}` for every `β > 1`, `R ≥ R₁(d, K)` and integer `L ≥ R`, with `P_β = lim_N p_{N,β}`, taking only the Aronow–Lopatto `N^{−7/10}` bound from the literature; its qualitative form (convergence for every `β`, uniformly in `L ≥ R`) is proved with no cited result. It also proves the steps of Section 2 (torus positivity, the SK upper comparison, the block lower comparison, the oscillation bound), the facts of Section 1.1 about admissible profiles, and steps of Sections 3 and 6. The Gaussian interpolation identity (11), the Poisson summation formula and the existence of the SK limit are proved; Guerra's bound (for Proposition 2.2 and the pressure-to-gradient comparison, as printed) and the Aronow–Lopatto bound enter as explicit hypotheses. The pressure-to-gradient inequality behind Theorem 1.1(b) is also proved. Every theorem uses only Lean's three standard axioms. Theorems 1.1(b), 1.2–1.4 and Corollary 1.5 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 27 mapped rows (18 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
