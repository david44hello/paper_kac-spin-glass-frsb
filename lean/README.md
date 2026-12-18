# Lean proofs: replica symmetry breaking for Gaussian Kac spin glasses

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kac-spin-glass-frsb).

This folder proves in Lean 4, with Lean's mathematical library Mathlib, the main results of the paper for the zero-field Gaussian Kac spin glass on `(ℤ/Lℤ)^d`, to the extent that Mathlib permits. Theorem 1.1 is proved in both parts: the free-energy rate `0 ≤ P_β − p_{L,R}(β) ≤ C R^{−a(d)}` and the gradient energy bound `E_R ≤ C R^{−a(d)/6}`, taking only the Aronow–Lopatto `N^{−7/10}` bound from the literature. Theorems 1.2–1.4 and Corollary 1.5 (overlap arrays, quenched spin laws, temperature chaos, infinite-volume-first limits) are proved in moment form from the paper's Kac-specific estimates (Propositions 3.2 and 3.4, Lemmas 4.1 and 4.2, all proved here), from cited results of Aronow and Lopatto taken as explicit hypotheses, and from the paper's identification step for limit objects, which is not formalized and is also taken as an explicit hypothesis. Every theorem uses only Lean's three standard axioms.

What is proved, what is taken as given, and how the release was checked: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 46 distinct declarations across 46 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
