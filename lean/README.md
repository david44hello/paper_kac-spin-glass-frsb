<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000101](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000101&version=2).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac-spin-glass-frsb/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

This folder proves the main theorems of the paper as they are stated there, with one exception: for the clusters in Theorem 1.2 (a) Lean proves the law of the partition, and not that the ranked frequencies have a Poisson–Dirichlet law.

- **Theorem 1.1** (rate of the free energy and bound on the gradient energy): proved in both parts.
- **Theorem 1.2** (overlap arrays, replica symmetry breaking, ultrametricity, clusters, quenched laws): proved in both parts.
- **Theorem 1.3** (quenched spin laws and the Gibbs measure in infinite volume): proved in both parts.
- **Theorem 1.4** (temperature chaos without field): proved.
- **Corollary 1.5** (infinite volume first): proved for all parts of Theorems 1.2 to 1.4, with metastates.

No theorem has a step of the paper's own proofs as a hypothesis. Theorems of Aronow and Lopatto and of Lopatto on the Sherrington–Kirkpatrick model are cited in the paper. In Lean they are explicit hypotheses. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their sources. All proofs use only Lean's three standard axioms.

The one file with open proofs is `RegistryChallenge.lean`. It states the 31 compared theorems, and seven small lemmas that its definitions need, for an independent check with `lake comparator`. The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md). Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
