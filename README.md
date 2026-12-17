# Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension*.

## Summary

Franz and Toninelli (2004) showed that finite-dimensional Gaussian spin glasses with Kac interactions of range `R` have the Sherrington–Kirkpatrick (SK) Parisi free energy as `R → ∞` after the thermodynamic limit, but their overlap results needed random perturbations of the Hamiltonian. This paper treats the original unperturbed model at zero field, in every dimension `d ≥ 1` and at every inverse temperature `β > 1`. On growing windows of diameter `O(R^(1+c))`, the local overlap array converges to the SK Ruelle probability cascade: full replica symmetry breaking (absolute-overlap support `[0, q_β]`), ultrametricity, Poisson–Dirichlet cluster weights, and non-self-averaging. The paper also identifies the limiting quenched spin laws and the limiting random Gibbs measure, and proves zero-field local temperature chaos. The key input is the free-energy rate `0 ≤ P_β − p_{L,R}(β) ≤ C R^(−a(d))`, `a(d) = 7d/(7d+10)`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/kac_spin_glass_frsb_v1.pdf` | Frozen `v1` manuscript PDF (22 pages) |
| `paper/kac_spin_glass_frsb.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`KacSpinGlass`, `23` unconditional `PROVED` + `4` conditional `PROVED GIVEN` = `27` mapped declarations across `36` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`23` unconditional `PROVED` + `4` conditional `PROVED GIVEN` = `27` mapped declarations, `0` custom axioms; Theorem 1.1(b), Theorems 1.2–1.4, and Corollary 1.5 kept in paper):** The two-sided free-energy rate of Theorem 1.1(a), `0 ≤ P_β − p_{L,R}(β) ≤ C R^(−a(d))`, is verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, given only the Aronow–Lopatto `N^(−7/10)` finite-size bound as an explicit hypothesis; the convergence of the Kac free energy to `P_β` is proved in Lean 4 with no cited input. Gaussian interpolation (11) and multidimensional Poisson summation are proved in Lean, and the pressure-to-gradient comparison toward Theorem 1.1(b) is proved given Guerra's bound. Theorem 1.1(b) itself, Theorems 1.2–1.4, and Corollary 1.5 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
