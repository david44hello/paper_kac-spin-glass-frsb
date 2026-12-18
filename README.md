# Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 18, 2026; first version `v1`, December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25322415](https://doi.org/10.5281/zenodo.25322415) · [Zenodo (`v1`): 10.5281/zenodo.25322416](https://doi.org/10.5281/zenodo.25322416)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v2/lean

This repository contains the frozen manuscript ([`paper/kac_spin_glass_frsb_v2.pdf`](paper/kac_spin_glass_frsb_v2.pdf), `v2`; `v1` preserved alongside), public LaTeX source ([`paper/kac_spin_glass_frsb.tex`](paper/kac_spin_glass_frsb.tex)) with figure ([`paper/fig1_kac_scales.pdf`](paper/fig1_kac_scales.pdf)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension*.

## Summary

Franz and Toninelli (2004) proved that the free energy of finite-dimensional Kac spin glasses converges to the Sherrington–Kirkpatrick (SK) Parisi free energy as the interaction range `R → ∞`, whereas their overlap theorem required added random perturbations. We resolve the unperturbed zero-field Kac model in every dimension `d ≥ 1` and at every `β > 1` for all smooth, even, nonnegative, compactly supported profiles with nonnegative Fourier transform (zeros allowed). As `R → ∞` with torus side `L ≫ R^(1+c)` (`0 < c < a(d)/12`, `a(d) = 7d/(7d+10)`), on growing cubic windows of diameter `O(R^(1+c))` the multi-replica overlap array converges to the symmetrized SK Ruelle cascade, yielding full replica symmetry breaking, ultrametricity, Poisson–Dirichlet clusters, and exact non-self-averaging variance. We also identify limiting quenched spin laws and infinite-volume Gibbs measures, prove zero-field temperature chaos on all growing cubic windows, and transfer every result to infinite-volume-first limits including Aizenman–Wehr metastates. The key inputs are a free-energy rate `O(R^(−a(d)))` and a heat-semigroup gradient bound. To the extent permitted by Mathlib, the main results are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/kac_spin_glass_frsb_v2.pdf` | Frozen `v2` manuscript PDF (25 pages) |
| `paper/kac_spin_glass_frsb.tex` | Public LaTeX source for `v2` |
| `paper/fig1_kac_scales.pdf` | Figure 1 PDF for `v2` |
| `paper/kac_spin_glass_frsb_v1.pdf` | Frozen `v1` manuscript PDF (22 pages, preserved) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`KacSpinGlass`, `25` unconditional `PROVED` + `21` conditional `PROVED GIVEN` = `46` mapped declarations across `86` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`25` unconditional `PROVED` + `21` conditional `PROVED GIVEN` = `46` mapped declarations, `0` custom axioms; limit-object identification in Sections 4.3, 5.1, and 6 kept in paper):** To the extent permitted by Mathlib, the main results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`; checked with `lake comparator` using `nanoda 0.4.32`). Theorem 1.1 is verified given only the Aronow–Lopatto finite-size bound; Theorems 1.2–1.4 and Corollary 1.5 are verified in moment form, for continuous tests, from the Kac estimates of Propositions 3.2 and 3.4 and Lemmas 4.1 and 4.2, given cited results of Aronow and Lopatto and the identification of the limit objects in Sections 4.3, 5.1, and 6, which is not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
