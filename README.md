# Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/GCFMT.BGVWT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25542436  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25322415](https://doi.org/10.5281/zenodo.25322415) · [Zenodo (`v1`): 10.5281/zenodo.25322416](https://doi.org/10.5281/zenodo.25322416)  

This repository contains the frozen manuscript ([`paper/kac_spin_glass_frsb_v3.pdf`](paper/kac_spin_glass_frsb_v3.pdf), `v3`), public LaTeX source ([`paper/kac_spin_glass_frsb.tex`](paper/kac_spin_glass_frsb.tex)) with figure ([`paper/fig1_kac_scales.pdf`](paper/fig1_kac_scales.pdf)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension*.

## Summary

Franz and Toninelli (2004) proved that the free energy of finite-dimensional Kac spin glasses converges to the Sherrington–Kirkpatrick (SK) Parisi free energy as the interaction range `R → ∞`, whereas their overlap theorem required added random perturbations. We resolve the unperturbed zero-field Kac model in every dimension `d ≥ 1` and at every `β > 1` for all smooth, even, nonnegative, compactly supported profiles with nonnegative Fourier transform (zeros allowed). As `R → ∞` with torus side `L ≫ R^(1+c)` (`0 < c < a(d)/12`, `a(d) = 7d/(7d+10)`), on growing cubic windows of diameter `O(R^(1+c))` the multi-replica overlap array converges to the symmetrized SK Ruelle cascade, yielding full replica symmetry breaking, ultrametricity, Poisson–Dirichlet clusters, and exact non-self-averaging variance. We also identify limiting quenched spin laws and infinite-volume Gibbs measures, prove zero-field temperature chaos on all growing cubic windows, and transfer every result to infinite-volume-first limits including Aizenman–Wehr metastates. The key inputs are a free-energy rate `O(R^(−a(d)))` and a heat-semigroup gradient bound.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/kac_spin_glass_frsb_v3.pdf` | Frozen `v3` manuscript PDF (26 pages) |
| `paper/kac_spin_glass_frsb.tex` | Public LaTeX source for `v3` |
| `paper/fig1_kac_scales.pdf` | Figure 1 PDF |
| `paper/kac_spin_glass_frsb_v1.pdf` | Frozen `v1` manuscript PDF (22 pages, preserved) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`KacSpinGlass`, `25` unconditional `PROVED` + `21` conditional `PROVED GIVEN` = `46` mapped declarations across `86` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 25 of 46 checked statements are proved unconditionally (including Lemmas 2.1 and 2.5, the Gaussian interpolation identity of Section 2 for spin configurations, and the convergence of the free energy without a rate), and 21 (Theorem 1.1, Theorems 1.2, 1.3, and 1.4 and Corollary 1.5 in moment form for continuous tests, Propositions 2.2, 2.4, and 3.4, Proposition 3.2 for cubic windows, Lemmas 4.1 and 4.2, and steps toward them) are proved from cited results of Guerra and of Aronow and Lopatto and, for Theorems 1.2–1.4 and Corollary 1.5, also from the limit law and the identification of the limits, assumed for general Gaussian systems and proved by hand in this paper for the Kac model in Sections 4.3, 5.1, and 6, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.2, Theorem 1.3, Theorem 1.4, Corollary 1.5, and Proposition 3.2 are not formalized as stated.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md).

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
