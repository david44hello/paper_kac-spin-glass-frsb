# Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/GCFMT.BGVWT  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25557561  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25322415  
**Hexagon Math:** https://hexagonmath.org/2612.03666

## Abstract

Franz and Toninelli (2004) proved that the free energy of finite-dimensional Kac spin glasses converges to the Sherrington-Kirkpatrick (SK) Parisi free energy as the interaction range R -> infinity, whereas their overlap theorem required added random perturbations. We resolve the unperturbed zero-field Kac model in every dimension d >= 1 and at every beta > 1 for all smooth, even, nonnegative, compactly supported profiles with nonnegative Fourier transform (zeros allowed). As R -> infinity with torus side L >> R^(1+c) (0 < c < a(d)/12, a(d) = 7d/(7d+10)), on growing cubic windows of diameter O(R^(1+c)) the multi-replica overlap array converges to the symmetrized SK Ruelle cascade, yielding full replica symmetry breaking, ultrametricity, Poisson-Dirichlet clusters, and exact non-self-averaging variance. We also identify limiting quenched spin laws and infinite-volume Gibbs measures, prove zero-field temperature chaos on all growing cubic windows, and transfer every result to infinite-volume-first limits including Aizenman-Wehr metastates. The key inputs are a free-energy rate O(R^(-a(d))) and a heat-semigroup gradient bound.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v4/lean (checked with lake comparator using nanoda 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000101&version=1). 18 of 38 checked statements are proved unconditionally (the bound a(d) ≥ 7/17, the existence of admissible profiles, of the limit P_β, of the Gaussian field in Theorem 1.3 and of the limits in Corollary 1.5 for one and for two temperatures, the uniqueness of the limiting array in Theorem 1.2(a), the existence of the Parisi diffusion, the three statements that limits taken jointly with the disorder and states sampled from a metastate are covered by Corollary 1.5, and seven small lemmas that the definitions need), and 20 (Theorems 1.1, 1.2, 1.3 and 1.4 and Corollary 1.5, with the existence of the directing measure on the sphere) are proved from cited theorems passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): [6, Theorem 1.1] (the only one for Theorem 1.1), [4, Lemmas 3.4, 5.3 and B.1 and Proposition 5.4], and [12, Theorem 1.1]. The theorems hold for every minimizer μ_β of the Parisi functional whose Parisi equation has a solution with the bounds of [4, Section 2]. For the clusters in Theorem 1.2(a) Lean proves the law of the random partition. That its ranked frequencies have the law PD(μ_β([0,q]), 0) is not formalized.

## Contents

- `paper/kac_spin_glass_frsb_v4.pdf`: the paper (v4, 33 pages).
- `paper/kac_spin_glass_frsb_v4.tex`: its LaTeX source.
- `paper/fig1_kac_scales.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac-spin-glass-frsb/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac-spin-glass-frsb/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac-spin-glass-frsb/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac-spin-glass-frsb/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:00:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
