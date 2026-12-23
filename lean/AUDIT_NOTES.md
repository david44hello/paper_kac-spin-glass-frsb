# Notes on scope

## Inputs

No theorem has a step of the paper's own proofs as a hypothesis. The project declares no axioms. The hypotheses of the main theorems are of three kinds.

**Conditions of the theorems in the paper:** `Admissible` (the interaction profile), `β > 1`, `0 < c < a(d)/12`, the growth of the sizes and of the windows.

**Objects of the SK model at inverse temperature β:**

- `IsParisiMeasure β μ φ u V φ₃`: `μ` is a probability measure on `[0,1]` that minimizes the Parisi functional, and `φ, u, V, φ₃` are the solution of its Parisi equation with the first three derivatives in `x`. That a minimizer with such a solution exists, and that there is only one minimizer, is cited and not proved here. `WHAT_TO_READ.md` has the sources.
- `IsParisiDiffusionOf β μ u P B X`: the diffusion of this equation. `exists_isParisiDiffusionOf` proves that it exists.

**Theorems of other authors about these objects:** `ALFiniteSizeBound`, `ALLemma34`, `ALLemma53`, `ALProp54`, `ALLemmaB1`, `LopattoTheorem`. The table in `WHAT_TO_READ.md` has the sources. Each says what its source prints, for the SK model without field, or less:

- `ALProp54` is only the last part of Proposition 5.4, the countable set. The part about the directing measure is proved here for the Kac limits.
- `LopattoTheorem` asks only for a continuous density. In the source it is smooth.

Theorem 1.2 of the overlap paper, the law of its limit array, is not used. The Ghirlanda–Guerra identities, ultrametricity, the signs and the clusters are proved here for the limits of the Kac model.

## Conventions

- Spins are Booleans, and `spin` gives the value `1` or `-1`.
- `kacCoeff` has the ordered pairs `(x, y)` of the paper, the diagonal included. `skCoeff` has the unordered pairs `i < j`, as in the paper of Aronow and Lopatto on the finite-size bound.
- `skLimit β` is defined with `limUnder`. `sec_1_1_sk_limit` proves that the limit exists, and that the free energies converge from below. In the paper of Aronow and Lopatto on the finite-size bound `P_β` is the minimum of the Parisi functional. By the Parisi formula (Talagrand, Ann. of Math. 163 (2006), 221–263) this is the same number.
- `gram v` and all limit arrays have the diagonal `1`. In the paper only the entries with `a < b` occur.
- `topPoint μ` is the largest point of the support, `q_β` in the paper.
- `cascadeLaw K ρ` is the law of an array with the diagonal `K`. The theorems use `K = 1`.
- In `coefOne` and `coefTwo` the time of the diffusion is `β² q`.
- `quenchedSpinLaw` and `cavityMeasure` have default values for weights that are not integrable. `theorem_1_3_weights` proves that this has probability zero.
- `IsVolumeLimit` allows other sizes `L_k` for every range `R`. Only the laws of the states must converge.

## Theorem 1.2 (a)

`theorem_1_2_a` tests with continuous functions of the overlaps of finitely many replicas. The arrays take values in a compact space, so this is weak convergence of the laws. `theorem_1_2_a_limit` has all sentences of "In particular" with one exception: Lean proves the law of the partition of `n` labels into clusters for every `n`. That its ranked block frequencies have the law `PD(μ_β([0,q]), 0)` is a classical theorem, and it is not formalized (see the lines after (8.5) in the overlap paper, which cite L. Petrov, *A two-parameter family of infinite-dimensional diffusions in the Kingman simplex*, Funct. Anal. Appl. 43 (2009), 279–296, Sections 1.3 and 2.3).

## Checks

The axiom report `AUDIT.md` lists the axioms of every declaration in `CLAIM_MAP.tsv`. `lake comparator` compares `RegistryChallenge.lean` with the library: all statements and definitions must agree, and the proofs are checked again by independent kernels.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
