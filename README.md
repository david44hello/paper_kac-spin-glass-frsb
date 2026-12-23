# Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25322415](https://doi.org/10.5281/zenodo.25322415)).

In a Kac spin glass the spins $`\sigma_x = \pm 1`$ sit on the torus $`(\mathbb{Z}/L\mathbb{Z})^d`$ and interact with Gaussian couplings over a finite range $`R`$. The interaction profile is smooth, even, nonnegative and compactly supported, its integral is $`1`$, and its Fourier transform is nonnegative. For $`R \to \infty`$ the model approaches the Sherrington–Kirkpatrick (SK) model of mean-field theory. The paper proves that, without field and at every inverse temperature $`\beta > 1`$, the overlaps of replicas in growing windows then have the law which Parisi's theory predicts for the SK model.

The theorems use results of other authors on the SK model, by Aronow and Lopatto and by Lopatto. The paper cites these results. In Lean they are explicit hypotheses. No step of the paper's own proofs is a hypothesis. All proofs use only Lean's three standard axioms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 31 theorems. It imports Mathlib only. The library in `lean/KacSpinGlass/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

These are Theorems 1.1 to 1.4 and Corollary 1.5 of the paper, with one exception: for the clusters in Theorem 1.2 (a) Lean proves the law of the partition, and not that the ranked frequencies have a Poisson–Dirichlet law.

1. **Free energy and gradient** (Theorem 1.1). For $`L \ge R \ge R_1`$ the free energy per site is at most the limit $`P_\beta`$ of the SK model and at least $`P_\beta - C R^{-a(d)}`$ with $`a(d) = 7d/(7d+10)`$. The gradient energy of the smoothed overlap field is at most $`C R^{-a(d)/6}`$.
2. **Overlap arrays** (Theorem 1.2 (a)). Let $`R \to \infty`$ and $`L/R^{1+c} \to \infty`$ with $`0 < c < a(d)/12`$. In finitely many cubic windows with sides that tend to infinity, inside a cube of side $`O(R^{1+c})`$, the overlap arrays converge jointly to copies of one array, the symmetrized Parisi cascade array of the SK model. It satisfies the Ghirlanda–Guerra identities for $`|R^{1,n+1}|`$ given the overlaps of the first $`n`$ replicas, its absolute values are ultrametric, its clusters $`|R^{ij}| > q`$ at a level $`q`$ between $`0`$ and $`q_\beta`$ have the two-parameter partition law with parameters $`(\mu_\beta([0,q]), 0)`$, and the support of the Parisi measure $`\mu_\beta`$ is $`[0, q_\beta]`$.
3. **Quenched laws** (Theorem 1.2 (b)). In the situation of 2 the random laws of the overlaps converge in distribution. The variance of $`\langle\psi(|R^{12}|)\rangle`$ over the disorder tends to a third of the variance of $`\psi`$ under $`\mu_\beta`$, for bounded Borel $`\psi`$ whose discontinuities in $`[0,1]`$ are a null set of $`\mu_\beta`$. The quenched law of $`|R^{12}|`$ has no deterministic limit.
4. **Spins and Gibbs measures** (Theorem 1.3). In the situation of 2 the laws of the spins at finitely many distinct sites in the same cube as the windows converge in distribution, jointly with the overlaps, to an explicit random law. The Gibbs measures converge in distribution to a random probability measure on $`\{-1,1\}^{\mathbb{Z}^d}`$.
5. **Temperature chaos** (Theorem 1.4). For two different inverse temperatures above one and the same disorder, with $`R`$ and $`L`$ as in 2, the overlap in cubic windows of any side that tends to infinity and is at most $`L`$ tends to zero in mean square.
6. **Infinite volume first** (Corollary 1.5). The same limits hold if $`L \to \infty`$ comes first and $`R \to \infty`$ second, for every limit in distribution of the Gibbs measures, and so for states sampled from a metastate.

The reading guide in the [`lean` folder](lean/README.md) lists the cited theorems and explains the definitions, the proofs and the differences from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
