# What to read

This guide explains what the Lean files prove about *Parisi's Replica Symmetry Breaking Proved for Kac Spin Glasses in Every Dimension* and where to look.

## The short version

1. The main theorems are in the folder `KacSpinGlass/Paper`: Theorems 1.1, 1.2, 1.3, 1.4 and Corollary 1.5, all parts, as the paper states them, with one exception: for the clusters in Theorem 1.2 (a) Lean proves the law of the partition, and not that the ranked frequencies have a Poisson–Dirichlet law. All numbers of theorems, sections and equations are those of version 4 of the paper.
2. No step of the paper's own proofs is a hypothesis. The paper cites theorems of other authors on the Sherrington–Kirkpatrick (SK) model. In Lean they are explicit hypotheses. They are listed below with their sources. Everything else is proved from Mathlib with Lean's three standard axioms.
3. To trust the result you need to read `RegistryChallenge.lean`. This one file has every definition and the 31 compared theorems, and it imports only Mathlib. It also states seven small lemmas which some definitions need, for example that a function is measurable. Lean checks the rest. The definitions in the library are the same, in `Defs.lean`.

## The cited theorems

| Lean | Source | Content |
| --- | --- | --- |
| `ALFiniteSizeBound` | Aronow and Lopatto, *An $N^{-7/10}$ bound for the finite-size bias of the Sherrington–Kirkpatrick free energy* (2026), Theorem 1.1 | $P_\beta - p_{N,\beta} \le C N^{-7/10}$ for $N \ge 2$. In the source $P_\beta$ is the minimum of the Parisi functional. By the Parisi formula (Talagrand, Ann. of Math. 163 (2006), 221–263) this is the limit `skLimit β`. The authors have proved this bound in Lean, too ([sk-mean-bias-palomar](https://github.com/pmaronow/sk-mean-bias-palomar/tree/7601a9d5ade08066632bc68b9a615e163f2dd02c), PALOMAR-2026-10-11-000006). This library does not import their proof |
| `ALLemma34` | Aronow and Lopatto, *Overlap structure of mixed even p-spin models* (2026), Lemma 3.4, (3.14) | Exponential bound for the SK model: groups of replicas with prescribed overlaps have the expected spin averages |
| `ALLemma53` | the same, Lemma 5.3, (5.3) and (5.5) | One scalar inequality for $0 \le q < q_\beta$, and equality for $q_\beta \le q \le 1$ |
| `ALProp54` | the same, Proposition 5.4, last part | The equation $\mathbb{E}\,u(\beta^2 s, X_{\beta^2 s})^2 = s$ has at most countably many solutions in $(q_\beta, 1)$. This is a statement about the scalar diffusion |
| `ALLemmaB1` | the same, Lemma B.1 | $P_\beta$ is differentiable with derivative $\frac{\beta}{2}(1 - \int q^2 \mu_\beta(dq))$ |
| `LopattoTheorem` | Lopatto, *Full replica symmetry breaking in the Sherrington–Kirkpatrick model* (2026), Theorem 1.1 | $\mu_\beta$ has a density on $[0, q_\beta)$ and an atom at $q_\beta$, and its support is $[0, q_\beta]$. Aronow and Lopatto have a public Lean proof of this theorem ([frsb-palomar](https://github.com/pmaronow/frsb-palomar/tree/b3ff38e8bc8c057b8ee2addf0fa2428db32f106b), `PalomarFRSB.fullRSB`). This library does not import it |

All of them are about the SK model or about the Parisi measure, none is about the Kac model. The three sources are preprints. Theorem 1.1 uses only `ALFiniteSizeBound`. Theorem 1.4 also needs Lemma 9.3 of the overlap paper, which says that for $0 < q \le 1$ the law of $\lvert u(\beta^2 q, X_{\beta^2 q})\rvert$ determines $\beta$. For the SK model without field Lean proves it (`Limit/ScalarTemperature.lean`). In each theorem the hypotheses are written out.

The theorems speak about every minimizer $\mu_\beta$ of the Parisi functional with a solution of its equation (`IsParisiMeasure`, `ParisiSolution`). That such a minimizer and such a solution exist is cited from Section 2 of the overlap paper. That there is only one minimizer is a theorem of Auffinger and Chen (*The Parisi formula has a unique minimizer*, Comm. Math. Phys. 335 (2015), 1429–1444). These facts are not proved here. The structure `ParisiSolution` contains bounds on the solution and its derivatives. They are those of Lemmas 2.1, 2.2 and 2.3 of the overlap paper. The constant $2e^{4K}$ stands in the proof of Lemma 2.3, and (6.8) has the same bounds in the time $t = \beta^2 q$, which Lean uses.

## The data in the theorems exist

The theorems also take a diffusion, a directing measure, a Gaussian field and a limit in infinite volume as given. Lean proves that they exist, the diffusion for β ≠ 0 and the directing measure for β > 1 under the cited theorems, both for every Parisi measure with a solution of its equation:

| Object | Theorem |
| --- | --- |
| The Parisi diffusion and its Brownian motion | `exists_isParisiDiffusionOf` |
| A directing measure of the limit array, on the sphere of radius $\sqrt{q_\beta}$ | `theorem_1_2_directing` |
| The Gaussian field with covariance $\beta^2 (v \cdot w)$ | `exists_isGaussField` |
| Limits of the periodic Gibbs measures in infinite volume | `exists_isVolumeLimit`, `exists_isVolumeLimitPair` |
| Admissible interactions in every dimension | `sec_1_1_admissible_exists` |

## The theorems

All names are in the namespace `KacSpinGlass`. "Compared" means that the statement is also in `RegistryChallenge.lean`.

| Paper | Lean | Compared |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1_a`, `theorem_1_1_b`, `theorem_1_1_exponent` | yes |
| Theorem 1.2 (a), convergence | `theorem_1_2_a` | yes |
| Theorem 1.2 (a), properties of the limit | `theorem_1_2_a_limit`, `theorem_1_2_unique` | yes |
| Theorem 1.2 (b) | `theorem_1_2_b_quenched`, `theorem_1_2_b_variance`, `theorem_1_2_b_no_deterministic_limit` | yes |
| Theorem 1.3 | `theorem_1_3_a`, `theorem_1_3_b`, `theorem_1_3_weights`, `directing_sphere` | yes |
| Theorem 1.4 | `theorem_1_4` | yes |
| Corollary 1.5 for Theorem 1.2 | `corollary_1_5_array`, `corollary_1_5_quenched`, `corollary_1_5_variance`, `corollary_1_5_no_deterministic_limit` | yes |
| Corollary 1.5 for Theorem 1.3 | `corollary_1_5_spins`, `corollary_1_5_state` | yes |
| Corollary 1.5 for Theorem 1.4 | `corollary_1_5_chaos` | yes |
| Corollary 1.5, metastates | `isVolumeLimit_of_joint`, `isVolumeLimit_of_metastate`, `isVolumeLimitPair_of_joint` | yes |
| Lemma 2.1, (11), Propositions 2.2 and 2.4, Lemma 2.5 | `lemma_2_1_psd`, `lemma_2_1_mass`, `eq_11_gaussian_interpolation`, `prop_2_2_at_limit`, `prop_2_4`, `lemma_2_5` | no |
| Propositions 3.2 and 3.4, Lemmas 4.1 and 4.2 | `prop_3_2`, `prop_3_2_window`, `prop_3_4`, `lemma_4_1`, `lemma_4_1_sup`, `lemma_4_2` | no |

`CLAIM_MAP.tsv` has one line for each formalized claim, with its Lean name and its scope.

## How to read the statements

- **The limit array.** `cascadeLaw 1 μ` is defined by a recursion: a new label chooses an old one, a level with the law $\mu$ is drawn, and all overlaps with other labels follow. Independent fair signs make the array symmetric. `theorem_1_2_unique` shows that this is the only law with the properties in Theorem 1.2 (a): symmetric with diagonal 1, entries in $[-1, 1]$, exchangeable, the Ghirlanda–Guerra law for the absolute value of a new overlap, ultrametric in absolute value, with consistent signs, and unchanged when labels are flipped. So it is the symmetrized Parisi cascade array.
- **Clusters.** Lean proves the law of the partition into clusters $\lvert R_{ij}\rvert > q$. That its ranked block frequencies have the law $\mathrm{PD}(\mu_\beta([0,q]), 0)$ is a classical theorem, and it is not formalized: see the lines after (8.5) in the overlap paper, which cite L. Petrov, *A two-parameter family of infinite-dimensional diffusions in the Kingman simplex*, Funct. Anal. Appl. 43 (2009), 279–296, Sections 1.3 and 2.3.
- **Directing measures.** A directing measure is any random law on a separable Hilbert space whose i.i.d. draws have the limit array as overlaps. The theorems hold for all of them.
- **The quenched spin law.** The definitions of `cavityMeasure` and `quenchedSpinLaw` give a default value if a weight is not integrable. `theorem_1_3_weights` proves that this happens with probability zero.
- **The Gaussian field.** The condition `approx` in `IsGaussField` is technical. The field from `exists_isGaussField` has it.
- **Theorem 1.3 (a)** is about an arbitrary sequence of lists of $m$ distinct sites. This is the same as "uniformly over all subsets". Lean has $p$ windows, the paper has one.
- **Theorem 1.3 (b)** contains the consistency of the marginals: there is exactly one law of a random probability measure on $\{-1,1\}^{\mathbb{Z}^d}$ with these marginals.
- **Corollary 1.5.** The paper takes the limits jointly with the disorder. Lean asks only for a limit in law of the states, so every limit of the paper is covered. `isVolumeLimit_of_joint` and `isVolumeLimit_of_metastate` prove this for limits jointly with the disorder and for states sampled from a metastate.
- **Statements about $\beta$ only.** `theorem_1_2_directing`, `theorem_1_2_a_limit`, `directing_sphere` and `theorem_1_3_weights` are about $\beta$ and $\mu_\beta$. The interaction and the sequences $L$ and $R$ in their hypotheses are used only in the proofs.

## How the proofs are organized

| Part of the paper | Files |
| --- | --- |
| Section 2, Theorem 1.1 (a) | `Proofs/FourierMass`, `Poisson`, `TorusPositivity`, `Interpolation`, `UpperComparison`, `Transfer*`, `LowerComparison`, `PressureRate`, `Thermodynamic` |
| Section 3, Theorem 1.1 (b) | `Proofs/Spatial`, `Gradient`, `CavitySync`, `Swap*` |
| Sections 4.1 and 4.2 | `Proofs/EnergyIdentity`, `Proofs/Identification*`, `Limit/Cavity*` |
| Section 4.3, Theorem 1.2 (a) | `Limit/CavityLimit*`, `DovbyshSudakov`, `DeFinetti`, `Residual`, `CascadeRule`, `CascadeUnique`, `CascadeLimit`, `Cluster*`, `WindowLimit`, `ArrayLimit` |
| Appendix C | `General/*`, `Limit/SpinMoments*`, `Limit/Assembly*`, `Limit/ScalarFrom*`, `Limit/Tilt*`, `Limit/Field*` |
| The Parisi diffusion | `Limit/Brownian*`, `Limit/Diffusion*`, `General/CameronMartin`, `General/PathMarkov` |
| Theorem 1.2 (b) | `Limit/Quenched*`, `Limit/OverlapVariance` |
| Section 5.1, Theorem 1.3 | `Limit/Bond*`, `CutCascade`, `JointStep*`, `JointSites*`, `SpinLawLimit*`, `VolumeLaw*` |
| Section 6, Appendix B, Theorem 1.4 | `Proofs/Chaos*`, `Limit/Typed*`, `Limit/TwoTemp*`, `Limit/ChaosCross*`, `ScalarLaw`, `ScalarTemperature`, `HomogeneousApprox` |
| Section 5.2, Corollary 1.5 | `Limit/StateLaw`, `Limit/VolumeTransfer` |

The ideas, in the order of the proof:

1. **Free energy and gradient.** Gaussian interpolation compares the Kac model with the SK model from both sides. The derivative of the free energy in the square roots of the couplings bounds the gradient energy, and this makes overlaps nearly constant on windows of side $O(R^{1+c})$.
2. **Finite-volume inputs.** On these windows deviations have small probability, the second moment of the overlap converges to that of the SK model, and the covariance of the cavity field at a site is $\beta^2$ times the overlap of the window (`LocalInputs`).
3. **A limit object.** Along a subsequence the overlap array and the spins at a uniform site converge to a system on a Hilbert space: a random law of vectors, reweighted by the hyperbolic cosine of a Gaussian field. The theorems of de Finetti and of Dovbysh and Sudakov are proved for this.
4. **Spin moments.** Vectors near a given one stand in for further replicas, and the deviation bounds determine all conditional moments of one spin and of two spins, given the overlaps.
5. **The law of the overlaps.** All vectors have the same norm $\sqrt{q_\beta}$. Gaussian integration by parts gives a linear equation for the law of a new overlap, and the scalar functions of the Parisi diffusion determine a measure. This gives the Ghirlanda–Guerra law, ultrametricity and the signs.
6. **Uniqueness.** These properties determine the array, so all subsequences have the same limit.
7. **Spins at several sites.** The sites are removed one after the other. The system without a site satisfies the same inputs, and restoring the site reweights the directing measure.
8. **Two temperatures.** The same limit exists for two temperatures with a common field. If an overlap between them were not zero, there would be large families of replicas at both temperatures with nearly the same mean spin and the same overlap level. Then all moments of the scalar laws would agree at this level, against Lemma 9.3 of the overlap paper, whose proof for zero field compares the scalar with a Brownian motion.
9. **Infinite volume first.** The space of laws of states is compact, and a diagonal choice of sizes carries every limit theorem over.

## Differences from the paper

- **More general in Lean:** $p$ windows in Theorem 1.3 (a), and limits only in law in Corollary 1.5.
- **Other routes:** the limit array is identified by its uniqueness, not by a comparison with the array of the SK model. The consistency of the marginals in Theorem 1.3 (b) follows from the convergence, and Corollary 1.6 of the overlap paper is not used.
- **Not formalized:** Remark 2.6 on heat kernels and on $\beta \le 1$, the remark on the conventions for the Hamiltonian, the statement on ranked cluster frequencies, and the discussion in Section 7. Lemmas 3.3, 4.3, 6.1 and 6.2, Corollary 3.5 and Theorem C.1 are proved in the form in which the main proofs use them, not as separate statements.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
