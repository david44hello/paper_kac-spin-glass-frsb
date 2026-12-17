# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 18.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KacSpinGlass.eq_11_gaussian_interpolation` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_mass` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_poisson_summation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_psd` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_5` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_glaeser` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_periodize` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_sqrt_bounds` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_3_swap` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2_projection` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_4` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_4_schur` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_exponent` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_telescope` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_admissible_exists` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_autocorrelation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_kacProfile_coupling` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_sk_limit` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_6_2_gram_tail` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a_convergence` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a_scale` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b_comparison` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b_exponents` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_rate_exponent_ge` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_c_hundredth` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
