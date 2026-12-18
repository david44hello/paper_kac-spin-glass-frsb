# Kernel axiom audit

Lean reported dependencies for 46 distinct declarations in 46 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KacSpinGlass.cor_1_5_a` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.cor_1_5_b` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.cor_1_5_c` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.eq_11_gaussian_interpolation` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_mass` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_poisson_summation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_psd` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_5` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_glaeser` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_periodize` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_sqrt_bounds` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_3_swap` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_1` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_1_sup` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_2` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2_at_limit` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2_projection` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_4` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_4_schur` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_exponent` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_telescope` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_window` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_4` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_admissible_exists` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_autocorrelation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_kacProfile_coupling` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_sk_limit` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_4_3_inputs` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_6_2_gram_tail` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a_convergence` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_a_scale` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b_comparison` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b_comparison_at_limit` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_b_exponents` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_1_rate_exponent_ge` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_a` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_b` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_b_variance` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_c_hundredth` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_3_a` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_3_b` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_4` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
