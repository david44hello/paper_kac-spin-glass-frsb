# Kernel axiom audit

Lean reported dependencies for 70 distinct declarations in 64 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KacSpinGlass.General.proposition_c_2` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.TwoTemp.cross_eq_zero` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.dovbyshSudakov_hilbertSeq` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.exists_cavityLimit` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.hasCascadeLaw_of_cavity` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.lemma93_of_parisi` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.measurable_infinitePi_kernel` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.Limit.typed_ibp` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.continuous_stateArrays` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_array` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_chaos` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_no_deterministic_limit` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_quenched` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_spins` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_state` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.corollary_1_5_variance` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.directing_sphere` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.eq_11_gaussian_interpolation` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.exists_isGaussField` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.exists_isParisiDiffusionOf` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.exists_isVolumeLimit` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.exists_isVolumeLimitPair` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isProbabilityMeasure_cavityMeasure` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isProbabilityMeasure_gibbsMeasure` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isProbabilityMeasure_quenchedSpinLaw` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isVolumeLimitPair_of_joint` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isVolumeLimit_of_joint` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.isVolumeLimit_of_metastate` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_mass` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_poisson_summation` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_1_psd` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_2_5` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_glaeser` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_periodize` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_1_sqrt_bounds` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_3_3_swap` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_1` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_1_sup` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.lemma_4_2` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.measurable_gram_sequence` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.measurable_windowArrays` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2_at_limit` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_2_projection` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_2_4` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_2_window` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.prop_3_4` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_admissible_exists` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_autocorrelation` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_kacProfile_coupling` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_1_1_sk_limit` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_4_3_inputs` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.sec_6_2_gram_tail` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_1_a` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_1_a_convergence` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_1_b` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_1_b_comparison_at_limit` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_1_exponent` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_a` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_a_limit` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_b_no_deterministic_limit` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_b_quenched` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_b_variance` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_directing` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_2_unique` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_3_a` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_3_b` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_3_weights` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.theorem_1_4` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `KacSpinGlass.thm_1_2_c_hundredth` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
