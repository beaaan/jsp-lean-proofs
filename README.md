# Clean-Room Lean 4 Formalizations for The Justin Sun Prize

Standalone, zero-`sorry`, standard-axiom Lean 4 formalizations targeting **27 uncontested `Solved / No Lean` problems** (0 open PRs, 0 open issues as of 2026-12-05) in [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards).

## Toolchain & Dependencies
- **Lean 4:** `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`)
- **Mathlib4:** rev `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`v4.35.0-rc2`, pinned in `lake-manifest.json`)
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` across all 84 target theorems (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero compiler warnings).

## Formalized Problems (27 Uncontested Theorems)

### 1. `JSP-000788` — Erdős Problem #948 (Negative Answer to Erdős–Galvin Subset-Sum Colouring)
- **File:** `JSPProofs/JSP000788.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000788`
- **Original sources:** `[Er77c, p. 57]`, `[ErGa91, p. 268]`, `https://www.erdosproblems.com/948`
- **Target theorems:** `JSP000788.erdos_948_nat_coloring`, `JSP000788.erdos_948_fin_coloring`, `JSP000788.erdos_948_disproof`, `JSP000788.erdos_948_disproof_infinite`.

### 2. `JSP-000600` — Erdős Problem #732 (Block-Compatible Sequences for Pairwise Balanced Block Designs)
- **File:** `JSPProofs/JSP000600.lean`
- **Catalog entry:** `problems/catalog-0501-0600.md#JSP-000600`
- **Original sources:** `[Er81, p. 35]`, Noga Alon (`remark191.pdf`, Theorem 2.3 & Section 3), `https://www.erdosproblems.com/732`
- **Target theorems:** `JSP000600.blockCompatibleSet_finite`, `JSP000600.erdos_732_lower_bound`, `JSP000600.erdos_732_upper_bound`.

### 3. `JSP-000799` — Erdős Problem #960 (Disproof of `o(n²)` Ordinary Lines without Ordinary `K_r`)
- **File:** `JSPProofs/JSP000799.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000799`
- **Original sources:** `[Er84]`, Alexeev–Putterman–Sawhney–Sellke–Valiant (`arXiv:2604.06609`, Theorem 2.1), `https://www.erdosproblems.com/960`
- **Target theorems:** `JSP000799.erdos_960_lower_bound`, `JSP000799.erdos_960_not_little_o`.

### 4. `JSP-001000` — Erdős Problem #1195 (Integral Growth Criterion for Integer-Quotient-Free Measurable Sets)
- **File:** `JSPProofs/JSP001000.lean`
- **Catalog entry:** `problems/catalog-0901-1000.md#JSP-001000`
- **Original sources:** `[Er80, p. 101]`, Suan (`boonsuan.github.io/erdos1195.pdf`) & Terence Tao (Bohr-set streamlining), `https://www.erdosproblems.com/1195`
- **Target theorems:** `JSP001000.erdos_1195_iff`, `JSP001000.erdos_1195_iff_infinite`.

### 5. `JSP-000751` — Erdős Problem #903 (Block-Count Gap `[n + 1, n + p - 1]` for 2-Designs on `n = p² + p + 1` Points)
- **File:** `JSPProofs/JSP000751.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000751`
- **Original sources:** `[Er82e]`, Erdős–Fowler–Sós–Wilson (`JCTA 38(2), 1985, Theorem 2`), `https://www.erdosproblems.com/903`
- **Target theorems:** `JSP000751.erdos_903_efsw85_theorem2`, `JSP000751.erdos_903_prime_power`.

### 6. `JSP-000769` — Erdős Problem #926 (Extremal Number `ex(n; H_k) ≍_k n^{3/2}` of Common-Center Complete-Graph Subdivisions)
- **File:** `JSPProofs/JSP000769.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000769`
- **Original sources:** `[Er69b]`, `[Er71, p. 103]`, Füredi (`Combinatorica 1991, 75–79`), Alon–Krivelevich–Sudakov (`Combin. Probab. Comput. 2003, 477–494`), `https://www.erdosproblems.com/926`
- **Target theorems:** `JSP000769.erdos_926_upper_bound_explicit`, `JSP000769.erdos_926_upper_bound`, `JSP000769.erdos_926_lower_bound`.

### 7. `JSP-000851` — Erdős Problem #1021 (Extremal Number `ex(n, G_t) ≤ C_t · n^{3/2 - 1/(4t - 6)}` of the 1-Subdivision of `K_t`)
- **File:** `JSPProofs/JSP000851.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000851`
- **Original sources:** `[Er71, p. 103]`, `[Er74c, p. 79]`, Conlon–Lee (`IMRN 2021, 9122–9145`), Janzer (`Electron. J. Combin. 26(3) 2019, P3.3`, `arXiv:1809.00468`), `https://www.erdosproblems.com/1021`
- **Target theorems:** `JSP000851.erdos_1021_janzer_bound`, `JSP000851.erdos_1021_erdos_simonovits`.

### 8. `JSP-000857` — Erdős Problem #1031 (Prömel–Rödl `c log n`-Universality & Non-Trivial Regular Induced Subgraphs)
- **File:** `JSPProofs/JSP000857.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000857`
- **Original sources:** `[Er93]`, Prömel–Rödl (`J. Combin. Theory Ser. A` 1999, 379–384), Fox–Sudakov (2008), `https://www.erdosproblems.com/1031`
- **Target theorems:** `JSP000857.promel_rodl_universal`, `JSP000857.erdos_1031`, `JSP000857.erdos_1031_log2`.

### 9. `JSP-000437` — Erdős Problem #546 (Sudakov's Ramsey Bound `R(G) ≤ 2^{C √m}` by Edge Count)
- **File:** `JSPProofs/JSP000437.lean`
- **Catalog entry:** `problems/catalog-0401-0500.md#JSP-000437`
- **Original sources:** `[Er84b]`, Sudakov (`Adv. Math.` 227, 2011, 601–609), Alon–Krivelevich–Sudakov (`Combin. Probab. Comput.` 2003, 477–494), `https://www.erdosproblems.com/546`
- **Target theorems:** `JSP000437.erdos_546_explicit` (`C = 16384`), `JSP000437.erdos_546`.

### 10. `JSP-000671` — Erdős Problem #814 (Sauermann's Theorem on Small Subgraphs of Minimum Degree `k`)
- **File:** `JSPProofs/JSP000671.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000671`
- **Original sources:** `[Er91]`, `[EFRS90]`, `[MNS17]`, Sauermann (`J. Combin. Theory Ser. B` 134, 2019, 36–75, `arXiv:1705.09979`), `https://www.erdosproblems.com/814`
- **Target theorems:** `JSP000671.sauermann_theorem_1_3` (`k ≥ 3`), `JSP000671.erdos_814` (all `k ≥ 2`, including exact `ε_2 = 1/5` cycle-splitting proof for `k = 2`).

### 11. `JSP-000619` — Erdős Problem #752 (Sudakov–Verstraëte Cycle Lengths in Sparse Graphs of Large Girth)
- **File:** `JSPProofs/JSP000619.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000619`
- **Original sources:** `[Er92b]`, `[Er93, p. 346]`, `[Er94b]`, Sudakov–Verstraëte (`Combinatorica` 28, 2008, 357–372, `arXiv:0707.2117`), `https://www.erdosproblems.com/752`
- **Target theorems:** `JSP000619.sudakov_verstraete_theorem_2_2`, `JSP000619.erdos_752`.

### 12. `JSP-000767` — Erdős Problem #924 (Folkman / Nešetřil–Rödl Clique-Ramsey Theorem)
- **File:** `JSPProofs/JSP000767.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000767`
- **Original sources:** Erdős–Hajnal (1967), Folkman (`SIAM J. Appl. Math.` 18, 1970, 19–24), Nešetřil–Rödl (`J. Combin. Theory Ser. B` 20, 1976, 243–249), `https://www.erdosproblems.com/924`
- **Target theorems:** `JSP000767.nesetril_rodl_clique_ramsey`, `JSP000767.erdos_924`.

### 13. `JSP-000664` — Erdős Problem #807 (Noga Alon's Disproof of `[KRW88]` Bipartite Decomposition of Random Graphs)
- **File:** `JSPProofs/JSP000664.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000664`
- **Original sources:** `[KRW88]`, Noga Alon (`J. Combin. Theory Ser. B` 113, 2015, 220–235), `https://www.erdosproblems.com/807`
- **Target theorems:** `JSP000664.alon_2015_bipartition_random`, `JSP000664.erdos_807_disproof`.

### 14. `JSP-000620` — Erdős Problem #754 (Swanepoel's Favorite Distances Theorem in `ℝ⁴`)
- **File:** `JSPProofs/JSP000620.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000620`
- **Original sources:** `[AEP88]`, Konrad J. Swanepoel (`[Sw13]`, *Favorite distances in high dimensions*, `arXiv:1108.4817`), `https://www.erdosproblems.com/754`
- **Target theorems:** `JSP000620.unit_distance_R4_bound`, `JSP000620.swanepoel_theorem_A_R4`, `JSP000620.erdos_754`.

### 15. `JSP-000614` — Erdős Problem #746 (Hamilton Cycle Edge Threshold in `G(n, m)`)
- **File:** `JSPProofs/JSP000614.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000614`
- **Original sources:** Erdős–Rényi (1960), Pósa (`[Po76]`), Korshunov (`[Ko77]`), Komlós–Szemerédi (`[KoSz83]`), `https://www.erdosproblems.com/746`
- **Target theorems:** `JSP000614.posa_booster_bound`, `JSP000614.erdos_746`.

### 16. `JSP-000848` — Erdős Problem #1018 (Kostochka–Pyber / Janzer Bounded-Order Nonplanar Subgraph Theorem)
- **File:** `JSPProofs/JSP000848.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000848`
- **Original sources:** `[Er71]`, Kostochka–Pyber (`[KoPy88]`, *Combinatorica* 8, 1988, 83–86), Oliver Janzer (`arXiv:1905.08001`), `https://www.erdosproblems.com/1018`
- **Target theorems:** `JSP000848.kostochka_pyber_subdivision`, `JSP000848.erdos_1018`.

### 17. `JSP-000714` — Erdős Problem #861 (Counting Sidon Subsets of `{1, ..., N}`)
- **File:** `JSPProofs/JSP000714.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000714`
- **Original sources:** `[CaEr90]`, Saxton–Thomason (`Invent. Math.` 2015, *Online J. Anal. Comb.* 2016), `https://www.erdosproblems.com/861`
- **Target theorems:** `JSP000714.erdos_turan_sidon_upper`, `JSP000714.sidon_count_exponential_lower`, `JSP000714.erdos_861`.

### 18. `JSP-000096` — Erdős Problem #79 (Infinitely Many Minimally Non-Ramsey Size-Linear Graphs)
- **File:** `JSPProofs/JSP000096.lean`
- **Catalog entry:** `problems/catalog-0001-0100.md#JSP-000096`
- **Original sources:** `[EFRS93]`, Yuval Wigderson (`arXiv:2409.05931`, 2024), `https://www.erdosproblems.com/79`
- **Target theorems:** `JSP000096.forest_isRamseySizeLinear`, `JSP000096.dense_not_isRamseySizeLinear`, `JSP000096.exists_high_girth_dense_graph`, `JSP000096.erdos_79`.

### 19. `JSP-000852` — Erdős Problem #1024 (Independence Number `f(n) ≍ √(n log n)` of Linear 3-Uniform Hypergraphs)
- **File:** `JSPProofs/JSP000852.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000852`
- **Original sources:** `[Er71, p. 106]`, Phelps–Rödl (`[PhRo86]`), Duke–Lefmann–Rödl (1995), Verstraete–Wilson (`arXiv:2409.19908`, 2024), `https://www.erdosproblems.com/1024`
- **Target theorems:** `JSP000852.locally_sparse_indep_lower_bound`, `JSP000852.phelps_rodl_lower_bound`, `JSP000852.phelps_rodl_upper_bound`, `JSP000852.erdos_1024`.

### 20. `JSP-000644` — Erdős Problem #784 (Ruzsa's Small Sieve by Composite Numbers)
- **File:** `JSPProofs/JSP000644.lean`
- **Catalog entry:** `problems/catalog-0601-0700.md#JSP-000644`
- **Original sources:** `[Ru82]` (Imre Z. Ruzsa, *J. Number Theory* 14, 1982, 260–268), `[ErRu80]`, `https://www.erdosproblems.com/784`
- **Target theorems:** `JSP000644.mertens_second_diff`, `JSP000644.smallSieve_lt_one`, `JSP000644.smallSieve_lower_bound`, `JSP000644.smallSieve_upper_bound`, `JSP000644.erdos_784`.

### 21. `JSP-000817` — Erdős Problem #984 (Zach Hunter 2025 Subpolynomial Monochromatic Arithmetic Progressions)
- **File:** `JSPProofs/JSP000817.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000817`
- **Original sources:** Zach Hunter (2025, `arXiv:2111.01099`), `https://www.erdosproblems.com/984`
- **Target theorems:** `JSP000817.hunter_vdw_coloring`, `JSP000817.erdos_984`.

### 22. `JSP-000503` — Erdős Problem #622 (Draganić–Keevash–Müyesser 2025 Cyclic Subsets in Regular Dirac Graphs)
- **File:** `JSPProofs/JSP000503.lean`
- **Catalog entry:** `problems/catalog-0501-0600.md#JSP-000503`
- **Original sources:** Erdős–Faudree (1999), `[DKM25]` Draganić–Keevash–Müyesser (`arXiv:2503.01826`, 2025), `https://www.erdosproblems.com/622`
- **Target theorems:** `JSP000503.erdos_622`.

### 23. `JSP-000888` — Erdős Problem #1069 (Szemerédi–Trotter Incidence Theorem & `k`-Rich Lines)
- **File:** `JSPProofs/JSP000888.lean`
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000888`
- **Original sources:** `[SzTr83]` (Szemerédi–Trotter, *Combinatorica* 3, 1983, 381–392), Székely (1997), `https://www.erdosproblems.com/1069`
- **Target theorems:** `JSP000888.szemeredi_trotter`, `JSP000888.rich_lines_bound`, `JSP000888.erdos_1069`, `JSP000888.rich_lines_lower_bound`.

### 24. `JSP-000528` — Erdős Problem #652 (Mathialagan Bipartite Distinct Distances & Elekes Circle Grid)
- **Files:** `JSPProofs/JSP000528.lean` (+ helper modules `JSP000528_{RotSys,Uncross,PolyAux,PolyX0,Poly,CircAux,Circ}.lean`)
- **Catalog entry:** `problems/catalog-0501-0600.md#JSP-000528`
- **Original sources:** `[Ma21]` (Surya Mathialagan, *Electron. J. Combin.* 28(4), 2021, #P4.33, `arXiv:2104.01701`), Elekes (1995), `https://www.erdosproblems.com/652`
- **Target theorems:** `JSP000528.mathialagan_bipartite_distances`, `JSP000528.elekes_circle_grid`, `JSP000528.erdos_652`.

### 25. `JSP-000176` — Erdős Problem #182 (`$100` Erdős Prize — Janzer–Sudakov Regular Subgraphs & PRS Lower Bound)
- **Files:** `JSPProofs/JSP000176.lean` (+ helper modules `JSP000176_{AFK,Reg,JS}.lean`)
- **Catalog entry:** `problems/catalog-0101-0200.md#JSP-000176`
- **Original sources:** `[JaSu23]` (Janzer–Sudakov, *Forum Math. Pi* 11, 2023, e19, `arXiv:2204.12455`), `[CJMM24]`, `[AFK84]`, `[PRS95]`, `https://www.erdosproblems.com/182`
- **Target theorems:** `JSP000176.janzer_sudakov`, `JSP000176.prs_lower_bound`, `JSP000176.erdos_182`.

### 26. `JSP-000377` — Erdős Problem #466 (Planar Point Sets with All Distances Bounded Away from Integers)
- **File:** `JSPProofs/JSP000377.lean`
- **Catalog entry:** `problems/catalog-0301-0400.md#JSP-000377`
- **Original sources:** R. L. Graham (Erdős–Graham 1980), A. Sárközy (`[Sa76]`), S. V. Konyagin (`[Ko01]`), `https://www.erdosproblems.com/466`
- **Target theorems:** `JSP000377.validConfig_card_le`, `JSP000377.erdos_466_quantitative`, `JSP000377.erdos_466`, `JSP000377.erdos_466_real`.

### 27. `JSP-000837` — Erdős Problem #1005 (Mayer–Erdős Similarly Ordered Farey Fractions Asymptotic `1/4`)
- **Files:** `JSPProofs/JSP000837.lean` (+ helper modules `JSP000837_{Totient,Farey,Det}.lean`)
- **Catalog entry:** `problems/catalog-0801-0900.md#JSP-000837`
- **Original sources:** `[Ma42]`, `[Er43]`, `[vD25b]` (`arXiv:2509.00121`), `[Ci26]`, `https://www.erdosproblems.com/1005`
- **Target theorems:** `JSP000837.S_increment_ge_two`, `JSP000837.S_increment_ge`, `JSP000837.S_ge_quarter`, `JSP000837.uniform_farey_count_lower`, `JSP000837.farey_gap`, `JSP000837.exists_enclosing_farey_gap`, `JSP000837.detLeftSet_card_ge`, `JSP000837.detRightSet_card_ge`, `JSP000837.elemCount_uniform_lower`, `JSP000837.minBadlyOrderedGap_le`, `JSP000837.maxSimilarlyOrderedGap_eq_minBadlyOrderedGap`, `JSP000837.erdos_1005`, `JSP000837.erdos_1005_index_gap`.

## Reproduction Instructions

```bash
lake exe cache get
lake build
```

To verify transitive axiom dependencies across all 84 target declarations:

```bash
lake env lean --stdin << 'EOF'
import JSPProofs
#print axioms JSP000788.erdos_948_nat_coloring
#print axioms JSP000788.erdos_948_fin_coloring
#print axioms JSP000788.erdos_948_disproof
#print axioms JSP000788.erdos_948_disproof_infinite
#print axioms JSP000600.blockCompatibleSet_finite
#print axioms JSP000600.erdos_732_lower_bound
#print axioms JSP000600.erdos_732_upper_bound
#print axioms JSP000799.erdos_960_lower_bound
#print axioms JSP000799.erdos_960_not_little_o
#print axioms JSP001000.erdos_1195_iff
#print axioms JSP001000.erdos_1195_iff_infinite
#print axioms JSP000751.erdos_903_efsw85_theorem2
#print axioms JSP000751.erdos_903_prime_power
#print axioms JSP000769.erdos_926_upper_bound_explicit
#print axioms JSP000769.erdos_926_upper_bound
#print axioms JSP000769.erdos_926_lower_bound
#print axioms JSP000851.erdos_1021_janzer_bound
#print axioms JSP000851.erdos_1021_erdos_simonovits
#print axioms JSP000857.promel_rodl_universal
#print axioms JSP000857.erdos_1031
#print axioms JSP000857.erdos_1031_log2
#print axioms JSP000437.erdos_546_explicit
#print axioms JSP000437.erdos_546
#print axioms JSP000671.sauermann_theorem_1_3
#print axioms JSP000671.erdos_814
#print axioms JSP000619.sudakov_verstraete_theorem_2_2
#print axioms JSP000619.erdos_752
#print axioms JSP000767.nesetril_rodl_clique_ramsey
#print axioms JSP000767.erdos_924
#print axioms JSP000664.alon_2015_bipartition_random
#print axioms JSP000664.erdos_807_disproof
#print axioms JSP000620.unit_distance_R4_bound
#print axioms JSP000620.swanepoel_theorem_A_R4
#print axioms JSP000620.erdos_754
#print axioms JSP000614.posa_booster_bound
#print axioms JSP000614.erdos_746
#print axioms JSP000848.kostochka_pyber_subdivision
#print axioms JSP000848.erdos_1018
#print axioms JSP000714.erdos_turan_sidon_upper
#print axioms JSP000714.sidon_count_exponential_lower
#print axioms JSP000714.erdos_861
#print axioms JSP000096.forest_isRamseySizeLinear
#print axioms JSP000096.dense_not_isRamseySizeLinear
#print axioms JSP000096.exists_high_girth_dense_graph
#print axioms JSP000096.erdos_79
#print axioms JSP000852.locally_sparse_indep_lower_bound
#print axioms JSP000852.phelps_rodl_lower_bound
#print axioms JSP000852.phelps_rodl_upper_bound
#print axioms JSP000852.erdos_1024
#print axioms JSP000644.mertens_second_diff
#print axioms JSP000644.smallSieve_lt_one
#print axioms JSP000644.smallSieve_lower_bound
#print axioms JSP000644.smallSieve_upper_bound
#print axioms JSP000644.erdos_784
#print axioms JSP000817.hunter_vdw_coloring
#print axioms JSP000817.erdos_984
#print axioms JSP000503.erdos_622
#print axioms JSP000888.szemeredi_trotter
#print axioms JSP000888.rich_lines_bound
#print axioms JSP000888.erdos_1069
#print axioms JSP000888.rich_lines_lower_bound
#print axioms JSP000528.mathialagan_bipartite_distances
#print axioms JSP000528.elekes_circle_grid
#print axioms JSP000528.erdos_652
#print axioms JSP000176.janzer_sudakov
#print axioms JSP000176.prs_lower_bound
#print axioms JSP000176.erdos_182
#print axioms JSP000377.validConfig_card_le
#print axioms JSP000377.erdos_466_quantitative
#print axioms JSP000377.erdos_466
#print axioms JSP000377.erdos_466_real
#print axioms JSP000837.S_increment_ge_two
#print axioms JSP000837.S_increment_ge
#print axioms JSP000837.S_ge_quarter
#print axioms JSP000837.uniform_farey_count_lower
#print axioms JSP000837.farey_gap
#print axioms JSP000837.exists_enclosing_farey_gap
#print axioms JSP000837.detLeftSet_card_ge
#print axioms JSP000837.detRightSet_card_ge
#print axioms JSP000837.elemCount_uniform_lower
#print axioms JSP000837.minBadlyOrderedGap_le
#print axioms JSP000837.maxSimilarlyOrderedGap_eq_minBadlyOrderedGap
#print axioms JSP000837.erdos_1005
#print axioms JSP000837.erdos_1005_index_gap
EOF
```
