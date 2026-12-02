# Clean-Room Lean 4 Formalizations for The Justin Sun Prize

Standalone, zero-`sorry`, standard-axiom Lean 4 formalizations targeting **10 uncontested `Solved / No Lean` problems** (0 open PRs, 0 open issues as of 2026-12-02) in [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards).

## Toolchain & Dependencies
- **Lean 4:** `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`)
- **Mathlib4:** rev `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`v4.35.0-rc2`, pinned in `lake-manifest.json`)
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` across all 25 target theorems (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero compiler warnings).

## Formalized Problems (10 Uncontested Theorems)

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

## Reproduction Instructions

```bash
lake exe cache get
lake build
```

To verify transitive axiom dependencies across all 25 target declarations:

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
EOF
```
