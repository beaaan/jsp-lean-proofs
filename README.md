# Clean-Room Lean 4 Formalizations for The Justin Sun Prize

Standalone, zero-`sorry`, standard-axiom Lean 4 formalizations targeting **5 uncontested `Solved / No Lean` problems** (0 open PRs, 0 open issues as of 2026-12-02) in [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards).

## Toolchain & Dependencies
- **Lean 4:** `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`)
- **Mathlib4:** rev `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`v4.35.0-rc2`, pinned in `lake-manifest.json`)
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` across all 13 target theorems (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero compiler warnings).

## Formalized Problems (5 Uncontested Theorems)

### 1. `JSP-000788` — Erdős Problem #948 (Negative Answer to Erdős–Galvin Subset-Sum Colouring)
- **File:** `JSPProofs/JSP000788.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000788`
- **Original sources:** `[Er77c, p. 57]`, `[ErGa91, p. 268]`, `https://www.erdosproblems.com/948`
- **Target theorems:**
  - `JSP000788.erdos_948_nat_coloring`: For every `f : ℕ → ℕ`, there exists an `ℕ`-colouring `c : ℕ → ℕ` such that for every strictly increasing sequence `a : ℕ → ℕ` with `a n < f n` infinitely often, its finite nonempty subset sums hit every colour in `ℕ`.
  - `JSP000788.erdos_948_fin_coloring`: Corresponding `k`-colouring `c : ℕ → Fin k` for every `k > 0`.
  - `JSP000788.erdos_948_disproof` & `JSP000788.erdos_948_disproof_infinite`: Direct negations of the original Erdős–Galvin existence question (with both `∀ N, ∃ n ≥ N` and `Set.Infinite` formulations).

### 2. `JSP-000600` — Erdős Problem #732 (Block-Compatible Sequences for Pairwise Balanced Block Designs)
- **File:** `JSPProofs/JSP000600.lean`
- **Catalog entry:** `problems/catalog-0501-0600.md#JSP-000600`
- **Original sources:** `[Er81, p. 35]`, Noga Alon (`remark191.pdf`, Theorem 2.3 & Section 3), `https://www.erdosproblems.com/732`
- **Target theorems:**
  - `JSP000600.blockCompatibleSet_finite`: Finiteness of the set of block-compatible sequences `n ≥ x₁ ≥ ⋯ ≥ xₘ ≥ 2` for `n`.
  - `JSP000600.erdos_732_lower_bound`: Noga Alon's lower bound — for all `n ≥ 10000`, `exp ((1 / 24) * √n * log n) ≤ (blockCompatibleSet n).ncard` (via explicit `PG(2, 𝔽_p)` over a Bertrand prime `p` + truncated lines + stars-and-bars injection).
  - `JSP000600.erdos_732_upper_bound`: Erdős's matching upper bound — for all `n ≥ 16`, `(blockCompatibleSet n).ncard ≤ exp (8 * √n * log n)` (via Bonferroni union bound on large blocks + multiplicity encoding of small blocks).

### 3. `JSP-000799` — Erdős Problem #960 (Disproof of `o(n²)` Ordinary Lines without Ordinary `K_r`)
- **File:** `JSPProofs/JSP000799.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000799`
- **Original sources:** `[Er84]`, Alexeev–Putterman–Sawhney–Sellke–Valiant (`arXiv:2604.06609`, Theorem 2.1), `https://www.erdosproblems.com/960`
- **Target theorems:**
  - `JSP000799.erdos_960_lower_bound`: For all `r ≥ 3`, `k ≥ 4`, and `n ≥ 72`, there exists an `n`-point subset `A ⊂ ℝ²` with no `k` (indeed at most `3`) collinear points, no `r`-clique of ordinary lines (the ordinary-line graph is bipartite), and at least `n² / 12 - (10 / 3) * n` ordinary lines (via a projectively shifted real acnodal cubic embedding of `ZMod (7 * m)` and an exact trigonometric determinant identity).
  - `JSP000799.erdos_960_not_little_o`: Direct negative resolution of Erdős's `o(n²)` conjecture for all `r ≥ 3`, `k ≥ 4`.

### 4. `JSP-001000` — Erdős Problem #1195 (Integral Growth Criterion for Integer-Quotient-Free Measurable Sets)
- **File:** `JSPProofs/JSP001000.lean`
- **Catalog entry:** `problems/catalog-0901-1000.md#JSP-001000`
- **Original sources:** `[Er80, p. 101]`, Suan (`boonsuan.github.io/erdos1195.pdf`) & Terence Tao (Bohr-set streamlining), `https://www.erdosproblems.com/1195`
- **Target theorems:**
  - `JSP001000.erdos_1195_iff`: For any nondecreasing nonnegative `F` on `[1, ∞)`, there exists a measurable `S ⊆ (0, ∞)` with no integer quotient `x / y` (`x ≠ y ∈ S`) and `|S ∩ (0, x)| ≥ F(x)` eventually iff `∫_1^∞ F(x) / x² dx < ∞`.
  - `JSP001000.erdos_1195_iff_infinite`: Explicit `volume S = ⊤` & `.toReal` formulation when `F(x) → ∞` (forward via pairwise disjoint dyadic shifts + finite double-sum reordering; converse via Simultaneous Dirichlet Approximation + Bohr sets + 1D Jacobian lower bound).

### 5. `JSP-000751` — Erdős Problem #903 (Block-Count Gap `[n + 1, n + p - 1]` for 2-Designs on `n = p² + p + 1` Points)
- **File:** `JSPProofs/JSP000751.lean`
- **Catalog entry:** `problems/catalog-0701-0800.md#JSP-000751`
- **Original sources:** `[Er82e]`, Erdős–Fowler–Sós–Wilson (`JCTA 38(2), 1985, Theorem 2`), `https://www.erdosproblems.com/903`
- **Target theorems:**
  - `JSP000751.erdos_903_efsw85_theorem2`: For any integer `p` and any nontrivial 2-design (linear space) on `n = p² + p + 1` points with `b > n` blocks, necessarily `b ≥ n + p = p² + 2p + 1` (proved from first principles via Stanton–Kalbfleisch + Lemmas 1–4 + explicit Sherman–Morrison rank & quadratic-form argument).
  - `JSP000751.erdos_903_prime_power`: Prime-power corollary matching Erdős & Sós's original statement.

## Reproduction Instructions

```bash
lake exe cache get
lake build
```

To verify transitive axiom dependencies across all 13 target declarations:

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
EOF
```
