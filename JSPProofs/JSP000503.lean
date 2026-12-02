import Mathlib

/-!
# Erdős Problem #622 (JSP-000503) — Cyclic Subsets in Regular Dirac Graphs

This file formalizes the solution of the Erdős–Faudree conjecture (Erdős Problem #622)
by Nemanja Draganić, Peter Keevash, and Alp Müyesser (*Cyclic subsets in regular Dirac graphs*,
arXiv:2503.01826, 2025, Theorem 2.2 / Conjecture 1.1):

> There exists an absolute constant `c > 0` such that every `(n + 1)`-regular simple graph `G`
> on `2 n` vertices (`n ≥ 1`) has at least `c · 2 ^ (2 n)` vertex subsets `S` that are *cyclic*
> (i.e., `S` is the vertex set of a cycle in `G`, equivalently `G[S]` is Hamiltonian).

## Proof Architecture (Self-Contained, Elementary, Zero MeasureTheory)
1. **Part 1 — Graph Primitives & Exact Finite Concentration:**
   - Explicit path/cycle definitions (`IsPath`, `IsHamCycle`, `IsCyclicSubset`), directed edge
     counts (`degIn`, `dirEdges`), and maximal matching / vertex cover helpers.
   - Exact finite Hoeffding/Chernoff bounds on `Finset V` (via `Real.cosh x ≤ Real.exp (x^2 / 2)`
     and `(3 + Real.exp (-t)) / 4 ≤ Real.exp (-t / 4 + t^2 / 8)`) for subset sizes, induced
     degrees, and surviving matching edges — completely without `MeasureTheory`.
   - Elementary central binomial lower bound `C(2n, n) ≥ 4^n / √(4n + 1)` (3-line induction) and
     ratio bound `C(2n, n + j) ≥ C(2n, n) · (1 - 2 j^2 / n)`, replacing the Central Limit Theorem
     in the almost-bipartite case with exact finite counting.
2. **Part 2 — Deterministic Hamiltonicity & Structural Classification:**
   - Dirac's theorem (`dirac_hamiltonian`) and Hamilton-connectivity (`lem_hamiltonconnected`).
   - Moon–Moser bipartite Dirac theorem (`dirac_bipartite_hamiltonian`) and bipartite
     Hamilton-connectivity (`lem_hamconnectedbipartite`).
   - Komlós–Sárközy–Szemerédi stability for Dirac's theorem (`dirac_stability`).
   - Krivelevich–Lee–Sudakov 3-way classification of Dirac graphs (`lem_casesdirac`) into
     bi-dense, almost two cliques, and almost bipartite.
   - Frieze–Kannan weak regularity lemma (`lem_FK`) via `L²` energy increment.
3. **Part 3 — Structural Lemmas for Almost-Two-Cliques & Almost-Bipartite Graphs:**
   - `lem_twocliqueshamilton`, `lem_xmatch` (via maximal matching vertex cover),
   - `lem_bipartitehamilton`, `lem_balancedcutbigmatching`.
4. **Part 4 — Three-Case Probabilistic Assembly & Main Theorem `JSP000503.erdos_622`:**
   - `lem_bidense`, `lem_near2c`, `lem_nearbip`, and small-`n` completion via Dirac's theorem.
-/

namespace JSP000503

open Finset

/-! ### Part 1: Graph Primitives & Exact Finite Concentration -/

section GraphPrimitives

variable {V : Type*}

/-- A simple path in `G`: a duplicate-free list where consecutive vertices are adjacent. -/
def IsPath (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ ∀ i : ℕ, (h : i + 1 < L.length) → G.Adj L[i] L[i + 1]

/-- A Hamiltonian cycle on a vertex subset `S ⊆ V`: a simple cycle of length `≥ 3` whose
vertex set is exactly `S`. -/
def IsHamCycle (G : SimpleGraph V) (S : Finset V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ (∀ v : V, v ∈ L ↔ v ∈ S) ∧
    ∀ i : Fin L.length, G.Adj L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

/-- A vertex subset `S ⊆ V` is *cyclic* in `G` if there is a cycle in `G` whose vertex set is
precisely `S`. -/
def IsCyclicSubset (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ L : List V, IsHamCycle G S L

/-- A Hamiltonian path on `S` from `u` to `w`. -/
def IsHamPath (G : SimpleGraph V) (S : Finset V) (u w : V) (L : List V) : Prop :=
  IsPath G L ∧ (∀ v : V, v ∈ L ↔ v ∈ S) ∧ L.head? = some u ∧ L.getLast? = some w

/-- Degree of `v` into a vertex subset `S`: `|{u ∈ S | G.Adj v u}|`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Number of ordered adjacent pairs `(a, b) ∈ A × B`:
equals `e(A, B)` when `Disjoint A B`, and `2 · e(G[A])` when `A = B`. -/
def dirEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, degIn G B a

private lemma degIn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degIn G Finset.univ v = G.degree v := by
  simp only [degIn, SimpleGraph.degree, SimpleGraph.neighborFinset]
  congr 1; ext u; simp [SimpleGraph.mem_neighborSet]

private lemma degIn_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hST : S ⊆ T) (v : V) : degIn G S v ≤ degIn G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

private lemma degIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degIn G S v ≤ S.card :=
  Finset.card_filter_le S _

private lemma degIn_le_card_sub_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {v : V} (hv : v ∈ S) : degIn G S v ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hv] at hle

private lemma degIn_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) (v : V) :
    degIn G (S ∪ T) v = degIn G S v + degIn G T v := by
  dsimp [degIn]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma degIn_sdiff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hTS : T ⊆ S) (v : V) :
    degIn G (S \ T) v + degIn G T v = degIn G S v := by
  rw [← degIn_union_of_disjoint G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTS]

private lemma degIn_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degIn G S v + degIn G (Finset.univ \ S) v = G.degree v := by
  rw [add_comm, degIn_sdiff G (Finset.subset_univ S), degIn_univ]

private lemma dirEdges_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    dirEdges G A B = ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card := by
  dsimp [dirEdges, degIn]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma dirEdges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    dirEdges G A B = dirEdges G B A := by
  rw [dirEdges_eq_card_filter, dirEdges_eq_card_filter]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩

private lemma dirEdges_le_mul (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    dirEdges G A B ≤ A.card * B.card := by
  calc dirEdges G A B
      ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum fun a _ => degIn_le_card G B a
    _ = A.card * B.card := by simp

private lemma dirEdges_self_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    dirEdges G A A ≤ A.card * (A.card - 1) := by
  calc dirEdges G A A
      ≤ ∑ _a ∈ A, (A.card - 1) := Finset.sum_le_sum fun a ha => degIn_le_card_sub_one G ha
    _ = A.card * (A.card - 1) := by simp

private lemma dirEdges_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {A A' B B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B') :
    dirEdges G A B ≤ dirEdges G A' B' := by
  calc dirEdges G A B
      ≤ ∑ a ∈ A, degIn G B' a := Finset.sum_le_sum fun a _ => degIn_mono G hB a
    _ ≤ ∑ a ∈ A', degIn G B' a := Finset.sum_le_sum_of_subset hA

private lemma dirEdges_union_left [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₁ A₂ B : Finset V} (hdisj : Disjoint A₁ A₂) :
    dirEdges G (A₁ ∪ A₂) B = dirEdges G A₁ B + dirEdges G A₂ B :=
  Finset.sum_union hdisj

private lemma dirEdges_union_right [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    dirEdges G A (B₁ ∪ B₂) = dirEdges G A B₁ + dirEdges G A B₂ := by
  rw [dirEdges_symm, dirEdges_union_left G hdisj, dirEdges_symm G B₁ A, dirEdges_symm G B₂ A]

private lemma dirEdges_univ_right [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    dirEdges G A Finset.univ = ∑ a ∈ A, G.degree a :=
  Finset.sum_congr rfl fun a _ => degIn_univ G a

/-- A matching inside a bipartite/general subset pair `(A, B)`: a list of vertex-disjoint
edges `(a, b) ∈ A × B` with `G.Adj a b`. Using ordered pairs `(a, b)` keeps disjointness
and survival counting completely elementary. -/
def IsMatchingIn (G : SimpleGraph V) (A B : Finset V) (M : List (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2) ∧
    (M.flatMap fun e => [e.1, e.2]).Nodup

private def matchingVerts [DecidableEq V] (M : List (V × V)) : Finset V :=
  (M.flatMap fun e => [e.1, e.2]).toFinset

private lemma card_matchingVerts [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {M : List (V × V)}
    (hM : IsMatchingIn G A B M) : (matchingVerts M).card = 2 * M.length := by
  dsimp [matchingVerts]
  rw [List.toFinset_card_of_nodup hM.2]
  induction M with
  | nil => simp
  | cons e tl ih =>
    have hnd : (tl.flatMap fun x => [x.1, x.2]).Nodup := by
      have h := hM.2
      rw [List.flatMap_cons] at h
      exact (List.nodup_append.mp h).2.1
    have htl : IsMatchingIn G A B tl :=
      ⟨fun x hx => hM.1 x (List.mem_cons_of_mem e hx), hnd⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    have := ih htl
    omega

private lemma mem_matchingVerts_iff [DecidableEq V] {M : List (V × V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp [matchingVerts]

/-- Existence of a maximal matching in `G[A, B]`, whose vertex set covers all edges between `A` and `B`. -/
private lemma exists_maximal_matching [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    ∃ M : List (V × V), IsMatchingIn G A B M ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ matchingVerts M ∨ b ∈ matchingVerts M := by
  classical
  have hle : ∀ M : List (V × V), IsMatchingIn G A B M → M.length ≤ Fintype.card V := by
    intro M hM
    have h1 : (matchingVerts M).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [card_matchingVerts hM] at h1
    omega
  let P (k : ℕ) : Prop := ∃ M : List (V × V), IsMatchingIn G A B M ∧ M.length = k
  have hP0 : P 0 := ⟨[], ⟨fun _ h => by simp at h, by simp⟩, rfl⟩
  let k := Nat.findGreatest P (Fintype.card V)
  obtain ⟨M, hM, hMlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hP0
  refine ⟨M, hM, ?_⟩
  intro a ha b hb hab
  by_contra hnot
  push Not at hnot
  have ha_not : a ∉ M.flatMap fun e => [e.1, e.2] := by
    simpa [matchingVerts] using hnot.1
  have hb_not : b ∉ M.flatMap fun e => [e.1, e.2] := by
    simpa [matchingVerts] using hnot.2
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hM' : IsMatchingIn G A B ((a, b) :: M) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨ha, hb, hab⟩
      · exact hM.1 e hmem
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
      refine ⟨by push Not; exact ⟨hab_ne, ha_not⟩, hb_not, hM.2⟩
  have hk1 : k + 1 ≤ Fintype.card V := by
    have := hle ((a, b) :: M) hM'
    simp only [List.length_cons, hMlen] at this
    exact this
  have hPk1 : P (k + 1) := ⟨(a, b) :: M, hM', by simp [hMlen, k]⟩
  have hcontra := Nat.le_findGreatest hk1 hPk1
  omega

/-- If `C ⊆ A` is a vertex cover of `G[A]` and every vertex of `A` has degree `≤ Δ` in `A`,
then `dirEdges G A A ≤ 2 * Δ * C.card`. -/
private lemma dirEdges_self_le_of_cover [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A C : Finset V} (hCA : C ⊆ A) (hcov : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → u ∈ C ∨ v ∈ C)
    {Δ : ℕ} (hΔ : ∀ v ∈ A, degIn G A v ≤ Δ) :
    dirEdges G A A ≤ 2 * Δ * C.card := by
  have hsplit : dirEdges G A A = dirEdges G C A + dirEdges G (A \ C) A := by
    rw [← dirEdges_union_left G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCA]
  have h1 : dirEdges G C A ≤ C.card * Δ := by
    calc dirEdges G C A
        ≤ ∑ _v ∈ C, Δ := Finset.sum_le_sum fun v hv => hΔ v (hCA hv)
      _ = C.card * Δ := by simp
  have h2 : dirEdges G (A \ C) (A \ C) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv huv
    rcases hcov u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv with huc | hvc
    · exact (Finset.mem_sdiff.mp hu).2 huc
    · exact (Finset.mem_sdiff.mp hv).2 hvc
  have h3 : dirEdges G (A \ C) A = dirEdges G (A \ C) C := by
    have hs : dirEdges G (A \ C) A = dirEdges G (A \ C) C + dirEdges G (A \ C) (A \ C) := by
      rw [← dirEdges_union_right G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCA]
    omega
  have h4 : dirEdges G (A \ C) C ≤ dirEdges G A C :=
    dirEdges_mono G Finset.sdiff_subset Subset.rfl
  rw [dirEdges_symm G A C] at h4
  have h5 : dirEdges G A A ≤ 2 * (C.card * Δ) := by omega
  calc dirEdges G A A ≤ 2 * (C.card * Δ) := h5
    _ = 2 * Δ * C.card := by ring

/-- Similarly, for a matching `M` inside `G[A, A]` that is maximal, `matchingVerts M ⊆ A` is a
vertex cover of `G[A]` of size `2 * M.length`. -/
private lemma matchingVerts_subset [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {M : List (V × V)}
    (hM : IsMatchingIn G A A M) : matchingVerts M ⊆ A := by
  intro v hv
  rcases mem_matchingVerts_iff.mp hv with ⟨e, he, rfl | rfl⟩
  · exact (hM.1 e he).1
  · exact (hM.1 e he).2.1

end GraphPrimitives

section FiniteConcentration

/-- Elementary inequality `Real.cosh x ≤ Real.exp (x^2 / 2)` for all `x : ℝ`. -/
private lemma cosh_le_exp_sq_half (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  -- First prove for `x ≥ 0` using two elementary monotonicity checks.
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    intro t ht
    -- Step 1: `Real.sinh u ≤ u * Real.cosh u` for all `u ≥ 0`.
    have hsinh : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
      intro u hu
      let h : ℝ → ℝ := fun z => z * Real.cosh z - Real.sinh z
      have hh_mono : MonotoneOn h (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        · intro z _
          exact (((differentiableAt_id.mul (Real.differentiableAt_cosh)).sub
            Real.differentiableAt_sinh).differentiableWithinAt)
        · intro z hz
          have hd : HasDerivAt h (z * Real.sinh z) z := by
            have h1 := (hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)
            have h2 := Real.hasDerivAt_sinh z
            have h3 := h1.sub h2
            convert h3 using 1; ring
          rw [hd.deriv]
          have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
          exact mul_nonneg hz0 (Real.sinh_nonneg_iff.mpr hz0)
      have h0 : h 0 ≤ h u := hh_mono (Set.mem_Ici.mpr le_rfl) hu hu
      dsimp [h] at h0
      simp only [zero_mul, Real.sinh_zero, sub_self] at h0
      linarith
    -- Step 2: `g(z) = exp(-z^2 / 2) * cosh z` is antitone on `[0, ∞)`.
    let g : ℝ → ℝ := fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul
          Real.continuous_cosh).continuousOn
      · intro z _
        have hd1 : DifferentiableAt ℝ (fun z : ℝ => -(z ^ 2 / 2)) z :=
          ((differentiableAt_id.pow 2).div_const 2).neg
        exact ((hd1.exp).mul Real.differentiableAt_cosh).differentiableWithinAt
      · intro z hz
        have hd1 : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-z) z := by
          have := ((hasDerivAt_pow 2 z).div_const 2).neg
          convert this using 1; ring
        have hd : HasDerivAt g (Real.exp (-(z ^ 2 / 2)) * (Real.sinh z - z * Real.cosh z)) z := by
          have h1 := (hd1.exp).mul (Real.hasDerivAt_cosh z)
          convert h1 using 1; ring
        rw [hd.deriv]
        have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hsinh z hz0])
    have hg_le : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hg_le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, Real.cosh_zero, mul_one] at hg_le
    have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hg_le (le_of_lt hpos)
    rw [← mul_assoc, ← Real.exp_add] at hmul
    simpa using hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have := hnonneg (-x) (neg_nonneg.mpr hx)
    rwa [Real.cosh_neg, neg_sq] at this

/-- Elementary inequality `Real.exp (-t) ≤ 1 - t + t^2 / 2` for `t ≥ 0`. -/
private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun z => 1 - z + z ^ 2 / 2 - Real.exp (-z)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg))).continuousOn
    · intro z _
      have h1 : DifferentiableAt ℝ (fun z : ℝ => 1 - z + z ^ 2 / 2) z :=
        ((differentiableAt_const 1).sub differentiableAt_id).add ((differentiableAt_id.pow 2).div_const 2)
      have h2 : DifferentiableAt ℝ (fun z : ℝ => Real.exp (-z)) z :=
        differentiableAt_id.neg.exp
      exact (h1.sub h2).differentiableWithinAt
    · intro z hz
      have h1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + z) z := by
        have ha := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
        have hb := (hasDerivAt_pow 2 z).div_const 2
        convert ha.add hb using 1; norm_num
      have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id' z).neg
        convert hneg.exp using 1; ring
      have hd : HasDerivAt f (-1 + z + Real.exp (-z)) z := by
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      have := Real.add_one_le_exp (-z)
      linarith
  have h0 : f 0 ≤ f t := hf_mono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [f] at h0
  norm_num at h0
  linarith

/-- Binomial MGF identity over powerset:
`∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) = (a + b) ^ U.card`. -/
private lemma sum_powerset_pow_mul {V : Type*} [DecidableEq V] (U : Finset V) (a b : ℝ) :
    ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) = (a + b) ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ S ∈ U.powerset, a ^ S.card * b ^ ((insert x U).card - S.card) =
            b * ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          rw [Finset.card_insert_of_notMem hx, show U.card + 1 - S.card = (U.card - S.card) + 1 by omega,
            pow_succ]
          ring
        have h2 : ∑ S ∈ U.powerset, a ^ (insert x S).card * b ^ ((insert x U).card - (insert x S).card) =
            a * ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hxS, Finset.card_insert_of_notMem hx,
            Nat.add_sub_add_right, pow_succ]
          ring
        rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]
        ring
      · intro S₁ hS₁ S₂ hS₂ heq
        have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp hS₁ h)
        have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun T => T.erase x) heq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x S))

/-- Exact finite Hoeffding upper tail on `U.powerset`:
for `U.card > 0` and `δ ≥ 0`,
`#{S ⊆ U | S.card ≥ U.card / 2 + δ} ≤ 2 ^ U.card · exp(-2 δ^2 / U.card)`. -/
private lemma card_powerset_upper_tail {V : Type*} [DecidableEq V] (U : Finset V)
    (hU : 0 < U.card) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((U.powerset.filter fun S => (U.card : ℝ) / 2 + δ ≤ (S.card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ U.card * Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU
  let t : ℝ := 4 * δ / (U.card : ℝ)
  have ht : 0 ≤ t := by positivity
  let Bad := U.powerset.filter fun S => (U.card : ℝ) / 2 + δ ≤ (S.card : ℝ)
  -- MGF identity: `∑_{S ⊆ U} exp(t (|S| - |U|/2)) = (2 cosh(t/2))^{|U|}`
  have hmgf : ∑ S ∈ U.powerset, Real.exp (t * ((S.card : ℝ) - (U.card : ℝ) / 2)) =
      (2 * Real.cosh (t / 2)) ^ U.card := by
    have hterm : ∀ S ∈ U.powerset,
        Real.exp (t * ((S.card : ℝ) - (U.card : ℝ) / 2)) =
        (Real.exp (t / 2)) ^ S.card * (Real.exp (-(t / 2))) ^ (U.card - S.card) := by
      intro S hS
      have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hsub : ((U.card - S.card : ℕ) : ℝ) = (U.card : ℝ) - (S.card : ℝ) := Nat.cast_sub hle
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm, sum_powerset_pow_mul]
    congr 1
    rw [Real.cosh_eq]; ring
  have hmgf_le : (2 * Real.cosh (t / 2)) ^ U.card ≤
      (2 : ℝ) ^ U.card * Real.exp ((U.card : ℝ) * t ^ 2 / 8) := by
    calc (2 * Real.cosh (t / 2)) ^ U.card
        = (2 : ℝ) ^ U.card * (Real.cosh (t / 2)) ^ U.card := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ U.card * (Real.exp ((t / 2) ^ 2 / 2)) ^ U.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _))
            (cosh_le_exp_sq_half (t / 2)) _) (by positivity)
      _ = (2 : ℝ) ^ U.card * Real.exp ((U.card : ℝ) * t ^ 2 / 8) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hmarkov : (Bad.card : ℝ) * Real.exp (t * δ) ≤
      ∑ S ∈ U.powerset, Real.exp (t * ((S.card : ℝ) - (U.card : ℝ) / 2)) := by
    calc (Bad.card : ℝ) * Real.exp (t * δ)
        = ∑ _S ∈ Bad, Real.exp (t * δ) := by simp
      _ ≤ ∑ S ∈ Bad, Real.exp (t * ((S.card : ℝ) - (U.card : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          have hcond := (Finset.mem_filter.mp hS).2
          nlinarith
      _ ≤ ∑ S ∈ U.powerset, Real.exp (t * ((S.card : ℝ) - (U.card : ℝ) / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_of_lt (Real.exp_pos _)
  have hcomb : (Bad.card : ℝ) * Real.exp (t * δ) ≤
      (2 : ℝ) ^ U.card * Real.exp ((U.card : ℝ) * t ^ 2 / 8) :=
    hmarkov.trans (hmgf ▸ hmgf_le)
  have hexp_eq : (U.card : ℝ) * t ^ 2 / 8 - t * δ = -2 * δ ^ 2 / (U.card : ℝ) := by
    dsimp [t]; field_simp; ring
  have hpos : 0 < Real.exp (t * δ) := Real.exp_pos _
  calc (Bad.card : ℝ)
      = ((Bad.card : ℝ) * Real.exp (t * δ)) * Real.exp (-(t * δ)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ((2 : ℝ) ^ U.card * Real.exp ((U.card : ℝ) * t ^ 2 / 8)) * Real.exp (-(t * δ)) :=
        mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos _))
    _ = (2 : ℝ) ^ U.card * Real.exp ((U.card : ℝ) * t ^ 2 / 8 - t * δ) := by
        rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ = (2 : ℝ) ^ U.card * Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by rw [hexp_eq]

/-- Exact finite Hoeffding two-sided tail over ALL subsets `S : Finset V` restricted to `U ⊆ V`:
for `U.card > 0` and `δ ≥ 0`,
`#{S : Finset V | |(S ∩ U).card - U.card / 2| ≥ δ} ≤ 2 · 2 ^ |V| · exp(-2 δ^2 / U.card)`. -/
private lemma card_subset_tail_two_sided {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (hU : 0 < U.card) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((Finset.univ : Finset (Finset V)).filter fun S =>
        δ ≤ |((S ∩ U).card : ℝ) - (U.card : ℝ) / 2|).card : ℝ) ≤
      2 * (2 : ℝ) ^ (Fintype.card V) * Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by
  -- Bijection `S ↦ (S ∩ U, S \ U)` between `Finset V` and `U.powerset ×ˢ (univ \ U).powerset`.
  let BadV := (Finset.univ : Finset (Finset V)).filter fun S =>
    δ ≤ |((S ∩ U).card : ℝ) - (U.card : ℝ) / 2|
  let BadU := U.powerset.filter fun T => δ ≤ |(T.card : ℝ) - (U.card : ℝ) / 2|
  let Rest := (Finset.univ \ U).powerset
  have hbij : BadV.card = (BadU ×ˢ Rest).card := by
    refine Finset.card_bij (fun S _ => (S ∩ U, S \ U)) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hS.2⟩,
        Finset.mem_powerset.mpr ?_⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · intro S₁ _ S₂ _ heq
      have h1 : S₁ ∩ U = S₂ ∩ U := congrArg Prod.fst heq
      have h2 : S₁ \ U = S₂ \ U := congrArg Prod.snd heq
      ext x
      by_cases hx : x ∈ U
      · have := Finset.ext_iff.mp h1 x; simp [hx] at this; exact this
      · have := Finset.ext_iff.mp h2 x; simp [hx] at this; exact this
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at h1
      rw [Finset.mem_powerset] at h2
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (h2 hx2)).2 (h1.1 hx1)
      have hinter : (p.1 ∪ p.2) ∩ U = p.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxU⟩
          · exact hx1
          · exact absurd hxU (Finset.mem_sdiff.mp (h2 hx2)).2
        · intro hx1; exact ⟨Or.inl hx1, h1.1 hx1⟩
      have hsdiff : (p.1 ∪ p.2) \ U = p.2 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxU⟩
          · exact absurd (h1.1 hx1) hxU
          · exact hx2
        · intro hx2; exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (h2 hx2)).2⟩
      refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinter]; exact h1.2⟩,
        Prod.ext hinter hsdiff⟩
  -- Bound `BadU.card` by `BadUp.card + BadLo.card = 2 * BadUp.card`.
  let BadUp := U.powerset.filter fun T => (U.card : ℝ) / 2 + δ ≤ (T.card : ℝ)
  let BadLo := U.powerset.filter fun T => (T.card : ℝ) ≤ (U.card : ℝ) / 2 - δ
  have hBadU_sub : BadU ⊆ BadUp ∪ BadLo := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hT.2 with h | h
    · exact Or.inl ⟨hT.1, by linarith⟩
    · exact Or.inr ⟨hT.1, by linarith⟩
  have hsym : BadLo.card = BadUp.card := by
    refine Finset.card_bij (fun T _ => U \ T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, ?_⟩
      have hc : ((U \ T).card : ℝ) = (U.card : ℝ) - (T.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hT.1, Nat.cast_sub (Finset.card_le_card hT.1)]
      linarith
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
      have := congrArg (fun X => U \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨U \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hT.1⟩
      have hc : ((U \ T).card : ℝ) = (U.card : ℝ) - (T.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hT.1, Nat.cast_sub (Finset.card_le_card hT.1)]
      linarith
  have hBadU_le : (BadU.card : ℝ) ≤ 2 * (2 : ℝ) ^ U.card * Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by
    have hnat : BadU.card ≤ 2 * BadUp.card := by
      have h1 := (Finset.card_le_card hBadU_sub).trans (Finset.card_union_le _ _)
      omega
    have hR : (BadU.card : ℝ) ≤ 2 * (BadUp.card : ℝ) := by exact_mod_cast hnat
    have hup := card_powerset_upper_tail U hU hδ
    linarith
  have hRest : Rest.card = 2 ^ (Fintype.card V - U.card) := by
    dsimp [Rest]
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  have hpow : (2 : ℝ) ^ U.card * (2 : ℝ) ^ (Fintype.card V - U.card) = (2 : ℝ) ^ (Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ U)]
  rw [hbij, Finset.card_product, hRest, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (BadU.card : ℝ) * (2 : ℝ) ^ (Fintype.card V - U.card)
      ≤ (2 * (2 : ℝ) ^ U.card * Real.exp (-2 * δ ^ 2 / (U.card : ℝ))) *
          (2 : ℝ) ^ (Fintype.card V - U.card) :=
        mul_le_mul_of_nonneg_right hBadU_le (by positivity)
    _ = 2 * ((2 : ℝ) ^ U.card * (2 : ℝ) ^ (Fintype.card V - U.card)) *
          Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by ring
    _ = 2 * (2 : ℝ) ^ (Fintype.card V) * Real.exp (-2 * δ ^ 2 / (U.card : ℝ)) := by rw [hpow]

/-- Exact finite MGF identity for surviving edges of a vertex-disjoint matching `M`:
`∑ S : Finset V, a ^ #{e ∈ M | e.1 ∈ S ∧ e.2 ∈ S} = 2 ^ (|V| - 2 |M|) · (3 + a) ^ |M|`. -/
private lemma sum_matching_survive_pow {V : Type*} [Fintype V] [DecidableEq V]
    (M : List (V × V)) (hnodup : (M.flatMap fun e => [e.1, e.2]).Nodup) (a : ℝ) :
    ∑ S : Finset V, a ^ (M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) =
      (2 : ℝ) ^ (Fintype.card V - 2 * M.length) * (3 + a) ^ M.length := by
  -- Prove over `U.powerset` by induction on `M` with `matchingVerts M ⊆ U`.
  have hgen : ∀ (M : List (V × V)) (U : Finset V),
      (M.flatMap fun e => [e.1, e.2]).Nodup →
      (∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ U) →
      ∑ S ∈ U.powerset, a ^ (M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) =
        (2 : ℝ) ^ (U.card - 2 * M.length) * (3 + a) ^ M.length := by
    intro M
    induction M with
    | nil =>
      intro U _ _
      simp [Finset.card_powerset]
    | cons e tl ih =>
      intro U hnd hsub
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      rcases hnd with ⟨h1, h2, htl_nd⟩
      push Not at h1
      have he_ne : e.1 ≠ e.2 := h1.1
      have he1_not : e.1 ∉ tl.flatMap fun x => [x.1, x.2] := h1.2
      have he2_not : e.2 ∉ tl.flatMap fun x => [x.1, x.2] := h2
      have heU := hsub e (List.mem_cons_self ..)
      let U' : Finset V := (U.erase e.1).erase e.2
      have he2_in : e.2 ∈ U.erase e.1 := Finset.mem_erase.mpr ⟨he_ne.symm, heU.2⟩
      have hU_card : U.card = U'.card + 2 := by
        have h1' : (U.erase e.1).card + 1 = U.card := Finset.card_erase_add_one heU.1
        have h2' : U'.card + 1 = (U.erase e.1).card := Finset.card_erase_add_one he2_in
        omega
      have htl_sub : ∀ x ∈ tl, x.1 ∈ U' ∧ x.2 ∈ U' := by
        intro x hx
        have hxU := hsub x (List.mem_cons_of_mem e hx)
        have hx1_ne1 : x.1 ≠ e.1 := fun h => he1_not (List.mem_flatMap.mpr ⟨x, hx, by simp [h]⟩)
        have hx1_ne2 : x.1 ≠ e.2 := fun h => he2_not (List.mem_flatMap.mpr ⟨x, hx, by simp [h]⟩)
        have hx2_ne1 : x.2 ≠ e.1 := fun h => he1_not (List.mem_flatMap.mpr ⟨x, hx, by simp [h]⟩)
        have hx2_ne2 : x.2 ≠ e.2 := fun h => he2_not (List.mem_flatMap.mpr ⟨x, hx, by simp [h]⟩)
        exact ⟨Finset.mem_erase.mpr ⟨hx1_ne2, Finset.mem_erase.mpr ⟨hx1_ne1, hxU.1⟩⟩,
               Finset.mem_erase.mpr ⟨hx2_ne2, Finset.mem_erase.mpr ⟨hx2_ne1, hxU.2⟩⟩⟩
      -- Bijection `U.powerset ≃ U'.powerset × ({false, true} × {false, true})`:
      -- split by membership of `e.1` and `e.2`.
      let f : Finset V × (Bool × Bool) → Finset V := fun p =>
        let S0 := p.1
        let S1 := if p.2.1 then insert e.1 S0 else S0
        if p.2.2 then insert e.2 S1 else S1
      have hmem_f : ∀ (p : Finset V × (Bool × Bool)) (v : V),
          v ∈ f p ↔ (v = e.2 ∧ p.2.2 = true) ∨ (v = e.1 ∧ p.2.1 = true) ∨ v ∈ p.1 := by
        intro ⟨S0, b1, b2⟩ v
        dsimp [f]
        cases b1 <;> cases b2 <;> simp [Finset.mem_insert]
      let P4 : Finset (Bool × Bool) := Finset.univ
      have hsum_bij : ∑ S ∈ U.powerset, a ^ ((e :: tl).countP fun x => decide (x.1 ∈ S ∧ x.2 ∈ S)) =
          ∑ p ∈ U'.powerset ×ˢ P4, a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f p ∧ x.2 ∈ f p)) := by
        symm
        refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
          rw [Finset.mem_powerset]
          intro v hv
          rcases (hmem_f p v).mp hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hv'
          · exact heU.2
          · exact heU.1
          · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hp1 hv'))
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' := Finset.mem_powerset.mp (Finset.mem_product.mp hp₁).1
          have hp₂' := Finset.mem_powerset.mp (Finset.mem_product.mp hp₂).1
          have hn1₁ : e.1 ∉ p₁.1 := fun h => (Finset.mem_erase.mp (Finset.erase_subset _ _ (hp₁' h))).1 rfl
          have hn2₁ : e.2 ∉ p₁.1 := fun h => (Finset.mem_erase.mp (hp₁' h)).1 rfl
          have hn1₂ : e.1 ∉ p₂.1 := fun h => (Finset.mem_erase.mp (Finset.erase_subset _ _ (hp₂' h))).1 rfl
          have hn2₂ : e.2 ∉ p₂.1 := fun h => (Finset.mem_erase.mp (hp₂' h)).1 rfl
          have hb1 : p₁.2.1 = p₂.2.1 := by
            have h1 : e.1 ∈ f p₁ ↔ p₁.2.1 = true := by rw [hmem_f]; simp [he_ne, hn1₁]
            have h2 : e.1 ∈ f p₂ ↔ p₂.2.1 = true := by rw [hmem_f]; simp [he_ne, hn1₂]
            have hiff : p₁.2.1 = true ↔ p₂.2.1 = true := by rw [← h1, heq, h2]
            cases h1b : p₁.2.1 <;> cases h2b : p₂.2.1 <;> simp_all
          have hb2 : p₁.2.2 = p₂.2.2 := by
            have h1 : e.2 ∈ f p₁ ↔ p₁.2.2 = true := by rw [hmem_f]; simp [he_ne.symm, hn2₁]
            have h2 : e.2 ∈ f p₂ ↔ p₂.2.2 = true := by rw [hmem_f]; simp [he_ne.symm, hn2₂]
            have hiff : p₁.2.2 = true ↔ p₂.2.2 = true := by rw [← h1, heq, h2]
            cases h1b : p₁.2.2 <;> cases h2b : p₂.2.2 <;> simp_all
          have hS : p₁.1 = p₂.1 := by
            ext v
            by_cases hv1 : v = e.1
            · subst hv1; simp [hn1₁, hn1₂]
            · by_cases hv2 : v = e.2
              · subst hv2; simp [hn2₁, hn2₂]
              · have h1 : v ∈ f p₁ ↔ v ∈ p₁.1 := by rw [hmem_f]; simp [hv1, hv2]
                have h2 : v ∈ f p₂ ↔ v ∈ p₂.1 := by rw [hmem_f]; simp [hv1, hv2]
                rw [← h1, heq, h2]
          exact Prod.ext hS (Prod.ext hb1 hb2)
        · intro S hS
          rw [Finset.mem_powerset] at hS
          let S' := (S.erase e.1).erase e.2
          refine ⟨(S', (decide (e.1 ∈ S), decide (e.2 ∈ S))), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_univ _⟩
            intro v hv
            rw [Finset.mem_erase, Finset.mem_erase] at hv ⊢
            exact ⟨hv.1, hv.2.1, hS hv.2.2⟩
          · ext v
            rw [hmem_f]
            simp only [S', decide_eq_true_eq, Finset.mem_erase]
            by_cases hv2 : v = e.2
            · subst hv2; simp [he_ne.symm]
            · by_cases hv1 : v = e.1
              · subst hv1; simp [he_ne]
              · simp [hv1, hv2]
      rw [hsum_bij, Finset.sum_product]
      have hinner : ∀ S' ∈ U'.powerset,
          ∑ b ∈ P4, a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', b) ∧ x.2 ∈ f (S', b))) =
          (3 + a) * a ^ (tl.countP fun x => decide (x.1 ∈ S' ∧ x.2 ∈ S')) := by
        intro S' hS'
        have hS'sub := Finset.mem_powerset.mp hS'
        have hn1 : e.1 ∉ S' := fun h => (Finset.mem_erase.mp (Finset.erase_subset _ _ (hS'sub h))).1 rfl
        have hn2 : e.2 ∉ S' := fun h => (Finset.mem_erase.mp (hS'sub h)).1 rfl
        have htl_eq : ∀ b : Bool × Bool,
            (tl.countP fun x => decide (x.1 ∈ f (S', b) ∧ x.2 ∈ f (S', b))) =
            (tl.countP fun x => decide (x.1 ∈ S' ∧ x.2 ∈ S')) := by
          intro b
          refine List.countP_congr fun x hx => ?_
          have hxU' := htl_sub x hx
          have hx11 : x.1 ≠ e.1 := (Finset.mem_erase.mp (Finset.erase_subset _ _ hxU'.1)).1
          have hx12 : x.1 ≠ e.2 := (Finset.mem_erase.mp hxU'.1).1
          have hx21 : x.2 ≠ e.1 := (Finset.mem_erase.mp (Finset.erase_subset _ _ hxU'.2)).1
          have hx22 : x.2 ≠ e.2 := (Finset.mem_erase.mp hxU'.2).1
          have h1 : x.1 ∈ f (S', b) ↔ x.1 ∈ S' := by rw [hmem_f]; simp [hx11, hx12]
          have h2 : x.2 ∈ f (S', b) ↔ x.2 ∈ S' := by rw [hmem_f]; simp [hx21, hx22]
          simp [h1, h2]
        have hP4_eval : ∑ b ∈ P4, a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', b) ∧ x.2 ∈ f (S', b))) =
            a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', (false, false)) ∧ x.2 ∈ f (S', (false, false)))) +
            a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', (false, true)) ∧ x.2 ∈ f (S', (false, true)))) +
            a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', (true, false)) ∧ x.2 ∈ f (S', (true, false)))) +
            a ^ ((e :: tl).countP fun x => decide (x.1 ∈ f (S', (true, true)) ∧ x.2 ∈ f (S', (true, true)))) := by
          dsimp [P4]
          rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          ring
        rw [hP4_eval]
        simp only [List.countP_cons, htl_eq]
        have hff : ¬ (e.1 ∈ f (S', (false, false)) ∧ e.2 ∈ f (S', (false, false))) := by simp [hmem_f, hn1]
        have hft : ¬ (e.1 ∈ f (S', (false, true)) ∧ e.2 ∈ f (S', (false, true))) := by simp [hmem_f, hn1, he_ne]
        have htf : ¬ (e.1 ∈ f (S', (true, false)) ∧ e.2 ∈ f (S', (true, false))) := by simp [hmem_f, hn2, he_ne.symm]
        have htt : e.1 ∈ f (S', (true, true)) ∧ e.2 ∈ f (S', (true, true)) := by simp [hmem_f]
        simp only [hff, hft, htf, htt, and_self, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, pow_succ]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih U' htl_nd htl_sub]
      simp only [List.length_cons]
      rw [show U.card - 2 * (tl.length + 1) = U'.card - 2 * tl.length by omega, pow_succ]
      ring
  have hres := hgen M Finset.univ hnodup (fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  simpa [Finset.powerset_univ] using hres

/-- Exact finite Chernoff lower tail for surviving edges of a vertex-disjoint matching `M`:
for `M.length > 0` and `0 ≤ c ≤ M.length / 4`,
`#{S : Finset V | #{e ∈ M | e ⊆ S} ≤ c} ≤ 2 ^ |V| · exp(-2 · (|M|/4 - c)^2 / |M|)`. -/
private lemma card_matching_survive_tail {V : Type*} [Fintype V] [DecidableEq V]
    (M : List (V × V)) (hnodup : (M.flatMap fun e => [e.1, e.2]).Nodup)
    (hM_pos : 0 < M.length) {c : ℝ} (hc : c ≤ (M.length : ℝ) / 4) :
    (((Finset.univ : Finset (Finset V)).filter fun S =>
        ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ) ≤ c).card : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card V) *
        Real.exp (-2 * ((M.length : ℝ) / 4 - c) ^ 2 / (M.length : ℝ)) := by
  have hr_pos : (0 : ℝ) < (M.length : ℝ) := Nat.cast_pos.mpr hM_pos
  have h2r_le : 2 * M.length ≤ Fintype.card V := by
    have hcard : (M.flatMap fun e => [e.1, e.2]).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnodup] at hcard
    have hlen : ∀ L : List (V × V), (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]; omega
    rw [hlen M] at hcard
    exact hcard
  let t : ℝ := 4 * ((M.length : ℝ) / 4 - c) / (M.length : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let Bad := (Finset.univ : Finset (Finset V)).filter fun S =>
    ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ) ≤ c
  have hmgf := sum_matching_survive_pow M hnodup (Real.exp (-t))
  have hbase : (3 + Real.exp (-t)) / 4 ≤ Real.exp (-t / 4 + t ^ 2 / 8) := by
    have h1 := exp_neg_le_quad ht
    have h2 : (3 + Real.exp (-t)) / 4 ≤ 1 + (-t / 4 + t ^ 2 / 8) := by linarith
    exact h2.trans (by simpa [add_comm] using Real.add_one_le_exp (-t / 4 + t ^ 2 / 8))
  have hmgf_le : (2 : ℝ) ^ (Fintype.card V - 2 * M.length) * (3 + Real.exp (-t)) ^ M.length ≤
      (2 : ℝ) ^ (Fintype.card V) * Real.exp ((M.length : ℝ) * (-t / 4 + t ^ 2 / 8)) := by
    have h3 : (3 + Real.exp (-t)) ^ M.length = (4 : ℝ) ^ M.length * ((3 + Real.exp (-t)) / 4) ^ M.length := by
      rw [← mul_pow]; congr 1; ring
    have h4 : (2 : ℝ) ^ (Fintype.card V - 2 * M.length) * (4 : ℝ) ^ M.length = (2 : ℝ) ^ (Fintype.card V) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel h2r_le]
    calc (2 : ℝ) ^ (Fintype.card V - 2 * M.length) * (3 + Real.exp (-t)) ^ M.length
        = ((2 : ℝ) ^ (Fintype.card V - 2 * M.length) * (4 : ℝ) ^ M.length) *
            ((3 + Real.exp (-t)) / 4) ^ M.length := by rw [h3]; ring
      _ = (2 : ℝ) ^ (Fintype.card V) * ((3 + Real.exp (-t)) / 4) ^ M.length := by rw [h4]
      _ ≤ (2 : ℝ) ^ (Fintype.card V) * (Real.exp (-t / 4 + t ^ 2 / 8)) ^ M.length :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ = (2 : ℝ) ^ (Fintype.card V) * Real.exp ((M.length : ℝ) * (-t / 4 + t ^ 2 / 8)) := by
          rw [← Real.exp_nat_mul]
  have hmarkov : (Bad.card : ℝ) * Real.exp (-t * c) ≤
      ∑ S : Finset V, (Real.exp (-t)) ^ (M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
    calc (Bad.card : ℝ) * Real.exp (-t * c)
        = ∑ _S ∈ Bad, Real.exp (-t * c) := by simp
      _ ≤ ∑ S ∈ Bad, (Real.exp (-t)) ^ (M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hcond := (Finset.mem_filter.mp hS).2
          nlinarith
      _ ≤ ∑ S : Finset V, (Real.exp (-t)) ^ (M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _
  have hcomb := hmarkov.trans (hmgf ▸ hmgf_le)
  have hexp_eq : (M.length : ℝ) * (-t / 4 + t ^ 2 / 8) + t * c =
      -2 * ((M.length : ℝ) / 4 - c) ^ 2 / (M.length : ℝ) := by
    dsimp [t]; field_simp; ring
  calc (Bad.card : ℝ)
      = ((Bad.card : ℝ) * Real.exp (-t * c)) * Real.exp (t * c) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ((2 : ℝ) ^ (Fintype.card V) * Real.exp ((M.length : ℝ) * (-t / 4 + t ^ 2 / 8))) * Real.exp (t * c) :=
        mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos _))
    _ = (2 : ℝ) ^ (Fintype.card V) * Real.exp ((M.length : ℝ) * (-t / 4 + t ^ 2 / 8) + t * c) := by
        rw [mul_assoc, ← Real.exp_add]
    _ = (2 : ℝ) ^ (Fintype.card V) *
          Real.exp (-2 * ((M.length : ℝ) / 4 - c) ^ 2 / (M.length : ℝ)) := by rw [hexp_eq]

/-- **Lemma `lem:bindiff` (Exact bit-flip bijection):**
For any partition `(A, B)` of `V` (`A ∪ B = univ`, `Disjoint A B`), flipping membership on `B`
gives a bijection on `Finset V` mapping `|S ∩ A| + |B| - |S ∩ B|` to `|S'|`. -/
private lemma card_subset_diff_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Finset V)).filter fun S => P ((S ∩ A).card + B.card - (S ∩ B).card)).card =
    ((Finset.univ : Finset (Finset V)).filter fun S => P S.card).card := by
  refine Finset.card_bij (fun S _ => (S ∩ A) ∪ (B \ S)) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdisj' : Disjoint (S ∩ A) (B \ S) :=
      hdisj.mono Finset.inter_subset_right Finset.sdiff_subset
    have hcard : ((S ∩ A) ∪ (B \ S)).card = (S ∩ A).card + B.card - (S ∩ B).card := by
      rw [Finset.card_union_of_disjoint hdisj']
      have hBs := Finset.card_sdiff_add_card_inter B S
      rw [Finset.inter_comm B S] at hBs
      omega
    rw [hcard]; exact hS.2
  · intro S₁ _ S₂ _ heq
    ext x
    have hxAB : x ∈ A ∨ x ∈ B := by
      have := Finset.mem_union.mp (hcov ▸ Finset.mem_univ x); exact this
    rcases hxAB with hxA | hxB
    · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      have := Finset.ext_iff.mp heq x
      simp [hxA, hxB] at this; exact this
    · have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
      have := Finset.ext_iff.mp heq x
      simp [hxA, hxB] at this; exact not_iff_not.mp this
  · intro T hT
    rw [Finset.mem_filter] at hT
    let S := (T ∩ A) ∪ (B \ T)
    have hSA : S ∩ A = T ∩ A := by
      ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxT, hxA⟩ | ⟨hxB, _⟩, hxA'⟩
        · exact ⟨hxT, hxA⟩
        · exact absurd hxB (Finset.disjoint_left.mp hdisj hxA')
      · rintro ⟨hxT, hxA⟩; exact ⟨Or.inl ⟨hxT, hxA⟩, hxA⟩
    have hBS : B \ S = T ∩ B := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hxB, hnot⟩
        push Not at hnot
        exact ⟨hnot.2 hxB, hxB⟩
      · rintro ⟨hxT, hxB⟩
        refine ⟨hxB, ?_⟩
        rintro (⟨_, hxA⟩ | ⟨_, hxT'⟩)
        · exact Finset.disjoint_left.mp hdisj hxA hxB
        · exact hxT' hxT
    have hT_eq : (S ∩ A) ∪ (B \ S) = T := by
      rw [hSA, hBS, ← Finset.inter_union_distrib_left, hcov, Finset.inter_univ]
    have hdisj' : Disjoint (S ∩ A) (B \ S) :=
      hdisj.mono Finset.inter_subset_right Finset.sdiff_subset
    have hcard : (S ∩ A).card + B.card - (S ∩ B).card = T.card := by
      rw [← hT_eq, Finset.card_union_of_disjoint hdisj']
      have hBs := Finset.card_sdiff_add_card_inter B S
      rw [Finset.inter_comm B S] at hBs
      omega
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard]; exact hT.2⟩, hT_eq⟩

/-- Elementary central binomial lower bound (replaces Stirling's formula):
`4 ^ n / √(4 n + 1) ≤ C(2 n, n)` for all `n : ℕ`. -/
private lemma central_binom_lower (n : ℕ) :
    (4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep_nat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
      have h6 : (2 * k + 2) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) * (k + 1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * k + 1) k)
      have h7 : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
        have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
        rw [hsym]
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * k) k).symm
      have h8 : (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) =
          Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1) := by
        calc (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1))
            = ((2 * k + 2) * Nat.choose (2 * k + 1) k) * (k + 1) := by ring
          _ = Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1) := by rw [h6]
      rw [h7] at h8
      have h9 : (4 * k + 2) * Nat.choose (2 * k) k * (k + 1) =
          Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1) := by
        calc (4 * k + 2) * Nat.choose (2 * k) k * (k + 1)
            = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by ring
          _ = Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1) := h8
      exact (Nat.mul_right_cancel (Nat.succ_pos k) h9).symm
    have hstep : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) := by
      have hR : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hstep_nat
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp; linarith
    rw [hstep]
    have hsq1 : (0 : ℝ) < Real.sqrt (4 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : (0 : ℝ) < Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hratio : (4 : ℝ) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤
        ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) / Real.sqrt (4 * (k : ℝ) + 1) := by
      rw [div_div, div_le_div_iff₀ hsq2 (by positivity)]
      have hsq_le : (4 * ((k : ℝ) + 1) * Real.sqrt (4 * (k : ℝ) + 1)) ^ 2 ≤
          ((4 * (k : ℝ) + 2) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; nlinarith
      nlinarith [sq_nonneg (4 * ((k : ℝ) + 1) * Real.sqrt (4 * (k : ℝ) + 1) -
        (4 * (k : ℝ) + 2) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)),
        mul_pos (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 1)) hsq1,
        mul_pos (by positivity : (0 : ℝ) < 4 * (k : ℝ) + 2) hsq2]
    calc (4 : ℝ) ^ (k + 1) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)
        = (4 : ℝ) ^ k * ((4 : ℝ) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) := by rw [pow_succ]; ring
      _ ≤ (4 : ℝ) ^ k * (((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) / Real.sqrt (4 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) * ((4 : ℝ) ^ k / Real.sqrt (4 * (k : ℝ) + 1)) := by ring
      _ ≤ ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)

/-- Bernoulli's inequality for `0 ≤ x ≤ 1`: `(1 - x) ^ m ≥ 1 - m * x`. -/
private lemma one_sub_pow_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    nlinarith [sq_nonneg x]

/-- Elementary ratio lower bound on shifted central binomials (replaces CLT!):
for `n ≥ 1` and `j ≤ n / 4`, `C(2 n, n + j) ≥ C(2 n, n) · (1 - 2 j^2 / n)`. -/
private lemma choose_shift_lower {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n / 4) :
    (Nat.choose (2 * n) n : ℝ) * (1 - 2 * (j : ℝ) ^ 2 / (n : ℝ)) ≤
      (Nat.choose (2 * n) (n + j) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Prove `C(2n, n + m) ≥ C(2n, n) * (1 - 2 j / n) ^ m` for all `m ≤ j`.
  have hpow : ∀ m ≤ j,
      (Nat.choose (2 * n) n : ℝ) * (1 - 2 * (j : ℝ) / (n : ℝ)) ^ m ≤
        (Nat.choose (2 * n) (n + m) : ℝ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr_lt : r < j := hr
      have hr_le : r ≤ j := Nat.le_of_lt hr_lt
      have hstep_nat : Nat.choose (2 * n) (n + r + 1) * (n + r + 1) =
          (n - r) * Nat.choose (2 * n) (n + r) := by
        have h := Nat.choose_succ_right_eq (2 * n) (n + r)
        have hsub : 2 * n - (n + r) = n - r := by omega
        rw [hsub] at h; linarith
      have hstep : (Nat.choose (2 * n) (n + (r + 1)) : ℝ) =
          (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) * (Nat.choose (2 * n) (n + r) : ℝ) := by
        have hR : (Nat.choose (2 * n) (n + (r + 1)) : ℝ) * ((n : ℝ) + (r : ℝ) + 1) =
            ((n : ℝ) - (r : ℝ)) * (Nat.choose (2 * n) (n + r) : ℝ) := by
          have hrn : r ≤ n := by omega
          have := congrArg (fun k : ℕ => (k : ℝ)) hstep_nat
          push_cast [Nat.cast_sub hrn] at this
          rw [show n + (r + 1) = n + r + 1 by omega]
          linarith
        have hd : (0 : ℝ) < (n : ℝ) + (r : ℝ) + 1 := by positivity
        field_simp; linarith
      have hratio : 1 - 2 * (j : ℝ) / (n : ℝ) ≤ ((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1) := by
        have hnr1 : (0 : ℝ) < (n : ℝ) + (r : ℝ) + 1 := by positivity
        rw [show 1 - 2 * (j : ℝ) / (n : ℝ) = ((n : ℝ) - 2 * (j : ℝ)) / (n : ℝ) by field_simp]
        rw [div_le_div_iff₀ hn_pos hnr1]
        have hr1 : (r : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hr_lt
        nlinarith
      have h1sub_nn : 0 ≤ 1 - 2 * (j : ℝ) / (n : ℝ) := by
        have hjR : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
        rw [sub_nonneg, div_le_one hn_pos]; exact hjR
      rw [hstep, pow_succ]
      calc (Nat.choose (2 * n) n : ℝ) * ((1 - 2 * (j : ℝ) / (n : ℝ)) ^ r * (1 - 2 * (j : ℝ) / (n : ℝ)))
          = ((Nat.choose (2 * n) n : ℝ) * (1 - 2 * (j : ℝ) / (n : ℝ)) ^ r) * (1 - 2 * (j : ℝ) / (n : ℝ)) := by ring
        _ ≤ (Nat.choose (2 * n) (n + r) : ℝ) * (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) :=
            mul_le_mul (ih hr_le) hratio h1sub_nn (Nat.cast_nonneg _)
        _ = (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) * (Nat.choose (2 * n) (n + r) : ℝ) := mul_comm _ _
  have hbern := one_sub_pow_ge (x := 2 * (j : ℝ) / (n : ℝ)) (by positivity)
    (by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 2 * j ≤ n)) j
  have hsq : 1 - 2 * (j : ℝ) ^ 2 / (n : ℝ) = 1 - (j : ℝ) * (2 * (j : ℝ) / (n : ℝ)) := by ring
  rw [hsq]
  exact (mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg _)).trans (hpow j le_rfl)

/-- **Elementary Binomial Interval Lower Bound (replaces CLT `lem:CLT`):**
For `n ≥ 10000`, `0 ≤ k ≤ ⌊√n / 100⌋`, and `w = ⌊√n / 10⌋`,
at least `(1 / 30) · 2 ^ (2 n)` subsets `S : Finset (Fin (2 * n))` satisfy `n + k ≤ S.card ≤ n + k + w`. -/
private lemma card_binom_interval_lower {n k : ℕ} (hn : 10000 ≤ n)
    (hk : (k : ℝ) ≤ Real.sqrt (n : ℝ) / 100) :
    let w : ℕ := Nat.floor (Real.sqrt (n : ℝ) / 10)
    (1 : ℝ) / 30 * (2 : ℝ) ^ (2 * n) ≤
      (((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
          n + k ≤ S.card ∧ S.card ≤ n + k + w).card : ℝ) := by
  intro w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (100 : ℝ) ^ 2 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    exact (Real.le_sqrt (by norm_num) (le_of_lt hn_pos)).mpr this
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by linarith
  -- Partition the filtered sets by exact cardinality `m ∈ Icc (n + k) (n + k + w)`.
  have hcard_eq : ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
        n + k ≤ S.card ∧ S.card ≤ n + k + w).card =
      ∑ m ∈ Finset.Icc (n + k) (n + k + w), Nat.choose (2 * n) m := by
    have hdisj : ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
          n + k ≤ S.card ∧ S.card ≤ n + k + w) =
        (Finset.Icc (n + k) (n + k + w)).biUnion fun m =>
          (Finset.univ : Finset (Fin (2 * n))).powersetCard m := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨m, hm, hcard⟩ => hcard ▸ hm⟩
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro m₁ _ m₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hcard_eq, Nat.cast_sum]
  -- Every `m = n + j` with `k ≤ j ≤ k + w` has `j ≤ 0.11 * √n`, so `C(2n, m) ≥ (9/10) C(2n, n)`.
  have hterm : ∀ m ∈ Finset.Icc (n + k) (n + k + w),
      (9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1)) ≤ (Nat.choose (2 * n) m : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    let j := m - n
    have hm_eq : m = n + j := by omega
    have hw_le : (w : ℝ) ≤ Real.sqrt (n : ℝ) / 10 := Nat.floor_le (by positivity)
    have hj_R : (j : ℝ) ≤ 11 / 100 * Real.sqrt (n : ℝ) := by
      have hj_le : j ≤ k + w := by omega
      have : (j : ℝ) ≤ (k : ℝ) + (w : ℝ) := by exact_mod_cast hj_le
      linarith
    have hj_sq : (j : ℝ) ^ 2 ≤ (11 / 100) ^ 2 * (n : ℝ) := by
      calc (j : ℝ) ^ 2 ≤ (11 / 100 * Real.sqrt (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hj_R 2
        _ = (11 / 100) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := mul_pow _ _ _
        _ = (11 / 100) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt (le_of_lt hn_pos)]
    have hj_nat : j ≤ n / 4 := by
      have hj_le_n : (4 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 100 := by
          have := mul_le_mul_of_nonneg_right hsqrt_ge (le_of_lt hsqrt_pos)
          rw [Real.mul_self_sqrt (le_of_lt hn_pos)] at this
          linarith
        linarith
      have h4j : 4 * j ≤ n := by exact_mod_cast hj_le_n
      omega
    have hfac : (9 : ℝ) / 10 ≤ 1 - 2 * (j : ℝ) ^ 2 / (n : ℝ) := by
      have : 2 * (j : ℝ) ^ 2 / (n : ℝ) ≤ 2 * ((11 / 100) ^ 2 * (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      have : 2 * (j : ℝ) ^ 2 / (n : ℝ) ≤ 2 * (11 / 100 : ℝ) ^ 2 := by
        calc 2 * (j : ℝ) ^ 2 / (n : ℝ) ≤ 2 * ((11 / 100) ^ 2 * (n : ℝ)) / (n : ℝ) := this
          _ = 2 * (11 / 100) ^ 2 := by field_simp
      linarith
    rw [hm_eq]
    calc (9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1))
        ≤ (9 : ℝ) / 10 * (Nat.choose (2 * n) n : ℝ) :=
          mul_le_mul_of_nonneg_left (central_binom_lower n) (by norm_num)
      _ ≤ (Nat.choose (2 * n) n : ℝ) * (1 - 2 * (j : ℝ) ^ 2 / (n : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
      _ ≤ (Nat.choose (2 * n) (n + j) : ℝ) := choose_shift_lower (by omega) hj_nat
  have hsum_ge : ((Finset.Icc (n + k) (n + k + w)).card : ℝ) *
      ((9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1))) ≤
      ∑ m ∈ Finset.Icc (n + k) (n + k + w), (Nat.choose (2 * n) m : ℝ) := by
    calc _ = ∑ _m ∈ Finset.Icc (n + k) (n + k + w),
              (9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1)) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hcard_Icc : (Real.sqrt (n : ℝ) / 10) ≤ ((Finset.Icc (n + k) (n + k + w)).card : ℝ) := by
    rw [Nat.card_Icc, show n + k + w + 1 - (n + k) = w + 1 by omega]
    have := Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / 10)
    exact_mod_cast le_of_lt this
  have hsqrt_ub : Real.sqrt (4 * (n : ℝ) + 1) ≤ 21 / 10 * Real.sqrt (n : ℝ) := by
    rw [show (21 / 10 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt ((21 / 10) ^ 2 * (n : ℝ)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]; norm_num
  have hmain : (1 : ℝ) / 30 * (2 : ℝ) ^ (2 * n) ≤
      ((Finset.Icc (n + k) (n + k + w)).card : ℝ) *
        ((9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1))) := by
    rw [← h4n]
    have hdiv : (4 : ℝ) ^ n / (21 / 10 * Real.sqrt (n : ℝ)) ≤
        (4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_ub
    calc (1 : ℝ) / 30 * (4 : ℝ) ^ n
        ≤ (Real.sqrt (n : ℝ) / 10) * ((9 : ℝ) / 10 * ((4 : ℝ) ^ n / (21 / 10 * Real.sqrt (n : ℝ)))) := by
          have hsimp : (Real.sqrt (n : ℝ) / 10) * ((9 : ℝ) / 10 * ((4 : ℝ) ^ n / (21 / 10 * Real.sqrt (n : ℝ)))) =
              (9 / 210 : ℝ) * (4 : ℝ) ^ n := by field_simp; ring
          rw [hsimp]
          have : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
          linarith
      _ ≤ ((Finset.Icc (n + k) (n + k + w)).card : ℝ) *
            ((9 : ℝ) / 10 * ((4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1))) :=
          mul_le_mul hcard_Icc (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity) (by positivity)
  exact hmain.trans hsum_ge

/-- Symmetric binomial interval lower bound for `[n - k - w, n - k]` (follows from
`card_binom_interval_lower` via complementation `S ↦ univ \ S`). -/
private lemma card_binom_interval_lower_neg {n k : ℕ} (hn : 10000 ≤ n)
    (hk : (k : ℝ) ≤ Real.sqrt (n : ℝ) / 100) :
    let w : ℕ := Nat.floor (Real.sqrt (n : ℝ) / 10)
    (1 : ℝ) / 30 * (2 : ℝ) ^ (2 * n) ≤
      (((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
          n - k - w ≤ S.card ∧ S.card ≤ n - k).card : ℝ) := by
  intro w
  have hw_le : (w : ℝ) ≤ Real.sqrt (n : ℝ) / 10 := Nat.floor_le (by positivity)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 100 := by
    have h100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (100 : ℝ) ^ 2 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr this
    have := mul_le_mul_of_nonneg_right h100 (Real.sqrt_nonneg (n : ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at this
    linarith
  have hkw_le : k + w ≤ n := by
    have : (k : ℝ) + (w : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hbij : ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
        n + k ≤ S.card ∧ S.card ≤ n + k + w).card =
      ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
        n - k - w ≤ S.card ∧ S.card ≤ n - k).card := by
    refine Finset.card_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      have hc : (Finset.univ \ S).card = 2 * n - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      exact ⟨Finset.mem_univ _, by omega⟩
    · intro S₁ _ S₂ _ heq
      have := congrArg (fun X => Finset.univ \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
    · intro T hT
      rw [Finset.mem_filter] at hT
      have hc : (Finset.univ \ T).card = 2 * n - T.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      exact ⟨Finset.univ \ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩
  rw [← hbij]
  exact card_binom_interval_lower hn hk

end FiniteConcentration

/-! ### Part 2: Deterministic Hamiltonicity & Dirac Stability -/

section Hamiltonicity

variable {V : Type*}

/-- A simple cycle of length `≥ 3` in `G`. -/
def IsCycle (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ i : Fin C.length, G.Adj C[i.val] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

private lemma isPath_of_isCycle {G : SimpleGraph V} {C : List V} (hC : IsCycle G C) :
    IsPath G C := by
  refine ⟨hC.2.1, fun i hi => ?_⟩
  have h1 := hC.2.2 ⟨i, by omega⟩
  have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa [hmod] using h1

private lemma isPath_reverse {G : SimpleGraph V} {L : List V} (hL : IsPath G L) :
    IsPath G L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hlt : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hadj := hL.2 (L.length - 1 - (i + 1)) hlt
  have heq : L[L.length - 1 - (i + 1) + 1]'hlt = L[L.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [heq] at hadj
  exact hadj.symm

private lemma isPath_take {G : SimpleGraph V} {L : List V} (hL : IsPath G L) (k : ℕ) :
    IsPath G (L.take k) := by
  refine ⟨hL.1.sublist (List.take_sublist k L), fun i hi => ?_⟩
  rw [List.length_take] at hi
  have hi1 : i + 1 < L.length := lt_of_lt_of_le hi (Nat.min_le_right k L.length)
  rw [List.getElem_take, List.getElem_take]
  exact hL.2 i hi1

private lemma isPath_drop {G : SimpleGraph V} {L : List V} (hL : IsPath G L) (k : ℕ) :
    IsPath G (L.drop k) := by
  refine ⟨hL.1.sublist (List.drop_sublist k L), fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have hlt : k + i + 1 < L.length := by omega
  simpa [Nat.add_assoc] using hL.2 (k + i) hlt

private lemma isPath_cons {G : SimpleGraph V} {x : V} {L : List V}
    (hx : x ∉ L) (hL : IsPath G L) (hadj : ∀ h : 0 < L.length, G.Adj x L[0]) :
    IsPath G (x :: L) := by
  refine ⟨List.nodup_cons.mpr ⟨hx, hL.1⟩, fun i hi => ?_⟩
  cases i with
  | zero =>
    simp only [List.length_cons] at hi
    exact hadj (by omega)
  | succ k =>
    simp only [List.length_cons] at hi
    exact hL.2 k (by omega)

private lemma isPath_append {G : SimpleGraph V} {L₁ L₂ : List V}
    (h1 : IsPath G L₁) (h2 : IsPath G L₂) (hdisj : L₁.Disjoint L₂)
    (hlink : ∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length), G.Adj L₁[L₁.length - 1] L₂[0]) :
    IsPath G (L₁ ++ L₂) := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, fun a ha b hb => fun h => hdisj ha (h ▸ hb)⟩, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt1 : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt1]
    exact h1.2 i hlt1
  · by_cases heq : i + 1 = L₁.length
    · have h1pos : 0 < L₁.length := by omega
      have h2pos : 0 < L₂.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have he1 : L₁[i]'(by omega) = L₁[L₁.length - 1]'(by omega) := by congr 1; omega
      have he2 : L₂[i + 1 - L₁.length]'(by omega) = L₂[0]'(by omega) := by congr 1; omega
      rw [he1, he2]
      exact hlink h1pos h2pos
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      simp only [hidx]
      exact h2.2 (i - L₁.length) (by omega)

private lemma list_cons_getElem_last {α : Type*} (a : α) (L : List α) (hL : 0 < L.length) :
    (a :: L)[(a :: L).length - 1]'(by simp) = L[L.length - 1]'(by omega) := by
  cases L with
  | nil => simp at hL
  | cons x xs => simp

private lemma isCycle_of_isPath {G : SimpleGraph V} {C : List V}
    (hlen : 3 ≤ C.length) (hP : IsPath G C) (hclose : G.Adj C[C.length - 1] C[0]) :
    IsCycle G C := by
  refine ⟨hlen, hP.1, fun i => ?_⟩
  by_cases hi : i.val + 1 < C.length
  · have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt hi
    simpa [hmod] using hP.2 i.val hi
  · have heq : i.val = C.length - 1 := by omega
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    simp only [heq, hmod]
    exact hclose

private lemma isCycle_reverse {G : SimpleGraph V} {C : List V} (hC : IsCycle G C) :
    IsCycle G C.reverse := by
  have hrevlen : C.reverse.length = C.length := List.length_reverse
  have hlen : 3 ≤ C.reverse.length := by rw [hrevlen]; exact hC.1
  have hP := isPath_reverse (isPath_of_isCycle hC)
  refine isCycle_of_isPath hlen hP ?_
  have h1 : C.reverse[C.reverse.length - 1]'(by omega) = C[0]'(by omega) := by
    rw [List.getElem_reverse (by omega)]; congr 1; omega
  have h2 : C.reverse[0]'(by omega) = C[C.length - 1]'(by omega) := by
    rw [List.getElem_reverse (by omega)]; congr 1
  rw [h1, h2]
  have hc := hC.2.2 ⟨C.length - 1, by omega⟩
  have hmod : (C.length - 1 + 1) % C.length = 0 := by
    rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
  simpa [hmod] using hc.symm

/-- Rotate a cycle `C` by `r` steps: `C.drop r ++ C.take r`. -/
private def rotateCycle (C : List V) (r : ℕ) : List V :=
  C.drop r ++ C.take r

private lemma rotateCycle_length (C : List V) (r : ℕ) :
    (rotateCycle C r).length = C.length := by
  dsimp [rotateCycle]
  rw [List.length_append, List.length_drop, List.length_take]
  omega

private lemma mem_rotateCycle (C : List V) (r : ℕ) (v : V) :
    v ∈ rotateCycle C r ↔ v ∈ C := by
  dsimp [rotateCycle]
  rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

private lemma rotateCycle_getElem {C : List V} {r i : ℕ} (hr : r < C.length) (hi : i < C.length) :
    (rotateCycle C r)[i]'(by rw [rotateCycle_length]; exact hi) =
      C[(r + i) % C.length]'(Nat.mod_lt _ (by omega)) := by
  change (C.drop r ++ C.take r)[i]'(by rw [List.length_append, List.length_drop, List.length_take]; omega) = _
  by_cases h1 : i < C.length - r
  · have hlt : i < (C.drop r).length := by rw [List.length_drop]; exact h1
    rw [List.getElem_append_left hlt, List.getElem_drop]
    congr 1; symm; exact Nat.mod_eq_of_lt (by omega)
  · have hge : (C.drop r).length ≤ i := by rw [List.length_drop]; omega
    rw [List.getElem_append_right hge, List.getElem_take]
    congr 1
    rw [List.length_drop]
    have hsub : r + i = C.length + (i - (C.length - r)) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma isCycle_rotateCycle {G : SimpleGraph V} {C : List V} (hC : IsCycle G C)
    {r : ℕ} (hr : r < C.length) : IsCycle G (rotateCycle C r) := by
  have hlen : (rotateCycle C r).length = C.length := rotateCycle_length C r
  have h3 : 3 ≤ (rotateCycle C r).length := by rw [hlen]; exact hC.1
  refine ⟨h3, ?_, ?_⟩
  · have hnd := hC.2.1
    rw [← List.take_append_drop r C] at hnd
    rcases List.nodup_append.mp hnd with ⟨h1, h2, hdisj⟩
    exact List.nodup_append.mpr ⟨h2, h1, fun a ha b hb => (hdisj b hb a ha).symm⟩
  · intro i
    have hi : i.val < C.length := by omega
    have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
    have h1 := rotateCycle_getElem hr hi
    have h2 := rotateCycle_getElem hr hi1
    simp only [hlen]
    rw [h1, h2]
    have hmod : (r + (i.val + 1) % C.length) % C.length = ((r + i.val) % C.length + 1) % C.length := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_assoc]
    simp only [hmod]
    exact hC.2.2 ⟨(r + i.val) % C.length, Nat.mod_lt _ (by omega)⟩

/-- **Pósa / Dirac path-closing surgery:**
Given a path `P` of length `≥ 3` and index `i` (`i + 1 < P.length`) such that
`G.Adj P[0] P[i + 1]` and `G.Adj P[P.length - 1] P[i]`, the reversed-suffix list
`P.take (i + 1) ++ (P.drop (i + 1)).reverse` is a cycle on the exact same vertex set `V(P)`. -/
private lemma isCycle_of_path_crossover {G : SimpleGraph V} {P : List V}
    (hlen : 3 ≤ P.length) (hP : IsPath G P) {i : ℕ} (hi : i + 1 < P.length)
    (h0 : G.Adj P[0] P[i + 1]) (hlast : G.Adj P[P.length - 1] P[i]) :
    let C := P.take (i + 1) ++ (P.drop (i + 1)).reverse
    IsCycle G C ∧ C.length = P.length ∧ ∀ v : V, v ∈ C ↔ v ∈ P := by
  intro C
  have hClen : C.length = P.length := by
    dsimp [C]; rw [List.length_append, List.length_take, List.length_reverse, List.length_drop]; omega
  have hCmem : ∀ v : V, v ∈ C ↔ v ∈ P := by
    intro v
    dsimp [C]
    rw [List.mem_append, List.mem_reverse, ← List.mem_append, List.take_append_drop]
  have hP1 : IsPath G (P.take (i + 1)) := isPath_take hP (i + 1)
  have hP2 : IsPath G (P.drop (i + 1)).reverse := isPath_reverse (isPath_drop hP (i + 1))
  have hdisj : (P.take (i + 1)).Disjoint (P.drop (i + 1)).reverse := by
    have hnd := hP.1
    rw [← List.take_append_drop (i + 1) P] at hnd
    have hd := (List.nodup_append.mp hnd).2.2
    intro v hv1 hv2
    exact hd v hv1 v (List.mem_reverse.mp hv2) rfl
  have hCP : IsPath G C := by
    refine isPath_append hP1 hP2 hdisj ?_
    intro _ _
    have hlt1 : (P.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    have hlt2 : (P.drop (i + 1)).reverse.length = P.length - (i + 1) := by
      rw [List.length_reverse, List.length_drop]
    have he1 : (P.take (i + 1))[(P.take (i + 1)).length - 1]'(by omega) = P[i]'(by omega) := by
      rw [List.getElem_take]; congr 1; omega
    have he2 : (P.drop (i + 1)).reverse[0]'(by omega) = P[P.length - 1]'(by omega) := by
      rw [List.getElem_reverse (by rw [List.length_reverse, List.length_drop]; omega), List.getElem_drop]
      congr 1; rw [List.length_drop]; omega
    rw [he1, he2]
    exact hlast.symm
  have hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have hlt1 : (P.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    have hlen_app : (P.take (i + 1) ++ (P.drop (i + 1)).reverse).length = P.length := hClen
    have hC0 : C[0]'(by omega) = P[0]'(by omega) := by
      change (P.take (i + 1) ++ (P.drop (i + 1)).reverse)[0]'(by omega) = _
      rw [List.getElem_append_left (by omega), List.getElem_take]
    have hClast : C[C.length - 1]'(by omega) = P[i + 1]'(by omega) := by
      change (P.take (i + 1) ++ (P.drop (i + 1)).reverse)[C.length - 1]'(by omega) = _
      rw [List.getElem_append_right (by omega),
        List.getElem_reverse (by rw [List.length_reverse, List.length_drop]; omega),
        List.getElem_drop]
      congr 1; rw [List.length_drop]; omega
    rw [hC0, hClast]
    exact h0.symm
  exact ⟨isCycle_of_isPath (by omega) hCP hclose, hClen, hCmem⟩

/-- Existence of a longest simple path inside a subset `S ⊆ V` (when `S` is nonempty). -/
private lemma exists_longest_path_in [DecidableEq V] (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    ∃ P : List V, IsPath G P ∧ (∀ v ∈ P, v ∈ S) ∧ 1 ≤ P.length ∧
      ∀ Q : List V, IsPath G Q → (∀ v ∈ Q, v ∈ S) → Q.length ≤ P.length := by
  classical
  have hbound : ∀ Q : List V, IsPath G Q → (∀ v ∈ Q, v ∈ S) → Q.length ≤ S.card := by
    intro Q hQ hQS
    have h1 : Q.toFinset ⊆ S := fun v hv => hQS v (List.mem_toFinset.mp hv)
    have h2 := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hQ.1] at h2
  let Pred (k : ℕ) : Prop := ∃ Q : List V, IsPath G Q ∧ (∀ v ∈ Q, v ∈ S) ∧ Q.length = k
  obtain ⟨v₀, hv₀⟩ := hS
  have hP0 : Pred 0 := ⟨[], ⟨List.nodup_nil, fun _ hi => by simp at hi⟩, fun _ h => by simp at h, rfl⟩
  have hP1 : Pred 1 := ⟨[v₀], ⟨List.nodup_singleton v₀, fun i hi => by simp at hi⟩,
    fun v hv => by simpa using (List.mem_singleton.mp hv ▸ hv₀), rfl⟩
  have h1le : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  let k := Nat.findGreatest Pred S.card
  have hk_ge : 1 ≤ k := Nat.le_findGreatest h1le hP1
  obtain ⟨P, hP, hPS, hPlen⟩ := Nat.findGreatest_spec (Nat.zero_le S.card) hP0
  refine ⟨P, hP, hPS, by omega, ?_⟩
  intro Q hQ hQS
  have hQle := hbound Q hQ hQS
  have hPQ : Pred Q.length := ⟨Q, hQ, hQS, rfl⟩
  have := Nat.le_findGreatest hQle hPQ
  omega

/-- Endpoints of a longest path in `S` have all their `S`-neighbors inside `P`. -/
private lemma longest_path_endpoints_closed {G : SimpleGraph V} {S : Finset V} {P : List V}
    (hP : IsPath G P) (hPS : ∀ v ∈ P, v ∈ S) (hPlen : 1 ≤ P.length)
    (hmax : ∀ Q : List V, IsPath G Q → (∀ v ∈ Q, v ∈ S) → Q.length ≤ P.length) :
    (∀ u ∈ S, G.Adj P[0] u → u ∈ P) ∧
    (∀ u ∈ S, G.Adj P[P.length - 1] u → u ∈ P) := by
  constructor
  · intro u hu hadj
    by_contra huP
    have hQ : IsPath G (u :: P) := isPath_cons huP hP (fun _ => hadj.symm)
    have hQS : ∀ v ∈ u :: P, v ∈ S := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu
      · exact hPS v hv'
    have hle := hmax (u :: P) hQ hQS
    simp only [List.length_cons] at hle
    omega
  · intro u hu hadj
    by_contra huP
    have hrev := isPath_reverse hP
    have huPr : u ∉ P.reverse := by simpa using huP
    have hQ : IsPath G (u :: P.reverse) := isPath_cons huPr hrev fun hpos => by
      rw [List.getElem_reverse (by omega)]
      have hidx : P.length - 1 - 0 = P.length - 1 := by omega
      simp only [hidx]
      exact hadj.symm
    have hQS : ∀ v ∈ u :: P.reverse, v ∈ S := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu
      · exact hPS v (List.mem_reverse.mp hv')
    have hle := hmax (u :: P.reverse) hQ hQS
    simp only [List.length_cons, List.length_reverse] at hle
    omega

/-- **Dirac's Theorem (1952) on any induced subset `S ⊆ V`:**
If `3 ≤ S.card` and every `v ∈ S` has `S.card ≤ 2 * degIn G S v`, then `S` is a cyclic subset
of `G` (i.e., `G[S]` has a Hamiltonian cycle). -/
private lemma dirac_hamiltonian [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : 3 ≤ S.card) (hdeg : ∀ v ∈ S, S.card ≤ 2 * degIn G S v) :
    IsCyclicSubset G S := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P, hP, hPS, hPlen1, hmax⟩ := exists_longest_path_in G hS_ne
  obtain ⟨hclosed0, hclosedL⟩ := longest_path_endpoints_closed hP hPS hPlen1 hmax
  have hv0 : P[0] ∈ S := hPS _ (List.getElem_mem _)
  have hvL : P[P.length - 1] ∈ S := hPS _ (List.getElem_mem _)
  -- Step 1: `P.length ≥ degIn G S P[0] + 1 ≥ 3`.
  have hPlen_ge : degIn G S P[0] + 1 ≤ P.length := by
    have hsub : insert P[0] (S.filter (G.Adj P[0])) ⊆ P.toFinset := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact List.mem_toFinset.mpr (List.getElem_mem _)
      · rw [Finset.mem_filter] at hu'
        exact List.mem_toFinset.mpr (hclosed0 u hu'.1 hu'.2)
    have hnot : P[0] ∉ S.filter (G.Adj P[0]) := by simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hP.1] at hc
    exact hc
  have hPlen3 : 3 ≤ P.length := by
    have := hdeg P[0] hv0
    omega
  -- Step 2: Close `P` into a cycle `C` on `V(P)` by pigeonhole on `Fin (P.length - 1)`.
  have hPlen_le : P.length ≤ S.card := by
    have h1 : P.toFinset ⊆ S := fun v hv => hPS v (List.mem_toFinset.mp hv)
    have h2 := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hP.1] at h2
  let k := P.length - 1
  have hk_pos : 0 < k := by omega
  let A : Finset (Fin k) := Finset.univ.filter fun i => G.Adj P[0] (P[i.val + 1]'(by omega))
  let B : Finset (Fin k) := Finset.univ.filter fun i => G.Adj P[P.length - 1] (P[i.val]'(by omega))
  have hA_card : A.card = degIn G S P[0] := by
    dsimp [A, degIn]
    refine Finset.card_bij (fun i _ => P[i.val + 1]'(by omega)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨hPS _ (List.getElem_mem _), hi.2⟩
    · intro i₁ _ i₂ _ heq
      have hidx := (List.Nodup.getElem_inj_iff hP.1).mp heq
      exact Fin.ext (by omega)
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u hu.1 hu.2)
      have hj_ne0 : j ≠ 0 := by
        intro h0; subst h0; exact G.loopless.irrefl _ hu.2
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [show j - 1 + 1 = j by omega] using hu.2
      · simp [show j - 1 + 1 = j by omega]
  have hB_card : B.card = degIn G S P[P.length - 1] := by
    dsimp [B, degIn]
    refine Finset.card_bij (fun i _ => P[i.val]'(by omega)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨hPS _ (List.getElem_mem _), hi.2⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp heq)
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosedL u hu.1 hu.2)
      have hj_lt : j < k := by
        by_contra hge
        have heq : j = P.length - 1 := by omega
        subst heq; exact G.loopless.irrefl _ hu.2
      exact ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  have hAB_inter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hsum : A.card + B.card ≤ k := by
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    have h0 := hdeg P[0] hv0
    have hL := hdeg P[P.length - 1] hvL
    omega
  obtain ⟨i, hi⟩ := hAB_inter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  let C := P.take (i.val + 1) ++ (P.drop (i.val + 1)).reverse
  have hcross := isCycle_of_path_crossover hPlen3 hP (i := i.val) (by omega) hi.1.2 hi.2.2
  have hC : IsCycle G C := hcross.1
  have hClen : C.length = P.length := hcross.2.1
  have hCmem : ∀ v : V, v ∈ C ↔ v ∈ P := hcross.2.2
  -- Step 3: Show `V(C) = S` (otherwise find an edge from `S \ V(C)` to `V(C)` and extend!).
  have hC_eq : ∀ v : V, v ∈ C ↔ v ∈ S := by
    intro v
    constructor
    · intro hv; exact hPS v ((hCmem v).mp hv)
    · intro hvS
      by_contra hvC
      have hex_edge : ∃ w ∈ S, w ∉ C ∧ ∃ r : Fin C.length, G.Adj w C[r.val] := by
        by_contra hno
        push Not at hno
        have hsub_out : insert v (S.filter (G.Adj v)) ⊆ S \ C.toFinset := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_sdiff.mpr ⟨hvS, by simpa using hvC⟩
          · rw [Finset.mem_filter] at hu'
            refine Finset.mem_sdiff.mpr ⟨hu'.1, ?_⟩
            intro huC
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huC)
            exact hno v hvS hvC ⟨r, hr⟩ hu'.2
        have hnot : v ∉ S.filter (G.Adj v) := by simp
        have hout_card : degIn G S v + 1 ≤ (S \ C.toFinset).card := by
          have := Finset.card_le_card hsub_out
          rwa [Finset.card_insert_of_notMem hnot] at this
        have hC_sub : C.toFinset ⊆ S := fun u hu => hPS u ((hCmem u).mp (List.mem_toFinset.mp hu))
        have hsum_card : (S \ C.toFinset).card + C.length = S.card := by
          rw [Finset.card_sdiff_of_subset hC_sub, List.toFinset_card_of_nodup hC.2.1]
          omega
        have hdv := hdeg v hvS
        have hd0 := hdeg P[0] hv0
        omega
      obtain ⟨w, hwS, hwC, r, hwr⟩ := hex_edge
      let Q := w :: rotateCycle C r.val
      have hrot := isCycle_rotateCycle hC r.isLt
      have hQ_path : IsPath G Q := by
        refine isPath_cons (by simpa [mem_rotateCycle] using hwC) (isPath_of_isCycle hrot) ?_
        intro _
        rw [rotateCycle_getElem r.isLt (by omega)]
        simpa [Nat.add_zero, Nat.mod_eq_of_lt r.isLt] using hwr
      have hQS : ∀ u ∈ Q, u ∈ S := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hwS
        · exact hPS u ((hCmem u).mp ((mem_rotateCycle C r.val u).mp hu'))
      have hQle := hmax Q hQ_path hQS
      simp only [Q, List.length_cons, rotateCycle_length] at hQle
      omega
  exact ⟨C, hC.1, hC.2.1, hC_eq, hC.2.2⟩

/-- **Lemma `lem:hamiltonconnected`:**
If `5 ≤ S.card` and every `v ∈ S` has `S.card + 2 ≤ 2 * degIn G S v`, then for any distinct
`a, b ∈ S`, there is a Hamiltonian path on `S` from `a` to `b`. -/
private lemma lem_hamiltonconnected [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : 5 ≤ S.card) (hdeg : ∀ v ∈ S, S.card + 2 ≤ 2 * degIn G S v)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ L : List V, IsHamPath G S a b L := by
  let S' := (S.erase a).erase b
  have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hS'_card : S'.card = S.card - 2 := by
    have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
    have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_in
    omega
  have hS'_sub : S' ⊆ S := (Finset.erase_subset b _).trans (Finset.erase_subset a S)
  have hS'_deg : ∀ v ∈ S', S'.card ≤ 2 * degIn G S' v := by
    intro v hv
    have hvS := hS'_sub hv
    have hdiff : degIn G S v ≤ degIn G S' v + 2 := by
      have hsub : S.filter (G.Adj v) ⊆ (S'.filter (G.Adj v)) ∪ {a, b} := by
        intro u hu
        rw [Finset.mem_filter] at hu
        by_cases hua : u = a
        · simp [hua]
        · by_cases hub : u = b
          · simp [hub]
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hu.1⟩⟩, hu.2⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      dsimp [degIn]; omega
    have := hdeg v hvS
    omega
  obtain ⟨C, hC3, hCnd, hCmem, hCadj⟩ := dirac_hamiltonian G (by omega) hS'_deg
  have hC : IsCycle G C := ⟨hC3, hCnd, hCadj⟩
  have hClen : C.length = S'.card := by
    rw [← List.toFinset_card_of_nodup hCnd]
    congr 1; ext v; simpa using hCmem v
  -- Pigeonhole on `Fin C.length`: `A = {i | Adj a C[i]}`, `B = {i | Adj b C[(i + 1) % m]}`.
  let A : Finset (Fin C.length) := Finset.univ.filter fun i => G.Adj a C[i.val]
  let B : Finset (Fin C.length) := Finset.univ.filter fun i =>
    G.Adj b (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  have hA_ge : degIn G S a - 1 ≤ A.card := by
    have hsub : (S.filter (G.Adj a)).erase b ⊆ A.image fun i => C[i.val] := by
      intro u hu
      rw [Finset.mem_erase, Finset.mem_filter] at hu
      have hu_ne_a : u ≠ a := (G.ne_of_adj hu.2.2).symm
      have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu.1, Finset.mem_erase.mpr ⟨hu_ne_a, hu.2.1⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hCmem u).mpr huS')
      exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : degIn G S a - 1 ≤ ((S.filter (G.Adj a)).erase b).card := Finset.pred_card_le_card_erase
    exact h2.trans h1
  have hB_ge : degIn G S b - 1 ≤ B.card := by
    have hsub : (S.filter (G.Adj b)).erase a ⊆ B.image fun i => C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
      intro u hu
      rw [Finset.mem_erase, Finset.mem_filter] at hu
      have hu_ne_b : u ≠ b := (G.ne_of_adj hu.2.2).symm
      have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu_ne_b, Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hCmem u).mpr huS')
      let i_val := (j + C.length - 1) % C.length
      have hi_lt : i_val < C.length := Nat.mod_lt _ (by omega)
      have hsucc : (i_val + 1) % C.length = j := by
        dsimp [i_val]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j + C.length - 1 + 1 = j + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      refine Finset.mem_image.mpr ⟨⟨i_val, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [hsucc] using hu.2.2
      · simp [hsucc]
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : degIn G S b - 1 ≤ ((S.filter (G.Adj b)).erase a).card := Finset.pred_card_le_card_erase
    exact h2.trans h1
  have hAB : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : A.card + B.card ≤ C.length := by
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint
              (Finset.disjoint_iff_inter_eq_empty.mpr hemp)).symm
        _ ≤ Fintype.card (Fin C.length) := Finset.card_le_univ _
        _ = C.length := Fintype.card_fin _
    have ha_deg := hdeg a ha
    have hb_deg := hdeg b hb
    omega
  obtain ⟨i, hi⟩ := hAB
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  -- Rotate `C` to start at `(i + 1) % m` (adjacent to `b`), then reverse it so it goes from `C[i]` to `C[(i+1)%m]`!
  let rotIdx := (i.val + 1) % C.length
  have hrotIdx : rotIdx < C.length := Nat.mod_lt _ (by omega)
  let R := (rotateCycle C rotIdx).reverse
  have hrot := isCycle_rotateCycle hC hrotIdx
  have hR_len : R.length = C.length := by rw [List.length_reverse, rotateCycle_length]
  have hR_mem : ∀ v, v ∈ R ↔ v ∈ S' := fun v => by
    rw [List.mem_reverse, mem_rotateCycle, hCmem]
  have hR_path : IsPath G R := isPath_reverse (isPath_of_isCycle hrot)
  have hR0 : R[0]'(by omega) = C[i.val] := by
    dsimp [R]
    rw [List.getElem_reverse (by rw [List.length_reverse, rotateCycle_length]; omega)]
    have hidx : (rotateCycle C rotIdx).length - 1 - 0 = C.length - 1 := by
      rw [rotateCycle_length]; omega
    simp only [hidx]
    rw [rotateCycle_getElem hrotIdx (by omega)]
    congr 1
    dsimp [rotIdx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (C.length - 1) = i.val + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hRlast : R[R.length - 1]'(by omega) = C[rotIdx]'hrotIdx := by
    dsimp [R]
    rw [List.getElem_reverse (by rw [List.length_reverse, rotateCycle_length]; omega)]
    have hidx : (rotateCycle C rotIdx).length - 1 - ((rotateCycle C rotIdx).reverse.length - 1) = 0 := by
      rw [List.length_reverse]; omega
    simp only [hidx]
    rw [rotateCycle_getElem hrotIdx (by omega)]
    congr 1
    exact Nat.mod_eq_of_lt hrotIdx
  have ha_not : a ∉ R := fun h => (Finset.mem_erase.mp (Finset.erase_subset b _ ((hR_mem a).mp h))).1 rfl
  have hb_not : b ∉ R := fun h => (Finset.mem_erase.mp ((hR_mem b).mp h)).1 rfl
  let L := (a :: R) ++ [b]
  have haR : IsPath G (a :: R) := isPath_cons ha_not hR_path (fun _ => by rw [hR0]; exact hi.1.2)
  have hL_path : IsPath G L := by
    refine isPath_append haR ⟨List.nodup_singleton b, fun _ h => by simp at h⟩ ?_ ?_
    · intro x hx1 hx2
      rw [List.mem_singleton.mp hx2] at hx1
      rcases List.mem_cons.mp hx1 with hba | hbR
      · exact hab hba.symm
      · exact hb_not hbR
    · intro _ _
      rw [list_cons_getElem_last a R (by omega), hRlast]
      exact hi.2.2.symm
  refine ⟨L, hL_path, ?_, by simp [L], ?_⟩
  · intro v
    simp only [L, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, hR_mem]
    constructor
    · rintro ((rfl | hvS') | rfl)
      · exact ha
      · exact hS'_sub hvS'
      · exact hb
    · intro hvS
      by_cases hva : v = a
      · exact Or.inl (Or.inl hva)
      · by_cases hvb : v = b
        · exact Or.inr hvb
        · exact Or.inl (Or.inr (Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvS⟩⟩))
  · change ((a :: R) ++ [b]).getLast? = some b
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]; rfl

/-- **Moon–Moser Bipartite Dirac Theorem (1963):**
Given disjoint sets `A, B ⊆ V` with `|A| = |B| = m ≥ 2` such that every `a ∈ A` has
`m < 2 * degIn G B a` and every `b ∈ B` has `m < 2 * degIn G A b`, there is an alternating
Hamiltonian cycle on `A ∪ B` using only edges between `A` and `B`. -/
private lemma dirac_bipartite_hamiltonian [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) {m : ℕ} (hm : 2 ≤ m)
    (hA_card : A.card = m) (hB_card : B.card = m)
    (hA_deg : ∀ a ∈ A, m < 2 * degIn G B a) (hB_deg : ∀ b ∈ B, m < 2 * degIn G A b) :
    ∃ C : List V, IsHamCycle G (A ∪ B) C ∧
      ∀ i : Fin C.length,
        (C[i.val] ∈ A ∧ C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ∈ B) ∨
        (C[i.val] ∈ B ∧ C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ∈ A) := by
  classical
  -- Define the bipartite subgraph `H` keeping only edges between `A` and `B`.
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
      symm := ⟨fun _ _ ⟨h, hab⟩ => ⟨h.symm, by tauto⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hH_le : ∀ u v, H.Adj u v → G.Adj u v := fun _ _ h => h.1
  have hH_degA : ∀ a ∈ A, degIn H B a = degIn G B a := by
    intro a ha; dsimp [degIn]; congr 1; ext b
    simp only [Finset.mem_filter, H]; exact ⟨fun ⟨hb, h, _⟩ => ⟨hb, h⟩, fun ⟨hb, h⟩ => ⟨hb, h, Or.inl ⟨ha, hb⟩⟩⟩
  have hH_degB : ∀ b ∈ B, degIn H A b = degIn G A b := by
    intro b hb; dsimp [degIn]; congr 1; ext a
    simp only [Finset.mem_filter, H]; exact ⟨fun ⟨ha, h, _⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, h, Or.inr ⟨hb, ha⟩⟩⟩
  -- Every `H`-path in `A ∪ B` alternates between `A` and `B`.
  have halt : ∀ (P : List V), IsPath H P → (∀ v ∈ P, v ∈ A ∪ B) →
      ∀ (i : ℕ) (hi : i < P.length),
        (P[0]'(by omega) ∈ A → (i % 2 = 0 → P[i] ∈ A) ∧ (i % 2 = 1 → P[i] ∈ B)) ∧
        (P[0]'(by omega) ∈ B → (i % 2 = 0 → P[i] ∈ B) ∧ (i % 2 = 1 → P[i] ∈ A)) := by
    intro P hP _ i
    induction i with
    | zero =>
      intro _
      exact ⟨fun h0 => ⟨fun _ => h0, fun h => by omega⟩, fun h0 => ⟨fun _ => h0, fun h => by omega⟩⟩
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hadj := (hP.2 k hk).2
      constructor
      · intro h0
        constructor
        · intro hev
          have hB := (ihk.1 h0).2 (by omega)
          rcases hadj with ⟨hA, _⟩ | ⟨_, hA'⟩
          · exact absurd hB (Finset.disjoint_left.mp hdisj hA)
          · exact hA'
        · intro hodd
          have hA := (ihk.1 h0).1 (by omega)
          rcases hadj with ⟨_, hB'⟩ | ⟨hB, _⟩
          · exact hB'
          · exact absurd hA (Finset.disjoint_right.mp hdisj hB)
      · intro h0
        constructor
        · intro hev
          have hA := (ihk.2 h0).2 (by omega)
          rcases hadj with ⟨_, hB'⟩ | ⟨hB, _⟩
          · exact hB'
          · exact absurd hA (Finset.disjoint_right.mp hdisj hB)
        · intro hodd
          have hB := (ihk.2 h0).1 (by omega)
          rcases hadj with ⟨hA, _⟩ | ⟨_, hA'⟩
          · exact absurd hB (Finset.disjoint_left.mp hdisj hA)
          · exact hA'
  have hS_ne : (A ∪ B).Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨a, Finset.mem_union_left B ha⟩
  obtain ⟨P, hP, hPS, hPlen1, hmax⟩ := exists_longest_path_in H hS_ne
  obtain ⟨hclosed0, hclosedL⟩ := longest_path_endpoints_closed hP hPS hPlen1 hmax
  -- Ensure `P` has `P.length ≥ 3` (since `m ≥ 2`, `deg ≥ 2` so longest path has `≥ 3` vertices).
  have hPlen3 : 3 ≤ P.length := by
    have hv0 := hPS P[0] (List.getElem_mem _)
    rcases Finset.mem_union.mp hv0 with h0A | h0B
    · have hsub : insert P[0] (B.filter (H.Adj P[0])) ⊆ P.toFinset := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact List.mem_toFinset.mpr (List.getElem_mem _)
        · rw [Finset.mem_filter] at hu'
          exact List.mem_toFinset.mpr (hclosed0 u (Finset.mem_union_right A hu'.1) hu'.2)
      have hnot : P[0] ∉ B.filter (H.Adj P[0]) := by simp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hP.1] at hc
      have := hA_deg P[0] h0A; rw [← hH_degA P[0] h0A] at this; dsimp [degIn] at this; omega
    · have hsub : insert P[0] (A.filter (H.Adj P[0])) ⊆ P.toFinset := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact List.mem_toFinset.mpr (List.getElem_mem _)
        · rw [Finset.mem_filter] at hu'
          exact List.mem_toFinset.mpr (hclosed0 u (Finset.mem_union_left B hu'.1) hu'.2)
      have hnot : P[0] ∉ A.filter (H.Adj P[0]) := by simp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hP.1] at hc
      have := hB_deg P[0] h0B; rw [← hH_degB P[0] h0B] at this; dsimp [degIn] at this; omega
  -- Helper proving `P.length` MUST be even (ruling out same-part endpoints!).
  have hrule_same_part : ∀ (X Y : Finset V), Disjoint X Y → X.card = m → Y.card = m →
      (∀ x ∈ X, m < 2 * degIn H Y x) → (∀ y ∈ Y, m < 2 * degIn H X y) →
      (∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) →
      ∀ (Q : List V), IsPath H Q → (∀ v ∈ Q, v ∈ X ∪ Y) → (hQ3 : 3 ≤ Q.length) →
      (∀ u ∈ X ∪ Y, H.Adj (Q[0]'(by omega)) u → u ∈ Q) →
      (∀ u ∈ X ∪ Y, H.Adj (Q[Q.length - 1]'(by omega)) u → u ∈ Q) →
      Q[0]'(by omega) ∈ X → Q.length % 2 = 1 →
      ∃ Q' : List V, IsPath H Q' ∧ (∀ v ∈ Q', v ∈ X ∪ Y) ∧ Q.length < Q'.length := by
    intro X Y hXY hXc hYc hXd hYd hHXY Q hQ hQS hQ3 hQc0 hQcL hQ0X hQodd
    let r := Q.length / 2
    have hQlen : Q.length = 2 * r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    -- Parity along `Q`: even indices are in `X`, odd indices are in `Y`.
    have hQalt : ∀ (i : ℕ) (hi : i < Q.length),
        (i % 2 = 0 → Q[i] ∈ X) ∧ (i % 2 = 1 → Q[i] ∈ Y) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨fun _ => hQ0X, fun h => by omega⟩
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hadj := hHXY _ _ (hQ.2 k hk)
        constructor
        · intro hev
          have hY := ihk.2 (by omega)
          rcases hadj with ⟨hX, _⟩ | ⟨_, hX'⟩
          · exact absurd hY (Finset.disjoint_left.mp hXY hX)
          · exact hX'
        · intro hodd
          have hX := ihk.1 (by omega)
          rcases hadj with ⟨_, hY'⟩ | ⟨hY, _⟩
          · exact hY'
          · exact absurd hX (Finset.disjoint_right.mp hXY hY)
    -- `|V(Q) ∩ X| = r + 1 ≤ m`, so `|V(Q) ∩ Y| = r < m`, hence `∃ y* ∈ Y \ V(Q)`.
    have hQX_card : (Finset.univ.image fun j : Fin (r + 1) => Q[2 * j.val]'(by omega)).card = r + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have := (List.Nodup.getElem_inj_iff hQ.1).mp heq
        exact Fin.ext (by omega)
    have hr_lt_m : r < m := by
      have hsub : (Finset.univ.image fun j : Fin (r + 1) => Q[2 * j.val]'(by omega)) ⊆ X := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact (hQalt (2 * j.val) (by omega)).1 (by omega)
      have := Finset.card_le_card hsub
      omega
    have hex_y : ∃ y ∈ Y, y ∉ Q := by
      by_contra hall; push Not at hall
      have hsub : Y ⊆ Finset.univ.image fun j : Fin r => Q[2 * j.val + 1]'(by omega) := by
        intro y hy
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hall y hy)
        have hodd : idx % 2 = 1 := by
          by_contra hev
          have hX := (hQalt idx hidx).1 (by omega)
          exact Finset.disjoint_left.mp hXY hX hy
        refine Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; simp; omega
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨y, hyY, hyQ⟩ := hex_y
    -- If `y` is adjacent to `Q[0]` or `Q[2r]`, immediately extend `Q`!
    by_cases hy0 : H.Adj y Q[0]
    · refine ⟨y :: Q, isPath_cons hyQ hQ (fun _ => hy0), fun v hv => ?_, by simp⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Finset.mem_union_right X hyY
      · exact hQS v hv'
    by_cases hyL : H.Adj y (Q[2 * r]'(by omega))
    · refine ⟨y :: Q.reverse, isPath_cons (by simpa using hyQ) (isPath_reverse hQ) (fun _ => ?_), fun v hv => ?_, by simp⟩
      · rw [List.getElem_reverse (by omega)]
        simpa [show Q.length - 1 - 0 = 2 * r by omega] using hyL
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact Finset.mem_union_right X hyY
        · exact hQS v (List.mem_reverse.mp hv')
    -- Otherwise, pigeonhole on `j ∈ {1, ..., r - 1}` (`Fin (r - 1)`):
    -- `J₁ = {j < r - 1 | H.Adj Q[0] Q[2*(j+1) + 1]}` has size `≥ deg_Y(Q[0]) - 1` (at most `Q[1]` missed).
    -- `J₂ = {j < r - 1 | H.Adj y Q[2*(j+1)]}` has size `≥ deg_X(y) - (m - (r + 1))` (since `Q[0], Q[2r]` non-adj).
    let J₁ : Finset (Fin (r - 1)) := Finset.univ.filter fun j =>
      H.Adj Q[0] (Q[2 * (j.val + 1) + 1]'(by omega))
    let J₂ : Finset (Fin (r - 1)) := Finset.univ.filter fun j =>
      H.Adj y (Q[2 * (j.val + 1)]'(by omega))
    have hJ1_ge : degIn H Y Q[0] - 1 ≤ J₁.card := by
      have hsub : (Y.filter (H.Adj Q[0])).erase (Q[1]'(by omega)) ⊆
          J₁.image fun j => Q[2 * (j.val + 1) + 1]'(by omega) := by
        intro u hu
        rw [Finset.mem_erase, Finset.mem_filter] at hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hQc0 u (Finset.mem_union_right X hu.2.1) hu.2.2)
        have hodd : idx % 2 = 1 := by
          by_contra hev
          exact Finset.disjoint_left.mp hXY ((hQalt idx hidx).1 (by omega)) hu.2.1
        have hne1 : idx ≠ 1 := fun h1 => hu.1 (by subst h1; rfl)
        refine Finset.mem_image.mpr ⟨⟨idx / 2 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [show 2 * (idx / 2 - 1 + 1) + 1 = idx by omega] using hu.2.2
        · congr 1; simp; omega
      exact (Finset.pred_card_le_card_erase).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    have hJ2_ge : degIn H X y ≤ J₂.card + (m - (r + 1)) := by
      let OutX := X \ (Finset.univ.image fun j : Fin (r + 1) => Q[2 * j.val]'(by omega))
      have hOut_card : OutX.card = m - (r + 1) := by
        have hsub : (Finset.univ.image fun j : Fin (r + 1) => Q[2 * j.val]'(by omega)) ⊆ X := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          exact (hQalt (2 * j.val) (by omega)).1 (by omega)
        rw [Finset.card_sdiff_of_subset hsub, hXc, hQX_card]
      have hsub : X.filter (H.Adj y) ⊆ (J₂.image fun j => Q[2 * (j.val + 1)]'(by omega)) ∪ OutX := by
        intro u hu
        rw [Finset.mem_filter] at hu
        by_cases huQ : u ∈ Q
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp huQ
          have hev : idx % 2 = 0 := by
            by_contra hodd
            exact Finset.disjoint_left.mp hXY hu.1 ((hQalt idx hidx).2 (by omega))
          have hne0 : idx ≠ 0 := fun h0 => hy0 (by subst h0; exact hu.2)
          have hneL : idx ≠ 2 * r := fun hL => hyL (by subst hL; exact hu.2)
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨idx / 2 - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
          · simpa [show 2 * (idx / 2 - 1 + 1) = idx by omega] using hu.2
          · congr 1; simp; omega
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu.1, ?_⟩)
          intro himg
          rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
          exact huQ (List.getElem_mem _)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have him := Finset.card_image_le (f := fun j : Fin (r - 1) => Q[2 * (j.val + 1)]'(by omega)) (s := J₂)
      dsimp [degIn]; omega
    have hJ_inter : (J₁ ∩ J₂).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum : J₁.card + J₂.card ≤ r - 1 := by
        calc J₁.card + J₂.card = (J₁ ∪ J₂).card := (Finset.card_union_of_disjoint
                (Finset.disjoint_iff_inter_eq_empty.mpr hemp)).symm
          _ ≤ Fintype.card (Fin (r - 1)) := Finset.card_le_univ _
          _ = r - 1 := Fintype.card_fin _
      have hd0 := hXd Q[0] hQ0X
      have hdy := hYd y hyY
      omega
    obtain ⟨j, hj⟩ := hJ_inter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
    -- Construct `Q' := y :: ((Q.take (2*(j+1) + 1)).reverse ++ Q.drop (2*(j+1) + 1))` of length `Q.length + 1`!
    let cut := 2 * (j.val + 1) + 1
    have hcut_lt : cut < Q.length := by omega
    let R₁ := (Q.take cut).reverse
    let R₂ := Q.drop cut
    have hR1 : IsPath H R₁ := isPath_reverse (isPath_take hQ cut)
    have hR2 : IsPath H R₂ := isPath_drop hQ cut
    have hdisjR : R₁.Disjoint R₂ := by
      have hnd := hQ.1
      rw [← List.take_append_drop cut Q] at hnd
      have hd := (List.nodup_append.mp hnd).2.2
      intro v hv1 hv2
      exact hd v (List.mem_reverse.mp hv1) v hv2 rfl
    have hR12 : IsPath H (R₁ ++ R₂) := by
      refine isPath_append hR1 hR2 hdisjR ?_
      intro _ _
      have h1 : R₁[R₁.length - 1]'(by dsimp [R₁]; rw [List.length_reverse, List.length_take]; omega) =
          Q[0]'(by omega) := by
        dsimp [R₁]
        rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take]; omega), List.getElem_take]
        congr 1; rw [List.length_reverse, List.length_take]; omega
      have h2 : R₂[0]'(by dsimp [R₂]; rw [List.length_drop]; omega) = Q[cut]'(by omega) := by
        dsimp [R₂]; rw [List.getElem_drop]
      rw [h1, h2]
      exact hj.1.2
    have hy_not : y ∉ R₁ ++ R₂ := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hyQ (List.mem_of_mem_take (List.mem_reverse.mp h1))
      · exact hyQ (List.mem_of_mem_drop h2)
    have hQ'_path : IsPath H (y :: (R₁ ++ R₂)) := by
      refine isPath_cons hy_not hR12 ?_
      intro _
      have hR1_pos : 0 < R₁.length := by dsimp [R₁]; rw [List.length_reverse, List.length_take]; omega
      rw [List.getElem_append_left hR1_pos]
      dsimp [R₁]
      rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take]; omega), List.getElem_take]
      have hidx : (Q.take cut).length - 1 - 0 = 2 * (j.val + 1) := by rw [List.length_take]; omega
      simp only [hidx]
      exact hj.2.2
    refine ⟨y :: (R₁ ++ R₂), hQ'_path, fun v hv => ?_, ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact Finset.mem_union_right X hyY
      · rcases List.mem_append.mp hv' with h1 | h2
        · exact hQS v (List.mem_of_mem_take (List.mem_reverse.mp h1))
        · exact hQS v (List.mem_of_mem_drop h2)
    · simp only [List.length_cons, List.length_append, R₁, R₂, List.length_reverse, List.length_take,
        List.length_drop]
      omega
  -- Therefore `P.length` MUST be even!
  have hPeven : P.length % 2 = 0 := by
    by_contra hodd
    have hodd1 : P.length % 2 = 1 := by omega
    rcases Finset.mem_union.mp (hPS P[0] (List.getElem_mem _)) with h0A | h0B
    · obtain ⟨Q', hQ', hQ'S, hgt⟩ := hrule_same_part A B hdisj hA_card hB_card
        (fun a ha => by rw [hH_degA a ha]; exact hA_deg a ha)
        (fun b hb => by rw [hH_degB b hb]; exact hB_deg b hb)
        (fun _ _ h => h.2) P hP hPS hPlen3 hclosed0 hclosedL h0A hodd1
      have := hmax Q' hQ' hQ'S; omega
    · obtain ⟨Q', hQ', hQ'S, hgt⟩ := hrule_same_part B A hdisj.symm hB_card hA_card
        (fun b hb => by rw [hH_degB b hb]; exact hB_deg b hb)
        (fun a ha => by rw [hH_degA a ha]; exact hA_deg a ha)
        (fun _ _ h => h.2.symm) P hP (fun v hv => by simpa [Finset.union_comm] using hPS v hv)
        hPlen3 (fun u hu => hclosed0 u (by simpa [Finset.union_comm] using hu))
        (fun u hu => hclosedL u (by simpa [Finset.union_comm] using hu)) h0B hodd1
      have := hmax Q' hQ' (fun v hv => by simpa [Finset.union_comm] using hQ'S v hv); omega
  -- Now `P.length = 2 * r` with `2 ≤ r ≤ m`, so `P[0]` and `P[2r - 1]` are in opposite parts!
  -- By pigeonhole on `Fin r`, close `P` into an `H`-cycle `C` of length `2 * r`.
  let r := P.length / 2
  have hPlen_eq : P.length = 2 * r := by omega
  have hr_le : r ≤ m := by
    have h1 : P.toFinset ⊆ A ∪ B := fun v hv => hPS v (List.mem_toFinset.mp hv)
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hP.1, Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at h2
    omega
  have hr2 : 2 ≤ r := by omega
  let I₀ : Finset (Fin r) := Finset.univ.filter fun j => H.Adj P[0] (P[2 * j.val + 1]'(by omega))
  let I₁ : Finset (Fin r) := Finset.univ.filter fun j => H.Adj P[P.length - 1] (P[2 * j.val]'(by omega))
  have hI_sum : m < I₀.card + I₁.card := by
    rcases Finset.mem_union.mp (hPS P[0] (List.getElem_mem _)) with h0A | h0B
    · have hLB : P[P.length - 1] ∈ B := (halt P hP hPS (P.length - 1) (by omega)).1 h0A |>.2 (by omega)
      have hI0_eq : I₀.card = degIn H B P[0] := by
        dsimp [I₀, degIn]
        refine Finset.card_bij (fun j _ => P[2 * j.val + 1]'(by omega)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_filter.mpr ⟨((halt P hP hPS (2 * j.val + 1) (by omega)).1 h0A).2 (by omega), hj.2⟩
        · intro j₁ _ j₂ _ heq
          have := (List.Nodup.getElem_inj_iff hP.1).mp heq; exact Fin.ext (by omega)
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u (Finset.mem_union_right A hu.1) hu.2)
          have hodd : idx % 2 = 1 := by
            by_contra hev
            exact Finset.disjoint_left.mp hdisj (((halt P hP hPS idx hidx).1 h0A).1 (by omega)) hu.1
          refine ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [show 2 * (idx / 2) + 1 = idx by omega] using hu.2
          · congr 1; simp; omega
      have hI1_eq : I₁.card = degIn H A P[P.length - 1] := by
        dsimp [I₁, degIn]
        refine Finset.card_bij (fun j _ => P[2 * j.val]'(by omega)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_filter.mpr ⟨((halt P hP hPS (2 * j.val) (by omega)).1 h0A).1 (by omega), hj.2⟩
        · intro j₁ _ j₂ _ heq
          have := (List.Nodup.getElem_inj_iff hP.1).mp heq; exact Fin.ext (by omega)
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosedL u (Finset.mem_union_left B hu.1) hu.2)
          have hev : idx % 2 = 0 := by
            by_contra hodd
            exact Finset.disjoint_left.mp hdisj hu.1 (((halt P hP hPS idx hidx).1 h0A).2 (by omega))
          refine ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [show 2 * (idx / 2) = idx by omega] using hu.2
          · congr 1; simp; omega
      have h0 := hA_deg P[0] h0A; rw [← hH_degA P[0] h0A] at h0
      have hL := hB_deg P[P.length - 1] hLB; rw [← hH_degB P[P.length - 1] hLB] at hL
      omega
    · have hLA : P[P.length - 1] ∈ A := (halt P hP hPS (P.length - 1) (by omega)).2 h0B |>.2 (by omega)
      have hI0_eq : I₀.card = degIn H A P[0] := by
        dsimp [I₀, degIn]
        refine Finset.card_bij (fun j _ => P[2 * j.val + 1]'(by omega)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_filter.mpr ⟨((halt P hP hPS (2 * j.val + 1) (by omega)).2 h0B).2 (by omega), hj.2⟩
        · intro j₁ _ j₂ _ heq
          have := (List.Nodup.getElem_inj_iff hP.1).mp heq; exact Fin.ext (by omega)
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u (Finset.mem_union_left B hu.1) hu.2)
          have hodd : idx % 2 = 1 := by
            by_contra hev
            exact Finset.disjoint_right.mp hdisj (((halt P hP hPS idx hidx).2 h0B).1 (by omega)) hu.1
          refine ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [show 2 * (idx / 2) + 1 = idx by omega] using hu.2
          · congr 1; simp; omega
      have hI1_eq : I₁.card = degIn H B P[P.length - 1] := by
        dsimp [I₁, degIn]
        refine Finset.card_bij (fun j _ => P[2 * j.val]'(by omega)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_filter.mpr ⟨((halt P hP hPS (2 * j.val) (by omega)).2 h0B).1 (by omega), hj.2⟩
        · intro j₁ _ j₂ _ heq
          have := (List.Nodup.getElem_inj_iff hP.1).mp heq; exact Fin.ext (by omega)
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosedL u (Finset.mem_union_right A hu.1) hu.2)
          have hev : idx % 2 = 0 := by
            by_contra hodd
            exact Finset.disjoint_right.mp hdisj hu.1 (((halt P hP hPS idx hidx).2 h0B).2 (by omega))
          refine ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [show 2 * (idx / 2) = idx by omega] using hu.2
          · congr 1; simp; omega
      have h0 := hB_deg P[0] h0B; rw [← hH_degB P[0] h0B] at h0
      have hL := hA_deg P[P.length - 1] hLA; rw [← hH_degA P[P.length - 1] hLA] at hL
      omega
  have hI_inter : (I₀ ∩ I₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : I₀.card + I₁.card ≤ r := by
      calc I₀.card + I₁.card = (I₀ ∪ I₁).card := (Finset.card_union_of_disjoint
              (Finset.disjoint_iff_inter_eq_empty.mpr hemp)).symm
        _ ≤ Fintype.card (Fin r) := Finset.card_le_univ _
        _ = r := Fintype.card_fin r
    omega
  obtain ⟨j, hj⟩ := hI_inter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
  let C := P.take (2 * j.val + 1) ++ (P.drop (2 * j.val + 1)).reverse
  have hcross := isCycle_of_path_crossover hPlen3 hP (i := 2 * j.val) (by omega) hj.1.2 hj.2.2
  have hCH : IsCycle H C := hcross.1
  have hClen : C.length = P.length := hcross.2.1
  have hCmem : ∀ v : V, v ∈ C ↔ v ∈ P := hcross.2.2
  -- Show `V(C) = A ∪ B`! Since `H` is connected on `A ∪ B`, any vertex outside `C` gives an edge to `C`.
  have hC_eq : ∀ v : V, v ∈ C ↔ v ∈ A ∪ B := by
    intro v
    constructor
    · intro hv; exact hPS v ((hCmem v).mp hv)
    · intro hvAB
      by_contra hvC
      -- First show there exists an edge in `H` from some `w ∈ (A ∪ B) \ V(C)` to some `C[idx]`.
      have hex_edge : ∃ w ∈ A ∪ B, w ∉ C ∧ ∃ idx : Fin C.length, H.Adj w C[idx.val] := by
        by_contra hno
        push Not at hno
        -- Note `C` contains `r` vertices of `A` and `r` vertices of `B` with `r > m / 2`!
        have hr_gt : m < 2 * r := by
          rcases Finset.mem_union.mp (hPS P[0] (List.getElem_mem _)) with h0A | h0B
          · have h0 := hA_deg P[0] h0A; rw [← hH_degA P[0] h0A] at h0
            have h1 : degIn H B P[0] ≤ r := by
              have hsub : B.filter (H.Adj P[0]) ⊆ Finset.univ.image fun k : Fin r => P[2 * k.val + 1]'(by omega) := by
                intro u hu; rw [Finset.mem_filter] at hu
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u (Finset.mem_union_right A hu.1) hu.2)
                have hodd : idx % 2 = 1 := by
                  by_contra hev
                  exact Finset.disjoint_left.mp hdisj (((halt P hP hPS idx hidx).1 h0A).1 (by omega)) hu.1
                exact Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by congr 1; simp; omega⟩
              exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
            omega
          · have h0 := hB_deg P[0] h0B; rw [← hH_degB P[0] h0B] at h0
            have h1 : degIn H A P[0] ≤ r := by
              have hsub : A.filter (H.Adj P[0]) ⊆ Finset.univ.image fun k : Fin r => P[2 * k.val + 1]'(by omega) := by
                intro u hu; rw [Finset.mem_filter] at hu
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u (Finset.mem_union_left B hu.1) hu.2)
                have hodd : idx % 2 = 1 := by
                  by_contra hev
                  exact Finset.disjoint_right.mp hdisj (((halt P hP hPS idx hidx).2 h0B).1 (by omega)) hu.1
                exact Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by congr 1; simp; omega⟩
              exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
            omega
        -- Any `v ∈ (A ∪ B) \ C` has `> m / 2` neighbors in the opposite part, all outside `C`!
        -- But `|A \ C| = |B \ C| = m - r < m / 2`, contradiction!
        have hAC : (A ∩ C.toFinset).card = r := by
          have heq : A ∩ C.toFinset = A ∩ P.toFinset := by
            ext u; simp only [Finset.mem_inter, List.mem_toFinset, hCmem]
          rw [heq]
          rcases Finset.mem_union.mp (hPS P[0] (List.getElem_mem _)) with h0A | h0B
          · have hset : A ∩ P.toFinset = Finset.univ.image fun k : Fin r => P[2 * k.val]'(by omega) := by
              ext u; simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨huA, huP⟩
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp huP
                have hev : idx % 2 = 0 := by
                  by_contra hodd
                  exact Finset.disjoint_left.mp hdisj huA (((halt P hP hPS idx hidx).1 h0A).2 (by omega))
                exact ⟨⟨idx / 2, by omega⟩, by congr 1; simp; omega⟩
              · rintro ⟨k, rfl⟩
                exact ⟨((halt P hP hPS (2 * k.val) (by omega)).1 h0A).1 (by omega), List.getElem_mem _⟩
            rw [hset, Finset.card_image_of_injective]
            · simp
            · intro k₁ k₂ heq'; have := (List.Nodup.getElem_inj_iff hP.1).mp heq'; exact Fin.ext (by omega)
          · have hset : A ∩ P.toFinset = Finset.univ.image fun k : Fin r => P[2 * k.val + 1]'(by omega) := by
              ext u; simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨huA, huP⟩
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp huP
                have hodd : idx % 2 = 1 := by
                  by_contra hev
                  exact Finset.disjoint_right.mp hdisj (((halt P hP hPS idx hidx).2 h0B).1 (by omega)) huA
                exact ⟨⟨idx / 2, by omega⟩, by congr 1; simp; omega⟩
              · rintro ⟨k, rfl⟩
                exact ⟨((halt P hP hPS (2 * k.val + 1) (by omega)).2 h0B).2 (by omega), List.getElem_mem _⟩
            rw [hset, Finset.card_image_of_injective]
            · simp
            · intro k₁ k₂ heq'; have := (List.Nodup.getElem_inj_iff hP.1).mp heq'; exact Fin.ext (by omega)
        have hBC : (B ∩ C.toFinset).card = r := by
          have hdisjAB : Disjoint (A ∩ C.toFinset) (B ∩ C.toFinset) :=
            hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
          have hunion : (A ∩ C.toFinset) ∪ (B ∩ C.toFinset) = C.toFinset := by
            rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr]
            intro u hu; exact hPS u ((hCmem u).mp (List.mem_toFinset.mp hu))
          have hsum := Finset.card_union_of_disjoint hdisjAB
          rw [hunion, List.toFinset_card_of_nodup hCH.2.1, hClen, hPlen_eq, hAC] at hsum
          omega
        rcases Finset.mem_union.mp hvAB with hvA | hvB
        · have hsub : B.filter (H.Adj v) ⊆ B \ C.toFinset := by
            intro u hu; rw [Finset.mem_filter] at hu
            refine Finset.mem_sdiff.mpr ⟨hu.1, fun huC => ?_⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huC)
            exact hno v hvAB hvC ⟨idx, hidx⟩ hu.2
          have hc := Finset.card_le_card hsub
          have hBs := Finset.card_sdiff_add_card_inter B C.toFinset
          have hd := hA_deg v hvA; rw [← hH_degA v hvA] at hd; dsimp [degIn] at hd; omega
        · have hsub : A.filter (H.Adj v) ⊆ A \ C.toFinset := by
            intro u hu; rw [Finset.mem_filter] at hu
            refine Finset.mem_sdiff.mpr ⟨hu.1, fun huC => ?_⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huC)
            exact hno v hvAB hvC ⟨idx, hidx⟩ hu.2
          have hc := Finset.card_le_card hsub
          have hAs := Finset.card_sdiff_add_card_inter A C.toFinset
          have hd := hB_deg v hvB; rw [← hH_degB v hvB] at hd; dsimp [degIn] at hd; omega
      obtain ⟨w, hwAB, hwC, idx, hwadj⟩ := hex_edge
      let Q := w :: rotateCycle C idx.val
      have hrot := isCycle_rotateCycle hCH idx.isLt
      have hQ_path : IsPath H Q := by
        refine isPath_cons (by simpa [mem_rotateCycle] using hwC) (isPath_of_isCycle hrot) ?_
        intro _
        rw [rotateCycle_getElem idx.isLt (by omega)]
        simpa [Nat.add_zero, Nat.mod_eq_of_lt idx.isLt] using hwadj
      have hQS : ∀ u ∈ Q, u ∈ A ∪ B := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hwAB
        · exact hPS u ((hCmem u).mp ((mem_rotateCycle C idx.val u).mp hu'))
      have hQle := hmax Q hQ_path hQS
      simp only [Q, List.length_cons, rotateCycle_length] at hQle
      omega
  refine ⟨C, ⟨hCH.1, hCH.2.1, hC_eq, fun idx => hH_le _ _ (hCH.2.2 idx)⟩, fun idx => (hCH.2.2 idx).2⟩

/-- **Lemma `lem:hamconnectedbipartite`:**
Given disjoint sets `A, B ⊆ V` with `|A| = |B| = m ≥ 3` such that every `a ∈ A` has
`m + 2 < 2 * degIn G B a` and every `b ∈ B` has `m + 2 < 2 * degIn G A b`, for any
`a ∈ A` and `b ∈ B` there is a Hamiltonian path on `A ∪ B` from `a` to `b`. -/
private lemma lem_hamconnectedbipartite [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) {m : ℕ} (hm : 3 ≤ m)
    (hA_card : A.card = m) (hB_card : B.card = m)
    (hA_deg : ∀ a ∈ A, m + 2 < 2 * degIn G B a) (hB_deg : ∀ b ∈ B, m + 2 < 2 * degIn G A b)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∃ L : List V, IsHamPath G (A ∪ B) a b L := by
  let A' := A.erase a
  let B' := B.erase b
  have hdisj' : Disjoint A' B' := hdisj.mono (Finset.erase_subset a A) (Finset.erase_subset b B)
  have hA'_card : A'.card = m - 1 := by rw [Finset.card_erase_of_mem ha, hA_card]
  have hB'_card : B'.card = m - 1 := by rw [Finset.card_erase_of_mem hb, hB_card]
  have hA'_deg : ∀ x ∈ A', m - 1 < 2 * degIn G B' x := by
    intro x hx
    have hxA := Finset.erase_subset a A hx
    have hdiff : degIn G B x - 1 ≤ degIn G B' x := by
      have hsub : (B.filter (G.Adj x)).erase b ⊆ B'.filter (G.Adj x) := by
        intro u hu; rw [Finset.mem_erase, Finset.mem_filter] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩, hu.2.2⟩
      exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
    have := hA_deg x hxA; omega
  have hB'_deg : ∀ y ∈ B', m - 1 < 2 * degIn G A' y := by
    intro y hy
    have hyB := Finset.erase_subset b B hy
    have hdiff : degIn G A y - 1 ≤ degIn G A' y := by
      have hsub : (A.filter (G.Adj y)).erase a ⊆ A'.filter (G.Adj y) := by
        intro u hu; rw [Finset.mem_erase, Finset.mem_filter] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩, hu.2.2⟩
      exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
    have := hB_deg y hyB; omega
  obtain ⟨C, ⟨hC3, hCnd, hCmem, hCadj⟩, hCalt⟩ :=
    dirac_bipartite_hamiltonian G hdisj' (by omega) hA'_card hB'_card hA'_deg hB'_deg
  have hC : IsCycle G C := ⟨hC3, hCnd, hCadj⟩
  have hClen : C.length = 2 * (m - 1) := by
    rw [← List.toFinset_card_of_nodup hCnd]
    have heq : C.toFinset = A' ∪ B' := by ext v; simpa using hCmem v
    rw [heq, Finset.card_union_of_disjoint hdisj', hA'_card, hB'_card]; omega
  -- Rotate `C` by 0 or 1 so `C'[0] ∈ A'` (then even indices are in `A'`, odd in `B'`).
  let r₀ : ℕ := if C[0]'(by omega) ∈ A' then 0 else 1
  have hr₀_lt : r₀ < C.length := by dsimp [r₀]; split_ifs <;> omega
  let C' := rotateCycle C r₀
  have hC' : IsCycle G C' := isCycle_rotateCycle hC hr₀_lt
  have hC'_len : C'.length = 2 * (m - 1) := by rw [rotateCycle_length, hClen]
  have hC'_mem : ∀ v, v ∈ C' ↔ v ∈ A' ∪ B' := fun v => by rw [mem_rotateCycle, hCmem]
  have hC'_alt : ∀ i : Fin C'.length,
      (C'[i.val] ∈ A' ∧ C'[(i.val + 1) % C'.length]'(Nat.mod_lt _ (by omega)) ∈ B') ∨
      (C'[i.val] ∈ B' ∧ C'[(i.val + 1) % C'.length]'(Nat.mod_lt _ (by omega)) ∈ A') := by
    intro i
    have hC'_eq : C'.length = C.length := rotateCycle_length C r₀
    have h1 := rotateCycle_getElem hr₀_lt (i := i.val) (by omega)
    have h2 := rotateCycle_getElem hr₀_lt (i := (i.val + 1) % C.length) (Nat.mod_lt _ (by omega))
    simp only [hC'_eq]
    rw [h1, h2]
    have hmod : (r₀ + (i.val + 1) % C.length) % C.length = ((r₀ + i.val) % C.length + 1) % C.length := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_assoc]
    simp only [hmod]
    exact hCalt ⟨(r₀ + i.val) % C.length, Nat.mod_lt _ (by omega)⟩
  have hC'0_in : C'[0]'(by omega) ∈ A' := by
    dsimp [C', r₀]
    split_ifs with h0
    · rw [rotateCycle_getElem (by omega) (by omega)]
      have hmod : (0 + 0) % C.length = 0 := by simp
      simpa [hmod] using h0
    · rw [rotateCycle_getElem (by omega) (by omega)]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      rcases hCalt ⟨0, by omega⟩ with ⟨hA, _⟩ | ⟨_, hA'⟩
      · exact absurd hA h0
      · simpa [Nat.mod_eq_of_lt (by omega : 1 < C.length)] using hA'
  have hC'_par : ∀ (i : ℕ) (hi : i < C'.length),
      (i % 2 = 0 → C'[i] ∈ A') ∧ (i % 2 = 1 → C'[i] ∈ B') := by
    intro i
    induction i with
    | zero => intro _; exact ⟨fun _ => hC'0_in, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hstep := hC'_alt ⟨k, by omega⟩
      have hmod : (k + 1) % C'.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at hstep
      constructor
      · intro hev
        have hB := ihk.2 (by omega)
        rcases hstep with ⟨hA, _⟩ | ⟨_, hA'⟩
        · exact absurd hB (Finset.disjoint_left.mp hdisj' hA)
        · exact hA'
      · intro hodd
        have hA := ihk.1 (by omega)
        rcases hstep with ⟨_, hB'⟩ | ⟨hB, _⟩
        · exact hB'
        · exact absurd hA (Finset.disjoint_right.mp hdisj' hB)
  -- Pigeonhole on `Fin (m - 1)`:
  -- `I_a = {j | Adj a C'[2j + 1]}` (`≥ deg_B(a) - 1`), `I_b = {j | Adj b C'[2j]}` (`≥ deg_A(b) - 1`).
  let Ia : Finset (Fin (m - 1)) := Finset.univ.filter fun j => G.Adj a (C'[2 * j.val + 1]'(by omega))
  let Ib : Finset (Fin (m - 1)) := Finset.univ.filter fun j => G.Adj b (C'[2 * j.val]'(by omega))
  have hIa_ge : degIn G B a - 1 ≤ Ia.card := by
    have hsub : (B.filter (G.Adj a)).erase b ⊆ Ia.image fun j => C'[2 * j.val + 1]'(by omega) := by
      intro u hu; rw [Finset.mem_erase, Finset.mem_filter] at hu
      have huB' : u ∈ B' := Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hC'_mem u).mpr (Finset.mem_union_right A' huB'))
      have hodd : idx % 2 = 1 := by
        by_contra hev
        exact Finset.disjoint_left.mp hdisj' ((hC'_par idx hidx).1 (by omega)) huB'
      refine Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [show 2 * (idx / 2) + 1 = idx by omega] using hu.2.2
      · congr 1; simp; omega
    exact Finset.pred_card_le_card_erase.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hIb_ge : degIn G A b - 1 ≤ Ib.card := by
    have hsub : (A.filter (G.Adj b)).erase a ⊆ Ib.image fun j => C'[2 * j.val]'(by omega) := by
      intro u hu; rw [Finset.mem_erase, Finset.mem_filter] at hu
      have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hC'_mem u).mpr (Finset.mem_union_left B' huA'))
      have hev : idx % 2 = 0 := by
        by_contra hodd
        exact Finset.disjoint_left.mp hdisj' huA' ((hC'_par idx hidx).2 (by omega))
      refine Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [show 2 * (idx / 2) = idx by omega] using hu.2.2
      · congr 1; simp; omega
    exact Finset.pred_card_le_card_erase.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hI_inter : (Ia ∩ Ib).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : Ia.card + Ib.card ≤ m - 1 := by
      calc Ia.card + Ib.card = (Ia ∪ Ib).card := (Finset.card_union_of_disjoint
              (Finset.disjoint_iff_inter_eq_empty.mpr hemp)).symm
        _ ≤ Fintype.card (Fin (m - 1)) := Finset.card_le_univ _
        _ = m - 1 := Fintype.card_fin _
    have hda := hA_deg a ha
    have hdb := hB_deg b hb
    omega
  obtain ⟨j, hj⟩ := hI_inter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
  -- Rotate `C'` to start at `2j + 1` (adjacent to `a`) and end at `2j` (adjacent to `b`)!
  let rotJ := 2 * j.val + 1
  have hrotJ : rotJ < C'.length := by omega
  let R := rotateCycle C' rotJ
  have hrot := isCycle_rotateCycle hC' hrotJ
  have hR_len : R.length = C'.length := rotateCycle_length C' rotJ
  have hR_mem : ∀ v, v ∈ R ↔ v ∈ A' ∪ B' := fun v => by rw [mem_rotateCycle, hC'_mem]
  have hR0 : R[0]'(by omega) = C'[2 * j.val + 1]'(by omega) := by
    dsimp [R]; rw [rotateCycle_getElem hrotJ (by omega)]
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  have hRlast : R[R.length - 1]'(by omega) = C'[2 * j.val]'(by omega) := by
    have hlt : R.length - 1 < C'.length := by omega
    dsimp [R]; rw [rotateCycle_getElem hrotJ hlt]
    congr 1
    dsimp [rotJ]
    rw [show 2 * j.val + 1 + (R.length - 1) = 2 * j.val + C'.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have ha_not : a ∉ R := by
    intro h; rcases Finset.mem_union.mp ((hR_mem a).mp h) with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact Finset.disjoint_left.mp hdisj ha (Finset.erase_subset b B h2)
  have hb_not : b ∉ R := by
    intro h; rcases Finset.mem_union.mp ((hR_mem b).mp h) with h1 | h2
    · exact Finset.disjoint_right.mp hdisj hb (Finset.erase_subset a A h1)
    · exact (Finset.mem_erase.mp h2).1 rfl
  let L := (a :: R) ++ [b]
  have haR : IsPath G (a :: R) := isPath_cons ha_not (isPath_of_isCycle hrot) (fun _ => by rw [hR0]; exact hj.1.2)
  have hL_path : IsPath G L := by
    refine isPath_append haR ⟨List.nodup_singleton b, fun _ h => by simp at h⟩ ?_ ?_
    · intro x hx1 hx2
      rw [List.mem_singleton.mp hx2] at hx1
      rcases List.mem_cons.mp hx1 with hba | hbR
      · exact hab hba.symm
      · exact hb_not hbR
    · intro _ _
      rw [list_cons_getElem_last a R (by omega), hRlast]
      exact hj.2.2.symm
  refine ⟨L, hL_path, ?_, by simp [L], ?_⟩
  · intro v
    simp only [L, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, hR_mem, Finset.mem_union]
    constructor
    · rintro ((rfl | (hvA' | hvB')) | rfl)
      · exact Or.inl ha
      · exact Or.inl (Finset.erase_subset a A hvA')
      · exact Or.inr (Finset.erase_subset b B hvB')
      · exact Or.inr hb
    · rintro (hvA | hvB)
      · by_cases hva : v = a
        · exact Or.inl (Or.inl hva)
        · exact Or.inl (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hva, hvA⟩)))
      · by_cases hvb : v = b
        · exact Or.inr hvb
        · exact Or.inl (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hvb, hvB⟩)))
  · change ((a :: R) ++ [b]).getLast? = some b
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]; rfl

/-! ### Part 2B: Dirac Stability, Krivelevich–Lee–Sudakov Classification, and Frieze–Kannan Regularity -/

/-- Any subset `S` of minimum induced degree `≥ d ≥ 2` contains a cycle of length `≥ d + 1`. -/
private lemma exists_cycle_of_min_deg_in [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : S.Nonempty) {d : ℕ} (hd2 : 2 ≤ d) (hdeg : ∀ v ∈ S, d ≤ degIn G S v) :
    ∃ C : List V, IsCycle G C ∧ (∀ v ∈ C, v ∈ S) ∧ d + 1 ≤ C.length := by
  obtain ⟨P, hP, hPS, hPlen1, hmax⟩ := exists_longest_path_in G hS
  obtain ⟨hclosed0, _⟩ := longest_path_endpoints_closed hP hPS hPlen1 hmax
  have hv0 : P[0] ∈ S := hPS _ (List.getElem_mem _)
  let J : Finset (Fin P.length) := Finset.univ.filter fun j => G.Adj P[0] P[j.val]
  have hJ_card : J.card = degIn G S P[0] := by
    dsimp [J, degIn]
    refine Finset.card_bij (fun j _ => P[j.val]) ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter] at hj
      exact Finset.mem_filter.mpr ⟨hPS _ (List.getElem_mem _), hj.2⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp heq)
    · intro u hu; rw [Finset.mem_filter] at hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed0 u hu.1 hu.2)
      exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by have := hdeg P[0] hv0; omega)
  let jmax := J.max' hJ_ne
  have hjmax_mem : jmax ∈ J := Finset.max'_mem J hJ_ne
  have hjmax_adj : G.Adj P[0] P[jmax.val] := (Finset.mem_filter.mp hjmax_mem).2
  have hjmax_ge : d ≤ jmax.val := by
    have hsub : J.image Fin.val ⊆ Finset.Icc 1 jmax.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hne0 : j.val ≠ 0 := by
        intro h0; have hadj := (Finset.mem_filter.mp hj).2
        simp [h0] at hadj
      have hle : j ≤ jmax := Finset.le_max' J j hj
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hc1 : (J.image Fin.val).card = J.card := Finset.card_image_of_injective J Fin.val_injective
    have hc2 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc2
    have := hdeg P[0] hv0
    omega
  let C := P.take (jmax.val + 1)
  have hClen : C.length = jmax.val + 1 := by dsimp [C]; rw [List.length_take]; omega
  have hCP : IsPath G C := isPath_take hP (jmax.val + 1)
  have hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have h1 : C[C.length - 1]'(by omega) = P[jmax.val] := by
      dsimp [C]; rw [List.getElem_take]; congr 1; rw [List.length_take]; omega
    have h2 : C[0]'(by omega) = P[0]'(by omega) := by
      dsimp [C]; rw [List.getElem_take]
    rw [h1, h2]; exact hjmax_adj.symm
  refine ⟨C, isCycle_of_isPath (by omega) hCP hclose,
    fun v hv => hPS v (List.mem_of_mem_take hv), by omega⟩

/-- Inserting a vertex `v ∉ C` adjacent to consecutive cycle vertices `C[i]` and `C[(i+1)%L]`
produces a cycle of length `L + 1`. -/
private lemma cycle_insert_adj {G : SimpleGraph V} {C : List V} (hC : IsCycle G C)
    {v : V} (hv : v ∉ C) {i : Fin C.length}
    (h1 : G.Adj v C[i.val])
    (h2 : G.Adj v (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) :
    ∃ C' : List V, IsCycle G C' ∧ C'.length = C.length + 1 ∧ ∀ u, u ∈ C' ↔ u = v ∨ u ∈ C := by
  let rot := (i.val + 1) % C.length
  have hrot : rot < C.length := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  let R := rotateCycle C rot
  have hR : IsCycle G R := isCycle_rotateCycle hC hrot
  have hRlen : R.length = C.length := rotateCycle_length C rot
  have hR0 : R[0]'(by omega) = C[rot]'hrot := by
    dsimp [R]; rw [rotateCycle_getElem hrot (by omega)]; congr 1; exact Nat.mod_eq_of_lt hrot
  have hRlast : R[R.length - 1]'(by omega) = C[i.val] := by
    have hlt : R.length - 1 < C.length := by omega
    dsimp [R]; rw [rotateCycle_getElem hrot (by rw [rotateCycle_length]; omega)]; congr 1; dsimp [rot]
    rw [rotateCycle_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (C.length - 1) = i.val + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hvR : v ∉ R := by simpa [R, mem_rotateCycle] using hv
  let C' := v :: R
  have hP : IsPath G C' := isPath_cons hvR (isPath_of_isCycle hR) (fun _ => by rw [hR0]; exact h2)
  have hC'len : C'.length = R.length + 1 := rfl
  have hclose : G.Adj (C'[C'.length - 1]'(by omega)) (C'[0]'(by omega)) := by
    have hget : C'[C'.length - 1]'(by omega) = R[R.length - 1]'(by omega) :=
      list_cons_getElem_last v R (by omega)
    rw [hget, hRlast]; exact h1.symm
  refine ⟨C', isCycle_of_isPath (by simp [C', hRlen]; have := hC.1; omega) hP hclose,
    by simp [C', hRlen], fun u => by simp [C', R, mem_rotateCycle]⟩

/-- Inserting a vertex `v ∉ C` adjacent to `C[i]` and `C[j]` (`i ≠ j`) when their successors
`C[(i+1)%L]` and `C[(j+1)%L]` are adjacent produces a cycle of length `L + 1`. -/
private lemma cycle_insert_shifted_edge {G : SimpleGraph V} {C : List V} (hC : IsCycle G C)
    {v : V} (hv : v ∉ C) {i j : Fin C.length} (hij : i ≠ j)
    (hi : G.Adj v C[i.val]) (hj : G.Adj v C[j.val])
    (hshift : G.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))
                    (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)))) :
    ∃ C' : List V, IsCycle G C' ∧ C'.length = C.length + 1 ∧ ∀ u, u ∈ C' ↔ u = v ∨ u ∈ C := by
  let rot := (i.val + 1) % C.length
  have hrot : rot < C.length := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  let R := rotateCycle C rot
  have hR : IsCycle G R := isCycle_rotateCycle hC hrot
  have hRlen : R.length = C.length := rotateCycle_length C rot
  -- Map `j` into `R`: `j' = (j + L - rot) % L < L - 1` (since `j ≠ i`).
  let j' := (j.val + C.length - rot) % C.length
  have hj'_lt : j' < C.length := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hj'_eq : (rot + j') % C.length = j.val := by
    have hstep : (rot + (j.val + C.length - rot) % C.length) % C.length =
        (rot + (j.val + C.length - rot)) % C.length := Nat.add_mod_mod _ _ _
    change (rot + (j.val + C.length - rot) % C.length) % C.length = j.val
    rw [hstep, show rot + (j.val + C.length - rot) = j.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hj'_ne_last : j' ≠ C.length - 1 := by
    intro hlast
    have hmod : (rot + (C.length - 1)) % C.length = i.val := by
      dsimp [rot]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + 1 + (C.length - 1) = i.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hlast, hmod] at hj'_eq
    exact hij (Fin.ext hj'_eq)
  have hj'1_lt : j' + 1 < R.length := by omega
  have hR0 : R[0]'(by omega) = C[rot]'hrot := by
    dsimp [R]; rw [rotateCycle_getElem hrot (by omega)]; congr 1; exact Nat.mod_eq_of_lt hrot
  have hRlast : R[R.length - 1]'(by omega) = C[i.val] := by
    dsimp [R]; rw [rotateCycle_getElem hrot (by rw [rotateCycle_length]; omega)]; congr 1; dsimp [rot]
    rw [rotateCycle_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (C.length - 1) = i.val + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hRj' : R[j']'(by omega) = C[j.val] := by
    dsimp [R]; rw [rotateCycle_getElem hrot hj'_lt]; congr 1
  have hRj'1 : R[j' + 1]'hj'1_lt = C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    dsimp [R]; rw [rotateCycle_getElem hrot (by omega)]; congr 1
    rw [← Nat.add_assoc, Nat.add_mod, hj'_eq, Nat.add_mod_mod]
  -- Build `R₁ = (R.take (j' + 1)).reverse` (from `R[j'] = C[j]` to `R[0] = C[i+1]`),
  -- `R₂ = R.drop (j' + 1)` (from `R[j'+1] = C[j+1]` to `R[L-1] = C[i]`).
  let R₁ := (R.take (j' + 1)).reverse
  let R₂ := R.drop (j' + 1)
  have hR1 : IsPath G R₁ := isPath_reverse (isPath_take (isPath_of_isCycle hR) (j' + 1))
  have hR2 : IsPath G R₂ := isPath_drop (isPath_of_isCycle hR) (j' + 1)
  have hdisj : R₁.Disjoint R₂ := by
    have hnd := hR.2.1
    rw [← List.take_append_drop (j' + 1) R] at hnd
    have hd := (List.nodup_append.mp hnd).2.2
    intro u hu1 hu2; exact hd u (List.mem_reverse.mp hu1) u hu2 rfl
  have hR1_len : R₁.length = j' + 1 := by dsimp [R₁]; rw [List.length_reverse, List.length_take]; omega
  have hR2_len : R₂.length = C.length - (j' + 1) := by dsimp [R₂]; rw [List.length_drop]; omega
  have hR12 : IsPath G (R₁ ++ R₂) := by
    refine isPath_append hR1 hR2 hdisj ?_
    intro _ _
    have h1 : R₁[R₁.length - 1]'(by omega) = R[0]'(by omega) := by
      dsimp [R₁]; rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take]; omega), List.getElem_take]
      congr 1; rw [List.length_reverse, List.length_take]; omega
    have h2 : R₂[0]'(by omega) = R[j' + 1]'hj'1_lt := by
      dsimp [R₂]; rw [List.getElem_drop]
    rw [h1, h2, hR0, hRj'1]; exact hshift
  have hR12_mem : ∀ u, u ∈ R₁ ++ R₂ ↔ u ∈ C := fun u => by
    dsimp [R₁, R₂]
    rw [List.mem_append, List.mem_reverse, ← List.mem_append, List.take_append_drop, mem_rotateCycle]
  have hv_not : v ∉ R₁ ++ R₂ := by simpa [hR12_mem] using hv
  let C' := v :: (R₁ ++ R₂)
  have hP : IsPath G C' := by
    refine isPath_cons hv_not hR12 ?_
    intro _
    rw [List.getElem_append_left (by omega)]
    have h0 : R₁[0]'(by omega) = R[j']'(by omega) := by
      dsimp [R₁]; rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take]; omega), List.getElem_take]
      congr 1; rw [List.length_take]; omega
    rw [h0, hRj']; exact hj
  have hC'len : C'.length = C.length + 1 := by simp [C', List.length_append, hR1_len, hR2_len]; omega
  have hclose : G.Adj (C'[C'.length - 1]'(by omega)) (C'[0]'(by omega)) := by
    have hlast : C'[C'.length - 1]'(by omega) = R[R.length - 1]'(by omega) := by
      have h1 : C'[C'.length - 1]'(by omega) = (R₁ ++ R₂)[(R₁ ++ R₂).length - 1]'(by rw [List.length_append]; omega) :=
        list_cons_getElem_last v (R₁ ++ R₂) (by rw [List.length_append]; omega)
      rw [h1, List.getElem_append_right (by rw [List.length_append]; omega)]
      dsimp [R₂]; rw [List.getElem_drop]; congr 1
      rw [List.length_append, hR1_len, List.length_drop]; omega
    rw [hlast, hRlast]; exact hi.symm
  refine ⟨C', isCycle_of_isPath (by have := hC.1; omega) hP hclose, hC'len, fun u => by simp [C', hR12_mem]⟩

/-- Replacing a short clockwise arc `C[i]..C[j]` of length `≤ Q.length` by a disjoint path `Q`
produces a strictly longer cycle `C'` inside `C ∪ Q`. -/
private lemma cycle_replace_arc_by_path {G : SimpleGraph V} {C Q : List V}
    (hC : IsCycle G C) (hQ : IsPath G Q) (hQpos : 1 ≤ Q.length) (hdisj : C.Disjoint Q)
    {i j : Fin C.length} (hij : i ≠ j)
    (hi : G.Adj C[i.val] (Q[0]'(by omega))) (hj : G.Adj (Q[Q.length - 1]'(by omega)) C[j.val])
    (hgap : (j.val + C.length - i.val) % C.length ≤ Q.length) :
    ∃ C' : List V, IsCycle G C' ∧ C.length < C'.length ∧ ∀ u ∈ C', u ∈ C ∨ u ∈ Q := by
  let L := C.length
  let g := (j.val + L - i.val) % L
  have hg_pos : 0 < g := by
    by_contra h0
    have h0' : (j.val + L - i.val) % L = 0 := by omega
    have hdiv : L ∣ j.val + L - i.val := Nat.dvd_of_mod_eq_zero h0'
    rcases hdiv with ⟨q, hq⟩
    have hq1 : q = 1 := by
      have : j.val + L - i.val < 2 * L := by omega
      have : 0 < j.val + L - i.val := by omega
      nlinarith
    rw [hq1, mul_one] at hq
    have : j.val = i.val := by omega
    exact hij (Fin.ext this.symm)
  have hg_lt : g < L := Nat.mod_lt _ (by omega)
  let R := rotateCycle C j.val
  have hR : IsCycle G R := isCycle_rotateCycle hC j.isLt
  have hRlen : R.length = L := rotateCycle_length C j.val
  -- In `R`, index `0` is `C[j]`, and index `m = L - g` is `C[i]`!
  let m := L - g
  have hm_lt : m < L := by omega
  have hR0 : R[0]'(by omega) = C[j.val] := by
    dsimp [R]; rw [rotateCycle_getElem j.isLt (by omega)]; congr 1; exact Nat.mod_eq_of_lt j.isLt
  have hRm : R[m]'(by omega) = C[i.val] := by
    dsimp [R]; rw [rotateCycle_getElem j.isLt hm_lt]; congr 1
    have hmod : (j.val + m) % L = i.val := by
      have h1 : (i.val + g) % L = j.val := by
        dsimp [g]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + (j.val + L - i.val) = j.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have h2 : (j.val + m) % L = (i.val + (g + m)) % L := by
        rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h2, show g + m = L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hmod
  let C' := R.take (m + 1) ++ Q
  have htake : IsPath G (R.take (m + 1)) := isPath_take (isPath_of_isCycle hR) (m + 1)
  have hdisj' : (R.take (m + 1)).Disjoint Q := fun u hu1 hu2 =>
    hdisj ((mem_rotateCycle C j.val u).mp (List.mem_of_mem_take hu1)) hu2
  have htake_len : (R.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
  have hC'P : IsPath G C' := by
    refine isPath_append htake hQ hdisj' ?_
    intro _ _
    have h1 : (R.take (m + 1))[(R.take (m + 1)).length - 1]'(by omega) = R[m]'(by omega) := by
      rw [List.getElem_take]; congr 1; omega
    rw [h1, hRm]; exact hi
  have hC'len : C'.length = m + 1 + Q.length := by dsimp [C']; rw [List.length_append, htake_len]
  have hclose : G.Adj (C'[C'.length - 1]'(by omega)) (C'[0]'(by omega)) := by
    have h1 : C'[0]'(by omega) = R[0]'(by omega) := by
      dsimp [C']; rw [List.getElem_append_left (by omega), List.getElem_take]
    have h2 : C'[C'.length - 1]'(by omega) = Q[Q.length - 1]'(by omega) := by
      dsimp [C']; rw [List.getElem_append_right (by rw [List.length_append, htake_len]; omega)]
      congr 1; rw [List.length_append, htake_len]; omega
    rw [h1, h2, hR0]; exact hj
  refine ⟨C', isCycle_of_isPath (by have := hC.1; omega) hC'P hclose, by dsimp [m, g, L] at hC'len; omega, fun u hu => ?_⟩
  rcases List.mem_append.mp hu with h1 | h2
  · exact Or.inl ((mem_rotateCycle C j.val u).mp (List.mem_of_mem_take h1))
  · exact Or.inr h2

/-- Merging two vertex-disjoint cycles `C₁, C₂` via two disjoint edges `(C₁[i₁], C₂[j₁])` and
`(C₁[i₂], C₂[j₂])` produces a cycle of length `≥ L₁ + L₂ + 2 - d₁ - d₂`, where `d₁, d₂` are the
shorter cyclic distances on `C₁, C₂`. -/
private lemma cycle_merge_two_cycles {G : SimpleGraph V} {C₁ C₂ : List V}
    (hC₁ : IsCycle G C₁) (hC₂ : IsCycle G C₂) (hdisj : C₁.Disjoint C₂)
    {i₁ i₂ : Fin C₁.length} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin C₂.length} (hj : j₁ ≠ j₂)
    (he₁ : G.Adj C₁[i₁.val] C₂[j₁.val]) (he₂ : G.Adj C₁[i₂.val] C₂[j₂.val]) :
    let d₁ := min ((i₂.val + C₁.length - i₁.val) % C₁.length) ((i₁.val + C₁.length - i₂.val) % C₁.length)
    let d₂ := min ((j₂.val + C₂.length - j₁.val) % C₂.length) ((j₁.val + C₂.length - j₂.val) % C₂.length)
    ∃ C' : List V, IsCycle G C' ∧ C₁.length + C₂.length + 2 ≤ C'.length + d₁ + d₂ ∧
      ∀ u ∈ C', u ∈ C₁ ∨ u ∈ C₂ := by
  intro d₁ d₂
  -- Helper: given a cycle `C` and distinct indices `a, b`, extract a simple path in `C` from `C[a]` to `C[b]`
  -- of length `≥ C.length + 1 - min((b - a) % L, (a - b) % L)`.
  have hex_long_arc : ∀ (C : List V), IsCycle G C → ∀ (a b : Fin C.length), a ≠ b →
      ∃ P : List V, ∃ hP2 : 2 ≤ P.length, IsPath G P ∧
        C.length + 1 ≤ P.length + min ((b.val + C.length - a.val) % C.length) ((a.val + C.length - b.val) % C.length) ∧
        P[0]'(by omega) = C[a.val] ∧ P[P.length - 1]'(by omega) = C[b.val] ∧
        ∀ u ∈ P, u ∈ C := by
    intro C hC a b hab
    let L := C.length
    let g₁ := (b.val + L - a.val) % L
    let g₂ := (a.val + L - b.val) % L
    have hg1_pos : 0 < g₁ := by
      by_contra h0
      have hdiv : L ∣ b.val + L - a.val := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hdiv with ⟨q, hq⟩
      have hlt : b.val + L - a.val < 2 * L := by omega
      have hpos : 0 < b.val + L - a.val := by omega
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact hab (Fin.ext (by omega))
    have hg2_pos : 0 < g₂ := by
      by_contra h0
      have hdiv : L ∣ a.val + L - b.val := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hdiv with ⟨q, hq⟩
      have hlt : a.val + L - b.val < 2 * L := by omega
      have hpos : 0 < a.val + L - b.val := by omega
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact hab (Fin.ext (by omega))
    have hg_sum : g₁ + g₂ = L := by
      have h1 : (a.val + g₁) % L = b.val := by
        dsimp [g₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.val + (b.val + L - a.val) = b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      have h2 : (b.val + g₂) % L = a.val := by
        dsimp [g₂]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + (a.val + L - b.val) = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have h3 : (a.val + (g₁ + g₂)) % L = a.val := by
        rw [← Nat.add_assoc, Nat.add_mod, h1, Nat.add_mod_mod, h2]
      have h4 : (g₁ + g₂) % L = 0 := by
        have hlt1 : g₁ < L := Nat.mod_lt _ (by omega)
        have hlt2 : g₂ < L := Nat.mod_lt _ (by omega)
        by_cases hle : g₁ + g₂ < L
        · have : (a.val + (g₁ + g₂)) % L ≠ a.val := by
            by_cases hlt : a.val + (g₁ + g₂) < L
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show a.val + (g₁ + g₂) = L + (a.val + g₁ + g₂ - L) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]; omega
          exact absurd h3 this
        · by_cases heq : g₁ + g₂ = L
          · rw [heq, Nat.mod_self]
          · have : (a.val + (g₁ + g₂)) % L ≠ a.val := by
              rw [show a.val + (g₁ + g₂) = L + (a.val + (g₁ + g₂ - L)) by omega, Nat.add_mod_left]
              by_cases hlt : a.val + (g₁ + g₂ - L) < L
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [show a.val + (g₁ + g₂ - L) = L + (a.val + g₁ + g₂ - 2 * L) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            exact absurd h3 this
      have hlt1 : g₁ < L := Nat.mod_lt _ (by omega)
      have hlt2 : g₂ < L := Nat.mod_lt _ (by omega)
      rcases Nat.dvd_of_mod_eq_zero h4 with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      omega
    by_cases hle : g₂ ≤ g₁
    · -- Forward arc from `a` to `b` has length `g₁ + 1` (and `g₁ = L - g₂ = L - min g₁ g₂`)!
      let R := rotateCycle C a.val
      have hR := isCycle_rotateCycle hC a.isLt
      have hRlen : R.length = L := rotateCycle_length C a.val
      let P := R.take (g₁ + 1)
      have hPlen : P.length = g₁ + 1 := by dsimp [P]; rw [List.length_take]; omega
      have hmin : min g₁ g₂ = g₂ := min_eq_right hle
      refine ⟨P, by omega, isPath_take (isPath_of_isCycle hR) (g₁ + 1), by dsimp [g₁, g₂, L] at hmin hg_sum hPlen ⊢; omega, ?_, ?_,
        fun u hu => (mem_rotateCycle C a.val u).mp (List.mem_of_mem_take hu)⟩
      · dsimp [P, R]; rw [List.getElem_take, rotateCycle_getElem a.isLt (by omega)]
        congr 1; exact Nat.mod_eq_of_lt a.isLt
      · dsimp [P, R]; rw [List.getElem_take, rotateCycle_getElem a.isLt (by rw [List.length_take, rotateCycle_length]; omega)]
        congr 1
        rw [show (R.take (g₁ + 1)).length - 1 = g₁ by rw [List.length_take, hRlen]; omega]
        dsimp [g₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.val + (b.val + L - a.val) = b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    · -- Backward arc from `a` to `b` (reverse of forward arc from `b` to `a`) has length `g₂ + 1`!
      let R := rotateCycle C b.val
      have hR := isCycle_rotateCycle hC b.isLt
      have hRlen : R.length = L := rotateCycle_length C b.val
      let P := (R.take (g₂ + 1)).reverse
      have hPlen : P.length = g₂ + 1 := by dsimp [P]; rw [List.length_reverse, List.length_take]; omega
      have hmin : min g₁ g₂ = g₁ := min_eq_left (by omega)
      refine ⟨P, by omega, isPath_reverse (isPath_take (isPath_of_isCycle hR) (g₂ + 1)), by dsimp [g₁, g₂, L] at hmin hg_sum hPlen ⊢; omega, ?_, ?_,
        fun u hu => (mem_rotateCycle C b.val u).mp (List.mem_of_mem_take (List.mem_reverse.mp hu))⟩
      · dsimp [P, R]; rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take, rotateCycle_length]; omega),
          List.getElem_take, rotateCycle_getElem b.isLt (by rw [List.length_take, rotateCycle_length]; omega)]
        congr 1
        rw [show (R.take (g₂ + 1)).length - 1 - 0 = g₂ by rw [List.length_take, hRlen]; omega]
        dsimp [g₂]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + (a.val + L - b.val) = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      · dsimp [P, R]; rw [List.getElem_reverse (by rw [List.length_reverse, List.length_take, rotateCycle_length]; omega),
          List.getElem_take, rotateCycle_getElem b.isLt (by rw [List.length_reverse, List.length_take, rotateCycle_length]; omega)]
        congr 1
        rw [show (R.take (g₂ + 1)).length - 1 - ((R.take (g₂ + 1)).reverse.length - 1) = 0 by
          rw [List.length_reverse, List.length_take, hRlen]; omega, Nat.add_zero]
        exact Nat.mod_eq_of_lt b.isLt
  obtain ⟨P₁, hP₁2, hP₁, hP₁len, hP₁0, hP₁L, hP₁mem⟩ := hex_long_arc C₁ hC₁ i₁ i₂ hi
  obtain ⟨P₂, hP₂2, hP₂, hP₂len, hP₂0, hP₂L, hP₂mem⟩ := hex_long_arc C₂ hC₂ j₂ j₁ hj.symm
  have hdisjP : P₁.Disjoint P₂ := fun u hu1 hu2 => hdisj (hP₁mem u hu1) (hP₂mem u hu2)
  let C' := P₁ ++ P₂
  have hC'P : IsPath G C' := by
    refine isPath_append hP₁ hP₂ hdisjP ?_
    intro _ _; rw [hP₁L, hP₂0]; exact he₂
  have hC'len : C'.length = P₁.length + P₂.length := List.length_append
  have hclose : G.Adj (C'[C'.length - 1]'(by omega)) (C'[0]'(by omega)) := by
    have h1 : C'[0]'(by omega) = P₁[0]'(by omega) := by
      dsimp [C']; rw [List.getElem_append_left (by omega)]
    have h2 : C'[C'.length - 1]'(by omega) = P₂[P₂.length - 1]'(by omega) := by
      dsimp [C']; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      congr 1; rw [List.length_append]; omega
    rw [h1, h2, hP₁0, hP₂L]; exact he₁.symm
  have hd₂_sym : min ((j₁.val + C₂.length - j₂.val) % C₂.length) ((j₂.val + C₂.length - j₁.val) % C₂.length) = d₂ :=
    min_comm _ _
  refine ⟨C', isCycle_of_isPath (by omega) hC'P hclose, by omega, fun u hu => ?_⟩
  rcases List.mem_append.mp hu with h1 | h2
  · exact Or.inl (hP₁mem u h1)
  · exact Or.inr (hP₂mem u h2)

/-- Elementary circular gap counting: if `N₁, N₂ ⊆ Fin L` are nonempty with `2 ≤ |N₁ ∪ N₂|`,
every gap within `N₁` or `N₂` is `≥ 2`, and every gap between distinct vertices of `N₁` and `N₂`
is `≥ r + 1` (`r ≥ 2`), then `2 · |N₁ ∪ N₂| + max 2 |N₁ ∩ N₂| · (r - 1) ≤ L`. -/
private lemma circular_gap_sum_bound {L r : ℕ} (hL : 3 ≤ L) (hr : 2 ≤ r)
    {N₁ N₂ : Finset (Fin L)} (hN1 : N₁.Nonempty) (hN2 : N₂.Nonempty)
    (ht2 : 2 ≤ (N₁ ∪ N₂).card)
    (hg1 : ∀ a ∈ N₁, ∀ b ∈ N₁, a ≠ b → 2 ≤ (b.val + L - a.val) % L)
    (hg2 : ∀ a ∈ N₂, ∀ b ∈ N₂, a ≠ b → 2 ≤ (b.val + L - a.val) % L)
    (hg12 : ∀ a ∈ N₁, ∀ b ∈ N₂, a ≠ b → r + 1 ≤ (b.val + L - a.val) % L)
    (hg21 : ∀ a ∈ N₂, ∀ b ∈ N₁, a ≠ b → r + 1 ≤ (b.val + L - a.val) % L) :
    2 * (N₁ ∪ N₂).card + max 2 (N₁ ∩ N₂).card * (r - 1) ≤ L := by
  let M := N₁ ∪ N₂
  let t := M.card
  let s := (N₁ ∩ N₂).card
  have ht2' : 2 ≤ t := ht2
  let Lst : List (Fin L) := M.sort (· ≤ ·)
  have hLst_len : Lst.length = t := Finset.length_sort (· ≤ ·)
  have hLst_nd : Lst.Nodup := M.sort_nodup (· ≤ ·)
  have hLst_mem : ∀ x, x ∈ Lst ↔ x ∈ M := fun x => Finset.mem_sort (· ≤ ·)
  have hLst_sorted : Lst.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort M (· ≤ ·)
    exact (hp.and hLst_nd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hLst_lt : ∀ (k₁ k₂ : ℕ) (h1 : k₁ < Lst.length) (h2 : k₂ < Lst.length),
      k₁ < k₂ → (Lst[k₁]'h1).val < (Lst[k₂]'h2).val := by
    intro k₁ k₂ h1 h2 hlt
    exact (List.pairwise_iff_getElem.mp hLst_sorted) k₁ k₂ h1 h2 hlt
  -- Define clockwise gap `gap k = (Lst[(k+1)%t] + L - Lst[k]) % L`.
  let gap (k : Fin t) : ℕ :=
    if hk : k.val + 1 < t then
      (Lst[k.val + 1]'(by omega)).val - (Lst[k.val]'(by omega)).val
    else
      L + (Lst[0]'(by omega)).val - (Lst[k.val]'(by omega)).val
  have hgap_eq_mod : ∀ k : Fin t,
      gap k = ((Lst[(k.val + 1) % t]'(by rw [hLst_len]; exact Nat.mod_lt _ (by omega))).val + L -
        (Lst[k.val]'(by omega)).val) % L := by
    intro k
    dsimp [gap]
    split_ifs with hk
    · have hmod : (k.val + 1) % t = k.val + 1 := Nat.mod_eq_of_lt hk
      have hlt : (Lst[k.val]'(by omega)).val < (Lst[k.val + 1]'(by omega)).val :=
        hLst_lt k.val (k.val + 1) (by omega) (by omega) (by omega)
      have hltL : (Lst[k.val + 1]'(by omega)).val < L := (Lst[k.val + 1]'(by omega)).isLt
      simp only [hmod]
      rw [show (Lst[k.val + 1]'(by omega)).val + L - (Lst[k.val]'(by omega)).val =
          L + ((Lst[k.val + 1]'(by omega)).val - (Lst[k.val]'(by omega)).val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hkeq : k.val = t - 1 := by omega
      have hmod : (k.val + 1) % t = 0 := by rw [show k.val + 1 = t by omega, Nat.mod_self]
      have hlt : (Lst[0]'(by omega)).val < (Lst[k.val]'(by omega)).val :=
        hLst_lt 0 k.val (by omega) (by omega) (by omega)
      have hltL : (Lst[k.val]'(by omega)).val < L := (Lst[k.val]'(by omega)).isLt
      simp only [hmod]
      rw [show (Lst[0]'(by omega)).val + L - (Lst[k.val]'(by omega)).val =
          L + (Lst[0]'(by omega)).val - (Lst[k.val]'(by omega)).val by omega,
        Nat.mod_eq_of_lt (by omega)]
  -- Sum of all `t` gaps is exactly `L`!
  have hsum_gap : ∑ k : Fin t, gap k = L := by
    have htele : ∀ m : ℕ, (hm : m < t) →
        ∑ k : Fin m, ((Lst[k.val + 1]'(by omega)).val - (Lst[k.val]'(by omega)).val) =
          (Lst[m]'(by omega)).val - (Lst[0]'(by omega)).val := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h0k : (Lst[0]'(by omega)).val ≤ (Lst[k]'(by omega)).val := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact le_rfl
          · exact le_of_lt (hLst_lt 0 k (by omega) (by omega) hkpos)
        have hkk1 : (Lst[k]'(by omega)).val ≤ (Lst[k + 1]'(by omega)).val :=
          le_of_lt (hLst_lt k (k + 1) (by omega) (by omega) (by omega))
        omega
    have hsplit' : ∑ k : Fin t, gap k =
        (∑ k : Fin (t - 1), ((Lst[k.val + 1]'(by omega)).val - (Lst[k.val]'(by omega)).val)) +
        (L + (Lst[0]'(by omega)).val - (Lst[t - 1]'(by omega)).val) := by
      have h1 : ∑ k : Fin t, gap k = ∑ k : Fin ((t - 1) + 1), gap ⟨k.val, by omega⟩ :=
        Finset.sum_bij (fun k _ => ⟨k.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [h1, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [gap]; simp [show k.val + 1 < t by omega]
      · dsimp [gap]; simp [show ¬ (t - 1 + 1 < t) by omega]
    rw [hsplit', htele (t - 1) (by omega)]
    have hlt0 : (Lst[0]'(by omega)).val < (Lst[t - 1]'(by omega)).val :=
      hLst_lt 0 (t - 1) (by omega) (by omega) (by omega)
    have hltL : (Lst[t - 1]'(by omega)).val < L := (Lst[t - 1]'(by omega)).isLt
    omega
  -- Every gap is `≥ 2`, and every gap in `Long := {k | (u ∈ N₁ ∧ v ∈ N₂) ∨ (u ∈ N₂ ∧ v ∈ N₁)}` is `≥ r + 1`!
  let uOf (k : Fin t) : Fin L := Lst[k.val]'(by omega)
  let vOf (k : Fin t) : Fin L := Lst[(k.val + 1) % t]'(by rw [hLst_len]; exact Nat.mod_lt _ (by omega))
  have huv_ne : ∀ k : Fin t, uOf k ≠ vOf k := by
    intro k heq
    have hidx := (List.Nodup.getElem_inj_iff hLst_nd).mp heq
    by_cases hk : k.val + 1 < t
    · rw [Nat.mod_eq_of_lt hk] at hidx; omega
    · rw [show k.val + 1 = t by omega, Nat.mod_self] at hidx; omega
  have hgap_ge2 : ∀ k : Fin t, 2 ≤ gap k := by
    intro k
    rw [hgap_eq_mod k]
    have huM : uOf k ∈ M := (hLst_mem _).mp (List.getElem_mem _)
    have hvM : vOf k ∈ M := (hLst_mem _).mp (List.getElem_mem _)
    rcases Finset.mem_union.mp huM with hu1 | hu2 <;> rcases Finset.mem_union.mp hvM with hv1 | hv2
    · exact hg1 _ hu1 _ hv1 (huv_ne k)
    · exact le_trans (by omega) (hg12 _ hu1 _ hv2 (huv_ne k))
    · exact le_trans (by omega) (hg21 _ hu2 _ hv1 (huv_ne k))
    · exact hg2 _ hu2 _ hv2 (huv_ne k)
  let Long : Finset (Fin t) := Finset.univ.filter fun k =>
    (uOf k ∈ N₁ ∧ vOf k ∈ N₂) ∨ (uOf k ∈ N₂ ∧ vOf k ∈ N₁)
  have hgap_long : ∀ k ∈ Long, r + 1 ≤ gap k := by
    intro k hk
    rw [hgap_eq_mod k]
    rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hg12 _ h1 _ h2 (huv_ne k)
    · exact hg21 _ h1 _ h2 (huv_ne k)
  -- Lower bound `Long.card ≥ s` AND `Long.card ≥ 2`!
  have hLong_ge_s : s ≤ Long.card := by
    have hsub : N₁ ∩ N₂ ⊆ Long.image uOf := by
      intro x hx
      have hxM : x ∈ M := Finset.mem_union_left N₂ (Finset.mem_inter.mp hx).1
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hLst_mem x).mpr hxM)
      refine Finset.mem_image.mpr ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hvM : vOf ⟨idx, by omega⟩ ∈ M := (hLst_mem _).mp (List.getElem_mem _)
      rcases Finset.mem_union.mp hvM with hv1 | hv2
      · exact Or.inr ⟨(Finset.mem_inter.mp hx).2, hv1⟩
      · exact Or.inl ⟨(Finset.mem_inter.mp hx).1, hv2⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hLong_ge_2 : 2 ≤ Long.card := by
    by_cases hs1 : 1 ≤ s
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp hs1
      have hxM : x ∈ M := Finset.mem_union_left N₂ (Finset.mem_inter.mp hx).1
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hLst_mem x).mpr hxM)
      let k₁ : Fin t := ⟨idx, by omega⟩
      let k₂ : Fin t := ⟨(idx + t - 1) % t, Nat.mod_lt _ (by omega)⟩
      have hk_ne : k₁ ≠ k₂ := by
        intro h; have hv := congrArg Fin.val h; dsimp [k₁, k₂] at hv
        by_cases h0 : idx = 0
        · subst h0; simp [Nat.mod_eq_of_lt (by omega : t - 1 < t)] at hv; omega
        · rw [show idx + t - 1 = t + (idx - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hk1_mem : k₁ ∈ Long := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hvM : vOf k₁ ∈ M := (hLst_mem _).mp (List.getElem_mem _)
        rcases Finset.mem_union.mp hvM with hv1 | hv2
        · exact Or.inr ⟨(Finset.mem_inter.mp hx).2, hv1⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp hx).1, hv2⟩
      have hk2_mem : k₂ ∈ Long := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hv2_eq : vOf k₂ = uOf k₁ := by
          dsimp [vOf, uOf, k₁, k₂]
          congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show idx + t - 1 + 1 = idx + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv2_eq]
        have huM : uOf k₂ ∈ M := (hLst_mem _).mp (List.getElem_mem _)
        rcases Finset.mem_union.mp huM with hu1 | hu2
        · exact Or.inl ⟨hu1, (Finset.mem_inter.mp hx).2⟩
        · exact Or.inr ⟨hu2, (Finset.mem_inter.mp hx).1⟩
      have hpair : ({k₁, k₂} : Finset (Fin t)) ⊆ Long := by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hk1_mem
        · rw [Finset.mem_singleton.mp hk']; exact hk2_mem
      have hc := Finset.card_le_card hpair
      rwa [Finset.card_pair hk_ne] at hc
    · -- `s = 0`: `N₁` and `N₂` are disjoint nonempty sets partitioning `M` -> at least one `N₁ → N₂` and one `N₂ → N₁`!
      have hdisj : Disjoint N₁ N₂ := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp (by omega))
      obtain ⟨x₁, hx₁⟩ := hN1
      obtain ⟨x₂, hx₂⟩ := hN2
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ((hLst_mem x₁).mpr (Finset.mem_union_left N₂ hx₁))
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ((hLst_mem x₂).mpr (Finset.mem_union_right N₁ hx₂))
      have hex_trans : ∀ (A B : Finset (Fin L)), (∀ k : Fin t, uOf k ∈ A ∨ uOf k ∈ B) →
          Disjoint A B → (∃ a : Fin t, uOf a ∈ A) → (∃ b : Fin t, uOf b ∈ B) →
          ∃ k : Fin t, uOf k ∈ A ∧ vOf k ∈ B := by
        intro A B hcov hAB ⟨a, ha⟩ ⟨b, hb⟩
        by_contra hno; push Not at hno
        have hall : ∀ d : ℕ, uOf ⟨(a.val + d) % t, Nat.mod_lt _ (by omega)⟩ ∈ A := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt a.isLt] using ha
          | succ m ih =>
            have hv_eq : vOf ⟨(a.val + m) % t, Nat.mod_lt _ (by omega)⟩ =
                uOf ⟨(a.val + (m + 1)) % t, Nat.mod_lt _ (by omega)⟩ := by
              dsimp [vOf, uOf]; congr 1
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            have hnotB := hno ⟨(a.val + m) % t, Nat.mod_lt _ (by omega)⟩ ih
            rw [hv_eq] at hnotB
            rcases hcov ⟨(a.val + (m + 1)) % t, Nat.mod_lt _ (by omega)⟩ with hA | hB
            · exact hA
            · exact absurd hB hnotB
        have hstep := hall (b.val + t - a.val)
        have hmod : (a.val + (b.val + t - a.val)) % t = b.val := by
          rw [show a.val + (b.val + t - a.val) = b.val + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
        have hbA : uOf b ∈ A := by simpa [hmod] using hstep
        exact Finset.disjoint_left.mp hAB hbA hb
      have hcov : ∀ k : Fin t, uOf k ∈ N₁ ∨ uOf k ∈ N₂ := fun k =>
        Finset.mem_union.mp ((hLst_mem _).mp (List.getElem_mem _))
      obtain ⟨k₁, hk₁A, hk₁B⟩ := hex_trans N₁ N₂ hcov hdisj ⟨⟨i₁, by omega⟩, hx₁⟩ ⟨⟨i₂, by omega⟩, hx₂⟩
      obtain ⟨k₂, hk₂A, hk₂B⟩ := hex_trans N₂ N₁ (fun k => (hcov k).symm) hdisj.symm
        ⟨⟨i₂, by omega⟩, hx₂⟩ ⟨⟨i₁, by omega⟩, hx₁⟩
      have hk_ne : k₁ ≠ k₂ := fun h => Finset.disjoint_left.mp hdisj hk₁A (h ▸ hk₂A)
      have hpair : ({k₁, k₂} : Finset (Fin t)) ⊆ Long := by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hk₁A, hk₁B⟩⟩
        · rw [Finset.mem_singleton.mp hk']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hk₂A, hk₂B⟩⟩
      have hc := Finset.card_le_card hpair
      rwa [Finset.card_pair hk_ne] at hc
  -- Sum over `Long` and `univ \ Long`:
  have hL_ge : 2 * t + Long.card * (r - 1) ≤ L := by
    have hsplit : ∑ k : Fin t, gap k = ∑ k ∈ Long, gap k + ∑ k ∈ Finset.univ \ Long, gap k := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h1 : Long.card * (r + 1) ≤ ∑ k ∈ Long, gap k := by
      calc Long.card * (r + 1) = ∑ _k ∈ Long, (r + 1) := by simp
        _ ≤ ∑ k ∈ Long, gap k := Finset.sum_le_sum hgap_long
    have h2 : (Finset.univ \ Long).card * 2 ≤ ∑ k ∈ Finset.univ \ Long, gap k := by
      calc (Finset.univ \ Long).card * 2 = ∑ _k ∈ Finset.univ \ Long, 2 := by simp
        _ ≤ ∑ k ∈ Finset.univ \ Long, gap k := Finset.sum_le_sum fun k _ => hgap_ge2 k
    have hc_compl : (Finset.univ \ Long).card + Long.card = t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : Long.card ≤ t := by
        calc Long.card ≤ Fintype.card (Fin t) := Finset.card_le_univ _
          _ = t := Fintype.card_fin t
      omega
    have hmul : Long.card * (r + 1) + (Finset.univ \ Long).card * 2 = 2 * t + Long.card * (r - 1) := by
      have : Long.card * (r + 1) = Long.card * 2 + Long.card * (r - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    omega
  have hmax_le : max 2 s ≤ Long.card := max_le hLong_ge_2 hLong_ge_s
  have hmul_le : max 2 s * (r - 1) ≤ Long.card * (r - 1) := Nat.mul_le_mul_right _ hmax_le
  exact (Nat.add_le_add_left hmul_le (2 * t)).trans hL_ge

private lemma dirac_stability_endpoint_deg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : 100 ≤ S.card) {δ : ℕ} (hδ_nat : 9 * S.card ≤ 20 * δ)
    (hδ_le_deg : ∀ v ∈ S, δ ≤ degIn G S v)
    {C : List V} (hC : IsCycle G C) (hCS : ∀ v ∈ C, v ∈ S) (_hCL_ge : δ + 1 ≤ C.length)
    (hCmax : ∀ C' : List V, IsCycle G C' → (∀ v ∈ C', v ∈ S) → C'.length ≤ C.length)
    {Q : List V} (hQ : IsPath G Q) (hQU : ∀ v ∈ Q, v ∈ S \ C.toFinset) (hQ2 : 2 ≤ Q.length)
    (hQc0 : ∀ u ∈ S \ C.toFinset, G.Adj (Q[0]'(by omega)) u → u ∈ Q)
    (hQcL : ∀ u ∈ S \ C.toFinset, G.Adj (Q[Q.length - 1]'(by omega)) u → u ∈ Q) :
    degIn G C.toFinset (Q[0]'(by omega)) ≤ 1 ∨ degIn G C.toFinset (Q[Q.length - 1]'(by omega)) ≤ 1 := by
  let U := S \ C.toFinset
  have hC_sub : C.toFinset ⊆ S := fun v hv => hCS v (List.mem_toFinset.mp hv)
  have hU_card : U.card + C.length = S.card := by
    rw [Finset.card_sdiff_of_subset hC_sub, List.toFinset_card_of_nodup hC.2.1]
    have hle := Finset.card_le_card hC_sub
    rw [List.toFinset_card_of_nodup hC.2.1] at hle; omega
  have hCQ_disj : C.Disjoint Q := fun v hvC hvQ =>
    (Finset.mem_sdiff.mp (hQU v hvQ)).2 (List.mem_toFinset.mpr hvC)
  let q₀ := Q[0]'(by omega)
  let q₁ := Q[Q.length - 1]'(by omega)
  have hq0U : q₀ ∈ U := hQU q₀ (List.getElem_mem _)
  have hq1U : q₁ ∈ U := hQU q₁ (List.getElem_mem _)
  have hq0C : q₀ ∉ C := fun h => (Finset.mem_sdiff.mp hq0U).2 (List.mem_toFinset.mpr h)
  have hq1C : q₁ ∉ C := fun h => (Finset.mem_sdiff.mp hq1U).2 (List.mem_toFinset.mpr h)
  by_contra hboth; push Not at hboth
  let N₁ : Finset (Fin C.length) := Finset.univ.filter fun i => G.Adj q₀ C[i.val]
  let N₂ : Finset (Fin C.length) := Finset.univ.filter fun i => G.Adj q₁ C[i.val]
  have hN1_card : N₁.card = degIn G C.toFinset q₀ := by
    dsimp [N₁, degIn]
    refine Finset.card_bij (fun i _ => C[i.val]) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hi.2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
    · intro u hu; rw [Finset.mem_filter] at hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu.1)
      exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  have hN2_card : N₂.card = degIn G C.toFinset q₁ := by
    dsimp [N₂, degIn]
    refine Finset.card_bij (fun i _ => C[i.val]) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hi.2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
    · intro u hu; rw [Finset.mem_filter] at hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu.1)
      exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  have hg1 : ∀ a ∈ N₁, ∀ b ∈ N₁, a ≠ b → 2 ≤ (b.val + C.length - a.val) % C.length := by
    intro a ha b hb hab
    by_contra hlt
    have hpos : 0 < (b.val + C.length - a.val) % C.length := by
      by_contra h0
      have h0' : (b.val + C.length - a.val) % C.length = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h0' with ⟨q, hq⟩
      have hlt2 : b.val + C.length - a.val < 2 * C.length := by omega
      have hpos2 : 0 < b.val + C.length - a.val := by omega
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact hab (Fin.ext (by omega))
    have h1 : (b.val + C.length - a.val) % C.length = 1 := by omega
    have hbe : (a.val + 1) % C.length = b.val := by
      rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + (b.val + C.length - a.val) = b.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hadj2 : G.Adj q₀ (C[(a.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
      simpa [hbe] using (Finset.mem_filter.mp hb).2
    obtain ⟨C', hC', hC'len, hC'mem⟩ := cycle_insert_adj hC hq0C (Finset.mem_filter.mp ha).2 hadj2
    have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
      rcases (hC'mem u).mp hu with rfl | huC
      · exact (Finset.mem_sdiff.mp hq0U).1
      · exact hCS u huC
    have := hCmax C' hC' hC'S; omega
  have hg2 : ∀ a ∈ N₂, ∀ b ∈ N₂, a ≠ b → 2 ≤ (b.val + C.length - a.val) % C.length := by
    intro a ha b hb hab
    by_contra hlt
    have hpos : 0 < (b.val + C.length - a.val) % C.length := by
      by_contra h0
      have h0' : (b.val + C.length - a.val) % C.length = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h0' with ⟨q, hq⟩
      have hlt2 : b.val + C.length - a.val < 2 * C.length := by omega
      have hpos2 : 0 < b.val + C.length - a.val := by omega
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact hab (Fin.ext (by omega))
    have h1 : (b.val + C.length - a.val) % C.length = 1 := by omega
    have hbe : (a.val + 1) % C.length = b.val := by
      rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + (b.val + C.length - a.val) = b.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hadj2 : G.Adj q₁ (C[(a.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
      simpa [hbe] using (Finset.mem_filter.mp hb).2
    obtain ⟨C', hC', hC'len, hC'mem⟩ := cycle_insert_adj hC hq1C (Finset.mem_filter.mp ha).2 hadj2
    have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
      rcases (hC'mem u).mp hu with rfl | huC
      · exact (Finset.mem_sdiff.mp hq1U).1
      · exact hCS u huC
    have := hCmax C' hC' hC'S; omega
  have hg12 : ∀ a ∈ N₁, ∀ b ∈ N₂, a ≠ b → Q.length + 1 ≤ (b.val + C.length - a.val) % C.length := by
    intro a ha b hb hab
    by_contra hlt
    obtain ⟨C', hC', hgt, hC'mem⟩ := cycle_replace_arc_by_path hC hQ (by omega) hCQ_disj hab
      (Finset.mem_filter.mp ha).2.symm (Finset.mem_filter.mp hb).2 (by omega)
    have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
      rcases hC'mem u hu with huC | huQ
      · exact hCS u huC
      · exact (Finset.mem_sdiff.mp (hQU u huQ)).1
    have := hCmax C' hC' hC'S; omega
  have hg21 : ∀ a ∈ N₂, ∀ b ∈ N₁, a ≠ b → Q.length + 1 ≤ (b.val + C.length - a.val) % C.length := by
    intro a ha b hb hab
    by_contra hlt
    have hQrev_len : Q.reverse.length = Q.length := List.length_reverse
    have hQrev0 : Q.reverse[0]'(by omega) = q₁ := by
      rw [List.getElem_reverse (by omega)]; congr 1
    have hQrevL : Q.reverse[Q.reverse.length - 1]'(by omega) = q₀ := by
      rw [List.getElem_reverse (by omega)]; congr 1; omega
    obtain ⟨C', hC', hgt, hC'mem⟩ := cycle_replace_arc_by_path hC (isPath_reverse hQ) (by omega)
      (fun u hu1 hu2 => hCQ_disj hu1 (List.mem_reverse.mp hu2)) hab
      (by rw [hQrev0]; exact (Finset.mem_filter.mp ha).2.symm)
      (by rw [hQrevL]; exact (Finset.mem_filter.mp hb).2) (by omega)
    have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
      rcases hC'mem u hu with huC | huQ
      · exact hCS u huC
      · exact (Finset.mem_sdiff.mp (hQU u (List.mem_reverse.mp huQ))).1
    have := hCmax C' hC' hC'S; omega
  have hN1_gt : 1 < N₁.card := by dsimp [q₀] at hN1_card; omega
  have hN2_gt : 1 < N₂.card := by dsimp [q₁] at hN2_card; omega
  have hgap := circular_gap_sum_bound hC.1 hQ2
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (le_trans (by omega : 2 ≤ N₁.card) (Finset.card_le_card Finset.subset_union_left))
    hg1 hg2 hg12 hg21
  have hq0_degU : degIn G U q₀ ≤ Q.length - 1 := by
    have hsub : U.filter (G.Adj q₀) ⊆ Q.toFinset.erase q₀ := by
      intro u hu; rw [Finset.mem_filter] at hu
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, List.mem_toFinset.mpr (hQc0 u hu.1 hu.2)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)),
      List.toFinset_card_of_nodup hQ.1] at hc
    exact hc
  have hq1_degU : degIn G U q₁ ≤ Q.length - 1 := by
    have hsub : U.filter (G.Adj q₁) ⊆ Q.toFinset.erase q₁ := by
      intro u hu; rw [Finset.mem_filter] at hu
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, List.mem_toFinset.mpr (hQcL u hu.1 hu.2)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)),
      List.toFinset_card_of_nodup hQ.1] at hc
    exact hc
  have hN1_lo : δ ≤ N₁.card + (Q.length - 1) := by
    have := degIn_sdiff G hC_sub q₀
    have := hδ_le_deg q₀ (Finset.mem_sdiff.mp hq0U).1
    dsimp [U] at hq0_degU; omega
  have hN2_lo : δ ≤ N₂.card + (Q.length - 1) := by
    have := degIn_sdiff G hC_sub q₁
    have := hδ_le_deg q₁ (Finset.mem_sdiff.mp hq1U).1
    dsimp [U] at hq1_degU; omega
  have hQ_le_U : Q.length ≤ U.card := by
    have hsub : Q.toFinset ⊆ U := fun v hv => hQU v (List.mem_toFinset.mp hv)
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hQ.1] at this
  have hCL_le : C.length + Q.length ≤ S.card := by omega
  have hUI : (N₁ ∪ N₂).card + (N₁ ∩ N₂).card = N₁.card + N₂.card := Finset.card_union_add_card_inter N₁ N₂
  let s := (N₁ ∩ N₂).card
  have hs_le1 : s ≤ N₁.card := Finset.card_le_card Finset.inter_subset_left
  have hs_le2 : s ≤ N₂.card := Finset.card_le_card Finset.inter_subset_right
  have hgap_bound' : 2 * (N₁ ∪ N₂).card + max 2 s * (Q.length - 1) ≤ C.length := hgap
  by_cases hQ2eq : Q.length = 2
  · have h1 : 2 * (N₁ ∪ N₂).card + s ≤ C.length := by
      have hm : s ≤ max 2 s := le_max_right 2 s
      have : max 2 s * (Q.length - 1) = max 2 s := by rw [hQ2eq]; ring
      omega
    omega
  · have hQ3 : 3 ≤ Q.length := by omega
    by_cases hs3 : s ≤ 3
    · have h1 : 2 * (N₁ ∪ N₂).card + 2 * (Q.length - 1) ≤ C.length := by
        have : 2 * (Q.length - 1) ≤ max 2 s * (Q.length - 1) := Nat.mul_le_mul_right _ (le_max_left 2 s)
        omega
      omega
    · have h1 : 2 * (N₁ ∪ N₂).card + s * (Q.length - 1) ≤ C.length := by
        have : s * (Q.length - 1) ≤ max 2 s * (Q.length - 1) := Nat.mul_le_mul_right _ (le_max_right 2 s)
        omega
      have h2 : 4 * (Q.length - 1) ≤ s * (Q.length - 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * s ≤ s * (Q.length - 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left s (show 2 ≤ Q.length - 1 by omega)
      have h4 : 4 * δ ≤ C.length + 4 * (Q.length - 1) := by omega
      have h5 : 4 * (Q.length - 1) ≤ C.length := by omega
      have h6 : 4 * δ ≤ 2 * C.length := by omega
      omega

/-- **Theorem `thm:diracstability` (Komlós–Sárközy–Szemerédi Lemma 11):**
For `0 < ε ≤ 1 / 20`, `100 ≤ S.card`, and `∀ v ∈ S, (1 / 2 - ε) · |S| ≤ degIn G S v`, one of:
(i) `S` is a cyclic subset (`IsCyclicSubset G S`),
(ii) `∃ A ⊆ S`, `(1 / 2 - ε) · |S| ≤ |A|` and `dirEdges G A A = 0` (independent set), or
(iii) `∃ A, B ⊆ S` disjoint, `(1 / 2 - ε) · |S| ≤ |A|, |B|` and `dirEdges G A B ≤ 6 · |S|`. -/
private lemma dirac_stability [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : 100 ≤ S.card) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hdeg : ∀ v ∈ S, (1 / 2 - ε) * (S.card : ℝ) ≤ (degIn G S v : ℝ)) :
    IsCyclicSubset G S ∨
    (∃ A ⊆ S, (1 / 2 - ε) * (S.card : ℝ) ≤ (A.card : ℝ) ∧ dirEdges G A A = 0) ∨
    (∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧
      (1 / 2 - ε) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
      (1 / 2 - ε) * (S.card : ℝ) ≤ (B.card : ℝ) ∧
      dirEdges G A B ≤ 6 * S.card) := by
  classical
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let δ : ℕ := Nat.ceil ((1 / 2 - ε) * (S.card : ℝ))
  have hδ_le_deg : ∀ v ∈ S, δ ≤ degIn G S v := fun v hv => Nat.ceil_le.mpr (hdeg v hv)
  have hδ_ge : (1 / 2 - ε) * (S.card : ℝ) ≤ (δ : ℝ) := Nat.le_ceil _
  have hδ_ge2 : 2 ≤ δ := by
    have : (45 : ℝ) ≤ (δ : ℝ) := by
      have hS100 : (100 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      nlinarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (δ : ℝ))
  -- Take a longest cycle `C` in `S` (exists of length `≥ δ + 1`).
  have hex_cyc := exists_cycle_of_min_deg_in G hS_ne hδ_ge2 hδ_le_deg
  let CycPred (k : ℕ) : Prop := ∃ C : List V, IsCycle G C ∧ (∀ v ∈ C, v ∈ S) ∧ C.length = k
  have hCycBound : ∀ C : List V, IsCycle G C → (∀ v ∈ C, v ∈ S) → C.length ≤ S.card := by
    intro C hC hCS
    have h1 : C.toFinset ⊆ S := fun v hv => hCS v (List.mem_toFinset.mp hv)
    have h2 := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hC.2.1] at h2
  obtain ⟨C₀, hC₀, hC₀S, hC₀len⟩ := hex_cyc
  have hCyc0 : CycPred 0 ∨ CycPred C₀.length := Or.inr ⟨C₀, hC₀, hC₀S, rfl⟩
  -- Use `Nat.findGreatest` with base `C₀.length ≤ S.card`.
  let L := Nat.findGreatest CycPred S.card
  have hL_ge : C₀.length ≤ L := Nat.le_findGreatest (hCycBound C₀ hC₀ hC₀S) ⟨C₀, hC₀, hC₀S, rfl⟩
  have hL_spec : CycPred L :=
    Nat.findGreatest_spec (hCycBound C₀ hC₀ hC₀S) ⟨C₀, hC₀, hC₀S, rfl⟩
  obtain ⟨C, hC, hCS, hClen⟩ := hL_spec
  have hCmax : ∀ C' : List V, IsCycle G C' → (∀ v ∈ C', v ∈ S) → C'.length ≤ C.length := by
    intro C' hC' hC'S
    have hle := hCycBound C' hC' hC'S
    have := Nat.le_findGreatest (P := CycPred) hle ⟨C', hC', hC'S, rfl⟩
    omega
  have hC_sub : C.toFinset ⊆ S := fun v hv => hCS v (List.mem_toFinset.mp hv)
  -- If `C.length = S.card`, `C` is Hamiltonian -> Case (i)!
  by_cases hHam : C.length = S.card
  · left
    refine ⟨C, hC.1, hC.2.1, fun v => ⟨fun hv => hCS v hv, fun hvS => ?_⟩, hC.2.2⟩
    have heq : C.toFinset = S := Finset.eq_of_subset_of_card_le hC_sub
      (by rw [List.toFinset_card_of_nodup hC.2.1]; omega)
    exact List.mem_toFinset.mp (heq ▸ hvS)
  -- Otherwise `U = S \ C.toFinset` is nonempty! Take a longest path `Q` in `U`.
  let U := S \ C.toFinset
  have hU_card : U.card + C.length = S.card := by
    rw [Finset.card_sdiff_of_subset hC_sub, List.toFinset_card_of_nodup hC.2.1]
    have := hCycBound C hC hCS; omega
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by have := hCycBound C hC hCS; omega)
  obtain ⟨Q, hQ, hQU, hQlen1, hQmax⟩ := exists_longest_path_in G hU_ne
  obtain ⟨hQc0, hQcL⟩ := longest_path_endpoints_closed hQ hQU hQlen1 hQmax
  have hCQ_disj : C.Disjoint Q := fun v hvC hvQ =>
    (Finset.mem_sdiff.mp (hQU v hvQ)).2 (List.mem_toFinset.mpr hvC)
  -- Case A: `Q.length = 1` (`U` is independent -> shifted neighborhood of `Q[0]` on `C` is independent -> Case (ii)!).
  by_cases hQ1 : Q.length = 1
  · right; left
    let v := Q[0]'(by omega)
    have hvU : v ∈ U := hQU v (List.getElem_mem _)
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hvU).1
    have hvC : v ∉ C := fun h => (Finset.mem_sdiff.mp hvU).2 (List.mem_toFinset.mpr h)
    have hv_degU : degIn G U v = 0 := by
      rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu huv
      have huQ := hQc0 u hu huv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp huQ
      have h0 : idx = 0 := by omega
      subst h0; exact G.loopless.irrefl _ huv
    have hv_degC : degIn G C.toFinset v = degIn G S v := by
      have := degIn_sdiff G hC_sub v
      dsimp [U] at hv_degU; omega
    let Nv : Finset (Fin C.length) := Finset.univ.filter fun i => G.Adj v C[i.val]
    have hNv_card : Nv.card = degIn G C.toFinset v := by
      dsimp [Nv, degIn]
      refine Finset.card_bij (fun i _ => C[i.val]) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hi.2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
      · intro u hu; rw [Finset.mem_filter] at hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu.1)
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
    let A : Finset V := Nv.image fun i => C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hA_sub : A ⊆ S := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hCS _ (List.getElem_mem _)
    have hA_card : A.card = degIn G S v := by
      rw [← hv_degC, ← hNv_card]
      refine Finset.card_image_of_injective Nv fun i₁ i₂ heq => ?_
      have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have h1 : (i₁.val + 1) % C.length = (i₂.val + 1) % C.length := hidx
      by_cases hi1 : i₁.val + 1 < C.length <;> by_cases hi2 : i₂.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at h1; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hi1, show i₂.val + 1 = C.length by omega, Nat.mod_self] at h1; omega
      · rw [show i₁.val + 1 = C.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hi2] at h1; omega
      · exact Fin.ext (by omega)
    have hA_indep : dirEdges G A A = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ hxy
      obtain ⟨C', hC', hC'len, hC'mem⟩ := cycle_insert_shifted_edge hC hvC hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hxy
      have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
        rcases (hC'mem u).mp hu with rfl | huC
        · exact hvS
        · exact hCS u huC
      have := hCmax C' hC' hC'S
      omega
    exact ⟨A, hA_sub, by rw [hA_card]; exact hdeg v hvS, hA_indep⟩
  -- Case B: `Q.length ≥ 2`!
  right; right
  have hQ2 : 2 ≤ Q.length := by omega
  let q₀ := Q[0]'(by omega)
  let q₁ := Q[Q.length - 1]'(by omega)
  have hq0U : q₀ ∈ U := hQU q₀ (List.getElem_mem _)
  have hq1U : q₁ ∈ U := hQU q₁ (List.getElem_mem _)
  have hq0C : q₀ ∉ C := fun h => (Finset.mem_sdiff.mp hq0U).2 (List.mem_toFinset.mpr h)
  have hq1C : q₁ ∉ C := fun h => (Finset.mem_sdiff.mp hq1U).2 (List.mem_toFinset.mpr h)
  -- Show at least one of `q₀, q₁` has `degIn G C.toFinset ≤ 1` using `dirac_stability_endpoint_deg`!
  have hδ_nat : 9 * S.card ≤ 20 * δ := by
    have hδ_R : (9 : ℝ) / 20 * (S.card : ℝ) ≤ (δ : ℝ) := by
      have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _; nlinarith
    have : (9 : ℝ) * (S.card : ℝ) ≤ 20 * (δ : ℝ) := by linarith
    exact_mod_cast this
  have hone_le1 : degIn G C.toFinset q₀ ≤ 1 ∨ degIn G C.toFinset q₁ ≤ 1 :=
    dirac_stability_endpoint_deg G hcard hδ_nat hδ_le_deg hC hCS (by omega) hCmax hQ hQU hQ2 hQc0 hQcL
  -- Now extract a cycle `C₂` inside `U` of length `≥ δ` (from whichever endpoint has `deg_C ≤ 1`)!
  have hex_C2 : ∃ C₂ : List V, IsCycle G C₂ ∧ (∀ v ∈ C₂, v ∈ U) ∧ δ ≤ C₂.length := by
    have hbuild : ∀ (P : List V), IsPath G P → (∀ v ∈ P, v ∈ U) → ∀ (hP2 : 2 ≤ P.length),
        (∀ u ∈ U, G.Adj (P[0]'(by omega)) u → u ∈ P) →
        degIn G C.toFinset (P[0]'(by omega)) ≤ 1 →
        ∃ C₂ : List V, IsCycle G C₂ ∧ (∀ v ∈ C₂, v ∈ U) ∧ δ ≤ C₂.length := by
      intro P hP hPU hP2 hPcl hdegC1
      have hdegU : δ - 1 ≤ degIn G U (P[0]'(by omega)) := by
        have := degIn_sdiff G hC_sub (P[0]'(by omega))
        have := hδ_le_deg (P[0]'(by omega)) (Finset.mem_sdiff.mp (hPU _ (List.getElem_mem _))).1
        dsimp [U]; omega
      let J : Finset (Fin P.length) := Finset.univ.filter fun j => G.Adj (P[0]'(by omega)) P[j.val]
      have hJ_card : J.card = degIn G U (P[0]'(by omega)) := by
        dsimp [J, degIn]
        refine Finset.card_bij (fun j _ => P[j.val]) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter] at hj
          exact Finset.mem_filter.mpr ⟨hPU _ (List.getElem_mem _), hj.2⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp heq)
        · intro u hu; rw [Finset.mem_filter] at hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hPcl u hu.1 hu.2)
          exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      let jmax := J.max' hJ_ne
      have hjmax_adj : G.Adj (P[0]'(by omega)) P[jmax.val] := (Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)).2
      have hjmax_ge : δ - 1 ≤ jmax.val := by
        have hsub : J.image Fin.val ⊆ Finset.Icc 1 jmax.val := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hne0 : j.val ≠ 0 := by
            intro h0; have hadj := (Finset.mem_filter.mp hj).2
            simp [h0] at hadj
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' J j hj⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective J Fin.val_injective, Nat.card_Icc] at hc
        omega
      let C₂ := P.take (jmax.val + 1)
      have hC₂len : C₂.length = jmax.val + 1 := by dsimp [C₂]; rw [List.length_take]; omega
      have hclose : G.Adj (C₂[C₂.length - 1]'(by omega)) (C₂[0]'(by omega)) := by
        have h1 : C₂[C₂.length - 1]'(by omega) = P[jmax.val] := by
          dsimp [C₂]; rw [List.getElem_take]; congr 1; rw [List.length_take]; omega
        have h2 : C₂[0]'(by omega) = P[0]'(by omega) := by dsimp [C₂]; rw [List.getElem_take]
        rw [h1, h2]; exact hjmax_adj.symm
      have hδ40 : 40 ≤ δ := by omega
      exact ⟨C₂, isCycle_of_isPath (by omega) (isPath_take hP (jmax.val + 1)) hclose,
        fun v hv => hPU v (List.mem_of_mem_take hv), by omega⟩
    rcases hone_le1 with h0 | h1
    · exact hbuild Q hQ hQU hQ2 hQc0 h0
    · have hQrev_len : Q.reverse.length = Q.length := List.length_reverse
      have hQrev0 : Q.reverse[0]'(by omega) = q₁ := by
        rw [List.getElem_reverse (by omega)]; congr 1
      refine hbuild Q.reverse (isPath_reverse hQ) (fun v hv => hQU v (List.mem_reverse.mp hv)) (by omega) ?_ ?_
      · intro u hu hadj; rw [hQrev0] at hadj; exact List.mem_reverse.mpr (hQcL u hu hadj)
      · rw [hQrev0]; exact h1
  obtain ⟨C₂, hC₂, hC₂U, hC₂len⟩ := hex_C2
  have hC₂_sub : C₂.toFinset ⊆ S := fun v hv => (Finset.mem_sdiff.mp (hC₂U v (List.mem_toFinset.mp hv))).1
  have hdisj12 : Disjoint C.toFinset C₂.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp (hC₂U v (List.mem_toFinset.mp hv2))).2 hv1
  have hdisjL : C.Disjoint C₂ := fun v hv1 hv2 =>
    Finset.disjoint_left.mp hdisj12 (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2)
  -- Show any maximal matching `M` between `C` and `C₂` has `M.length ≤ 3`!
  obtain ⟨M, hM, hMmax⟩ := exists_maximal_matching G C.toFinset C₂.toFinset
  have hM_le3 : M.length ≤ 3 := by
    by_contra hM4
    have h4 : 4 ≤ M.length := by omega
    -- Extract the 4 distinct indices on `C` and `C₂` of the first 4 matching edges!
    have hex_idx : ∀ k : Fin 4, ∃ (i : Fin C.length) (j : Fin C₂.length),
        C[i.val] = (M[k.val]'(by omega)).1 ∧ C₂[j.val] = (M[k.val]'(by omega)).2 := by
      intro k
      have hmem := hM.1 (M[k.val]'(by omega)) (List.getElem_mem _)
      obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem.1)
      obtain ⟨j, hj, hCj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem.2.1)
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hCi, hCj⟩
    let iOf (k : Fin 4) : Fin C.length := (hex_idx k).choose
    let jOf (k : Fin 4) : Fin C₂.length := (hex_idx k).choose_spec.choose
    have hi_eq : ∀ k : Fin 4, C[(iOf k).val] = (M[k.val]'(by omega)).1 :=
      fun k => (hex_idx k).choose_spec.choose_spec.1
    have hj_eq : ∀ k : Fin 4, C₂[(jOf k).val] = (M[k.val]'(by omega)).2 :=
      fun k => (hex_idx k).choose_spec.choose_spec.2
    -- All `iOf k` are pairwise distinct (and `jOf k` are pairwise distinct) since `M` is a matching!
    have hM_inj1 : Function.Injective iOf := by
      intro k₁ k₂ heq
      have hv : (M[k₁.val]'(by omega)).1 = (M[k₂.val]'(by omega)).1 := by
        rw [← hi_eq k₁, ← hi_eq k₂]; congr 1; exact congrArg Fin.val heq
      by_contra hne
      have hnd := hM.2
      have hflat : ∀ (L : List (V × V)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          (L.flatMap fun e => [e.1, e.2]).Nodup → a ≠ b → (L[a]'ha).1 ≠ (L[b]'hb).1 := by
        intro L
        induction L with
        | nil => intro a _ ha; simp at ha
        | cons e tl ih =>
          intro a b ha hb hnd hab
          rw [List.flatMap_cons] at hnd
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd
          cases a with
          | zero =>
            cases b with
            | zero => exact absurd rfl hab
            | succ b' =>
              intro h; apply hnd.1.2
              exact List.mem_flatMap.mpr ⟨tl[b']'(by simp at hb; omega), List.getElem_mem _,
                by rw [List.mem_cons]; left; exact h⟩
          | succ a' =>
            cases b with
            | zero =>
              intro h; apply hnd.1.2
              exact List.mem_flatMap.mpr ⟨tl[a']'(by simp at ha; omega), List.getElem_mem _,
                by rw [List.mem_cons]; left; exact h.symm⟩
            | succ b' =>
              exact ih a' b' (by simp at ha; omega) (by simp at hb; omega) hnd.2.2 (by omega)
      exact hflat M k₁.val k₂.val (by omega) (by omega) hnd (fun h => hne (Fin.ext h)) hv
    have hM_inj2 : Function.Injective jOf := by
      intro k₁ k₂ heq
      have hv : (M[k₁.val]'(by omega)).2 = (M[k₂.val]'(by omega)).2 := by
        rw [← hj_eq k₁, ← hj_eq k₂]; congr 1; exact congrArg Fin.val heq
      by_contra hne
      have hnd := hM.2
      have hflat : ∀ (L : List (V × V)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          (L.flatMap fun e => [e.1, e.2]).Nodup → a ≠ b → (L[a]'ha).2 ≠ (L[b]'hb).2 := by
        intro L
        induction L with
        | nil => intro a _ ha; simp at ha
        | cons e tl ih =>
          intro a b ha hb hnd hab
          rw [List.flatMap_cons] at hnd
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd
          cases a with
          | zero =>
            cases b with
            | zero => exact absurd rfl hab
            | succ b' =>
              intro h; apply hnd.2.1
              exact List.mem_flatMap.mpr ⟨tl[b']'(by simp at hb; omega), List.getElem_mem _, by right; exact List.mem_singleton.mpr h⟩
          | succ a' =>
            cases b with
            | zero =>
              intro h; apply hnd.2.1
              exact List.mem_flatMap.mpr ⟨tl[a']'(by simp at ha; omega), List.getElem_mem _, by right; exact List.mem_singleton.mpr h.symm⟩
            | succ b' =>
              exact ih a' b' (by simp at ha; omega) (by simp at hb; omega) hnd.2.2 (by omega)
      exact hflat M k₁.val k₂.val (by omega) (by omega) hnd (fun h => hne (Fin.ext h)) hv
    -- Pigeonhole on the 4 points `iOf 0, iOf 1, iOf 2, iOf 3` on the circle `Fin C.length`:
    -- sort them into `s₀ < s₁ < s₂ < s₃`; the 4 gaps sum to `C.length`, so some gap is `≤ C.length / 4`!
    let S4 : Finset (Fin C.length) := Finset.univ.image iOf
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_image_of_injective _ hM_inj1, Finset.card_univ, Fintype.card_fin]
    let L4 := S4.sort (· ≤ ·)
    have hL4_len : L4.length = 4 := by rw [Finset.length_sort, hS4_card]
    have hL4_sorted : L4.Pairwise (· < ·) :=
      ((Finset.pairwise_sort S4 (· ≤ ·)).and (S4.sort_nodup (· ≤ ·))).imp
        fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    have hlt01 : (L4[0]'(by omega)).val < (L4[1]'(by omega)).val :=
      (List.pairwise_iff_getElem.mp hL4_sorted) 0 1 (by omega) (by omega) (by omega)
    have hlt12 : (L4[1]'(by omega)).val < (L4[2]'(by omega)).val :=
      (List.pairwise_iff_getElem.mp hL4_sorted) 1 2 (by omega) (by omega) (by omega)
    have hlt23 : (L4[2]'(by omega)).val < (L4[3]'(by omega)).val :=
      (List.pairwise_iff_getElem.mp hL4_sorted) 2 3 (by omega) (by omega) (by omega)
    have hlt3L : (L4[3]'(by omega)).val < C.length := (L4[3]'(by omega)).isLt
    -- Pick two distinct indices `k₁, k₂ : Fin 4` with cyclic distance `≤ C.length / 4`!
    have hex_close : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧
        min (((iOf k₂).val + C.length - (iOf k₁).val) % C.length)
            (((iOf k₁).val + C.length - (iOf k₂).val) % C.length) ≤ C.length / 4 := by
      have hmem4 : ∀ idx : Fin 4, ∃ k : Fin 4, iOf k = L4[idx.val]'(by omega) := fun idx => by
        have hm : L4[idx.val]'(by omega) ∈ S4 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
        exact ⟨k, hk⟩
      obtain ⟨k0, hk0⟩ := hmem4 0
      obtain ⟨k1, hk1⟩ := hmem4 1
      obtain ⟨k2, hk2⟩ := hmem4 2
      obtain ⟨k3, hk3⟩ := hmem4 3
      have h0v : (iOf k0).val = (L4[0]'(by omega)).val := congrArg Fin.val hk0
      have h1v : (iOf k1).val = (L4[1]'(by omega)).val := congrArg Fin.val hk1
      have h2v : (iOf k2).val = (L4[2]'(by omega)).val := congrArg Fin.val hk2
      have h3v : (iOf k3).val = (L4[3]'(by omega)).val := congrArg Fin.val hk3
      have hlt3 : (L4[3]'(by omega)).val < C.length := (L4[3]'(by omega)).isLt
      by_cases g01 : (L4[1]'(by omega)).val - (L4[0]'(by omega)).val ≤ C.length / 4
      · refine ⟨k0, k1, fun h => by rw [h] at h0v; omega, ?_⟩
        rw [h0v, h1v]
        refine le_trans (min_le_left _ _) ?_
        rw [show (L4[1]'(by omega)).val + C.length - (L4[0]'(by omega)).val =
            C.length + ((L4[1]'(by omega)).val - (L4[0]'(by omega)).val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact g01
      · by_cases g12 : (L4[2]'(by omega)).val - (L4[1]'(by omega)).val ≤ C.length / 4
        · refine ⟨k1, k2, fun h => by rw [h] at h1v; omega, ?_⟩
          rw [h1v, h2v]
          refine le_trans (min_le_left _ _) ?_
          rw [show (L4[2]'(by omega)).val + C.length - (L4[1]'(by omega)).val =
              C.length + ((L4[2]'(by omega)).val - (L4[1]'(by omega)).val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact g12
        · by_cases g23 : (L4[3]'(by omega)).val - (L4[2]'(by omega)).val ≤ C.length / 4
          · refine ⟨k2, k3, fun h => by rw [h] at h2v; omega, ?_⟩
            rw [h2v, h3v]
            refine le_trans (min_le_left _ _) ?_
            rw [show (L4[3]'(by omega)).val + C.length - (L4[2]'(by omega)).val =
                C.length + ((L4[3]'(by omega)).val - (L4[2]'(by omega)).val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact g23
          · refine ⟨k3, k0, fun h => by rw [h] at h3v; omega, ?_⟩
            rw [h3v, h0v]
            refine le_trans (min_le_left _ _) ?_
            rw [Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨k₁, k₂, hk_ne, hd1_le⟩ := hex_close
    have hadj_eq : ∀ {a b a' b' : V}, a = a' → b = b' → G.Adj a' b' → G.Adj a b :=
      fun h1 h2 h => h1 ▸ h2 ▸ h
    have he₁ : G.Adj C[(iOf k₁).val] C₂[(jOf k₁).val] :=
      hadj_eq (hi_eq k₁) (hj_eq k₁) (hM.1 (M[k₁.val]'(by omega)) (List.getElem_mem _)).2.2
    have he₂ : G.Adj C[(iOf k₂).val] C₂[(jOf k₂).val] :=
      hadj_eq (hi_eq k₂) (hj_eq k₂) (hM.1 (M[k₂.val]'(by omega)) (List.getElem_mem _)).2.2
    obtain ⟨C', hC', hC'len, hC'mem⟩ := cycle_merge_two_cycles hC hC₂ hdisjL
      (fun h => hk_ne (hM_inj1 h)) (fun h => hk_ne (hM_inj2 h)) he₁ he₂
    have hC'S : ∀ u ∈ C', u ∈ S := fun u hu => by
      rcases hC'mem u hu with h1 | h2
      · exact hCS u h1
      · exact (Finset.mem_sdiff.mp (hC₂U u h2)).1
    have hle_max := hCmax C' hC' hC'S
    -- Note `d₂ ≤ C₂.length / 2` because the two arcs on `C₂` sum to `C₂.length`!
    have hd2_le : min (((jOf k₂).val + C₂.length - (jOf k₁).val) % C₂.length)
        (((jOf k₁).val + C₂.length - (jOf k₂).val) % C₂.length) ≤ C₂.length / 2 := by
      let a := (jOf k₁).val; let b := (jOf k₂).val; let L2 := C₂.length
      have ha : a < L2 := (jOf k₁).isLt; have hb : b < L2 := (jOf k₂).isLt
      by_cases hab : a ≤ b
      · have h1 : (b + L2 - a) % L2 = b - a := by
          rw [show b + L2 - a = L2 + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a + L2 - b) % L2 = L2 - (b - a) := by
          by_cases heq : a = b
          · exact absurd (hM_inj2 (Fin.ext heq)) hk_ne
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1, h2]; omega
      · have h1 : (b + L2 - a) % L2 = L2 - (a - b) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h2 : (a + L2 - b) % L2 = a - b := by
          rw [show a + L2 - b = L2 + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
    -- `C.length + C₂.length ≤ S.card`, `δ ≤ C₂.length`, `9 * S.card ≤ 20 * δ`, so `2 * C₂.length > C.length`!
    have hsum12 : C.length + C₂.length ≤ S.card := by
      have h1 : C₂.toFinset ⊆ U := fun v hv => hC₂U v (List.mem_toFinset.mp hv)
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hC₂.2.1] at h2
      omega
    have hδ_nat : 9 * S.card ≤ 20 * δ := by
      have : (9 : ℝ) * (S.card : ℝ) ≤ 20 * (δ : ℝ) := by
        have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _; nlinarith
      exact_mod_cast this
    omega
  -- Therefore `dirEdges G C.toFinset C₂.toFinset ≤ 6 * S.card` (since `matchingVerts M` is a vertex cover of size `≤ 6`)!
  have hedges : dirEdges G C.toFinset C₂.toFinset ≤ 6 * S.card := by
    let V1 := C.toFinset ∩ matchingVerts M
    let V2 := C₂.toFinset ∩ matchingVerts M
    have hV12 : V1.card + V2.card ≤ 6 := by
      have hdisjV : Disjoint V1 V2 := hdisj12.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsub : V1 ∪ V2 ⊆ matchingVerts M := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisjV, card_matchingVerts hM] at hc
      omega
    have hzero : dirEdges G (C.toFinset \ V1) (C₂.toFinset \ V2) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv huv
      rw [Finset.mem_sdiff] at hu hv
      rcases hMmax u hu.1 v hv.1 huv with huM | hvM
      · exact hu.2 (Finset.mem_inter.mpr ⟨hu.1, huM⟩)
      · exact hv.2 (Finset.mem_inter.mpr ⟨hv.1, hvM⟩)
    have hsp1 : dirEdges G C.toFinset C₂.toFinset =
        dirEdges G V1 C₂.toFinset + dirEdges G (C.toFinset \ V1) C₂.toFinset := by
      rw [← dirEdges_union_left G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.inter_subset_left]
    have hsp2 : dirEdges G (C.toFinset \ V1) C₂.toFinset =
        dirEdges G (C.toFinset \ V1) V2 + dirEdges G (C.toFinset \ V1) (C₂.toFinset \ V2) := by
      rw [← dirEdges_union_right G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.inter_subset_left]
    have hb1 : dirEdges G V1 C₂.toFinset ≤ V1.card * S.card :=
      (dirEdges_le_mul G V1 C₂.toFinset).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hC₂_sub))
    have hb2 : dirEdges G (C.toFinset \ V1) V2 ≤ S.card * V2.card :=
      (dirEdges_le_mul G _ V2).trans (Nat.mul_le_mul_right _
        (Finset.card_le_card (Finset.sdiff_subset.trans hC_sub)))
    have htot : dirEdges G C.toFinset C₂.toFinset ≤ (V1.card + V2.card) * S.card := by
      rw [add_mul, mul_comm V2.card S.card]; omega
    exact htot.trans (Nat.mul_le_mul_right S.card hV12)
  refine ⟨C.toFinset, hC_sub, C₂.toFinset, hC₂_sub, hdisj12, ?_, ?_, hedges⟩
  · rw [List.toFinset_card_of_nodup hC.2.1]
    exact hδ_ge.trans (by exact_mod_cast (by omega : δ ≤ C.length))
  · rw [List.toFinset_card_of_nodup hC₂.2.1]
    exact hδ_ge.trans (by exact_mod_cast hC₂len)

private lemma lem_casesdirac_case2 {n : ℕ} (hn : 10000 ≤ n) {ε : ℝ} (_hε0 : 0 < ε) (_hε : ε ≤ 1 / 1000)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    (X : Finset (Fin (2 * n))) (hX : X.card = n)
    (hinit_cut : (dirEdges G X (Finset.univ \ X) : ℝ) < 5 * ε * (n : ℝ) ^ 2) :
    ∃ A : Finset (Fin (2 * n)),
      n ≤ A.card ∧ (A.card : ℝ) ≤ (1 + 32 * ε) * (n : ℝ) ∧
      (dirEdges G A (Finset.univ \ A) : ℝ) ≤ 24 * ε * (n : ℝ) ^ 2 ∧
      (∀ a ∈ A, 2 * n / 5 ≤ degIn G A a) ∧
      (∀ b ∈ Finset.univ \ A, 2 * n / 5 ≤ degIn G (Finset.univ \ A) b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hXR : (X.card : ℝ) = (n : ℝ) := by exact_mod_cast hX
  have hiter : ∀ (k : ℕ) (A : Finset (Fin (2 * n))),
      dirEdges G A (Finset.univ \ A) = k →
      (dirEdges G A (Finset.univ \ A) : ℝ) + ((A \ X).card + (X \ A).card : ℝ) * ((n : ℝ) / 5) <
        5 * ε * (n : ℝ) ^ 2 →
      ∃ A' : Finset (Fin (2 * n)),
        (dirEdges G A' (Finset.univ \ A') : ℝ) < 5 * ε * (n : ℝ) ^ 2 ∧
        ((A' \ X).card + (X \ A').card : ℝ) < 25 * ε * (n : ℝ) ∧
        (∀ a ∈ A', 2 * n / 5 ≤ degIn G A' a) ∧
        (∀ b ∈ Finset.univ \ A', 2 * n / 5 ≤ degIn G (Finset.univ \ A') b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A hk hpot
      by_cases hgood : (∀ a ∈ A, 2 * n / 5 ≤ degIn G A a) ∧
          (∀ b ∈ Finset.univ \ A, 2 * n / 5 ≤ degIn G (Finset.univ \ A) b)
      · have hsym_nn : (0 : ℝ) ≤ ((A \ X).card + (X \ A).card : ℝ) := by positivity
        have hcut_nn : (0 : ℝ) ≤ (dirEdges G A (Finset.univ \ A) : ℝ) := by positivity
        exact ⟨A, by nlinarith, by nlinarith, hgood.1, hgood.2⟩
      · have hex_bad : (∃ a ∈ A, degIn G A a < 2 * n / 5) ∨
            (∃ b ∈ Finset.univ \ A, degIn G (Finset.univ \ A) b < 2 * n / 5) := by
          by_contra hno; push Not at hno; exact hgood hno
        have htoggle : ∀ (v : Fin (2 * n)) (A₁ : Finset (Fin (2 * n))),
            (v ∈ A ∧ A₁ = A.erase v ∧ degIn G A v < 2 * n / 5) ∨
            (v ∉ A ∧ A₁ = insert v A ∧ degIn G (Finset.univ \ A) v < 2 * n / 5) →
            dirEdges G A₁ (Finset.univ \ A₁) + (n / 5 + 1) ≤ dirEdges G A (Finset.univ \ A) ∧
            (A₁ \ X).card + (X \ A₁).card ≤ (A \ X).card + (X \ A).card + 1 := by
          intro v A₁ hcase
          rcases hcase with ⟨hvA, rfl, hdeg_lt⟩ | ⟨hvA, rfl, hdeg_lt⟩
          · have hcompl : Finset.univ \ A.erase v = insert v (Finset.univ \ A) := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
              by_cases huv : u = v
              · subst huv; simp [hvA]
              · simp [huv]
            have hdisj1 : Disjoint (A.erase v) {v} := by simp
            have hdisj2 : Disjoint (Finset.univ \ A) {v} := by simp [hvA]
            have hA_eq : A = A.erase v ∪ {v} := by rw [Finset.union_singleton, Finset.insert_erase hvA]
            have hC_eq : Finset.univ \ A.erase v = (Finset.univ \ A) ∪ {v} := by rw [hcompl, Finset.union_singleton]
            have h1 : dirEdges G A (Finset.univ \ A) =
                dirEdges G (A.erase v) (Finset.univ \ A) + degIn G (Finset.univ \ A) v := by
              calc dirEdges G A (Finset.univ \ A)
                  = dirEdges G (A.erase v ∪ {v}) (Finset.univ \ A) :=
                    congrArg (fun S => dirEdges G S (Finset.univ \ A)) hA_eq
                _ = dirEdges G (A.erase v) (Finset.univ \ A) + dirEdges G {v} (Finset.univ \ A) :=
                    dirEdges_union_left G hdisj1
                _ = dirEdges G (A.erase v) (Finset.univ \ A) + degIn G (Finset.univ \ A) v := by
                    simp [dirEdges]
            have h2 : dirEdges G (A.erase v) (Finset.univ \ A.erase v) =
                dirEdges G (A.erase v) (Finset.univ \ A) + degIn G (A.erase v) v := by
              rw [hC_eq, dirEdges_union_right G hdisj2, dirEdges_symm G (A.erase v) {v}]
              simp [dirEdges]
            have h3 : degIn G (A.erase v) v = degIn G A v := by
              dsimp [degIn]; congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩
            have h4 : degIn G A v + degIn G (Finset.univ \ A) v = n + 1 := by
              rw [degIn_compl, hreg]
            constructor
            · omega
            · have hs1 : (A.erase v \ X).card ≤ (A \ X).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) Subset.rfl)
              have hs2 : (X \ A.erase v).card ≤ (X \ A).card + 1 := by
                have hsub : X \ A.erase v ⊆ insert v (X \ A) := by
                  intro u hu; rw [Finset.mem_sdiff, Finset.mem_erase] at hu
                  by_cases huv : u = v
                  · exact Finset.mem_insert.mpr (Or.inl huv)
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu.1, fun h => hu.2 ⟨huv, h⟩⟩))
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              omega
          · have hcompl : Finset.univ \ insert v A = (Finset.univ \ A).erase v := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hdisj1 : Disjoint A {v} := by simp [hvA]
            have hdisj2 : Disjoint ((Finset.univ \ A).erase v) {v} := by simp
            have hv_inC : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
            have hA_eq : insert v A = A ∪ {v} := by rw [Finset.union_singleton]
            have hC_eq : Finset.univ \ A = (Finset.univ \ A).erase v ∪ {v} := by
              rw [Finset.union_singleton, Finset.insert_erase hv_inC]
            have h1 : dirEdges G A (Finset.univ \ A) =
                dirEdges G A ((Finset.univ \ A).erase v) + degIn G A v := by
              calc dirEdges G A (Finset.univ \ A)
                  = dirEdges G A ((Finset.univ \ A).erase v ∪ {v}) :=
                    congrArg (dirEdges G A) hC_eq
                _ = dirEdges G A ((Finset.univ \ A).erase v) + dirEdges G A {v} :=
                    dirEdges_union_right G hdisj2
                _ = dirEdges G A ((Finset.univ \ A).erase v) + degIn G A v := by
                    rw [dirEdges_symm G A {v}]; simp [dirEdges]
            have h2 : dirEdges G (insert v A) (Finset.univ \ insert v A) =
                dirEdges G A ((Finset.univ \ A).erase v) + degIn G ((Finset.univ \ A).erase v) v := by
              rw [hcompl, hA_eq, dirEdges_union_left G hdisj1]
              simp [dirEdges]
            have h3 : degIn G ((Finset.univ \ A).erase v) v = degIn G (Finset.univ \ A) v := by
              dsimp [degIn]; congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩
            have h4 : degIn G A v + degIn G (Finset.univ \ A) v = n + 1 := by
              rw [degIn_compl, hreg]
            constructor
            · omega
            · have hs1 : (insert v A \ X).card ≤ (A \ X).card + 1 := by
                have hsub : insert v A \ X ⊆ insert v (A \ X) := by
                  intro u hu; rw [Finset.mem_sdiff, Finset.mem_insert] at hu
                  rcases hu.1 with rfl | huA
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huA, hu.2⟩)
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              have hs2 : (X \ insert v A).card ≤ (X \ A).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert v A))
              omega
        rcases hex_bad with ⟨a, ha, hlt⟩ | ⟨b, hb, hlt⟩
        · obtain ⟨hdrop, hsym⟩ := htoggle a (A.erase a) (Or.inl ⟨ha, rfl, hlt⟩)
          have hdropR : (dirEdges G (A.erase a) (Finset.univ \ A.erase a) : ℝ) + (n : ℝ) / 5 ≤
              (dirEdges G A (Finset.univ \ A) : ℝ) := by
            have hnat : 5 * dirEdges G (A.erase a) (Finset.univ \ A.erase a) + n ≤
                5 * dirEdges G A (Finset.univ \ A) := by omega
            have hR : 5 * (dirEdges G (A.erase a) (Finset.univ \ A.erase a) : ℝ) + (n : ℝ) ≤
                5 * (dirEdges G A (Finset.univ \ A) : ℝ) := by exact_mod_cast hnat
            linarith
          have hsymR : ((A.erase a \ X).card + (X \ A.erase a).card : ℝ) ≤
              ((A \ X).card + (X \ A).card : ℝ) + 1 := by exact_mod_cast hsym
          exact ih (dirEdges G (A.erase a) (Finset.univ \ A.erase a)) (by omega) (A.erase a) rfl (by nlinarith)
        · have hb_not : b ∉ A := (Finset.mem_sdiff.mp hb).2
          obtain ⟨hdrop, hsym⟩ := htoggle b (insert b A) (Or.inr ⟨hb_not, rfl, hlt⟩)
          have hdropR : (dirEdges G (insert b A) (Finset.univ \ insert b A) : ℝ) + (n : ℝ) / 5 ≤
              (dirEdges G A (Finset.univ \ A) : ℝ) := by
            have hnat : 5 * dirEdges G (insert b A) (Finset.univ \ insert b A) + n ≤
                5 * dirEdges G A (Finset.univ \ A) := by omega
            have hR : 5 * (dirEdges G (insert b A) (Finset.univ \ insert b A) : ℝ) + (n : ℝ) ≤
                5 * (dirEdges G A (Finset.univ \ A) : ℝ) := by exact_mod_cast hnat
            linarith
          have hsymR : ((insert b A \ X).card + (X \ insert b A).card : ℝ) ≤
              ((A \ X).card + (X \ A).card : ℝ) + 1 := by exact_mod_cast hsym
          exact ih (dirEdges G (insert b A) (Finset.univ \ insert b A)) (by omega) (insert b A) rfl (by nlinarith)
  obtain ⟨A', hcut', hsym', hdegA', hdegB'⟩ := hiter (dirEdges G X (Finset.univ \ X)) X rfl (by simpa using hinit_cut)
  have hdiff_card : |(A'.card : ℝ) - (n : ℝ)| < 25 * ε * (n : ℝ) := by
    have h1 : A'.card + (X \ A').card = X.card + (A' \ X).card := by
      have ha := Finset.card_sdiff_add_card_inter A' X
      have hx := Finset.card_sdiff_add_card_inter X A'
      rw [Finset.inter_comm X A'] at hx; omega
    have hR : (A'.card : ℝ) - (n : ℝ) = ((A' \ X).card : ℝ) - ((X \ A').card : ℝ) := by
      have : (A'.card : ℝ) + ((X \ A').card : ℝ) = (X.card : ℝ) + ((A' \ X).card : ℝ) := by exact_mod_cast h1
      linarith
    rw [hR, abs_lt]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A' \ X).card, Nat.cast_nonneg (α := ℝ) (X \ A').card]
  by_cases hge : n ≤ A'.card
  · exact ⟨A', hge, by nlinarith [(abs_lt.mp hdiff_card).2], by nlinarith, hdegA', hdegB'⟩
  · let B' := Finset.univ \ A'
    have hB'_card : B'.card + A'.card = 2 * n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ A'; rw [Fintype.card_fin] at this; omega
    have hcompl : Finset.univ \ B' = A' := Finset.sdiff_sdiff_eq_self (Finset.subset_univ A')
    refine ⟨B', by omega, ?_, ?_, ?_, ?_⟩
    · have hBR : (B'.card : ℝ) = 2 * (n : ℝ) - (A'.card : ℝ) := by
        have : (B'.card : ℝ) + (A'.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hB'_card
        linarith
      nlinarith [(abs_lt.mp hdiff_card).1]
    · rw [hcompl, dirEdges_symm]; nlinarith
    · exact hdegB'
    · rw [hcompl]; exact hdegA'

private lemma lem_casesdirac_case3_phase1 {n : ℕ} (hn : 10000 ≤ n) {ε γ : ℝ}
    (_hε0 : 0 < ε) (_hε : ε ≤ 1 / 1000) (hγ_lo : 32 * ε ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    (X : Finset (Fin (2 * n)))
    (hinit_in : (dirEdges G X X + dirEdges G (Finset.univ \ X) (Finset.univ \ X) : ℝ) < 10 * ε * (n : ℝ) ^ 2) :
    ∃ A₁ : Finset (Fin (2 * n)),
      (dirEdges G A₁ A₁ + dirEdges G (Finset.univ \ A₁) (Finset.univ \ A₁) : ℝ) < 10 * ε * (n : ℝ) ^ 2 ∧
      ((A₁ \ X).card + (X \ A₁).card : ℝ) < 10 * ε * (n : ℝ) ∧
      (∀ a ∈ A₁, Nat.ceil (2 * γ * (n : ℝ)) ≤ degIn G (Finset.univ \ A₁) a) ∧
      (∀ b ∈ Finset.univ \ A₁, Nat.ceil (2 * γ * (n : ℝ)) ≤ degIn G A₁ b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hγ0 : 0 < γ := by linarith
  let thresh : ℕ := Nat.ceil (2 * γ * (n : ℝ))
  have hthresh_le : (thresh : ℝ) ≤ 2 * γ * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hthresh_lt_half : 2 * thresh + n / 2 ≤ n + 1 := by
    have : (2 : ℝ) * (thresh : ℝ) + (n : ℝ) / 2 ≤ (n : ℝ) + 1 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have h2 : 4 * thresh + n ≤ 2 * n + 2 := by
      exact_mod_cast (by linarith : (4 : ℝ) * (thresh : ℝ) + (n : ℝ) ≤ 2 * (n : ℝ) + 2)
    omega
  have hphase1 : ∀ (k : ℕ) (A : Finset (Fin (2 * n))),
      dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) = k →
      (dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) : ℝ) +
          ((A \ X).card + (X \ A).card : ℝ) * (n : ℝ) < 10 * ε * (n : ℝ) ^ 2 →
      ∃ A₁ : Finset (Fin (2 * n)),
        (dirEdges G A₁ A₁ + dirEdges G (Finset.univ \ A₁) (Finset.univ \ A₁) : ℝ) < 10 * ε * (n : ℝ) ^ 2 ∧
        ((A₁ \ X).card + (X \ A₁).card : ℝ) < 10 * ε * (n : ℝ) ∧
        (∀ a ∈ A₁, thresh ≤ degIn G (Finset.univ \ A₁) a) ∧
        (∀ b ∈ Finset.univ \ A₁, thresh ≤ degIn G A₁ b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A hk hpot
      by_cases hgood : (∀ a ∈ A, thresh ≤ degIn G (Finset.univ \ A) a) ∧
          (∀ b ∈ Finset.univ \ A, thresh ≤ degIn G A b)
      · have hsym_nn : (0 : ℝ) ≤ ((A \ X).card + (X \ A).card : ℝ) := by positivity
        have hin_nn : (0 : ℝ) ≤ (dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) : ℝ) := by positivity
        exact ⟨A, by nlinarith, by nlinarith, hgood.1, hgood.2⟩
      · have hex_bad : (∃ a ∈ A, degIn G (Finset.univ \ A) a < thresh) ∨
            (∃ b ∈ Finset.univ \ A, degIn G A b < thresh) := by
          by_contra hno; push Not at hno; exact hgood hno
        have htoggle : ∀ (v : Fin (2 * n)) (A₁ : Finset (Fin (2 * n))),
            (v ∈ A ∧ A₁ = A.erase v ∧ degIn G (Finset.univ \ A) v < thresh) ∨
            (v ∉ A ∧ A₁ = insert v A ∧ degIn G A v < thresh) →
            (dirEdges G A₁ A₁ + dirEdges G (Finset.univ \ A₁) (Finset.univ \ A₁)) + n ≤
              dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) ∧
            (A₁ \ X).card + (X \ A₁).card ≤ (A \ X).card + (X \ A).card + 1 := by
          intro v A₁ hcase
          rcases hcase with ⟨hvA, rfl, hlt⟩ | ⟨hvA, rfl, hlt⟩
          · have hcompl : Finset.univ \ A.erase v = insert v (Finset.univ \ A) := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
              by_cases huv : u = v <;> simp [huv, hvA]
            have hdisj1 : Disjoint (A.erase v) {v} := by simp
            have hdisj2 : Disjoint (Finset.univ \ A) {v} := by simp [hvA]
            have hA_eq : A = A.erase v ∪ {v} := by rw [Finset.union_singleton, Finset.insert_erase hvA]
            have hC_eq : Finset.univ \ A.erase v = (Finset.univ \ A) ∪ {v} := by rw [hcompl, Finset.union_singleton]
            have hself : dirEdges G {v} {v} = 0 := by simp [dirEdges, degIn]
            have hAA : dirEdges G A A = dirEdges G (A.erase v) (A.erase v) + 2 * degIn G (A.erase v) v := by
              conv_lhs => rw [hA_eq, dirEdges_union_left G hdisj1, dirEdges_union_right G hdisj1,
                dirEdges_union_right G hdisj1, dirEdges_symm G (A.erase v) {v}, hself]
              simp [dirEdges]; omega
            have hCC : dirEdges G (Finset.univ \ A.erase v) (Finset.univ \ A.erase v) =
                dirEdges G (Finset.univ \ A) (Finset.univ \ A) + 2 * degIn G (Finset.univ \ A) v := by
              rw [hC_eq, dirEdges_union_left G hdisj2, dirEdges_union_right G hdisj2,
                dirEdges_union_right G hdisj2, dirEdges_symm G (Finset.univ \ A) {v}, hself]
              simp [dirEdges]; omega
            have h3 : degIn G (A.erase v) v = degIn G A v := by
              dsimp [degIn]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩
            have h4 : degIn G A v + degIn G (Finset.univ \ A) v = n + 1 := by rw [degIn_compl, hreg]
            constructor
            · omega
            · have hs1 : (A.erase v \ X).card ≤ (A \ X).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) Subset.rfl)
              have hs2 : (X \ A.erase v).card ≤ (X \ A).card + 1 := by
                have hsub : X \ A.erase v ⊆ insert v (X \ A) := by
                  intro u hu; rw [Finset.mem_sdiff, Finset.mem_erase] at hu
                  by_cases huv : u = v
                  · exact Finset.mem_insert.mpr (Or.inl huv)
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu.1, fun h => hu.2 ⟨huv, h⟩⟩))
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              omega
          · have hcompl : Finset.univ \ insert v A = (Finset.univ \ A).erase v := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]; tauto
            have hv_inC : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
            have hdisj1 : Disjoint A {v} := by simp [hvA]
            have hdisj2 : Disjoint ((Finset.univ \ A).erase v) {v} := by simp
            have hA_eq : insert v A = A ∪ {v} := by rw [Finset.union_singleton]
            have hC_eq : Finset.univ \ A = (Finset.univ \ A).erase v ∪ {v} := by
              rw [Finset.union_singleton, Finset.insert_erase hv_inC]
            have hself : dirEdges G {v} {v} = 0 := by simp [dirEdges, degIn]
            have hAA : dirEdges G (insert v A) (insert v A) = dirEdges G A A + 2 * degIn G A v := by
              rw [hA_eq, dirEdges_union_left G hdisj1, dirEdges_union_right G hdisj1,
                dirEdges_union_right G hdisj1, dirEdges_symm G A {v}, hself]
              simp [dirEdges]; omega
            have hCC : dirEdges G (Finset.univ \ A) (Finset.univ \ A) =
                dirEdges G (Finset.univ \ insert v A) (Finset.univ \ insert v A) +
                  2 * degIn G ((Finset.univ \ A).erase v) v := by
              conv_lhs => rw [hC_eq, dirEdges_union_left G hdisj2, dirEdges_union_right G hdisj2,
                dirEdges_union_right G hdisj2, dirEdges_symm G ((Finset.univ \ A).erase v) {v}, hself]
              rw [hcompl]; simp [dirEdges]; omega
            have h3 : degIn G ((Finset.univ \ A).erase v) v = degIn G (Finset.univ \ A) v := by
              dsimp [degIn]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩
            have h4 : degIn G A v + degIn G (Finset.univ \ A) v = n + 1 := by rw [degIn_compl, hreg]
            constructor
            · omega
            · have hs1 : (insert v A \ X).card ≤ (A \ X).card + 1 := by
                have hsub : insert v A \ X ⊆ insert v (A \ X) := by
                  intro u hu; rw [Finset.mem_sdiff, Finset.mem_insert] at hu
                  rcases hu.1 with rfl | huA
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huA, hu.2⟩)
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              have hs2 : (X \ insert v A).card ≤ (X \ A).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert v A))
              omega
        rcases hex_bad with ⟨a, ha, hlt⟩ | ⟨b, hb, hlt⟩
        · obtain ⟨hdrop, hsym⟩ := htoggle a (A.erase a) (Or.inl ⟨ha, rfl, hlt⟩)
          have hdropR : (dirEdges G (A.erase a) (A.erase a) +
              dirEdges G (Finset.univ \ A.erase a) (Finset.univ \ A.erase a) : ℝ) + (n : ℝ) ≤
              (dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) : ℝ) := by exact_mod_cast hdrop
          have hsymR : ((A.erase a \ X).card + (X \ A.erase a).card : ℝ) ≤
              ((A \ X).card + (X \ A).card : ℝ) + 1 := by exact_mod_cast hsym
          exact ih _ (by omega) (A.erase a) rfl (by nlinarith)
        · have hb_not : b ∉ A := (Finset.mem_sdiff.mp hb).2
          obtain ⟨hdrop, hsym⟩ := htoggle b (insert b A) (Or.inr ⟨hb_not, rfl, hlt⟩)
          have hdropR : (dirEdges G (insert b A) (insert b A) +
              dirEdges G (Finset.univ \ insert b A) (Finset.univ \ insert b A) : ℝ) + (n : ℝ) ≤
              (dirEdges G A A + dirEdges G (Finset.univ \ A) (Finset.univ \ A) : ℝ) := by exact_mod_cast hdrop
          have hsymR : ((insert b A \ X).card + (X \ insert b A).card : ℝ) ≤
              ((A \ X).card + (X \ A).card : ℝ) + 1 := by exact_mod_cast hsym
          exact ih _ (by omega) (insert b A) rfl (by nlinarith)
  exact hphase1 (dirEdges G X X + dirEdges G (Finset.univ \ X) (Finset.univ \ X)) X rfl (by simpa using hinit_in)

private lemma lem_casesdirac_case3 {n : ℕ} (hn : 10000 ≤ n) {ε γ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hγ_lo : 32 * ε ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    (X : Finset (Fin (2 * n))) (hX : X.card = n)
    (hinit_in : (dirEdges G X X + dirEdges G (Finset.univ \ X) (Finset.univ \ X) : ℝ) < 10 * ε * (n : ℝ) ^ 2) :
    ∃ A : Finset (Fin (2 * n)),
      n ≤ A.card ∧ (A.card : ℝ) ≤ (1 + 32 * ε) * (n : ℝ) ∧
      (1 - 56 * ε) * (n : ℝ) ^ 2 ≤ (dirEdges G A (Finset.univ \ A) : ℝ) ∧
      (∀ a ∈ A, (γ / 2) * (n : ℝ) ≤ (degIn G (Finset.univ \ A) a : ℝ)) ∧
      (∀ b ∈ Finset.univ \ A, (γ / 2) * (n : ℝ) ≤ (degIn G A b : ℝ)) ∧
      (A.card = n ∨ ∀ a ∈ A, (degIn G A a : ℝ) ≤ γ * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hγ0 : 0 < γ := by linarith
  have hXR : (X.card : ℝ) = (n : ℝ) := by exact_mod_cast hX
  let thresh : ℕ := Nat.ceil (2 * γ * (n : ℝ))
  have hthresh_ge : 2 * γ * (n : ℝ) ≤ (thresh : ℝ) := Nat.le_ceil _
  obtain ⟨A₁', h1in, h1sym, h1degA, h1degB⟩ :=
    lem_casesdirac_case3_phase1 hn hε0 hε hγ_lo hγ_hi G hreg X hinit_in
  have hex_A1 : ∃ A₁ : Finset (Fin (2 * n)),
      n ≤ A₁.card ∧ (A₁.card : ℝ) ≤ (1 + 10 * ε) * (n : ℝ) ∧
      (dirEdges G A₁ A₁ : ℝ) < 10 * ε * (n : ℝ) ^ 2 ∧
      (∀ a ∈ A₁, thresh ≤ degIn G (Finset.univ \ A₁) a) ∧
      (∀ b ∈ Finset.univ \ A₁, thresh ≤ degIn G A₁ b) := by
    have hdiff : |(A₁'.card : ℝ) - (n : ℝ)| < 10 * ε * (n : ℝ) := by
      have h1 : A₁'.card + (X \ A₁').card = X.card + (A₁' \ X).card := by
        have ha := Finset.card_sdiff_add_card_inter A₁' X
        have hx := Finset.card_sdiff_add_card_inter X A₁'
        rw [Finset.inter_comm X A₁'] at hx; omega
      have hR : (A₁'.card : ℝ) - (n : ℝ) = ((A₁' \ X).card : ℝ) - ((X \ A₁').card : ℝ) := by
        have : (A₁'.card : ℝ) + ((X \ A₁').card : ℝ) = (X.card : ℝ) + ((A₁' \ X).card : ℝ) := by exact_mod_cast h1
        linarith
      rw [hR, abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A₁' \ X).card, Nat.cast_nonneg (α := ℝ) (X \ A₁').card]
    by_cases hge : n ≤ A₁'.card
    · exact ⟨A₁', hge, by linarith [(abs_lt.mp hdiff).2],
        by linarith [Nat.cast_nonneg (α := ℝ) (dirEdges G (Finset.univ \ A₁') (Finset.univ \ A₁'))], h1degA, h1degB⟩
    · let B₁' := Finset.univ \ A₁'
      have hcompl : Finset.univ \ B₁' = A₁' := Finset.sdiff_sdiff_eq_self (Finset.subset_univ A₁')
      have hBc : B₁'.card + A₁'.card = 2 * n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_univ A₁'; rw [Fintype.card_fin] at this; omega
      refine ⟨B₁', by omega, ?_, ?_, ?_, ?_⟩
      · have hBR : (B₁'.card : ℝ) = 2 * (n : ℝ) - (A₁'.card : ℝ) := by
          have : (B₁'.card : ℝ) + (A₁'.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hBc
          linarith
        linarith [(abs_lt.mp hdiff).1]
      · linarith [Nat.cast_nonneg (α := ℝ) (dirEdges G A₁' A₁')]
      · rw [hcompl]; exact h1degB
      · rw [hcompl]; exact h1degA
  obtain ⟨A₁, hA1_lo, hA1_hi, hA1_in, hA1_degA, hA1_degB⟩ := hex_A1
  have hphase2 : ∀ (d : ℕ) (A : Finset (Fin (2 * n))),
      A ⊆ A₁ → n ≤ A.card → A.card - n = d →
      (∀ a ∈ A, thresh ≤ degIn G (Finset.univ \ A) a) →
      (∀ b ∈ Finset.univ \ A, (γ : ℝ) * (n : ℝ) - ((A₁ \ A).card : ℝ) ≤ (degIn G A b : ℝ)) →
      ∃ A₂ : Finset (Fin (2 * n)),
        A₂ ⊆ A₁ ∧ n ≤ A₂.card ∧
        (∀ a ∈ A₂, thresh ≤ degIn G (Finset.univ \ A₂) a) ∧
        (∀ b ∈ Finset.univ \ A₂, (γ : ℝ) * (n : ℝ) - ((A₁ \ A₂).card : ℝ) ≤ (degIn G A₂ b : ℝ)) ∧
        (A₂.card = n ∨ ∀ a ∈ A₂, (degIn G A₂ a : ℝ) ≤ γ * (n : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro A hsub hge h0 hdA hdB
      exact ⟨A, hsub, hge, hdA, hdB, Or.inl (by omega)⟩
    | succ d' ih =>
      intro A hsub hge hd hdA hdB
      by_cases hall : ∀ a ∈ A, (degIn G A a : ℝ) ≤ γ * (n : ℝ)
      · exact ⟨A, hsub, hge, hdA, hdB, Or.inr hall⟩
      · push Not at hall
        obtain ⟨v, hvA, hv_gt⟩ := hall
        let A' := A.erase v
        have hA'_sub : A' ⊆ A₁ := (Finset.erase_subset v A).trans hsub
        have hA'_card : A'.card + 1 = A.card := Finset.card_erase_add_one hvA
        have hdiff_inc : (A₁ \ A').card = (A₁ \ A).card + 1 := by
          have h1 : A₁ \ A' = insert v (A₁ \ A) := by
            ext u; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            by_cases huv : u = v
            · subst huv; simp [hsub hvA, hvA]
            · simp [huv]
          rw [h1, Finset.card_insert_of_notMem (by simp [hvA])]
        have hdA' : ∀ a ∈ A', thresh ≤ degIn G (Finset.univ \ A') a := by
          intro a ha
          have hsubC : Finset.univ \ A ⊆ Finset.univ \ A' :=
            Finset.sdiff_subset_sdiff Subset.rfl (Finset.erase_subset v A)
          exact (hdA a (Finset.erase_subset v A ha)).trans (degIn_mono G hsubC a)
        have hdB' : ∀ b ∈ Finset.univ \ A', (γ : ℝ) * (n : ℝ) - ((A₁ \ A').card : ℝ) ≤ (degIn G A' b : ℝ) := by
          intro b hb
          rw [hdiff_inc, Nat.cast_add, Nat.cast_one]
          by_cases hbv : b = v
          · rw [hbv]
            have heq : degIn G A' v = degIn G A v := by
              dsimp [degIn, A']; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩
            rw [heq]; linarith [Nat.cast_nonneg (α := ℝ) (A₁ \ A).card]
          · have hbC : b ∈ Finset.univ \ A := by
              rw [Finset.mem_sdiff] at hb ⊢
              exact ⟨hb.1, fun h => hb.2 (Finset.mem_erase.mpr ⟨hbv, h⟩)⟩
            have hdrop : degIn G A b - 1 ≤ degIn G A' b := by
              have hsub1 : (A.filter (G.Adj b)).erase v ⊆ A'.filter (G.Adj b) := by
                intro u hu; rw [Finset.mem_erase, Finset.mem_filter] at hu
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu.1, hu.2.1⟩, hu.2.2⟩
              exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub1)
            have hdropR : (degIn G A b : ℝ) - 1 ≤ (degIn G A' b : ℝ) := by
              by_cases h0 : degIn G A b = 0
              · simp [h0]; linarith [Nat.cast_nonneg (α := ℝ) (degIn G A' b)]
              · have hsub := Nat.cast_sub (R := ℝ) (show 1 ≤ degIn G A b by omega)
                rw [Nat.cast_one] at hsub
                have hR : ((degIn G A b - 1 : ℕ) : ℝ) ≤ (degIn G A' b : ℝ) := by exact_mod_cast hdrop
                linarith
            linarith [hdB b hbC]
        exact ih A' hA'_sub (by omega) (by omega) hdA' hdB'
  obtain ⟨A₂, hA2_sub, hA2_lo, hA2_degA, hA2_degB, hA2_max⟩ :=
    hphase2 (A₁.card - n) A₁ Subset.rfl hA1_lo rfl hA1_degA
      (fun b hb => by
        rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, sub_zero]
        have h1 : (thresh : ℝ) ≤ (degIn G A₁ b : ℝ) := by exact_mod_cast hA1_degB b hb
        nlinarith)
  have hA2_hi : (A₂.card : ℝ) ≤ (1 + 32 * ε) * (n : ℝ) := by
    have h1 : (A₂.card : ℝ) ≤ (A₁.card : ℝ) := by exact_mod_cast Finset.card_le_card hA2_sub
    nlinarith
  have hdiff_A12 : ((A₁ \ A₂).card : ℝ) ≤ 10 * ε * (n : ℝ) := by
    rw [Finset.card_sdiff_of_subset hA2_sub, Nat.cast_sub (Finset.card_le_card hA2_sub)]
    have hloR : (n : ℝ) ≤ (A₂.card : ℝ) := by exact_mod_cast hA2_lo
    linarith
  have hcross_ge : (1 - 56 * ε) * (n : ℝ) ^ 2 ≤ (dirEdges G A₂ (Finset.univ \ A₂) : ℝ) := by
    have h1 : dirEdges G A₂ A₂ + dirEdges G A₂ (Finset.univ \ A₂) = A₂.card * (n + 1) := by
      rw [← dirEdges_union_right G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _),
        dirEdges_univ_right]; simp [hreg]
    have h2 : dirEdges G A₂ A₂ ≤ dirEdges G A₁ A₁ := dirEdges_mono G hA2_sub hA2_sub
    have h1R : (dirEdges G A₂ A₂ : ℝ) + (dirEdges G A₂ (Finset.univ \ A₂) : ℝ) =
        (A₂.card : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h1
    have h2R : (dirEdges G A₂ A₂ : ℝ) ≤ (dirEdges G A₁ A₁ : ℝ) := by exact_mod_cast h2
    have hloR : (n : ℝ) ≤ (A₂.card : ℝ) := by exact_mod_cast hA2_lo
    nlinarith
  refine ⟨A₂, hA2_lo, hA2_hi, hcross_ge, ?_, ?_, hA2_max⟩
  · intro a ha
    have h1 : (thresh : ℝ) ≤ (degIn G (Finset.univ \ A₂) a : ℝ) := by exact_mod_cast hA2_degA a ha
    nlinarith
  · intro b hb
    have h1 := hA2_degB b hb
    nlinarith

/-- **Lemma `lem:casesdirac` (Krivelevich–Lee–Sudakov 3-way classification for `(n+1)`-regular graphs on `2n` vertices):**
For `0 < ε ≤ 1 / 1000`, `32 * ε ≤ γ ≤ 1 / 10`, and `n ≥ 10000`, every `(n + 1)`-regular graph `G`
on `Fin (2 * n)` satisfies one of:
- (i) **Bi-dense:** `∀ A B : Finset (Fin (2 * n))`, `A.card = n → B.card = n → ε * n^2 ≤ dirEdges G A B`,
- (ii) **Almost two cliques:** `∃ A`, `n ≤ A.card ≤ (1 + 32 * ε) * n`, `dirEdges G A (univ \ A) ≤ 24 * ε * n^2`,
  and `∀ a ∈ A, 2 * n / 5 ≤ degIn G A a` and `∀ b ∈ univ \ A, 2 * n / 5 ≤ degIn G (univ \ A) b`, or
- (iii) **Almost bipartite:** `∃ A`, `n ≤ A.card ≤ (1 + 32 * ε) * n`, `(1 - 56 * ε) * n^2 ≤ dirEdges G A (univ \ A)`,
  `∀ a ∈ A, (γ / 2) * n ≤ degIn G (univ \ A) a`, `∀ b ∈ univ \ A, (γ / 2) * n ≤ degIn G A b`,
  and `(A.card = n ∨ ∀ a ∈ A, (degIn G A a : ℝ) ≤ γ * n)`. -/
private lemma lem_casesdirac {n : ℕ} (hn : 10000 ≤ n)
    {ε γ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (hγ_lo : 32 * ε ≤ γ) (hγ_hi : γ ≤ 1 / 10)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = n + 1) :
    (∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n → ε * (n : ℝ) ^ 2 ≤ (dirEdges G A B : ℝ)) ∨
    (∃ A : Finset (Fin (2 * n)),
      n ≤ A.card ∧ (A.card : ℝ) ≤ (1 + 32 * ε) * (n : ℝ) ∧
      (dirEdges G A (Finset.univ \ A) : ℝ) ≤ 24 * ε * (n : ℝ) ^ 2 ∧
      (∀ a ∈ A, 2 * n / 5 ≤ degIn G A a) ∧
      (∀ b ∈ Finset.univ \ A, 2 * n / 5 ≤ degIn G (Finset.univ \ A) b)) ∨
    (∃ A : Finset (Fin (2 * n)),
      n ≤ A.card ∧ (A.card : ℝ) ≤ (1 + 32 * ε) * (n : ℝ) ∧
      (1 - 56 * ε) * (n : ℝ) ^ 2 ≤ (dirEdges G A (Finset.univ \ A) : ℝ) ∧
      (∀ a ∈ A, (γ / 2) * (n : ℝ) ≤ (degIn G (Finset.univ \ A) a : ℝ)) ∧
      (∀ b ∈ Finset.univ \ A, (γ / 2) * (n : ℝ) ≤ (degIn G A b : ℝ)) ∧
      (A.card = n ∨ ∀ a ∈ A, (degIn G A a : ℝ) ≤ γ * (n : ℝ))) := by
  by_cases hbidense : ∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n →
      ε * (n : ℝ) ^ 2 ≤ (dirEdges G A B : ℝ)
  · exact Or.inl hbidense
  right
  push Not at hbidense
  obtain ⟨X, Y, hX, hY, hXY_lt⟩ := hbidense
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let c := (X ∩ Y).card
  let Z := Finset.univ \ (X ∪ Y)
  have hZ_card : Z.card = c := by
    have h1 := Finset.card_union_add_card_inter X Y
    have h2 : Z.card + (X ∪ Y).card = 2 * n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : (X ∪ Y).card ≤ 2 * n := by
        calc (X ∪ Y).card ≤ Fintype.card (Fin (2 * n)) := Finset.card_le_univ _
          _ = 2 * n := Fintype.card_fin _
      omega
    omega
  have hc_quad : (c : ℝ) * ((n : ℝ) - (c : ℝ)) < 2 * ε * (n : ℝ) ^ 2 := by
    have h1 : dirEdges G (X ∩ Y) Y ≤ dirEdges G X Y := dirEdges_mono G Finset.inter_subset_left Subset.rfl
    have h2 : dirEdges G (X ∩ Y) X ≤ dirEdges G X Y := by
      rw [dirEdges_symm G (X ∩ Y) X]
      exact dirEdges_mono G Subset.rfl Finset.inter_subset_right
    have h3 : dirEdges G (X ∩ Y) (X ∪ Y) ≤ dirEdges G (X ∩ Y) X + dirEdges G (X ∩ Y) Y := by
      have hsp : X ∪ Y = X ∪ (Y \ X) := (Finset.union_sdiff_self_eq_union).symm
      rw [hsp, dirEdges_union_right G Finset.disjoint_sdiff]
      exact Nat.add_le_add_left (dirEdges_mono G Subset.rfl Finset.sdiff_subset) _
    have h4 : dirEdges G (X ∩ Y) Z + dirEdges G (X ∩ Y) (X ∪ Y) = c * (n + 1) := by
      rw [← dirEdges_union_right G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _),
        dirEdges_univ_right]
      simp [hreg, c]
    have h5 : dirEdges G (X ∩ Y) Z ≤ c * c := by
      simpa [c, hZ_card] using dirEdges_le_mul G (X ∩ Y) Z
    have hnat : c * (n + 1) ≤ c * c + 2 * dirEdges G X Y := by omega
    have hR : (c : ℝ) * ((n : ℝ) + 1) ≤ (c : ℝ) * (c : ℝ) + 2 * (dirEdges G X Y : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hc_le_n : c ≤ n := by
    have : (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hc_dich : (c : ℝ) < 4 * ε * (n : ℝ) ∨ (1 - 4 * ε) * (n : ℝ) < (c : ℝ) := by
    by_contra hmid; push Not at hmid
    have h1 : 4 * ε * (n : ℝ) ≤ (c : ℝ) := hmid.1
    have h2 : 4 * ε * (n : ℝ) ≤ (n : ℝ) - (c : ℝ) := by linarith [hmid.2]
    have hprod : 4 * ε * (n : ℝ) * ((n : ℝ) - 4 * ε * (n : ℝ)) ≤ (c : ℝ) * ((n : ℝ) - (c : ℝ)) := by nlinarith
    have hbig : 2 * ε * (n : ℝ) ^ 2 ≤ 4 * ε * (n : ℝ) * ((n : ℝ) - 4 * ε * (n : ℝ)) := by nlinarith
    linarith
  rcases hc_dich with hc_small | hc_large
  · left
    have hinit_cut : (dirEdges G X (Finset.univ \ X) : ℝ) < 5 * ε * (n : ℝ) ^ 2 := by
      have hdisj : Disjoint (Y \ X) Z := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_union_right X (Finset.mem_sdiff.mp hu1).1)
      have hcov : (Finset.univ \ X) = (Y \ X) ∪ Z := by
        ext u; simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
      rw [hcov, dirEdges_union_right G hdisj]
      have h1 : dirEdges G X (Y \ X) ≤ dirEdges G X Y := dirEdges_mono G Subset.rfl Finset.sdiff_subset
      have h2 : dirEdges G X Z ≤ n * c := by simpa [hX, hZ_card] using dirEdges_le_mul G X Z
      have hR : (dirEdges G X (Y \ X) + dirEdges G X Z : ℝ) ≤ (dirEdges G X Y : ℝ) + (n : ℝ) * (c : ℝ) := by
        exact_mod_cast Nat.add_le_add h1 h2
      push_cast; nlinarith
    exact lem_casesdirac_case2 hn hε0 hε G hreg X hX hinit_cut
  · right
    have hinit_in : (dirEdges G X X + dirEdges G (Finset.univ \ X) (Finset.univ \ X) : ℝ) < 10 * ε * (n : ℝ) ^ 2 := by
      have hX_in : (dirEdges G X X : ℝ) < 5 * ε * (n : ℝ) ^ 2 := by
        have hsp : X = (X ∩ Y) ∪ (X \ Y) := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (X ∩ Y) (X \ Y) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hsplit : dirEdges G X X = dirEdges G X (X ∩ Y) + dirEdges G X (X \ Y) := by
          calc dirEdges G X X = dirEdges G X ((X ∩ Y) ∪ (X \ Y)) := congrArg (dirEdges G X) hsp
            _ = dirEdges G X (X ∩ Y) + dirEdges G X (X \ Y) := dirEdges_union_right G hdisj
        have h1 : dirEdges G X (X ∩ Y) ≤ dirEdges G X Y := dirEdges_mono G Subset.rfl Finset.inter_subset_right
        have h2 : dirEdges G X (X \ Y) ≤ n * (n - c) := by
          have hsd := Finset.card_sdiff_add_card_inter X Y
          have : (X \ Y).card = n - c := by omega
          simpa [hX, this] using dirEdges_le_mul G X (X \ Y)
        have hR : (dirEdges G X X : ℝ) ≤ (dirEdges G X Y : ℝ) + (n : ℝ) * ((n : ℝ) - (c : ℝ)) := by
          have hsub : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le_n
          have hnat : dirEdges G X X ≤ dirEdges G X Y + n * (n - c) := by
            rw [hsplit]; exact Nat.add_le_add h1 h2
          have : (dirEdges G X X : ℝ) ≤ (dirEdges G X Y : ℝ) + (n : ℝ) * ((n - c : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rwa [hsub] at this
        nlinarith
      have hsym_in : dirEdges G (Finset.univ \ X) (Finset.univ \ X) = dirEdges G X X := by
        have hC_card : (Finset.univ \ X).card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hX]; omega
        have h1 : dirEdges G X X + dirEdges G X (Finset.univ \ X) = n * (n + 1) := by
          rw [← dirEdges_union_right G Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _),
            dirEdges_univ_right]; simp [hreg, hX]
        have h2 : dirEdges G (Finset.univ \ X) (Finset.univ \ X) + dirEdges G (Finset.univ \ X) X = n * (n + 1) := by
          rw [← dirEdges_union_right G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _),
            dirEdges_univ_right]; simp [hreg, hC_card]
        rw [dirEdges_symm G (Finset.univ \ X) X] at h2; omega
      rw [hsym_in]; linarith
    exact lem_casesdirac_case3 hn hε0 hε hγ_lo hγ_hi G hreg X hX hinit_in

private noncomputable def fkDens {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : ℝ :=
  (dirEdges G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

private noncomputable def fkEnergy {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) : ℝ :=
  ∑ X ∈ P, ∑ Y ∈ P, (X.card : ℝ) * (Y.card : ℝ) * (fkDens G X Y) ^ 2

private lemma lem_FK_refine {V : Type*} [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 < η)
    (P : Finset (Finset V)) (hne : ∀ X ∈ P, X.Nonempty)
    (hpd : (P : Set (Finset V)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (A B : Finset V)
    (hviol : η * (Fintype.card V : ℝ) ^ 2 < |(dirEdges G A B : ℝ) -
      ∑ X ∈ P, ∑ Y ∈ P,
        (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
          (dirEdges G X Y : ℝ)|) :
    ∃ P' : Finset (Finset V),
      P'.card ≤ 4 * P.card ∧
      (∀ U ∈ P', U.Nonempty) ∧
      (P' : Set (Finset V)).PairwiseDisjoint id ∧
      P'.biUnion id = Finset.univ ∧
      fkEnergy G P + η ^ 2 * (Fintype.card V : ℝ) ^ 2 < fkEnergy G P' := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hV
  let cells (X : Finset V) : Finset (Finset V) :=
    ({X ∩ A ∩ B, (X ∩ A) \ B, (X \ A) ∩ B, (X \ A) \ B} : Finset (Finset V)).filter Finset.Nonempty
  have hcells_card : ∀ X, (cells X).card ≤ 4 := fun X => by
    calc (cells X).card ≤ ({X ∩ A ∩ B, (X ∩ A) \ B, (X \ A) ∩ B, (X \ A) \ B} : Finset (Finset V)).card :=
          Finset.card_filter_le _ _
      _ ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
  have hcells_sub : ∀ X U, U ∈ cells X → U ⊆ X := fun X U hU => by
    have hmem := (Finset.mem_filter.mp hU).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Finset.inter_subset_left.trans Finset.inter_subset_left
    · exact Finset.sdiff_subset.trans Finset.inter_subset_left
    · exact Finset.inter_subset_left.trans Finset.sdiff_subset
    · exact Finset.sdiff_subset.trans Finset.sdiff_subset
  have hcells_pd : ∀ X, (cells X : Set (Finset V)).PairwiseDisjoint id := fun X => by
    intro U hU W hW hneUW
    have hU' := (Finset.mem_filter.mp hU).1
    have hW' := (Finset.mem_filter.mp hW).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU' hW'
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvU hvW
    simp only [id_eq] at hvU hvW
    rcases hU' with rfl | rfl | rfl | rfl <;> rcases hW' with rfl | rfl | rfl | rfl
    all_goals try exact hneUW rfl
    all_goals simp only [Finset.mem_inter, Finset.mem_sdiff] at hvU hvW; tauto
  have hcells_union : ∀ X, (cells X).biUnion id = X := fun X => by
    ext v
    simp only [Finset.mem_biUnion, id_eq, cells, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨U, ⟨rfl | rfl | rfl | rfl, _⟩, hv⟩ <;>
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hv <;> tauto
    · intro hvX
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B
      · exact ⟨X ∩ A ∩ B, ⟨Or.inl rfl, ⟨v, by simp [hvX, hvA, hvB]⟩⟩, by simp [hvX, hvA, hvB]⟩
      · exact ⟨(X ∩ A) \ B, ⟨Or.inr (Or.inl rfl), ⟨v, by simp [hvX, hvA, hvB]⟩⟩, by simp [hvX, hvA, hvB]⟩
      · exact ⟨(X \ A) ∩ B, ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨v, by simp [hvX, hvA, hvB]⟩⟩, by simp [hvX, hvA, hvB]⟩
      · exact ⟨(X \ A) \ B, ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨v, by simp [hvX, hvA, hvB]⟩⟩, by simp [hvX, hvA, hvB]⟩
  let P' : Finset (Finset V) := P.biUnion cells
  have hP'_card : P'.card ≤ 4 * P.card := by
    calc P'.card ≤ ∑ X ∈ P, (cells X).card := Finset.card_biUnion_le
      _ ≤ ∑ _X ∈ P, 4 := Finset.sum_le_sum fun X _ => hcells_card X
      _ = 4 * P.card := by simp [mul_comm]
  have hP'_ne : ∀ U ∈ P', U.Nonempty := fun U hU => by
    rcases Finset.mem_biUnion.mp hU with ⟨X, _, hUX⟩
    exact (Finset.mem_filter.mp hUX).2
  have hP'_pd : (P' : Set (Finset V)).PairwiseDisjoint id := by
    intro U hU W hW hneUW
    rcases Finset.mem_biUnion.mp hU with ⟨X, hX, hUX⟩
    rcases Finset.mem_biUnion.mp hW with ⟨Y, hY, hWY⟩
    by_cases hXY : X = Y
    · subst hXY; exact hcells_pd X hUX hWY hneUW
    · exact (hpd hX hY hXY).mono (hcells_sub X U hUX) (hcells_sub Y W hWY)
  have hP'_cov : P'.biUnion id = Finset.univ := by
    rw [← hcov]
    ext v
    simp only [P', Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨U, ⟨X, hX, hUX⟩, hvU⟩
      exact ⟨X, hX, hcells_sub X U hUX hvU⟩
    · rintro ⟨X, hX, hvX⟩
      have hv' : v ∈ (cells X).biUnion id := by rw [hcells_union X]; exact hvX
      rcases Finset.mem_biUnion.mp hv' with ⟨U, hUX, hvU⟩
      exact ⟨U, ⟨X, hX, hUX⟩, hvU⟩
  have hcells_disj : (P : Set (Finset V)).PairwiseDisjoint cells := by
    intro X hX Y hY hXY
    rw [Function.onFun, Finset.disjoint_left]
    intro U hUX hUY
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hUX).2
    exact Finset.disjoint_left.mp (hpd hX hY hXY) (hcells_sub X U hUX hv) (hcells_sub Y U hUY hv)
  have hsum_P' : ∀ (f : Finset V → ℝ), ∑ U ∈ P', f U = ∑ X ∈ P, ∑ U ∈ cells X, f U :=
    fun f => Finset.sum_biUnion hcells_disj
  have hdir_cells_left : ∀ X Y : Finset V, dirEdges G X Y = ∑ U ∈ cells X, dirEdges G U Y := by
    intro X Y
    conv_lhs => rw [← hcells_union X]
    dsimp [dirEdges]
    exact Finset.sum_biUnion (hcells_pd X)
  have hdir_cells_right : ∀ X Y : Finset V, dirEdges G X Y = ∑ W ∈ cells Y, dirEdges G X W := by
    intro X Y; rw [dirEdges_symm, hdir_cells_left Y X]
    exact Finset.sum_congr rfl fun W _ => dirEdges_symm G W X
  have horth : ∀ X ∈ P, ∀ Y ∈ P,
      (∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W) ^ 2) -
        (X.card : ℝ) * (Y.card : ℝ) * (fkDens G X Y) ^ 2 =
      ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W - fkDens G X Y) ^ 2 := by
    intro X hX Y hY
    have hcardX : ∑ U ∈ cells X, (U.card : ℝ) = (X.card : ℝ) := by
      have hnat : ∑ U ∈ cells X, U.card = X.card := by
        simpa [id_eq] using (Finset.card_biUnion (hcells_pd X)).symm.trans (congrArg Finset.card (hcells_union X))
      exact_mod_cast hnat
    have hcardY : ∑ W ∈ cells Y, (W.card : ℝ) = (Y.card : ℝ) := by
      have hnat : ∑ W ∈ cells Y, W.card = Y.card := by
        simpa [id_eq] using (Finset.card_biUnion (hcells_pd Y)).symm.trans (congrArg Finset.card (hcells_union Y))
      exact_mod_cast hnat
    have hsum_UW : ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) := by
      calc ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ)
          = ∑ U ∈ cells X, (U.card : ℝ) * ∑ W ∈ cells Y, (W.card : ℝ) :=
            Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ U ∈ cells X, (U.card : ℝ)) * (Y.card : ℝ) := by rw [hcardY, ← Finset.sum_mul]
        _ = (X.card : ℝ) * (Y.card : ℝ) := by rw [hcardX]
    have hsum_dir : ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * fkDens G U W =
        (X.card : ℝ) * (Y.card : ℝ) * fkDens G X Y := by
      have hLHS : ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * fkDens G U W =
          ∑ U ∈ cells X, ∑ W ∈ cells Y, (dirEdges G U W : ℝ) := by
        refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW => ?_
        have hUp : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hU).2)
        have hWp : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hW).2)
        dsimp [fkDens]; exact mul_div_cancel₀ _ (mul_pos hUp hWp).ne'
      have hRHS : (X.card : ℝ) * (Y.card : ℝ) * fkDens G X Y = (dirEdges G X Y : ℝ) := by
        have hXp : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne X hX))
        have hYp : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne Y hY))
        dsimp [fkDens]; exact mul_div_cancel₀ _ (mul_pos hXp hYp).ne'
      rw [hLHS, hRHS]
      have hnat : dirEdges G X Y = ∑ U ∈ cells X, ∑ W ∈ cells Y, dirEdges G U W := by
        rw [hdir_cells_left X Y]
        exact Finset.sum_congr rfl fun U _ => hdir_cells_right U Y
      exact_mod_cast hnat.symm
    have hexpand : ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W - fkDens G X Y) ^ 2 =
        (∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W) ^ 2) -
        2 * fkDens G X Y * (∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * fkDens G U W) +
        (fkDens G X Y) ^ 2 * (∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ)) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun W _ => by ring
    rw [hexpand, hsum_dir, hsum_UW]; ring
  have henergy_diff : fkEnergy G P' - fkEnergy G P =
      ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cells X, ∑ W ∈ cells Y,
        (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W - fkDens G X Y) ^ 2 := by
    dsimp [fkEnergy]
    rw [hsum_P']
    have hswap : ∑ X ∈ P, ∑ U ∈ cells X, ∑ W ∈ P', (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W) ^ 2 =
        ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W) ^ 2 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      trans (∑ U ∈ cells X, ∑ Y ∈ P, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W) ^ 2)
      · exact Finset.sum_congr rfl fun U _ => hsum_P' _
      · exact Finset.sum_comm
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Y hY => horth X hX Y hY
  let cellsA (X : Finset V) := (cells X).filter fun U => U ⊆ A
  let cellsB (Y : Finset V) := (cells Y).filter fun W => W ⊆ B
  have hcellsA_union : ∀ X, (cellsA X).biUnion id = A ∩ X := fun X => by
    ext v
    simp only [cellsA, Finset.mem_biUnion, Finset.mem_filter, id_eq, Finset.mem_inter]
    constructor
    · rintro ⟨U, ⟨hUX, hUA⟩, hvU⟩; exact ⟨hUA hvU, hcells_sub X U hUX hvU⟩
    · rintro ⟨hvA, hvX⟩
      by_cases hvB : v ∈ B
      · refine ⟨X ∩ A ∩ B, ⟨?_, Finset.inter_subset_left.trans Finset.inter_subset_right⟩, by simp [hvX, hvA, hvB]⟩
        exact Finset.mem_filter.mpr ⟨by simp, ⟨v, by simp [hvX, hvA, hvB]⟩⟩
      · refine ⟨(X ∩ A) \ B, ⟨?_, Finset.sdiff_subset.trans Finset.inter_subset_right⟩, by simp [hvX, hvA, hvB]⟩
        exact Finset.mem_filter.mpr ⟨by simp, ⟨v, by simp [hvX, hvA, hvB]⟩⟩
  have hcellsB_union : ∀ Y, (cellsB Y).biUnion id = B ∩ Y := fun Y => by
    ext v
    simp only [cellsB, Finset.mem_biUnion, Finset.mem_filter, id_eq, Finset.mem_inter]
    constructor
    · rintro ⟨W, ⟨hWY, hWB⟩, hvW⟩; exact ⟨hWB hvW, hcells_sub Y W hWY hvW⟩
    · rintro ⟨hvB, hvY⟩
      by_cases hvA : v ∈ A
      · refine ⟨Y ∩ A ∩ B, ⟨?_, Finset.inter_subset_right⟩, by simp [hvY, hvA, hvB]⟩
        exact Finset.mem_filter.mpr ⟨by simp, ⟨v, by simp [hvY, hvA, hvB]⟩⟩
      · refine ⟨(Y \ A) ∩ B, ⟨?_, Finset.inter_subset_right⟩, by simp [hvY, hvA, hvB]⟩
        exact Finset.mem_filter.mpr ⟨by simp, ⟨v, by simp [hvY, hvA, hvB]⟩⟩
  let err : ℝ := (dirEdges G A B : ℝ) -
    ∑ X ∈ P, ∑ Y ∈ P,
      (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) * (dirEdges G X Y : ℝ)
  have herr_eq : err = ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y,
      (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W - fkDens G X Y) := by
    have hA_part : A = P.biUnion fun X => A ∩ X := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hvA
        have : v ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ v
        rcases Finset.mem_biUnion.mp this with ⟨X, hX, hvX⟩
        exact ⟨X, hX, hvA, hvX⟩
      · rintro ⟨_, _, hvA, _⟩; exact hvA
    have hB_part : B = P.biUnion fun Y => B ∩ Y := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hvB
        have : v ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ v
        rcases Finset.mem_biUnion.mp this with ⟨Y, hY, hvY⟩
        exact ⟨Y, hY, hvB, hvY⟩
      · rintro ⟨_, _, hvB, _⟩; exact hvB
    have hdir_AB : (dirEdges G A B : ℝ) = ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y,
        (U.card : ℝ) * (W.card : ℝ) * fkDens G U W := by
      have hnat : dirEdges G A B = ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, dirEdges G U W := by
        have hpdA : (P : Set (Finset V)).PairwiseDisjoint (fun X => A ∩ X) := fun X hX Y hY hXY =>
          (hpd hX hY hXY).mono Finset.inter_subset_right Finset.inter_subset_right
        have hpdB : (P : Set (Finset V)).PairwiseDisjoint (fun Y => B ∩ Y) := fun X hX Y hY hXY =>
          (hpd hX hY hXY).mono Finset.inter_subset_right Finset.inter_subset_right
        conv_lhs => rw [hA_part]
        rw [show dirEdges G (P.biUnion fun X => A ∩ X) B = ∑ X ∈ P, dirEdges G (A ∩ X) B from
          Finset.sum_biUnion hpdA]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [dirEdges_symm, hB_part, show dirEdges G (P.biUnion fun Y => B ∩ Y) (A ∩ X) =
          ∑ Y ∈ P, dirEdges G (B ∩ Y) (A ∩ X) from Finset.sum_biUnion hpdB]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [dirEdges_symm, ← hcellsA_union X, show dirEdges G ((cellsA X).biUnion id) (B ∩ Y) =
          ∑ U ∈ cellsA X, dirEdges G U (B ∩ Y) from
            Finset.sum_biUnion ((hcells_pd X).subset (Finset.filter_subset _ _))]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [dirEdges_symm, ← hcellsB_union Y, show dirEdges G ((cellsB Y).biUnion id) U =
          ∑ W ∈ cellsB Y, dirEdges G W U from
            Finset.sum_biUnion ((hcells_pd Y).subset (Finset.filter_subset _ _))]
        exact Finset.sum_congr rfl fun W _ => dirEdges_symm G W U
      rw [hnat]; push_cast
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
        Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW => ?_
      have hUp : (0 : ℝ) < (U.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2)
      have hWp : (0 : ℝ) < (W.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).2)
      dsimp [fkDens]; exact (mul_div_cancel₀ _ (mul_pos hUp hWp).ne').symm
    have happrox : ∑ X ∈ P, ∑ Y ∈ P,
        (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) * (dirEdges G X Y : ℝ) =
        ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, (U.card : ℝ) * (W.card : ℝ) * fkDens G X Y := by
      refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
      have hAX : (A ∩ X).card = ∑ U ∈ cellsA X, U.card := by
        simpa [id_eq] using (congrArg Finset.card (hcellsA_union X)).symm.trans
          (Finset.card_biUnion ((hcells_pd X).subset (Finset.filter_subset _ _)))
      have hBY : (B ∩ Y).card = ∑ W ∈ cellsB Y, W.card := by
        simpa [id_eq] using (congrArg Finset.card (hcellsB_union Y)).symm.trans
          (Finset.card_biUnion ((hcells_pd Y).subset (Finset.filter_subset _ _)))
      have hAXR : ((A ∩ X).card : ℝ) = ∑ U ∈ cellsA X, (U.card : ℝ) := by exact_mod_cast hAX
      have hBYR : ((B ∩ Y).card : ℝ) = ∑ W ∈ cellsB Y, (W.card : ℝ) := by exact_mod_cast hBY
      calc (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) * (dirEdges G X Y : ℝ)
          = ((A ∩ X).card : ℝ) * ((B ∩ Y).card : ℝ) * fkDens G X Y := by
            dsimp [fkDens]; ring
        _ = (∑ U ∈ cellsA X, (U.card : ℝ)) * (∑ W ∈ cellsB Y, (W.card : ℝ)) * fkDens G X Y := by rw [hAXR, hBYR]
        _ = ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, (U.card : ℝ) * (W.card : ℝ) * fkDens G X Y := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    dsimp [err]; rw [hdir_AB, happrox, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun W _ => by ring
  let I : Finset ((Finset V × Finset V) × (Finset V × Finset V)) :=
    (P ×ˢ P).biUnion fun XY => (cellsA XY.1 ×ˢ cellsB XY.2).image fun UW => (XY, UW)
  have hsum_I : ∀ (f : (Finset V × Finset V) × (Finset V × Finset V) → ℝ),
      ∑ q ∈ I, f q = ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, f ((X, Y), (U, W)) := by
    intro f
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.sum_product]
    · intro p₁ _ p₂ _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨_, _, heq⟩
      exact hne' (congrArg Prod.fst heq).symm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun q => Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)))
    (fun q => Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) * (fkDens G q.2.1 q.2.2 - fkDens G q.1.1 q.1.2))
  have hLHS_CS : ∑ q ∈ I, Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) *
      (Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) * (fkDens G q.2.1 q.2.2 - fkDens G q.1.1 q.1.2)) = err := by
    rw [hsum_I, herr_eq]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
      Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun W _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hW_sum : ∑ q ∈ I, (Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ))) ^ 2 ≤ N ^ 2 := by
    rw [hsum_I]
    calc ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, (Real.sqrt ((U.card : ℝ) * (W.card : ℝ))) ^ 2
        = ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, (U.card : ℝ) * (W.card : ℝ) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ ∑ X ∈ P, ∑ Y ∈ P, ∑ U ∈ cells X, ∑ W ∈ cells Y, (U.card : ℝ) * (W.card : ℝ) := by
          refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) |>.trans
              (Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = ∑ X ∈ P, ∑ Y ∈ P, (X.card : ℝ) * (Y.card : ℝ) := by
          refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
          have hX : ∑ U ∈ cells X, (U.card : ℝ) = (X.card : ℝ) := by
            have hnat : ∑ U ∈ cells X, U.card = X.card := by
              simpa [id_eq] using (Finset.card_biUnion (hcells_pd X)).symm.trans (congrArg Finset.card (hcells_union X))
            exact_mod_cast hnat
          have hY : ∑ W ∈ cells Y, (W.card : ℝ) = (Y.card : ℝ) := by
            have hnat : ∑ W ∈ cells Y, W.card = Y.card := by
              simpa [id_eq] using (Finset.card_biUnion (hcells_pd Y)).symm.trans (congrArg Finset.card (hcells_union Y))
            exact_mod_cast hnat
          rw [← hX, ← hY, Finset.sum_mul]
          exact Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
      _ = N ^ 2 := by
          have hsum_card : ∑ X ∈ P, (X.card : ℝ) = N := by
            have hnat : ∑ X ∈ P, X.card = Fintype.card V := by
              simpa [id_eq] using (Finset.card_biUnion hpd).symm.trans (by rw [hcov, Finset.card_univ])
            dsimp [N]; exact_mod_cast hnat
          rw [← hsum_card, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun X _ => (Finset.mul_sum _ _ _).symm
  have hE_sum : ∑ q ∈ I, (Real.sqrt ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) *
      (fkDens G q.2.1 q.2.2 - fkDens G q.1.1 q.1.2)) ^ 2 ≤ fkEnergy G P' - fkEnergy G P := by
    rw [hsum_I, henergy_diff]
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    have h1 : ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y,
          (Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) * (fkDens G U W - fkDens G X Y)) ^ 2 =
        ∑ U ∈ cellsA X, ∑ W ∈ cellsB Y, (U.card : ℝ) * (W.card : ℝ) * (fkDens G U W - fkDens G X Y) ^ 2 := by
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun W _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rw [h1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))).trans
      (Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  rw [hLHS_CS] at hCS
  have herr_sq : (η * N ^ 2) ^ 2 < err ^ 2 := by
    have h1 : η * N ^ 2 < |err| := hviol
    have hpos : 0 < η * N ^ 2 := mul_pos hη (sq_pos_of_pos hN_pos)
    have h2 : (η * N ^ 2) ^ 2 < |err| ^ 2 := by nlinarith [abs_nonneg err]
    rwa [sq_abs] at h2
  have hprod_le : err ^ 2 ≤ N ^ 2 * (fkEnergy G P' - fkEnergy G P) :=
    hCS.trans (mul_le_mul hW_sum hE_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg N))
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
  have hinc : η ^ 2 * N ^ 2 < fkEnergy G P' - fkEnergy G P := by
    have : N ^ 2 * (η ^ 2 * N ^ 2) < N ^ 2 * (fkEnergy G P' - fkEnergy G P) := by nlinarith
    exact lt_of_mul_lt_mul_left this (le_of_lt hN2_pos)
  exact ⟨P', hP'_card, hP'_ne, hP'_pd, hP'_cov, by dsimp [N] at hinc; linarith⟩

/-- **Lemma `lem:FK` (Frieze–Kannan Weak Regularity via `L²` Energy Increment):**
For any graph `G` on `V` (`0 < Fintype.card V`) and any `η > 0`, there exists a partition `P`
of `V` into at most `4 ^ (Nat.floor (1 / η ^ 2) + 1)` nonempty pairwise-disjoint subsets covering
`Finset.univ` such that for ALL `A, B : Finset V`,
`|dirEdges G A B - ∑ X ∈ P, ∑ Y ∈ P, (|A ∩ X| / |X|) · (|B ∩ Y| / |Y|) · dirEdges G X Y| ≤ η · |V|^2`. -/
private lemma lem_FK {V : Type*} [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 < η) :
    ∃ P : Finset (Finset V),
      P.card ≤ 4 ^ (Nat.floor (1 / η ^ 2) + 1) ∧
      (∀ X ∈ P, X.Nonempty) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ ∧
      ∀ A B : Finset V,
        |(dirEdges G A B : ℝ) -
          ∑ X ∈ P, ∑ Y ∈ P,
            (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
              (dirEdges G X Y : ℝ)| ≤ η * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hV
  have henergy_le : ∀ P : Finset (Finset V), (∀ X ∈ P, X.Nonempty) →
      (P : Set (Finset V)).PairwiseDisjoint id → P.biUnion id = Finset.univ →
      fkEnergy G P ≤ N ^ 2 := by
    intro P hne hpd hcov
    have hsum_card : ∑ X ∈ P, (X.card : ℝ) = N := by
      have hnat : ∑ X ∈ P, X.card = Fintype.card V := by
        simpa [id_eq] using (Finset.card_biUnion hpd).symm.trans (by rw [hcov, Finset.card_univ])
      dsimp [N]; exact_mod_cast hnat
    calc fkEnergy G P
        ≤ ∑ X ∈ P, ∑ Y ∈ P, (X.card : ℝ) * (Y.card : ℝ) := by
          refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => ?_
          have hXp : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne X hX))
          have hYp : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne Y hY))
          have hd_le1 : fkDens G X Y ≤ 1 := by
            dsimp [fkDens]; rw [div_le_one (mul_pos hXp hYp)]
            exact_mod_cast dirEdges_le_mul G X Y
          have hd_nn : 0 ≤ fkDens G X Y := by dsimp [fkDens]; positivity
          have hd_sq : (fkDens G X Y) ^ 2 ≤ 1 := by nlinarith
          nlinarith [mul_pos hXp hYp]
      _ = (∑ X ∈ P, (X.card : ℝ)) * (∑ Y ∈ P, (Y.card : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun X _ => (Finset.mul_sum _ _ _).symm
      _ = N ^ 2 := by rw [hsum_card, sq]
  let K : ℕ := Nat.floor (1 / η ^ 2) + 1
  have hK_gt : (1 : ℝ) / η ^ 2 < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
  have hloop : ∀ (rem : ℕ) (P : Finset (Finset V)),
      P.card ≤ 4 ^ (K - rem) →
      (∀ X ∈ P, X.Nonempty) →
      (P : Set (Finset V)).PairwiseDisjoint id →
      P.biUnion id = Finset.univ →
      ((K - rem : ℕ) : ℝ) * (η ^ 2 * N ^ 2) ≤ fkEnergy G P →
      rem ≤ K →
      ∃ P' : Finset (Finset V),
        P'.card ≤ 4 ^ K ∧
        (∀ X ∈ P', X.Nonempty) ∧
        (P' : Set (Finset V)).PairwiseDisjoint id ∧
        P'.biUnion id = Finset.univ ∧
        ∀ A B : Finset V,
          |(dirEdges G A B : ℝ) -
            ∑ X ∈ P', ∑ Y ∈ P',
              (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
                (dirEdges G X Y : ℝ)| ≤ η * N ^ 2 := by
    intro rem
    induction rem with
    | zero =>
      intro P hPcard hne hpd hcov hE _
      have hle := henergy_le P hne hpd hcov
      have hgt : N ^ 2 < ((K : ℝ) * (η ^ 2 * N ^ 2)) := by
        have h1 : 1 < (K : ℝ) * η ^ 2 := by
          have := (div_lt_iff₀ (by positivity : 0 < η ^ 2)).mp hK_gt; linarith
        nlinarith [sq_pos_of_pos hN_pos]
      simp only [Nat.sub_zero] at hE
      linarith
    | succ r ih =>
      intro P hPcard hne hpd hcov hE hrK
      by_cases hgood : ∀ A B : Finset V,
          |(dirEdges G A B : ℝ) -
            ∑ X ∈ P, ∑ Y ∈ P,
              (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
                (dirEdges G X Y : ℝ)| ≤ η * N ^ 2
      · exact ⟨P, hPcard.trans (Nat.pow_le_pow_right (by omega) (by omega)), hne, hpd, hcov, hgood⟩
      · push Not at hgood
        obtain ⟨A, B, hviol⟩ := hgood
        obtain ⟨P', hP'c, hP'ne, hP'pd, hP'cov, hP'E⟩ := lem_FK_refine hV G hη P hne hpd hcov A B hviol
        have hsub_eq : K - r = (K - (r + 1)) + 1 := by omega
        have hcard' : P'.card ≤ 4 ^ (K - r) := by
          rw [hsub_eq, pow_succ, mul_comm]; exact hP'c.trans (Nat.mul_le_mul_left 4 hPcard)
        have hE' : ((K - r : ℕ) : ℝ) * (η ^ 2 * N ^ 2) ≤ fkEnergy G P' := by
          rw [hsub_eq, Nat.cast_add, Nat.cast_one]; dsimp [N] at hP'E ⊢; linarith
        exact ih P' hcard' hP'ne hP'pd hP'cov hE' (by omega)
  have hP0_ne : ∀ X ∈ ({Finset.univ} : Finset (Finset V)), X.Nonempty := fun X hX => by
    rw [Finset.mem_singleton.mp hX]; exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV)
  have hP0_pd : (({Finset.univ} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    simp
  have hP0_cov : ({Finset.univ} : Finset (Finset V)).biUnion id = Finset.univ := by simp
  have hP0_E : (0 : ℝ) ≤ fkEnergy G {Finset.univ} := by
    dsimp [fkEnergy]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  exact hloop K {Finset.univ} (by simp) hP0_ne hP0_pd hP0_cov (by simpa using hP0_E) le_rfl

end Hamiltonicity

/-!
## Part 3: Structural Hamiltonicity & Matching Lemmas for Cases 2 & 3
- `isPath_glue_shared`, `isCycle_glue_two_paths` (clean path/cycle gluing primitives)
- `exists_hamPath_almost_clique`, `lem_twocliqueshamilton`
- `lem_xmatch` (elementary `dirEdges` matching bound, zero König's theorem)
- `lem_bipartitehamilton` (single-path inductive absorption of matching `M`, `L_A`, `L_B` + `lem_hamconnectedbipartite`)
- `lem_balancedcutbigmatching`
-/

section Structural

variable {V : Type*}

/-- Gluing two simple paths `P` (from `a` to `c`) and `Q` (from `c` to `b`) whose ONLY shared
vertex is `c`: `P.dropLast ++ Q` is a simple path from `a` to `b` on `V(P) ∪ V(Q)`. -/
private lemma isPath_glue_shared {G : SimpleGraph V} {P Q : List V} {a b c : V}
    (hP : IsPath G P) (hQ : IsPath G Q) (hP1 : 1 ≤ P.length) (hQ1 : 1 ≤ Q.length)
    (hP0 : P[0]'(by omega) = a) (hPL : P[P.length - 1]'(by omega) = c)
    (hQ0 : Q[0]'(by omega) = c) (hQL : Q[Q.length - 1]'(by omega) = b)
    (hinter : ∀ v, v ∈ P → v ∈ Q → v = c) :
    let R := P.dropLast ++ Q
    IsPath G R ∧ 1 ≤ R.length ∧
      (∀ v, v ∈ R ↔ v ∈ P ∨ v ∈ Q) ∧
      R[0]'(by rw [List.length_append]; omega) = a ∧
      R[R.length - 1]'(by rw [List.length_append]; omega) = b := by
  intro R
  have hdl_eq : P.dropLast = P.take (P.length - 1) := List.dropLast_eq_take
  have hdl_len : P.dropLast.length = P.length - 1 := List.length_dropLast
  have hRlen : R.length = (P.length - 1) + Q.length := by dsimp [R]; rw [List.length_append, hdl_len]
  have hc_not_dl : c ∉ P.dropLast := by
    intro hc
    rw [hdl_eq] at hc
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hc
    rw [List.length_take] at hi
    rw [List.getElem_take] at hget
    have hi_lt : i < P.length - 1 := by omega
    have hinj := (List.Nodup.getElem_inj_iff hP.1).mp (hget.trans hPL.symm)
    omega
  have hdl_mem : ∀ v, v ∈ P.dropLast ↔ v ∈ P ∧ v ≠ c := by
    intro v
    constructor
    · intro hv
      refine ⟨List.mem_of_mem_dropLast hv, ?_⟩
      rintro rfl; exact hc_not_dl hv
    · rintro ⟨hvP, hvc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvP
      have hne : i ≠ P.length - 1 := by rintro rfl; exact hvc hPL
      rw [hdl_eq]
      exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hPdl : IsPath G P.dropLast := by rw [hdl_eq]; exact isPath_take hP (P.length - 1)
  have hdisj : P.dropLast.Disjoint Q := by
    intro v hv1 hv2
    have h1 := (hdl_mem v).mp hv1
    exact h1.2 (hinter v h1.1 hv2)
  have hRP : IsPath G R := by
    refine isPath_append hPdl hQ hdisj ?_
    intro h1 _
    have hget : P.dropLast[P.dropLast.length - 1]'(by omega) = P[P.length - 2]'(by omega) := by
      simp only [hdl_eq, List.getElem_take]; congr 1; rw [List.length_take]; omega
    rw [hget, hQ0, ← hPL]
    have h2 : P.length - 2 + 1 = P.length - 1 := by omega
    simpa [h2] using hP.2 (P.length - 2) (by omega)
  have hRmem : ∀ v, v ∈ R ↔ v ∈ P ∨ v ∈ Q := by
    intro v; dsimp [R]; rw [List.mem_append, hdl_mem]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (hP' | hQ')
      · by_cases hvc : v = c
        · subst hvc; exact Or.inr (hQ0 ▸ List.getElem_mem _)
        · exact Or.inl ⟨hP', hvc⟩
      · exact Or.inr hQ'
  have hR0 : R[0]'(by omega) = a := by
    by_cases h1 : P.length = 1
    · have hdl0 : P.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hac : a = c := by rw [← hP0, ← hPL]; congr 1; omega
      dsimp [R]; simp [hdl0, hQ0, hac]
    · dsimp [R]; rw [List.getElem_append_left (by omega)]
      simp only [hdl_eq, List.getElem_take]; exact hP0
  have hRL : R[R.length - 1]'(by omega) = b := by
    dsimp [R]; rw [List.getElem_append_right (by rw [List.length_append, hdl_len]; omega)]
    have hidx : (P.dropLast ++ Q).length - 1 - P.dropLast.length = Q.length - 1 := by
      rw [List.length_append, hdl_len]; omega
    simp only [hidx]; exact hQL
  exact ⟨hRP, by omega, hRmem, hR0, hRL⟩

/-- Gluing two internally vertex-disjoint paths `P` (from `a` to `b`) and `Q` (from `b` to `a`),
each of length `≥ 2`, with `V(P) ∩ V(Q) = {a, b}`, yields a cycle `P.dropLast ++ Q.dropLast` on `V(P) ∪ V(Q)`. -/
private lemma isCycle_glue_two_paths {G : SimpleGraph V} {P Q : List V} {a b : V}
    (hP : IsPath G P) (hQ : IsPath G Q) (hP2 : 2 ≤ P.length) (hQ2 : 2 ≤ Q.length)
    (hsum5 : 5 ≤ P.length + Q.length)
    (hP0 : P[0]'(by omega) = a) (hPL : P[P.length - 1]'(by omega) = b)
    (hQ0 : Q[0]'(by omega) = b) (hQL : Q[Q.length - 1]'(by omega) = a)
    (hinter : ∀ v, v ∈ P → v ∈ Q → v = a ∨ v = b) :
    let C := P.dropLast ++ Q.dropLast
    IsCycle G C ∧ ∀ v, v ∈ C ↔ v ∈ P ∨ v ∈ Q := by
  intro C
  have hab : a ≠ b := by
    intro h
    have hinj := (List.Nodup.getElem_inj_iff hP.1).mp (hP0.trans (h.trans hPL.symm))
    omega
  have hPdl_eq : P.dropLast = P.take (P.length - 1) := List.dropLast_eq_take
  have hQdl_eq : Q.dropLast = Q.take (Q.length - 1) := List.dropLast_eq_take
  have hPdl_len : P.dropLast.length = P.length - 1 := List.length_dropLast
  have hQdl_len : Q.dropLast.length = Q.length - 1 := List.length_dropLast
  have hPdl_mem : ∀ v, v ∈ P.dropLast ↔ v ∈ P ∧ v ≠ b := by
    intro v
    constructor
    · intro hv
      refine ⟨List.mem_of_mem_dropLast hv, ?_⟩
      rintro rfl
      rw [hPdl_eq] at hv
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
      rw [List.length_take] at hi; rw [List.getElem_take] at hget
      have := (List.Nodup.getElem_inj_iff hP.1).mp (hget.trans hPL.symm); omega
    · rintro ⟨hvP, hvb⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvP
      have hne : i ≠ P.length - 1 := by rintro rfl; exact hvb hPL
      rw [hPdl_eq]; exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hQdl_mem : ∀ v, v ∈ Q.dropLast ↔ v ∈ Q ∧ v ≠ a := by
    intro v
    constructor
    · intro hv
      refine ⟨List.mem_of_mem_dropLast hv, ?_⟩
      rintro rfl
      rw [hQdl_eq] at hv
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
      rw [List.length_take] at hi; rw [List.getElem_take] at hget
      have := (List.Nodup.getElem_inj_iff hQ.1).mp (hget.trans hQL.symm); omega
    · rintro ⟨hvQ, hva⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvQ
      have hne : i ≠ Q.length - 1 := by rintro rfl; exact hva hQL
      rw [hQdl_eq]; exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hPdl : IsPath G P.dropLast := by rw [hPdl_eq]; exact isPath_take hP (P.length - 1)
  have hQdl : IsPath G Q.dropLast := by rw [hQdl_eq]; exact isPath_take hQ (Q.length - 1)
  have hdisj : P.dropLast.Disjoint Q.dropLast := by
    intro v hv1 hv2
    have h1 := (hPdl_mem v).mp hv1
    have h2 := (hQdl_mem v).mp hv2
    rcases hinter v h1.1 h2.1 with rfl | rfl
    · exact h2.2 rfl
    · exact h1.2 rfl
  have hCP : IsPath G C := by
    refine isPath_append hPdl hQdl hdisj ?_
    intro _ _
    have h1 : P.dropLast[P.dropLast.length - 1]'(by omega) = P[P.length - 2]'(by omega) := by
      simp only [hPdl_eq, List.getElem_take]; congr 1; rw [List.length_take]; omega
    have h2 : Q.dropLast[0]'(by omega) = b := by
      simp only [hQdl_eq, List.getElem_take]; exact hQ0
    rw [h1, h2, ← hPL]
    simpa [show P.length - 2 + 1 = P.length - 1 by omega] using hP.2 (P.length - 2) (by omega)
  have hClen : C.length = (P.length - 1) + (Q.length - 1) := by dsimp [C]; rw [List.length_append, hPdl_len, hQdl_len]
  have hC3 : 3 ≤ C.length := by omega
  have hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have h0 : C[0]'(by omega) = a := by
      dsimp [C]; rw [List.getElem_append_left (by omega)]
      simp only [hPdl_eq, List.getElem_take]; exact hP0
    have hL : C[C.length - 1]'(by omega) = Q[Q.length - 2]'(by omega) := by
      dsimp [C]; rw [List.getElem_append_right (by rw [List.length_append, hPdl_len, hQdl_len]; omega)]
      simp only [hQdl_eq, List.getElem_take]; congr 1
      rw [List.length_append, hPdl_len, List.length_take]; omega
    rw [h0, hL, ← hQL]
    simpa [show Q.length - 2 + 1 = Q.length - 1 by omega] using hQ.2 (Q.length - 2) (by omega)
  have hCmem : ∀ v, v ∈ C ↔ v ∈ P ∨ v ∈ Q := by
    intro v; dsimp [C]; rw [List.mem_append, hPdl_mem, hQdl_mem]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (hP' | hQ')
      · by_cases hvb : v = b
        · subst hvb; exact Or.inr ⟨hQ0 ▸ List.getElem_mem _, hab.symm⟩
        · exact Or.inl ⟨hP', hvb⟩
      · by_cases hva : v = a
        · subst hva; exact Or.inl ⟨hP0 ▸ List.getElem_mem _, hab⟩
        · exact Or.inr ⟨hQ', hva⟩
  exact ⟨isCycle_of_isPath hC3 hCP hclose, hCmem⟩

/-- Helper: picking a vertex in `S \ U` when `U.card < S.card`. -/
private lemma exists_mem_sdiff_of_card_lt [DecidableEq V] {S U : Finset V} (h : U.card < S.card) :
    ∃ v ∈ S, v ∉ U := by
  have hne : (S \ U).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter S U
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := U))
    omega)
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩

/-- Helper: picking two distinct vertices in `S \ U` when `U.card + 1 < S.card`. -/
private lemma exists_two_mem_sdiff_of_card_lt [DecidableEq V] {S U : Finset V} (h : U.card + 1 < S.card) :
    ∃ u ∈ S, ∃ w ∈ S, u ∉ U ∧ w ∉ U ∧ u ≠ w := by
  obtain ⟨u, huS, huU⟩ := exists_mem_sdiff_of_card_lt (by omega : U.card < S.card)
  have hcard : (insert u U).card < S.card := by
    have := Finset.card_insert_le u U; omega
  obtain ⟨w, hwS, hwU⟩ := exists_mem_sdiff_of_card_lt hcard
  rw [Finset.mem_insert, not_or] at hwU
  exact ⟨u, huS, w, hwS, huU, hwU.2, Ne.symm hwU.1⟩

/-- Helper: common neighbors of two vertices `u, w` in `S` have size `≥ deg_S(u) + deg_S(w) - |S|`. -/
private lemma card_common_neighbors_ge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u w : V) :
    degIn G S u + degIn G S w ≤ S.card + (S.filter fun v => G.Adj u v ∧ G.Adj w v).card := by
  let Nu := S.filter (G.Adj u)
  let Nw := S.filter (G.Adj w)
  have hinter : Nu ∩ Nw = S.filter fun v => G.Adj u v ∧ G.Adj w v := by
    ext v; simp [Nu, Nw, and_assoc, and_left_comm]
  have hunion : (Nu ∪ Nw).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h := Finset.card_union_add_card_inter Nu Nw
  rw [hinter] at h
  dsimp [degIn, Nu, Nw] at h hunion ⊢
  omega

/-- **Almost-clique Hamiltonian path (`exists_hamPath_almost_clique`):**
In a set `A` of size `≥ 1000` where every vertex has `deg_A ≥ |A| / 5` and at most `|A| / 100`
low-degree vertices have `deg_A < 9 |A| / 10`, there is a Hamiltonian path in `G[A]` between
ANY two distinct vertices `a₁ ≠ a₂ ∈ A`. -/
private lemma exists_hamPath_almost_clique [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} (hA_big : 1000 ≤ A.card)
    (hLA_small : 100 * (A.filter fun v => degIn G A v < 9 * A.card / 10).card ≤ A.card)
    (hmin_deg : ∀ v ∈ A, A.card / 5 ≤ degIn G A v)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) :
    ∃ P : List V, ∃ hP1 : 1 ≤ P.length, IsPath G P ∧ (∀ v, v ∈ P ↔ v ∈ A) ∧
      P[0]'(by omega) = a₁ ∧ P[P.length - 1]'(by omega) = a₂ := by
  let L_A := A.filter fun v => degIn G A v < 9 * A.card / 10
  have hLA_le : 100 * L_A.card ≤ A.card := hLA_small
  let Good := A \ L_A
  have hGood_deg : ∀ v ∈ Good, 9 * A.card / 10 ≤ degIn G A v := by
    intro v hv; rw [Finset.mem_sdiff, Finset.mem_filter] at hv; push Not at hv; exact hv.2 hv.1
  have hGood_sub : Good ⊆ A := Finset.sdiff_subset
  -- Step 1: Build short suffix `P₂` (length 1 or 2) from some `a₂' ∈ Good` to `a₂`, avoiding `a₁`.
  have hex_P2 : ∃ P₂ : List V, ∃ hP₂1 : 1 ≤ P₂.length, IsPath G P₂ ∧ P₂.length ≤ 2 ∧
      (∀ v ∈ P₂, v ∈ A) ∧ a₁ ∉ P₂ ∧
      P₂[0]'(by omega) ∈ Good ∧ P₂[P₂.length - 1]'(by omega) = a₂ := by
    by_cases h2g : a₂ ∈ Good
    · refine ⟨[a₂], by simp, ⟨List.nodup_singleton _, fun _ h => by simp at h⟩, by simp,
        by simp [ha₂], by simp [hne], by simpa using h2g, by simp⟩
    · have hdeg := hmin_deg a₂ ha₂
      have hcard : (L_A ∪ {a₁}).card < (A.filter (G.Adj a₂)).card := by
        have h1 : (L_A ∪ {a₁}).card ≤ L_A.card + 1 := (Finset.card_union_le L_A {a₁}).trans (by simp)
        dsimp [degIn] at hdeg; omega
      obtain ⟨a₂', ha₂'N, ha₂'not⟩ := exists_mem_sdiff_of_card_lt hcard
      rw [Finset.mem_filter] at ha₂'N
      rw [Finset.mem_union, Finset.mem_singleton, not_or] at ha₂'not
      have ha₂'_ne : a₂' ≠ a₂ := (G.ne_of_adj ha₂'N.2).symm
      refine ⟨[a₂', a₂], by simp, ?_, by simp, ?_, ?_,
        Finset.mem_sdiff.mpr ⟨ha₂'N.1, ha₂'not.1⟩, by simp⟩
      · refine ⟨by simp [ha₂'_ne], fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ha₂'N.2.symm
      · intro v hv; simp at hv; rcases hv with rfl | rfl
        · exact ha₂'N.1
        · exact ha₂
      · simp [Ne.symm ha₂'not.2, hne]
  obtain ⟨P₂, hP₂_1, hP₂, hP₂_2, hP₂_A, ha₁_not_P2, hP₂0_G, hP₂L⟩ := hex_P2
  -- Step 2: Build short prefix `P₁₀` (length 1 or 2) from `a₁` to some `a₁' ∈ Good`, disjoint from `P₂`.
  have hex_P10 : ∃ P₁₀ : List V, ∃ hP₁₀1 : 1 ≤ P₁₀.length, IsPath G P₁₀ ∧ P₁₀.length ≤ 2 ∧
      (∀ v ∈ P₁₀, v ∈ A) ∧ P₁₀.Disjoint P₂ ∧
      P₁₀[0]'(by omega) = a₁ ∧ P₁₀[P₁₀.length - 1]'(by omega) ∈ Good := by
    by_cases h1g : a₁ ∈ Good
    · refine ⟨[a₁], by simp, ⟨List.nodup_singleton _, fun _ h => by simp at h⟩, by simp,
        by simp [ha₁], fun v hv1 hv2 => by rw [List.mem_singleton.mp hv1] at hv2; exact ha₁_not_P2 hv2,
        by simp, by simpa using h1g⟩
    · have hdeg := hmin_deg a₁ ha₁
      have hP2c : P₂.toFinset.card ≤ 2 := (List.toFinset_card_le P₂).trans hP₂_2
      have hcard : (L_A ∪ P₂.toFinset).card < (A.filter (G.Adj a₁)).card := by
        have h1 := Finset.card_union_le L_A P₂.toFinset; dsimp [degIn] at hdeg; omega
      obtain ⟨a₁', ha₁'N, ha₁'not⟩ := exists_mem_sdiff_of_card_lt hcard
      rw [Finset.mem_filter] at ha₁'N
      rw [Finset.mem_union, List.mem_toFinset, not_or] at ha₁'not
      have ha₁'_ne : a₁ ≠ a₁' := G.ne_of_adj ha₁'N.2
      refine ⟨[a₁, a₁'], by simp, ?_, by simp, ?_, ?_, by simp, ?_⟩
      · refine ⟨by simp [ha₁'_ne], fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ha₁'N.2
      · intro v hv; simp at hv; rcases hv with rfl | rfl
        · exact ha₁
        · exact ha₁'N.1
      · intro v hv1 hv2; simp at hv1; rcases hv1 with rfl | rfl
        · exact ha₁_not_P2 hv2
        · exact ha₁'not.2 hv2
      · simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_cons_zero]
        exact Finset.mem_sdiff.mpr ⟨ha₁'N.1, ha₁'not.1⟩
  obtain ⟨P₁₀, hP₁₀_1, hP₁₀, hP₁₀_2, hP₁₀_A, hP₁₀_disj, hP₁₀0, hP₁₀L_G⟩ := hex_P10
  -- Step 3: Inductively absorb every `x ∈ L_A \ (P₁₀ ∪ P₂)` into `P₁`!
  let Rem := L_A \ (P₁₀.toFinset ∪ P₂.toFinset)
  have hRem_sub : Rem ⊆ L_A := Finset.sdiff_subset
  have habsorb : ∀ T : Finset V, T ⊆ Rem →
      ∃ P₁ : List V, ∃ hP₁1 : 1 ≤ P₁.length, IsPath G P₁ ∧ P₁.length ≤ 2 + 4 * T.card ∧
        (∀ v ∈ P₁, v ∈ A) ∧ P₁.Disjoint P₂ ∧
        (∀ x ∈ T, x ∈ P₁) ∧
        P₁[0]'(by omega) = a₁ ∧ P₁[P₁.length - 1]'(by omega) ∈ Good := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨P₁₀, hP₁₀_1, hP₁₀, by omega, hP₁₀_A, hP₁₀_disj, by simp, hP₁₀0, hP₁₀L_G⟩
    | @insert x T hxT ih =>
      intro hsub
      have hTsub : T ⊆ Rem := (Finset.subset_insert x T).trans hsub
      have hxRem : x ∈ Rem := hsub (Finset.mem_insert_self x T)
      have hxLA : x ∈ L_A := hRem_sub hxRem
      have hxA : x ∈ A := (Finset.mem_filter.mp hxLA).1
      have hx_not_P2 : x ∉ P₂ := fun h =>
        (Finset.mem_sdiff.mp hxRem).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      obtain ⟨P₁, hP₁_1, hP₁, hP₁_len, hP₁_A, hP₁_disj, hP₁_cov, hP₁0, hP₁L_G⟩ := ih hTsub
      have hTcard : T.card ≤ L_A.card := Finset.card_le_card (hTsub.trans hRem_sub)
      by_cases hxP1 : x ∈ P₁
      · refine ⟨P₁, hP₁_1, hP₁, ?_, hP₁_A, hP₁_disj, ?_, hP₁0, hP₁L_G⟩
        · rw [Finset.card_insert_of_notMem hxT]; omega
        · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact hxP1
          · exact hP₁_cov y hyT
      · -- Append `[z, u, x, w]` onto `P₁`!
        let cur := P₁[P₁.length - 1]'(by omega)
        let Used := P₁.toFinset ∪ P₂.toFinset ∪ L_A
        have hUsed_card : Used.card ≤ P₁.length + 2 + L_A.card := by
          have h1 := Finset.card_union_le (P₁.toFinset ∪ P₂.toFinset) L_A
          have h2 := Finset.card_union_le P₁.toFinset P₂.toFinset
          have h3 := List.toFinset_card_le P₁
          have h4 := List.toFinset_card_le P₂
          dsimp only [Used]; omega
        have hdegx := hmin_deg x hxA
        obtain ⟨u, huN, w, hwN, hu_not, hw_not, huw_ne⟩ :=
          exists_two_mem_sdiff_of_card_lt (S := A.filter (G.Adj x)) (U := Used) (by dsimp [degIn] at hdegx; omega)
        rw [Finset.mem_filter] at huN hwN
        have hu_Good : u ∈ Good := Finset.mem_sdiff.mpr ⟨huN.1, fun h => hu_not (Finset.mem_union_right _ h)⟩
        have hw_Good : w ∈ Good := Finset.mem_sdiff.mpr ⟨hwN.1, fun h => hw_not (Finset.mem_union_right _ h)⟩
        have hcommon := card_common_neighbors_ge G A cur u
        have hdc := hGood_deg cur hP₁L_G
        have hdu := hGood_deg u hu_Good
        let Used2 := Used ∪ {u, w}
        have hUsed2_card : Used2.card ≤ Used.card + 2 := by
          have h1 := Finset.card_union_le Used {u, w}
          have h2 : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
          dsimp only [Used2]; omega
        obtain ⟨z, hzN, hz_not⟩ := exists_mem_sdiff_of_card_lt
          (S := A.filter fun v => G.Adj cur v ∧ G.Adj u v) (U := Used2) (by omega)
        rw [Finset.mem_filter] at hzN
        have hzu : z ≠ u := fun h => hz_not (Finset.mem_union_right _ (by simp [h]))
        have hzw : z ≠ w := fun h => hz_not (Finset.mem_union_right _ (by simp [h]))
        have hzx : z ≠ x := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hxLA)))
        have hux : u ≠ x := (G.ne_of_adj huN.2).symm
        have hwx : w ≠ x := (G.ne_of_adj hwN.2).symm
        let ext4 : List V := [z, u, x, w]
        have hext4_P : IsPath G ext4 := by
          refine ⟨by simp [ext4, hzu, hzx, hzw, hux, huw_ne, hwx.symm], fun i hi => ?_⟩
          have hi3 : i < 3 := by simp [ext4] at hi; omega
          interval_cases i
          · exact hzN.2.2.symm
          · exact huN.2.symm
          · exact hwN.2
        have hdisj_ext : P₁.Disjoint ext4 := by
          intro v hv1 hv2
          have hvU : v ∈ Used := Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hv1))
          simp only [ext4, List.mem_cons, List.mem_nil_iff, or_false] at hv2
          rcases hv2 with rfl | rfl | rfl | rfl
          · exact hz_not (Finset.mem_union_left _ hvU)
          · exact hu_not hvU
          · exact hxP1 hv1
          · exact hw_not hvU
        let P₁' := P₁ ++ ext4
        have hP₁'_P : IsPath G P₁' :=
          isPath_append hP₁ hext4_P hdisj_ext (fun _ _ => hzN.2.1)
        have hP₁'_len : P₁'.length = P₁.length + 4 := by simp [P₁', ext4]
        refine ⟨P₁', by omega, hP₁'_P, by rw [Finset.card_insert_of_notMem hxT]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; rcases List.mem_append.mp hv with h1 | h2
          · exact hP₁_A v h1
          · simp only [ext4, List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact hzN.1
            · exact huN.1
            · exact hxA
            · exact hwN.1
        · intro v hv1 hv2
          rcases List.mem_append.mp hv1 with h1 | h2
          · exact hP₁_disj h1 hv2
          · have hvU : v ∈ Used := Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hv2))
            simp only [ext4, List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact hz_not (Finset.mem_union_left _ hvU)
            · exact hu_not hvU
            · exact hx_not_P2 hv2
            · exact hw_not hvU
        · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact List.mem_append_right P₁ (by simp [ext4])
          · exact List.mem_append_left ext4 (hP₁_cov y hyT)
        · dsimp [P₁']; rw [List.getElem_append_left (by omega)]; exact hP₁0
        · have hlast : P₁'[P₁'.length - 1]'(by omega) = w := by
            dsimp [P₁']; rw [List.getElem_append_right (by rw [List.length_append]; simp [ext4])]
            simp [ext4]
          rw [hlast]; exact hw_Good
  obtain ⟨P₁, hP₁_1, hP₁, hP₁_len, hP₁_A, hP₁_disj, hP₁_cov, hP₁0, hP₁L_G⟩ := habsorb Rem Subset.rfl
  have hRem_card : Rem.card ≤ L_A.card := Finset.card_le_card hRem_sub
  -- Step 4: Connect `c₁ = P₁.last` to `a₂' = P₂[0]` through `Core := (A \ (P₁ ∪ P₂)) ∪ {c₁, a₂'}` via `lem_hamiltonconnected`!
  let c₁ := P₁[P₁.length - 1]'(by omega)
  let a₂' := P₂[0]'(by omega)
  have hc1_ne_a2' : c₁ ≠ a₂' := by
    intro h
    have h1 : c₁ ∈ P₁ := List.getElem_mem _
    have h2 : c₁ ∈ P₂ := h ▸ List.getElem_mem _
    exact hP₁_disj h1 h2
  let Core := (A \ (P₁.toFinset ∪ P₂.toFinset)) ∪ {c₁, a₂'}
  have hCore_sub : Core ⊆ A := Finset.union_subset Finset.sdiff_subset (by
    intro v hv; simp at hv; rcases hv with rfl | rfl
    · exact hP₁_A _ (List.getElem_mem _)
    · exact hP₂_A _ (List.getElem_mem _))
  have hCore_Good : ∀ v ∈ Core, v ∈ Good := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rw [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_toFinset, not_or] at h1
      refine Finset.mem_sdiff.mpr ⟨h1.1, fun hvLA => ?_⟩
      by_cases h10 : v ∈ P₁₀
      · -- Wait: `v` might be in `P₁₀ \ P₁`? Actually `P₁₀ ⊆ P₁`? Not tracked! Let's check:
        -- `v ∈ L_A`, `v ∉ P₁`, `v ∉ P₂`. If `v ∈ P₁₀`: `P₁₀` has length ≤ 2, `P₁₀[0] = a₁ ∈ P₁`, and if `P₁₀ = [a₁, a₁']`, `a₁' ∈ Good` so `a₁' ∉ L_A`!
        have hv10 : v = a₁ ∨ v ∈ Good := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h10
          by_cases hi0 : i = 0
          · subst hi0; exact Or.inl hP₁₀0
          · have hi1 : i = P₁₀.length - 1 := by omega
            subst hi1; exact Or.inr hP₁₀L_G
        rcases hv10 with rfl | hvG
        · exact h1.2.1 (hP₁0 ▸ List.getElem_mem _)
        · exact (Finset.mem_sdiff.mp hvG).2 hvLA
      · have hvRem : v ∈ Rem := Finset.mem_sdiff.mpr ⟨hvLA, by simp [h10, h1.2.2]⟩
        exact h1.2.1 (hP₁_cov v hvRem)
    · simp at h2; rcases h2 with rfl | rfl
      · exact hP₁L_G
      · exact hP₂0_G
  have hP12_card : (P₁.toFinset ∪ P₂.toFinset).card ≤ P₁.length + 2 := by
    have h1 := Finset.card_union_le P₁.toFinset P₂.toFinset
    have h2 := List.toFinset_card_le P₁
    have h3 := List.toFinset_card_le P₂
    omega
  have hCore_card_lo : A.card - (P₁.length + 2) ≤ Core.card := by
    have h1 : A.card - (P₁.toFinset ∪ P₂.toFinset).card ≤ (A \ (P₁.toFinset ∪ P₂.toFinset)).card := by
      have := Finset.card_sdiff_add_card_inter A (P₁.toFinset ∪ P₂.toFinset)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := P₁.toFinset ∪ P₂.toFinset))
      omega
    have h2 : (A \ (P₁.toFinset ∪ P₂.toFinset)).card ≤ Core.card := Finset.card_le_card Finset.subset_union_left
    omega
  have hCore_card_hi : Core.card ≤ A.card := Finset.card_le_card hCore_sub
  have hCore_deg : ∀ v ∈ Core, Core.card + 2 ≤ 2 * degIn G Core v := by
    intro v hv
    have hdv := hGood_deg v (hCore_Good v hv)
    have hdiff := degIn_sdiff G hCore_sub v
    have hdiff_le : degIn G (A \ Core) v ≤ (A \ Core).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hAC : (A \ Core).card = A.card - Core.card := Finset.card_sdiff_of_subset hCore_sub
    omega
  obtain ⟨Q, hQ, hQmem, hQ0, hQL⟩ := lem_hamiltonconnected G (by omega : 5 ≤ Core.card) hCore_deg
    (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)) hc1_ne_a2'
  have hQlen : Q.length = Core.card := by
    rw [← List.toFinset_card_of_nodup hQ.1]
    congr 1; ext v; rw [List.mem_toFinset]; exact hQmem v
  have hQ0' : Q[0]'(by omega) = c₁ := by
    rcases List.head?_eq_some_iff.mp hQ0 with ⟨t, ht⟩; simp [ht]
  have hQL' : Q[Q.length - 1]'(by omega) = a₂' := by
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hQlen; omega)] at hQL
    have h1 := Option.some.inj hQL
    rwa [List.getLast_eq_getElem] at h1
  -- Glue `P₁` + `Q` + `P₂` using `isPath_glue_shared` twice!
  have hinter1 : ∀ v, v ∈ P₁ → v ∈ Q → v = c₁ := by
    intro v hv1 hvQ
    have hvC := (hQmem v).mp hvQ
    rcases Finset.mem_union.mp hvC with h1 | h2
    · exact absurd (Finset.mem_union_left _ (List.mem_toFinset.mpr hv1)) (Finset.mem_sdiff.mp h1).2
    · simp at h2; rcases h2 with rfl | rfl
      · rfl
      · exact absurd (List.getElem_mem _) (hP₁_disj hv1)
  let R₁ := P₁.dropLast ++ Q
  obtain ⟨hR₁, hR₁_1, hR₁_mem, hR₁0, hR₁L⟩ :=
    isPath_glue_shared hP₁ hQ hP₁_1 (by omega) hP₁0 rfl hQ0' hQL' hinter1
  have hinter2 : ∀ v, v ∈ R₁ → v ∈ P₂ → v = a₂' := by
    intro v hvR hv2
    rcases (hR₁_mem v).mp hvR with hv1 | hvQ
    · exact absurd hv2 (hP₁_disj hv1)
    · have hvC := (hQmem v).mp hvQ
      rcases Finset.mem_union.mp hvC with h1 | h2
      · exact absurd (Finset.mem_union_right _ (List.mem_toFinset.mpr hv2)) (Finset.mem_sdiff.mp h1).2
      · simp at h2; rcases h2 with rfl | rfl
        · exact absurd hv2 (hP₁_disj (List.getElem_mem _))
        · rfl
  let R := R₁.dropLast ++ P₂
  obtain ⟨hR, hR_1, hR_mem, hR0, hRL⟩ :=
    isPath_glue_shared hR₁ hP₂ hR₁_1 hP₂_1 hR₁0 hR₁L rfl hP₂L hinter2
  refine ⟨R, hR_1, hR, ?_, hR0, hRL⟩
  intro v
  rw [hR_mem, hR₁_mem, hQmem]
  constructor
  · rintro ((hv1 | hvC) | hv2)
    · exact hP₁_A v hv1
    · exact hCore_sub hvC
    · exact hP₂_A v hv2
  · intro hvA
    by_cases hv1 : v ∈ P₁
    · exact Or.inl (Or.inl hv1)
    · by_cases hv2 : v ∈ P₂
      · exact Or.inr hv2
      · exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvA, by simp [hv1, hv2]⟩)))

/-- **Lemma `lem:twocliqueshamilton`:**
If `A` and `B` are disjoint almost-cliques (each of size `≥ 1000`, `deg ≥ |·|/5`, at most `|·|/100`
low-degree vertices with `deg < 9|·|/10`) joined by a matching of size 2 (`a₁ ≠ a₂ ∈ A`, `b₁ ≠ b₂ ∈ B`,
`G.Adj a₁ b₁`, `G.Adj a₂ b₂`), then `A ∪ B` is a cyclic subset (`IsCyclicSubset G (A ∪ B)`). -/
private lemma lem_twocliqueshamilton [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_big : 1000 ≤ A.card) (hB_big : 1000 ≤ B.card)
    (hLA_small : 100 * (A.filter fun v => degIn G A v < 9 * A.card / 10).card ≤ A.card)
    (hLB_small : 100 * (B.filter fun v => degIn G B v < 9 * B.card / 10).card ≤ B.card)
    (hminA : ∀ v ∈ A, A.card / 5 ≤ degIn G A v)
    (hminB : ∀ v ∈ B, B.card / 5 ≤ degIn G B v)
    {a₁ a₂ b₁ b₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha_ne : a₁ ≠ a₂)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb_ne : b₁ ≠ b₂)
    (he₁ : G.Adj a₁ b₁) (he₂ : G.Adj a₂ b₂) :
    IsCyclicSubset G (A ∪ B) := by
  obtain ⟨PA, hPA1, hPA, hPAmem, hPA0, hPAL⟩ :=
    exists_hamPath_almost_clique G hA_big hLA_small hminA ha₁ ha₂ ha_ne
  obtain ⟨PB, hPB1, hPB, hPBmem, hPB0, hPBL⟩ :=
    exists_hamPath_almost_clique G hB_big hLB_small hminB hb₂ hb₁ hb_ne.symm
  have hPA_len : PA.length = A.card := by
    rw [← List.toFinset_card_of_nodup hPA.1]; congr 1; ext v; rw [List.mem_toFinset]; exact hPAmem v
  have hPB_len : PB.length = B.card := by
    rw [← List.toFinset_card_of_nodup hPB.1]; congr 1; ext v; rw [List.mem_toFinset]; exact hPBmem v
  have hdisjP : PA.Disjoint PB := fun v hvA hvB =>
    Finset.disjoint_left.mp hdisj ((hPAmem v).mp hvA) ((hPBmem v).mp hvB)
  let C := PA ++ PB
  have hCP : IsPath G C := isPath_append hPA hPB hdisjP (fun _ _ => by rw [hPAL, hPB0]; exact he₂)
  have hClen : C.length = PA.length + PB.length := List.length_append
  have hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have h0 : C[0]'(by omega) = a₁ := by dsimp [C]; rw [List.getElem_append_left (by omega)]; exact hPA0
    have hL : C[C.length - 1]'(by omega) = b₁ := by
      dsimp [C]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have hidx : (PA ++ PB).length - 1 - PA.length = PB.length - 1 := by rw [List.length_append]; omega
      simp only [hidx]; exact hPBL
    rw [h0, hL]; exact he₁.symm
  have hCcyc : IsCycle G C := isCycle_of_isPath (by omega) hCP hclose
  refine ⟨C, hCcyc.1, hCcyc.2.1, fun v => ?_, hCcyc.2.2⟩
  dsimp [C]; rw [List.mem_append, Finset.mem_union, hPAmem, hPBmem]

private lemma nodup_map_fst_of_flatMap_nodup {L : List (V × V)}
    (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    rw [List.flatMap_cons] at hnd
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih hnd.2.2⟩
    rcases List.mem_map.mp h with ⟨x, hx, hxe⟩
    exact hnd.1.2 ⟨x, hx, Or.inl hxe.symm⟩

private lemma nodup_map_snd_of_flatMap_nodup {L : List (V × V)}
    (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup) : (L.map Prod.snd).Nodup := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    rw [List.flatMap_cons] at hnd
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih hnd.2.2⟩
    rcases List.mem_map.mp h with ⟨x, hx, hxe⟩
    exact hnd.2.1 ⟨x, hx, Or.inr (Or.inl hxe.symm)⟩

private lemma lem_xmatch_balanced_contra {n m : ℕ}
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    (hm_sq : m * m + 3 * m < 2 * n)
    (X Y X' Y' : Finset (Fin (2 * n)))
    (hYX : Y = Finset.univ \ X) (hXc : X.card = n) (hYc : Y.card = n)
    (hX'X : X' ⊆ X) (hY'Y : Y' ⊆ Y) (hX'c : X'.card = m) (hY'c : Y'.card = m)
    (hzero : dirEdges G (X \ X') (Y \ Y') = 0)
    (hle : dirEdges G Y' (X \ X') ≤ dirEdges G X' (Y \ Y')) : False := by
  let t := dirEdges G X' (Y \ Y')
  have hdisjXY : Disjoint X Y := by rw [hYX]; exact Finset.disjoint_sdiff
  have hdisj_sub : Disjoint (X \ X') (Y \ Y') := hdisjXY.mono Finset.sdiff_subset Finset.sdiff_subset
  have h1 : dirEdges G X' (X \ X') + t ≤ m * (n + 1) := by
    have hsub : (X \ X') ∪ (Y \ Y') ⊆ Finset.univ := Finset.subset_univ _
    calc dirEdges G X' (X \ X') + t
        = dirEdges G X' ((X \ X') ∪ (Y \ Y')) := (dirEdges_union_right G hdisj_sub).symm
      _ ≤ dirEdges G X' Finset.univ := dirEdges_mono G Subset.rfl hsub
      _ = m * (n + 1) := by rw [dirEdges_univ_right]; simp [hreg, hX'c]
  have h2 : dirEdges G (X \ X') (X \ X') + dirEdges G (X \ X') X' + dirEdges G (X \ X') Y' = (n - m) * (n + 1) := by
    have hpart : Finset.univ = ((X \ X') ∪ X') ∪ ((Y \ Y') ∪ Y') := by
      rw [Finset.sdiff_union_of_subset hX'X, Finset.sdiff_union_of_subset hY'Y, hYX,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have htot : dirEdges G (X \ X') Finset.univ = (n - m) * (n + 1) := by
      rw [dirEdges_univ_right]; simp [hreg, Finset.card_sdiff_of_subset hX'X, hXc, hX'c]
    rw [hpart, dirEdges_union_right G (by rw [Finset.sdiff_union_of_subset hX'X, Finset.sdiff_union_of_subset hY'Y]; exact hdisjXY),
      dirEdges_union_right G Finset.sdiff_disjoint, dirEdges_union_right G Finset.sdiff_disjoint,
      hzero, Nat.zero_add] at htot
    omega
  have h3 : dirEdges G (X \ X') (X \ X') ≤ (n - m) * (n - m - 1) := by
    have hcard : (X \ X').card = n - m := by rw [Finset.card_sdiff_of_subset hX'X, hXc, hX'c]
    calc dirEdges G (X \ X') (X \ X')
        = ∑ v ∈ X \ X', degIn G (X \ X') v := rfl
      _ ≤ ∑ _v ∈ X \ X', (n - m - 1) := Finset.sum_le_sum fun v hv => by
          have hsub : (X \ X').filter (G.Adj v) ⊆ (X \ X').erase v := fun u hu => by
            rw [Finset.mem_filter] at hu
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv, hcard])
      _ = (n - m) * (n - m - 1) := by simp [hcard]
  have hsym1 : dirEdges G (X \ X') X' = dirEdges G X' (X \ X') := dirEdges_symm G _ _
  have hsym2 : dirEdges G (X \ X') Y' = dirEdges G Y' (X \ X') := dirEdges_symm G _ _
  have hm_le_n : m + 1 ≤ n := by nlinarith
  have hR1 : (dirEdges G X' (X \ X') : ℤ) + (t : ℤ) ≤ (m : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h1
  have hR2 : (dirEdges G (X \ X') (X \ X') : ℤ) + (dirEdges G (X \ X') X' : ℤ) + (dirEdges G (X \ X') Y' : ℤ) =
      ((n : ℤ) - (m : ℤ)) * ((n : ℤ) + 1) := by
    have : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub (by omega)
    have h2Z : (dirEdges G (X \ X') (X \ X') : ℤ) + (dirEdges G (X \ X') X' : ℤ) + (dirEdges G (X \ X') Y' : ℤ) =
        ((n - m : ℕ) : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h2
    rwa [this] at h2Z
  have hR3 : (dirEdges G (X \ X') (X \ X') : ℤ) ≤ ((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) - 1) := by
    have hsub1 : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub (by omega)
    have hsub2 : ((n - m - 1 : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h3Z : (dirEdges G (X \ X') (X \ X') : ℤ) ≤ ((n - m : ℕ) : ℤ) * ((n - m - 1 : ℕ) : ℤ) := by exact_mod_cast h3
    rwa [hsub1, hsub2] at h3Z
  have hRsym1 : (dirEdges G (X \ X') X' : ℤ) = (dirEdges G X' (X \ X') : ℤ) := by exact_mod_cast hsym1
  have hRsym2 : (dirEdges G (X \ X') Y' : ℤ) ≤ (t : ℤ) := by
    rw [hsym2]; exact_mod_cast hle
  have hRm : (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) < 2 * (n : ℤ) := by exact_mod_cast hm_sq
  nlinarith

/-- **Lemma `lem:xmatch` (Cross-matching in `(n+1)`-regular graphs, ZERO König's theorem):**
For `n ≥ 10000`, every `(n + 1)`-regular graph `G` on `Fin (2 * n)` and every set `A` with
`n ≤ A.card` and `n / 2 ≤ (univ \ A).card` admits a matching between `A` and `univ \ A` of
size at least `Nat.ceil (Real.sqrt n / 100)`. -/
private lemma lem_xmatch {n : ℕ} (hn : 10000 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    (A : Finset (Fin (2 * n))) (hA_lo : n ≤ A.card) (hB_lo : n / 2 ≤ (Finset.univ \ A).card) :
    ∃ M : List (Fin (2 * n) × Fin (2 * n)),
      IsMatchingIn G A (Finset.univ \ A) M ∧ Nat.ceil (Real.sqrt (n : ℝ) / 100) ≤ M.length := by
  let B := Finset.univ \ A
  have hB_lo' : n / 2 ≤ B.card := hB_lo
  let r := Nat.ceil (Real.sqrt (n : ℝ) / 100)
  have hAB_card : A.card + B.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ A; rw [Fintype.card_fin] at this; omega
  have hr_bound : (r : ℝ) ≤ Real.sqrt (n : ℝ) / 100 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hr_sq : 100 * r * r ≤ n := by
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : 100 ≤ Real.sqrt (n : ℝ) := by
      have : Real.sqrt (10000 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnR
      have h100 : Real.sqrt (10000 : ℝ) = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hr_le : (r : ℝ) ≤ Real.sqrt (n : ℝ) / 50 := by linarith
    have hR : 100 * (r : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
      have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith
    exact_mod_cast hR
  -- Case 1: `A.card - n ≥ r`: then every `b ∈ B` has `degIn G A b ≥ r + 2`, so any maximal matching has `≥ r` edges!
  by_cases himb : r ≤ A.card - n
  · obtain ⟨M, hM, hMmax⟩ := exists_maximal_matching G A B
    refine ⟨M, hM, ?_⟩
    by_contra hlt
    let C₁ := (M.map Prod.fst).toFinset
    let C₂ := (M.map Prod.snd).toFinset
    have hC1_card : C₁.card ≤ M.length := (List.toFinset_card_le _).trans (by simp)
    have hC2_card : C₂.card ≤ M.length := (List.toFinset_card_le _).trans (by simp)
    have hB_gt : C₂.card < B.card := by
      have : 10 * r ≤ n := by nlinarith
      omega
    obtain ⟨b, hbB, hbC2⟩ := exists_mem_sdiff_of_card_lt hB_gt
    have hb_notM : b ∉ matchingVerts M := by
      intro hm
      rcases mem_matchingVerts_iff.mp hm with ⟨e, heM, rfl | rfl⟩
      · exact (Finset.mem_sdiff.mp hbB).2 (hM.1 e heM).1
      · exact hbC2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, heM, rfl⟩))
    have hsub : A.filter (G.Adj b) ⊆ C₁ := by
      intro a ha; rw [Finset.mem_filter] at ha
      by_contra haC1
      have ha_notM : a ∉ matchingVerts M := by
        intro hm
        rcases mem_matchingVerts_iff.mp hm with ⟨e, heM, rfl | rfl⟩
        · exact haC1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, heM, rfl⟩))
        · exact (Finset.mem_sdiff.mp (hM.1 e heM).2.1).2 ha.1
      rcases hMmax a ha.1 b hbB ha.2.symm with h1 | h2
      · exact ha_notM h1
      · exact hb_notM h2
    have hdegA : degIn G A b ≤ C₁.card := Finset.card_le_card hsub
    have hdegB : degIn G B b ≤ B.card - 1 := by
      have hsubB : B.filter (G.Adj b) ⊆ B.erase b := by
        intro u hu; rw [Finset.mem_filter] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
      exact (Finset.card_le_card hsubB).trans (by rw [Finset.card_erase_of_mem hbB])
    have htot : degIn G A b + degIn G B b = n + 1 := by rw [degIn_compl, hreg]
    omega
  -- Case 2: `k := A.card - n < r`! Balance `(A, B)` to `(Ab, Bb)` (`|Ab| = |Bb| = n`) by moving `k` vertices from `A` to `B`!
  let k := A.card - n
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (show k ≤ A.card by omega)
  let Ab := A \ S
  let Bb := B ∪ S
  have hAb_card : Ab.card = n := by rw [Finset.card_sdiff_of_subset hSA, hScard]; omega
  have hBb_eq : Bb = Finset.univ \ Ab := by
    ext u; simp only [Bb, Ab, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases huS : u ∈ S
    · simp [huS, hSA huS]
    · simp [huS]
  have hBb_card : Bb.card = n := by
    rw [hBb_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAb_card]; omega
  obtain ⟨Mb, hMb, hMbmax⟩ := exists_maximal_matching G Ab Bb
  -- Prove `2 * r ≤ Mb.length` by elementary `dirEdges` double-counting!
  have hMb_ge : 2 * r ≤ Mb.length := by
    by_contra hlt
    let m := Mb.length
    have hm_le : m ≤ 2 * r := by omega
    have hm_sq : m * m + 3 * m < 2 * n := by
      have hrr : 100 * (r * r) ≤ n := by linarith [hr_sq]
      nlinarith
    let C₁ := (Mb.map Prod.fst).toFinset
    let C₂ := (Mb.map Prod.snd).toFinset
    have hC1_sub : C₁ ⊆ Ab := fun u hu => by
      rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨e, he, rfl⟩; exact (hMb.1 e he).1
    have hC2_sub : C₂ ⊆ Bb := fun u hu => by
      rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨e, he, rfl⟩; exact (hMb.1 e he).2.1
    have hC1_card : C₁.card = m := by
      rw [List.toFinset_card_of_nodup (nodup_map_fst_of_flatMap_nodup hMb.2), List.length_map]
    have hC2_card : C₂.card = m := by
      rw [List.toFinset_card_of_nodup (nodup_map_snd_of_flatMap_nodup hMb.2), List.length_map]
    have hno_cross : dirEdges G (Ab \ C₁) (Bb \ C₂) = 0 := by
      dsimp [dirEdges, degIn]
      refine Finset.sum_eq_zero fun a ha => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb hadj => ?_)
      rw [Finset.mem_sdiff] at ha hb
      have ha_not : a ∉ matchingVerts Mb := by
        intro hm; rcases mem_matchingVerts_iff.mp hm with ⟨e, he, rfl | rfl⟩
        · exact ha.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
        · have hb' := (hMb.1 e he).2.1; rw [hBb_eq] at hb'; exact (Finset.mem_sdiff.mp hb').2 ha.1
      have hb_not : b ∉ matchingVerts Mb := by
        intro hm; rcases mem_matchingVerts_iff.mp hm with ⟨e, he, rfl | rfl⟩
        · rw [hBb_eq] at hb; exact (Finset.mem_sdiff.mp hb.1).2 (hMb.1 e he).1
        · exact hb.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
      rcases hMbmax a ha.1 b hb.1 hadj with h1 | h2
      · exact ha_not h1
      · exact hb_not h2
    by_cases hcmp : dirEdges G C₂ (Ab \ C₁) ≤ dirEdges G C₁ (Bb \ C₂)
    · exact lem_xmatch_balanced_contra G hreg hm_sq Ab Bb C₁ C₂ hBb_eq hAb_card hBb_card hC1_sub hC2_sub hC1_card hC2_card hno_cross hcmp
    · have hAb_eq : Ab = Finset.univ \ Bb := by rw [hBb_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      rw [dirEdges_symm G (Ab \ C₁) (Bb \ C₂)] at hno_cross
      exact lem_xmatch_balanced_contra G hreg hm_sq Bb Ab C₂ C₁ hAb_eq hBb_card hAb_card hC2_sub hC1_sub hC2_card hC1_card hno_cross (by omega)
  -- Filter out edges of `Mb` whose `Bb`-endpoint lies in `S` (at most `k < r` edges!) to get a matching in `G[A, B]`!
  let M := Mb.filter fun e => decide (e.2 ∉ S)
  have hM_sub : ∀ e ∈ M, e ∈ Mb ∧ e.2 ∉ S := fun e he => by
    have := List.mem_filter.mp he; exact ⟨this.1, of_decide_eq_true this.2⟩
  have hM_match : IsMatchingIn G A B M := by
    refine ⟨fun e he => ?_, ?_⟩
    · have ⟨heMb, hnotS⟩ := hM_sub e he
      have h1 := hMb.1 e heMb
      refine ⟨Finset.sdiff_subset h1.1, ?_, h1.2.2⟩
      rcases Finset.mem_union.mp h1.2.1 with hb | hs
      · exact hb
      · exact absurd hs hnotS
    · have hsub : M.Sublist Mb := List.filter_sublist
      exact hMb.2.sublist (hsub.flatMap _)
  have hbad_le : (Mb.filter fun e => decide (e.2 ∈ S)).length ≤ k := by
    have hnd2 : (Mb.map Prod.snd).Nodup := nodup_map_snd_of_flatMap_nodup hMb.2
    let Bad := Mb.filter fun e => decide (e.2 ∈ S)
    have hnd_bad : (Bad.map Prod.snd).Nodup := hnd2.sublist (List.filter_sublist.map _)
    have hsubS : (Bad.map Prod.snd).toFinset ⊆ S := by
      intro v hv
      rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨e, he, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp he).2
    have h1 := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hnd_bad, List.length_map, hScard] at h1
    exact h1
  have hlen_split : M.length + (Mb.filter fun e => decide (e.2 ∈ S)).length = Mb.length := by
    have hgen : ∀ L : List (Fin (2 * n) × Fin (2 * n)),
        (L.filter fun e => decide (e.2 ∉ S)).length + (L.filter fun e => decide (e.2 ∈ S)).length = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons e tl ih =>
        by_cases he : e.2 ∈ S
        · have h1 : decide (e.2 ∉ S) = false := decide_eq_false (not_not.mpr he)
          have h2 : decide (e.2 ∈ S) = true := decide_eq_true he
          simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : decide (e.2 ∉ S) = true := decide_eq_true he
          have h2 : decide (e.2 ∈ S) = false := decide_eq_false he
          simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    exact hgen Mb
  exact ⟨M, hM_match, by omega⟩

/-- **Lemma `lem:balancedcutbigmatching` (Vertex cover product bound for balanced cuts):**
If `G` is `(n + 1)`-regular on `Fin (2 * n)`, `(A, univ \ A)` is a balanced cut (`A.card = n`),
and `A' ⊆ A`, `B' ⊆ univ \ A` are vertex covers of `G[A]` and `G[univ \ A]` respectively
(i.e. `dirEdges G (A \ A') (A \ A') = 0` and `dirEdges G (B \ B') (B \ B') = 0`), then
`n + 1 ≤ (A'.card + 1) * (B'.card + 1)`. -/
private lemma lem_balancedcutbigmatching {n : ℕ}
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    {A A' B' : Finset (Fin (2 * n))} (hA : A.card = n)
    (hA' : A' ⊆ A) (hB' : B' ⊆ Finset.univ \ A)
    (hcovA : dirEdges G (A \ A') (A \ A') = 0)
    (hcovB : dirEdges G ((Finset.univ \ A) \ B') ((Finset.univ \ A) \ B') = 0) :
    n + 1 ≤ (A'.card + 1) * (B'.card + 1) := by
  let B := Finset.univ \ A
  have hB : B.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]; omega
  have hsym : ∀ (X Y X' Y' : Finset (Fin (2 * n))),
      Y = Finset.univ \ X → X.card = n → Y.card = n →
      X' ⊆ X → Y' ⊆ Y →
      dirEdges G (Y \ Y') (Y \ Y') = 0 →
      dirEdges G (Y \ Y') Y' ≤ dirEdges G (X \ X') X' →
      n + 1 ≤ (X'.card + 1) * (Y'.card + 1) := by
    intro X Y X' Y' hYX hXc hYc hX'X hY'Y hzeroY hle
    have hdisjXY : Disjoint X Y := by rw [hYX]; exact Finset.disjoint_sdiff
    have hX'le : X'.card ≤ n := by have := Finset.card_le_card hX'X; omega
    have hY'le : Y'.card ≤ n := by have := Finset.card_le_card hY'Y; omega
    -- `dirEdges G X' (Y \ Y') + dirEdges G X' (X \ X') ≤ X'.card * (n + 1)`
    have h1 : dirEdges G X' (Y \ Y') + dirEdges G X' (X \ X') ≤ X'.card * (n + 1) := by
      have hdisj : Disjoint (Y \ Y') (X \ X') := hdisjXY.symm.mono Finset.sdiff_subset Finset.sdiff_subset
      calc dirEdges G X' (Y \ Y') + dirEdges G X' (X \ X')
          = dirEdges G X' ((Y \ Y') ∪ (X \ X')) := (dirEdges_union_right G hdisj).symm
        _ ≤ dirEdges G X' Finset.univ := dirEdges_mono G Subset.rfl (Finset.subset_univ _)
        _ = X'.card * (n + 1) := by rw [dirEdges_univ_right]; simp [hreg]
    -- `dirEdges G (Y \ Y') Y' + dirEdges G (Y \ Y') (X \ X') + dirEdges G (Y \ Y') X' = (n - Y'.card) * (n + 1)`
    have h2 : dirEdges G (Y \ Y') Y' + dirEdges G (Y \ Y') (X \ X') + dirEdges G (Y \ Y') X' = (n - Y'.card) * (n + 1) := by
      have hpart : Finset.univ = ((X \ X') ∪ X') ∪ ((Y \ Y') ∪ Y') := by
        rw [Finset.sdiff_union_of_subset hX'X, Finset.sdiff_union_of_subset hY'Y, hYX,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have htot : dirEdges G (Y \ Y') Finset.univ = (n - Y'.card) * (n + 1) := by
        rw [dirEdges_univ_right]; simp [hreg, Finset.card_sdiff_of_subset hY'Y, hYc]
      rw [hpart, dirEdges_union_right G (by rw [Finset.sdiff_union_of_subset hX'X, Finset.sdiff_union_of_subset hY'Y]; exact hdisjXY),
        dirEdges_union_right G Finset.sdiff_disjoint, dirEdges_union_right G Finset.sdiff_disjoint,
        hzeroY, Nat.zero_add] at htot
      omega
    -- `dirEdges G (Y \ Y') (X \ X') ≤ (n - Y'.card) * (n - X'.card)`
    have h3 : dirEdges G (Y \ Y') (X \ X') ≤ (n - Y'.card) * (n - X'.card) := by
      simpa [Finset.card_sdiff_of_subset hY'Y, Finset.card_sdiff_of_subset hX'X, hYc, hXc] using
        dirEdges_le_mul G (Y \ Y') (X \ X')
    have hsym1 : dirEdges G (Y \ Y') X' = dirEdges G X' (Y \ Y') := dirEdges_symm G _ _
    have hsym2 : dirEdges G (X \ X') X' = dirEdges G X' (X \ X') := dirEdges_symm G _ _
    have h1Z : (dirEdges G X' (Y \ Y') : ℤ) + (dirEdges G X' (X \ X') : ℤ) ≤ (X'.card : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h1
    have h2Z : (dirEdges G (Y \ Y') Y' : ℤ) + (dirEdges G (Y \ Y') (X \ X') : ℤ) + (dirEdges G (Y \ Y') X' : ℤ) =
        ((n : ℤ) - (Y'.card : ℤ)) * ((n : ℤ) + 1) := by
      have hsub : ((n - Y'.card : ℕ) : ℤ) = (n : ℤ) - (Y'.card : ℤ) := Nat.cast_sub hY'le
      have h2' : (dirEdges G (Y \ Y') Y' : ℤ) + (dirEdges G (Y \ Y') (X \ X') : ℤ) + (dirEdges G (Y \ Y') X' : ℤ) =
          ((n - Y'.card : ℕ) : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h2
      rwa [hsub] at h2'
    have h3Z : (dirEdges G (Y \ Y') (X \ X') : ℤ) ≤ ((n : ℤ) - (Y'.card : ℤ)) * ((n : ℤ) - (X'.card : ℤ)) := by
      have hs1 : ((n - Y'.card : ℕ) : ℤ) = (n : ℤ) - (Y'.card : ℤ) := Nat.cast_sub hY'le
      have hs2 : ((n - X'.card : ℕ) : ℤ) = (n : ℤ) - (X'.card : ℤ) := Nat.cast_sub hX'le
      have h3' : (dirEdges G (Y \ Y') (X \ X') : ℤ) ≤ ((n - Y'.card : ℕ) : ℤ) * ((n - X'.card : ℕ) : ℤ) := by exact_mod_cast h3
      rwa [hs1, hs2] at h3'
    have hleZ : (dirEdges G (Y \ Y') Y' : ℤ) ≤ (dirEdges G X' (X \ X') : ℤ) := by rw [← hsym2]; exact_mod_cast hle
    have hsym1Z : (dirEdges G (Y \ Y') X' : ℤ) = (dirEdges G X' (Y \ Y') : ℤ) := by exact_mod_cast hsym1
    have hgoalZ : (n : ℤ) + 1 ≤ ((X'.card : ℤ) + 1) * ((Y'.card : ℤ) + 1) := by nlinarith
    exact_mod_cast hgoalZ
  by_cases hcmp : dirEdges G (B \ B') B' ≤ dirEdges G (A \ A') A'
  · exact hsym A B A' B' rfl hA hB hA' hB' hcovB hcmp
  · have hAB : A = Finset.univ \ B := (Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)).symm
    have hres := hsym B A B' A' hAB hB hA hB' hA' hcovA (by omega)
    rwa [mul_comm] at hres

/-- **Lemma `lem:bipartitehamilton` (Almost-bipartite Hamiltonicity via matching absorption):**
Let `A, B` be disjoint subsets with `100000 ≤ B.card ≤ A.card`, `100000 * (A.card - B.card) ≤ B.card`,
at most `B.card / 100000` low-degree vertices on each side (`deg < 9/10` of opposite side),
minimum cross-degree `≥ |opposite| / 2500` for every vertex, and a matching `M` inside `G[A]`
of exact size `M.length = A.card - B.card`. Then `A ∪ B` is a cyclic subset! -/
private lemma lem_bipartitehamilton [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hB_big : 100000 ≤ B.card) (hB_le : B.card ≤ A.card)
    (hdiff_small : 100000 * (A.card - B.card) ≤ B.card)
    (hLA_small : 100000 * (A.filter fun a => degIn G B a < 9 * B.card / 10).card ≤ B.card)
    (hLB_small : 100000 * (B.filter fun b => degIn G A b < 9 * A.card / 10).card ≤ B.card)
    (hminA : ∀ a ∈ A, B.card / 2500 ≤ degIn G B a)
    (hminB : ∀ b ∈ B, A.card / 2500 ≤ degIn G A b)
    {M : List (V × V)} (hM : IsMatchingIn G A A M) (hMlen : M.length = A.card - B.card) :
    IsCyclicSubset G (A ∪ B) := by
  let L_A := A.filter fun a => degIn G B a < 9 * B.card / 10
  let L_B := B.filter fun b => degIn G A b < 9 * A.card / 10
  have hLA_le : 100000 * L_A.card ≤ B.card := hLA_small
  have hLB_le : 100000 * L_B.card ≤ B.card := hLB_small
  let GoodA := A \ L_A
  let GoodB := B \ L_B
  have hGoodA_deg : ∀ a ∈ GoodA, 9 * B.card / 10 ≤ degIn G B a := by
    intro a ha; rw [Finset.mem_sdiff, Finset.mem_filter] at ha; push Not at ha; exact ha.2 ha.1
  have hGoodB_deg : ∀ b ∈ GoodB, 9 * A.card / 10 ≤ degIn G A b := by
    intro b hb; rw [Finset.mem_sdiff, Finset.mem_filter] at hb; push Not at hb; exact hb.2 hb.1
  let VM : Finset V := (M.flatMap fun e => [e.1, e.2]).toFinset
  have hVM_card : VM.card ≤ 2 * M.length := by
    have h1 := List.toFinset_card_le (M.flatMap fun e => [e.1, e.2])
    have h2 : (M.flatMap fun e => [e.1, e.2]).length = 2 * M.length := by
      clear hM hMlen h1; induction M with | nil => simp | cons e tl ih => simp [ih]; omega
    exact h1.trans (le_of_eq h2)
  -- Pick initial edge `[a₀, b₀]` with `a₀ ∈ GoodA \ VM`, `b₀ ∈ GoodB`, `G.Adj a₀ b₀`!
  obtain ⟨a₀, ha₀A, ha₀not⟩ := exists_mem_sdiff_of_card_lt (S := A) (U := L_A ∪ VM) (by
    have := Finset.card_union_le L_A VM; omega)
  have ha₀G : a₀ ∈ GoodA := Finset.mem_sdiff.mpr ⟨ha₀A, fun h => ha₀not (Finset.mem_union_left _ h)⟩
  have ha₀VM : a₀ ∉ VM := fun h => ha₀not (Finset.mem_union_right _ h)
  obtain ⟨b₀, hb₀N, hb₀not⟩ := exists_mem_sdiff_of_card_lt (S := B.filter (G.Adj a₀)) (U := L_B) (by
    have := hGoodA_deg a₀ ha₀G; dsimp [degIn] at this; omega)
  rw [Finset.mem_filter] at hb₀N
  have hb₀G : b₀ ∈ GoodB := Finset.mem_sdiff.mpr ⟨hb₀N.1, hb₀not⟩
  -- Helper: distinct indices in `M` have disjoint endpoints!
  have hM_disj_idx : ∀ (i j : ℕ) (hi : i < M.length) (hj : j < M.length), i ≠ j →
      (M[i]'hi).1 ≠ (M[j]'hj).1 ∧ (M[i]'hi).1 ≠ (M[j]'hj).2 ∧
      (M[i]'hi).2 ≠ (M[j]'hj).1 ∧ (M[i]'hi).2 ≠ (M[j]'hj).2 := by
    have hgen : ∀ (L : List (V × V)), (L.flatMap fun e => [e.1, e.2]).Nodup →
        ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
          (L[i]'hi).1 ≠ (L[j]'hj).1 ∧ (L[i]'hi).1 ≠ (L[j]'hj).2 ∧
          (L[i]'hi).2 ≠ (L[j]'hj).1 ∧ (L[i]'hi).2 ≠ (L[j]'hj).2 := by
      intro L
      induction L with
      | nil => intro _ i _ hi; simp at hi
      | cons e tl ih =>
        intro hnd i j hi hj hij
        rw [List.flatMap_cons] at hnd
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at hnd
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j' =>
            have hmem : tl[j']'(by simp at hj; omega) ∈ tl := List.getElem_mem _
            refine ⟨fun h => hnd.1.2 ⟨_, hmem, Or.inl h⟩,
              fun h => hnd.1.2 ⟨_, hmem, Or.inr (Or.inl h)⟩,
              fun h => hnd.2.1 ⟨_, hmem, Or.inl h⟩,
              fun h => hnd.2.1 ⟨_, hmem, Or.inr (Or.inl h)⟩⟩
        | succ i' =>
          cases j with
          | zero =>
            have hmem : tl[i']'(by simp at hi; omega) ∈ tl := List.getElem_mem _
            refine ⟨fun h => hnd.1.2 ⟨_, hmem, Or.inl h.symm⟩,
              fun h => hnd.2.1 ⟨_, hmem, Or.inl h.symm⟩,
              fun h => hnd.1.2 ⟨_, hmem, Or.inr (Or.inl h.symm)⟩,
              fun h => hnd.2.1 ⟨_, hmem, Or.inr (Or.inl h.symm)⟩⟩
          | succ j' => exact ih hnd.2.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
    exact hgen M hM.2
  -- Step 1: Absorb the first `k` edges of `M` by induction on `k ≤ M.length`!
  have habsorbM : ∀ (k : ℕ), k ≤ M.length →
      ∃ P : List V, ∃ hP2 : 2 ≤ P.length, IsPath G P ∧ P.length ≤ 2 + 5 * k ∧
        (∀ v ∈ P, v ∈ A ∪ B) ∧
        P[0]'(by omega) = a₀ ∧ P[P.length - 1]'(by omega) ∈ GoodB ∧
        (P.toFinset ∩ A).card = (P.toFinset ∩ B).card + k ∧
        (∀ j : ℕ, (hj : j < M.length) → k ≤ j → (M[j]'hj).1 ∉ P ∧ (M[j]'hj).2 ∉ P) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hab0 : a₀ ≠ b₀ := G.ne_of_adj hb₀N.2
      refine ⟨[a₀, b₀], by simp, ⟨by simp [hab0], fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hb₀N.2⟩,
        by simp, fun v hv => by simp at hv; rcases hv with rfl | rfl; exact Finset.mem_union_left _ ha₀A; exact Finset.mem_union_right _ hb₀N.1,
        by simp, by simpa using hb₀G, ?_, ?_⟩
      · have h1 : ([a₀, b₀].toFinset ∩ A) = {a₀} := by
          ext v; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_inter,
            Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hvA⟩
            · rfl
            · exact absurd hvA (Finset.disjoint_right.mp hdisj hb₀N.1)
          · rintro rfl; exact ⟨Or.inl rfl, ha₀A⟩
        have h2 : ([a₀, b₀].toFinset ∩ B) = {b₀} := by
          ext v; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_inter,
            Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hvB⟩
            · exact absurd hvB (Finset.disjoint_left.mp hdisj ha₀A)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hb₀N.1⟩
        rw [h1, h2]; simp
      · intro j hj _
        have he := List.getElem_mem hj
        have he1 : (M[j]'hj).1 ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, he, by simp⟩)
        have he2 : (M[j]'hj).2 ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, he, by simp⟩)
        have he1A : (M[j]'hj).1 ∈ A := (hM.1 _ he).1
        have he2A : (M[j]'hj).2 ∈ A := (hM.1 _ he).2.1
        constructor <;> (intro h; simp at h; rcases h with h | h)
        · exact ha₀VM (h ▸ he1)
        · exact Finset.disjoint_left.mp hdisj he1A (h ▸ hb₀N.1)
        · exact ha₀VM (h ▸ he2)
        · exact Finset.disjoint_left.mp hdisj he2A (h ▸ hb₀N.1)
    | succ k ih =>
      intro hk
      obtain ⟨P, hP2, hP, hPlen, hPAB, hP0, hPL_G, hPbal, hPrem⟩ := ih (by omega)
      let e := M[k]'(by omega)
      let u := e.1; let w := e.2
      have heM : e ∈ M := List.getElem_mem (by omega)
      have huA : u ∈ A := (hM.1 e heM).1
      have hwA : w ∈ A := (hM.1 e heM).2.1
      have huw : G.Adj u w := (hM.1 e heM).2.2
      have huw_ne : u ≠ w := G.ne_of_adj huw
      have hu_notP : u ∉ P := (hPrem k (by omega) le_rfl).1
      have hw_notP : w ∉ P := (hPrem k (by omega) le_rfl).2
      let cur := P[P.length - 1]'(by omega)
      let Used := P.toFinset ∪ L_A ∪ L_B ∪ VM
      have hUsed_card : Used.card ≤ P.length + L_A.card + L_B.card + 2 * M.length := by
        have h1 := Finset.card_union_le (P.toFinset ∪ L_A ∪ L_B) VM
        have h2 := Finset.card_union_le (P.toFinset ∪ L_A) L_B
        have h3 := Finset.card_union_le P.toFinset L_A
        have h4 := List.toFinset_card_le P
        dsimp only [Used]; omega
      have hdegu := hminA u huA
      have hdegw := hminA w hwA
      obtain ⟨uB, huBN, huBnot⟩ := exists_mem_sdiff_of_card_lt (S := B.filter (G.Adj u)) (U := Used)
        (by dsimp [degIn] at hdegu; omega)
      rw [Finset.mem_filter] at huBN
      obtain ⟨wB, hwBN, hwBnot⟩ := exists_mem_sdiff_of_card_lt (S := B.filter (G.Adj w)) (U := insert uB Used)
        (by have := Finset.card_insert_le uB Used; dsimp [degIn] at hdegw; omega)
      rw [Finset.mem_filter] at hwBN
      rw [Finset.mem_insert, not_or] at hwBnot
      have huB_G : uB ∈ GoodB := Finset.mem_sdiff.mpr ⟨huBN.1, fun h => huBnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      have hwB_G : wB ∈ GoodB := Finset.mem_sdiff.mpr ⟨hwBN.1, fun h => hwBnot.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      have hcomm := card_common_neighbors_ge G A cur uB
      have hdc := hGoodB_deg cur hPL_G
      have hduB := hGoodB_deg uB huB_G
      obtain ⟨zA, hzAN, hzAnot⟩ := exists_mem_sdiff_of_card_lt
        (S := A.filter fun v => G.Adj cur v ∧ G.Adj uB v) (U := Used) (by omega)
      rw [Finset.mem_filter] at hzAN
      have hzA_notVM : zA ∉ VM := fun h => hzAnot (Finset.mem_union_right _ h)
      have huVM : u ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, heM, by simp [u]⟩)
      have hwVM : w ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, heM, by simp [w]⟩)
      have hzAu : zA ≠ u := fun h => hzA_notVM (h ▸ huVM)
      have hzAw : zA ≠ w := fun h => hzA_notVM (h ▸ hwVM)
      have hzAuB : zA ≠ uB := fun h => Finset.disjoint_left.mp hdisj hzAN.1 (h ▸ huBN.1)
      have hzAwB : zA ≠ wB := fun h => Finset.disjoint_left.mp hdisj hzAN.1 (h ▸ hwBN.1)
      have huBu : uB ≠ u := fun h => Finset.disjoint_right.mp hdisj huBN.1 (h ▸ huA)
      have huBw : uB ≠ w := fun h => Finset.disjoint_right.mp hdisj huBN.1 (h ▸ hwA)
      have huBwB : uB ≠ wB := Ne.symm hwBnot.1
      have huwB : u ≠ wB := fun h => Finset.disjoint_left.mp hdisj huA (h ▸ hwBN.1)
      have hwwB : w ≠ wB := fun h => Finset.disjoint_left.mp hdisj hwA (h ▸ hwBN.1)
      let ext5 : List V := [zA, uB, u, w, wB]
      have hext5_P : IsPath G ext5 := by
        refine ⟨by simp [ext5, hzAuB, hzAu, hzAw, hzAwB, huBu, huBw, huBwB, huw_ne, huwB, hwwB], fun i hi => ?_⟩
        have hi4 : i < 4 := by simp [ext5] at hi; omega
        interval_cases i
        · exact hzAN.2.2.symm
        · exact huBN.2.symm
        · exact huw
        · exact hwBN.2
      have hdisj5 : P.Disjoint ext5 := by
        intro v hvP hv5
        have hvU : v ∈ Used := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hvP)))
        simp only [ext5, List.mem_cons, List.mem_nil_iff, or_false] at hv5
        rcases hv5 with rfl | rfl | rfl | rfl | rfl
        · exact hzAnot hvU
        · exact huBnot hvU
        · exact hu_notP hvP
        · exact hw_notP hvP
        · exact hwBnot.2 hvU
      let P' := P ++ ext5
      have hP'_P : IsPath G P' := isPath_append hP hext5_P hdisj5 (fun _ _ => hzAN.2.1)
      have hP'_len : P'.length = P.length + 5 := by simp [P', ext5]
      refine ⟨P', by omega, hP'_P, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; rcases List.mem_append.mp hv with h1 | h2
        · exact hPAB v h1
        · simp only [ext5, List.mem_cons, List.mem_nil_iff, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ hzAN.1
          · exact Finset.mem_union_right _ huBN.1
          · exact Finset.mem_union_left _ huA
          · exact Finset.mem_union_left _ hwA
          · exact Finset.mem_union_right _ hwBN.1
      · dsimp [P']; rw [List.getElem_append_left (by omega)]; exact hP0
      · have hlast : P'[P'.length - 1]'(by omega) = wB := by
          dsimp [P']; rw [List.getElem_append_right (by rw [List.length_append]; simp [ext5])]
          simp [ext5]
        rw [hlast]; exact hwB_G
      · -- Balance: `|P' ∩ A| = |P ∩ A| + 3`, `|P' ∩ B| = |P ∩ B| + 2`!
        have hPA' : P'.toFinset ∩ A = (P.toFinset ∩ A) ∪ {zA, u, w} := by
          ext v; simp only [P', ext5, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨hvP | (rfl | rfl | rfl | rfl | rfl), hvA⟩
            · exact Or.inl ⟨hvP, hvA⟩
            · exact Or.inr (Or.inl rfl)
            · exact absurd hvA (Finset.disjoint_right.mp hdisj huBN.1)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd hvA (Finset.disjoint_right.mp hdisj hwBN.1)
          · rintro (⟨hvP, hvA⟩ | (rfl | rfl | rfl))
            · exact ⟨Or.inl hvP, hvA⟩
            · exact ⟨Or.inr (Or.inl rfl), hzAN.1⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), huA⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hwA⟩
        have hPB' : P'.toFinset ∩ B = (P.toFinset ∩ B) ∪ {uB, wB} := by
          ext v; simp only [P', ext5, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
          constructor
          · rintro ⟨hvP | (rfl | rfl | rfl | rfl | rfl), hvB⟩
            · exact Or.inl ⟨hvP, hvB⟩
            · exact absurd hvB (Finset.disjoint_left.mp hdisj hzAN.1)
            · exact Or.inr (Or.inl rfl)
            · exact absurd hvB (Finset.disjoint_left.mp hdisj huA)
            · exact absurd hvB (Finset.disjoint_left.mp hdisj hwA)
            · exact Or.inr (Or.inr rfl)
          · rintro (⟨hvP, hvB⟩ | (rfl | rfl))
            · exact ⟨Or.inl hvP, hvB⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), huBN.1⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hwBN.1⟩
        have hdA : Disjoint (P.toFinset ∩ A) {zA, u, w} := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvP : v ∈ P := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact hdisj5 hvP (by simp [ext5])
          · exact hu_notP hvP
          · exact hw_notP hvP
        have hdB : Disjoint (P.toFinset ∩ B) {uB, wB} := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvP : v ∈ P := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact hdisj5 hvP (by simp [ext5])
          · exact hdisj5 hvP (by simp [ext5])
        have hc3 : ({zA, u, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hzAu, hzAw]), Finset.card_pair huw_ne]
        have hc2 : ({uB, wB} : Finset V).card = 2 := Finset.card_pair huBwB
        rw [hPA', hPB', Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB, hc3, hc2]
        omega
      · intro j hj hkj
        have hne_kj : k ≠ j := by omega
        have hdj := hM_disj_idx k j (by omega) hj hne_kj
        have hj1_VM : (M[j]'hj).1 ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, by simp⟩)
        have hj2_VM : (M[j]'hj).2 ∈ VM := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, by simp⟩)
        have hj1A : (M[j]'hj).1 ∈ A := (hM.1 _ (List.getElem_mem hj)).1
        have hj2A : (M[j]'hj).2 ∈ A := (hM.1 _ (List.getElem_mem hj)).2.1
        constructor <;> (intro h; rcases List.mem_append.mp h with h1 | h2)
        · exact (hPrem j hj (by omega)).1 h1
        · simp only [ext5, List.mem_cons, List.mem_nil_iff, or_false] at h2
          rcases h2 with h2 | h2 | h2 | h2 | h2
          · exact hzA_notVM (h2 ▸ hj1_VM)
          · exact Finset.disjoint_left.mp hdisj hj1A (h2 ▸ huBN.1)
          · exact hdj.1 h2.symm
          · exact hdj.2.2.1 h2.symm
          · exact Finset.disjoint_left.mp hdisj hj1A (h2 ▸ hwBN.1)
        · exact (hPrem j hj (by omega)).2 h1
        · simp only [ext5, List.mem_cons, List.mem_nil_iff, or_false] at h2
          rcases h2 with h2 | h2 | h2 | h2 | h2
          · exact hzA_notVM (h2 ▸ hj2_VM)
          · exact Finset.disjoint_left.mp hdisj hj2A (h2 ▸ huBN.1)
          · exact hdj.2.1 h2.symm
          · exact hdj.2.2.2 h2.symm
          · exact Finset.disjoint_left.mp hdisj hj2A (h2 ▸ hwBN.1)
  obtain ⟨P₁, hP₁2, hP₁, hP₁len, hP₁AB, hP₁0, hP₁L_G, hP₁bal, _⟩ := habsorbM M.length le_rfl
  -- Step 2: Absorb all remaining vertices of `L_A` (`+2` in `A`, `+2` in `B` per vertex, preserving balance!)
  have habsorbLA : ∀ T : Finset V, T ⊆ L_A →
      ∃ P : List V, ∃ hP2 : 2 ≤ P.length, IsPath G P ∧ P.length ≤ 2 + 5 * M.length + 4 * T.card ∧
        (∀ v ∈ P, v ∈ A ∪ B) ∧
        P[0]'(by omega) = a₀ ∧ P[P.length - 1]'(by omega) ∈ GoodB ∧
        (P.toFinset ∩ A).card = (P.toFinset ∩ B).card + M.length ∧
        (∀ x ∈ T, x ∈ P) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨P₁, hP₁2, hP₁, by omega, hP₁AB, hP₁0, hP₁L_G, hP₁bal, by simp⟩
    | @insert x T hxT ih =>
      intro hsub
      have hTsub : T ⊆ L_A := (Finset.subset_insert x T).trans hsub
      have hxLA : x ∈ L_A := hsub (Finset.mem_insert_self x T)
      have hxA : x ∈ A := (Finset.mem_filter.mp hxLA).1
      obtain ⟨P, hP2, hP, hPlen, hPAB, hP0, hPL_G, hPbal, hPcov⟩ := ih hTsub
      have hTcard : T.card ≤ L_A.card := Finset.card_le_card hTsub
      by_cases hxP : x ∈ P
      · refine ⟨P, hP2, hP, by rw [Finset.card_insert_of_notMem hxT]; omega, hPAB, hP0, hPL_G, hPbal, ?_⟩
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyT; exact hxP; exact hPcov y hyT
      · let cur := P[P.length - 1]'(by omega)
        let Used := P.toFinset ∪ L_A ∪ L_B
        have hUsed_card : Used.card ≤ P.length + L_A.card + L_B.card := by
          have h1 := Finset.card_union_le (P.toFinset ∪ L_A) L_B
          have h2 := Finset.card_union_le P.toFinset L_A
          have h3 := List.toFinset_card_le P; dsimp only [Used]; omega
        have hdegx := hminA x hxA
        obtain ⟨b₁, hb₁N, b₂, hb₂N, hb₁not, hb₂not, hb12_ne⟩ :=
          exists_two_mem_sdiff_of_card_lt (S := B.filter (G.Adj x)) (U := Used) (by dsimp [degIn] at hdegx; omega)
        rw [Finset.mem_filter] at hb₁N hb₂N
        have hb₁G : b₁ ∈ GoodB := Finset.mem_sdiff.mpr ⟨hb₁N.1, fun h => hb₁not (Finset.mem_union_right _ h)⟩
        have hb₂G : b₂ ∈ GoodB := Finset.mem_sdiff.mpr ⟨hb₂N.1, fun h => hb₂not (Finset.mem_union_right _ h)⟩
        have hcomm := card_common_neighbors_ge G A cur b₁
        have hdc := hGoodB_deg cur hPL_G
        have hdb1 := hGoodB_deg b₁ hb₁G
        obtain ⟨zA, hzAN, hzAnot⟩ := exists_mem_sdiff_of_card_lt
          (S := A.filter fun v => G.Adj cur v ∧ G.Adj b₁ v) (U := Used) (by omega)
        rw [Finset.mem_filter] at hzAN
        have hzAx : zA ≠ x := fun h => hzAnot (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hxLA)))
        have hzAb1 : zA ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj hzAN.1 (h ▸ hb₁N.1)
        have hzAb2 : zA ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj hzAN.1 (h ▸ hb₂N.1)
        have hb1x : b₁ ≠ x := fun h => Finset.disjoint_right.mp hdisj hb₁N.1 (h ▸ hxA)
        have hxb2 : x ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj hxA (h ▸ hb₂N.1)
        let ext4 : List V := [zA, b₁, x, b₂]
        have hext4_P : IsPath G ext4 := by
          refine ⟨by simp [ext4, hzAb1, hzAx, hzAb2, hb1x, hb12_ne, hxb2], fun i hi => ?_⟩
          have hi3 : i < 3 := by simp [ext4] at hi; omega
          interval_cases i
          · exact hzAN.2.2.symm
          · exact hb₁N.2.symm
          · exact hb₂N.2
        have hdisj4 : P.Disjoint ext4 := by
          intro v hvP hv4
          have hvU : v ∈ Used := Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hvP))
          simp only [ext4, List.mem_cons, List.mem_nil_iff, or_false] at hv4
          rcases hv4 with rfl | rfl | rfl | rfl
          · exact hzAnot hvU
          · exact hb₁not hvU
          · exact hxP hvP
          · exact hb₂not hvU
        let P' := P ++ ext4
        have hP'_P : IsPath G P' := isPath_append hP hext4_P hdisj4 (fun _ _ => hzAN.2.1)
        have hP'_len : P'.length = P.length + 4 := by simp [P', ext4]
        refine ⟨P', by omega, hP'_P, by rw [Finset.card_insert_of_notMem hxT]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; rcases List.mem_append.mp hv with h1 | h2
          · exact hPAB v h1
          · simp only [ext4, List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ hzAN.1
            · exact Finset.mem_union_right _ hb₁N.1
            · exact Finset.mem_union_left _ hxA
            · exact Finset.mem_union_right _ hb₂N.1
        · dsimp [P']; rw [List.getElem_append_left (by omega)]; exact hP0
        · have hlast : P'[P'.length - 1]'(by omega) = b₂ := by
            dsimp [P']; rw [List.getElem_append_right (by rw [List.length_append]; simp [ext4])]
            simp [ext4]
          rw [hlast]; exact hb₂G
        · have hPA' : P'.toFinset ∩ A = (P.toFinset ∩ A) ∪ {zA, x} := by
            ext v; simp only [P', ext4, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
            constructor
            · rintro ⟨hvP | (rfl | rfl | rfl | rfl), hvA⟩
              · exact Or.inl ⟨hvP, hvA⟩
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvA (Finset.disjoint_right.mp hdisj hb₁N.1)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hvA (Finset.disjoint_right.mp hdisj hb₂N.1)
            · rintro (⟨hvP, hvA⟩ | (rfl | rfl))
              · exact ⟨Or.inl hvP, hvA⟩
              · exact ⟨Or.inr (Or.inl rfl), hzAN.1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hxA⟩
          have hPB' : P'.toFinset ∩ B = (P.toFinset ∩ B) ∪ {b₁, b₂} := by
            ext v; simp only [P', ext4, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
            constructor
            · rintro ⟨hvP | (rfl | rfl | rfl | rfl), hvB⟩
              · exact Or.inl ⟨hvP, hvB⟩
              · exact absurd hvB (Finset.disjoint_left.mp hdisj hzAN.1)
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvB (Finset.disjoint_left.mp hdisj hxA)
              · exact Or.inr (Or.inr rfl)
            · rintro (⟨hvP, hvB⟩ | (rfl | rfl))
              · exact ⟨Or.inl hvP, hvB⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hb₁N.1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hb₂N.1⟩
          have hdA : Disjoint (P.toFinset ∩ A) {zA, x} := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvP := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl; exact hdisj4 hvP (by simp [ext4]); exact hxP hvP
          have hdB : Disjoint (P.toFinset ∩ B) {b₁, b₂} := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvP := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl; exact hdisj4 hvP (by simp [ext4]); exact hdisj4 hvP (by simp [ext4])
          rw [hPA', hPB', Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB,
            Finset.card_pair hzAx, Finset.card_pair hb12_ne]
          omega
        · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact List.mem_append_right P (by simp [ext4])
          · exact List.mem_append_left ext4 (hPcov y hyT)
  obtain ⟨P₂, hP₂2, hP₂, hP₂len, hP₂AB, hP₂0, hP₂L_G, hP₂bal, hP₂_covLA⟩ := habsorbLA L_A Subset.rfl
  -- Step 3: Absorb all remaining vertices of `L_B` (`+3` in `A`, `+3` in `B` per vertex, preserving balance!)
  have habsorbLB : ∀ T : Finset V, T ⊆ L_B →
      ∃ P : List V, ∃ hP2 : 2 ≤ P.length, IsPath G P ∧ P.length ≤ 2 + 5 * M.length + 4 * L_A.card + 6 * T.card ∧
        (∀ v ∈ P, v ∈ A ∪ B) ∧
        P[0]'(by omega) = a₀ ∧ P[P.length - 1]'(by omega) ∈ GoodB ∧
        (P.toFinset ∩ A).card = (P.toFinset ∩ B).card + M.length ∧
        (∀ x ∈ L_A, x ∈ P) ∧ (∀ y ∈ T, y ∈ P) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨P₂, hP₂2, hP₂, by omega, hP₂AB, hP₂0, hP₂L_G, hP₂bal, hP₂_covLA, by simp⟩
    | @insert y T hyT ih =>
      intro hsub
      have hTsub : T ⊆ L_B := (Finset.subset_insert y T).trans hsub
      have hyLB : y ∈ L_B := hsub (Finset.mem_insert_self y T)
      have hyB : y ∈ B := (Finset.mem_filter.mp hyLB).1
      obtain ⟨P, hP2, hP, hPlen, hPAB, hP0, hPL_G, hPbal, hPcovLA, hPcovLB⟩ := ih hTsub
      have hTcard : T.card ≤ L_B.card := Finset.card_le_card hTsub
      by_cases hyP : y ∈ P
      · refine ⟨P, hP2, hP, by rw [Finset.card_insert_of_notMem hyT]; omega, hPAB, hP0, hPL_G, hPbal, hPcovLA, ?_⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT; exact hyP; exact hPcovLB z hzT
      · let cur := P[P.length - 1]'(by omega)
        let Used := P.toFinset ∪ L_A ∪ L_B
        have hUsed_card : Used.card ≤ P.length + L_A.card + L_B.card := by
          have h1 := Finset.card_union_le (P.toFinset ∪ L_A) L_B
          have h2 := Finset.card_union_le P.toFinset L_A
          have h3 := List.toFinset_card_le P; dsimp only [Used]; omega
        have hdegy := hminB y hyB
        obtain ⟨a₁, ha₁N, a₂, ha₂N, ha₁not, ha₂not, ha12_ne⟩ :=
          exists_two_mem_sdiff_of_card_lt (S := A.filter (G.Adj y)) (U := Used) (by dsimp [degIn] at hdegy; omega)
        rw [Finset.mem_filter] at ha₁N ha₂N
        have ha₁G : a₁ ∈ GoodA := Finset.mem_sdiff.mpr ⟨ha₁N.1, fun h => ha₁not (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
        have ha₂G : a₂ ∈ GoodA := Finset.mem_sdiff.mpr ⟨ha₂N.1, fun h => ha₂not (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
        obtain ⟨b₂, hb₂N, hb₂not⟩ := exists_mem_sdiff_of_card_lt (S := B.filter (G.Adj a₂)) (U := Used)
          (by have := hGoodA_deg a₂ ha₂G; dsimp [degIn] at this; omega)
        rw [Finset.mem_filter] at hb₂N
        have hb₂G : b₂ ∈ GoodB := Finset.mem_sdiff.mpr ⟨hb₂N.1, fun h => hb₂not (Finset.mem_union_right _ h)⟩
        obtain ⟨zA, hzAN, hzAnot⟩ := exists_mem_sdiff_of_card_lt (S := A.filter (G.Adj cur)) (U := Used ∪ {a₁, a₂})
          (by have := hGoodB_deg cur hPL_G; have h1 := Finset.card_union_le Used {a₁, a₂}; have h2 : ({a₁, a₂} : Finset V).card ≤ 2 := Finset.card_le_two; dsimp [degIn] at this; omega)
        rw [Finset.mem_filter] at hzAN
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hzAnot
        have hzAG : zA ∈ GoodA := Finset.mem_sdiff.mpr ⟨hzAN.1, fun h => hzAnot.1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
        have hcomm := card_common_neighbors_ge G B zA a₁
        have hdzA := hGoodA_deg zA hzAG
        have hda1 := hGoodA_deg a₁ ha₁G
        obtain ⟨zB, hzBN, hzBnot⟩ := exists_mem_sdiff_of_card_lt
          (S := B.filter fun v => G.Adj zA v ∧ G.Adj a₁ v) (U := insert b₂ Used)
          (by have := Finset.card_insert_le b₂ Used; omega)
        rw [Finset.mem_filter] at hzBN
        rw [Finset.mem_insert, not_or] at hzBnot
        -- Pairwise distinctness of `[zA, zB, a₁, y, a₂, b₂]`:
        have hzAa1 : zA ≠ a₁ := hzAnot.2.1
        have hzAa2 : zA ≠ a₂ := hzAnot.2.2
        have hzBy : zB ≠ y := fun h => hzBnot.2 (Finset.mem_union_right _ (h ▸ hyLB))
        have hzBb2 : zB ≠ b₂ := hzBnot.1
        have hyb2 : y ≠ b₂ := fun h => hb₂not (Finset.mem_union_right _ (h ▸ hyLB))
        have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        let ext6 : List V := [zA, zB, a₁, y, a₂, b₂]
        have hext6_P : IsPath G ext6 := by
          refine ⟨by simp [ext6, hzAa1, hzAa2, ha12_ne, hzBy, hzBb2, hyb2,
            hAB_ne zA hzAN.1 zB hzBN.1, hAB_ne zA hzAN.1 y hyB, hAB_ne zA hzAN.1 b₂ hb₂N.1,
            (hAB_ne a₁ ha₁N.1 zB hzBN.1).symm, (hAB_ne a₂ ha₂N.1 zB hzBN.1).symm,
            hAB_ne a₁ ha₁N.1 y hyB, hAB_ne a₁ ha₁N.1 b₂ hb₂N.1,
            (hAB_ne a₂ ha₂N.1 y hyB).symm, hAB_ne a₂ ha₂N.1 b₂ hb₂N.1], fun i hi => ?_⟩
          have hi5 : i < 5 := by simp [ext6] at hi; omega
          interval_cases i
          · exact hzBN.2.1
          · exact hzBN.2.2.symm
          · exact ha₁N.2.symm
          · exact ha₂N.2
          · exact hb₂N.2
        have hdisj6 : P.Disjoint ext6 := by
          intro v hvP hv6
          have hvU : v ∈ Used := Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hvP))
          simp only [ext6, List.mem_cons, List.mem_nil_iff, or_false] at hv6
          rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hzAnot.1 hvU
          · exact hzBnot.2 hvU
          · exact ha₁not hvU
          · exact hyP hvP
          · exact ha₂not hvU
          · exact hb₂not hvU
        let P' := P ++ ext6
        have hP'_P : IsPath G P' := isPath_append hP hext6_P hdisj6 (fun _ _ => hzAN.2)
        have hP'_len : P'.length = P.length + 6 := by simp [P', ext6]
        refine ⟨P', by omega, hP'_P, by rw [Finset.card_insert_of_notMem hyT]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; rcases List.mem_append.mp hv with h1 | h2
          · exact hPAB v h1
          · simp only [ext6, List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ hzAN.1
            · exact Finset.mem_union_right _ hzBN.1
            · exact Finset.mem_union_left _ ha₁N.1
            · exact Finset.mem_union_right _ hyB
            · exact Finset.mem_union_left _ ha₂N.1
            · exact Finset.mem_union_right _ hb₂N.1
        · dsimp [P']; rw [List.getElem_append_left (by omega)]; exact hP0
        · have hlast : P'[P'.length - 1]'(by omega) = b₂ := by
            dsimp [P']; rw [List.getElem_append_right (by rw [List.length_append]; simp [ext6])]
            simp [ext6]
          rw [hlast]; exact hb₂G
        · have hPA' : P'.toFinset ∩ A = (P.toFinset ∩ A) ∪ {zA, a₁, a₂} := by
            ext v; simp only [P', ext6, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
            constructor
            · rintro ⟨hvP | (rfl | rfl | rfl | rfl | rfl | rfl), hvA⟩
              · exact Or.inl ⟨hvP, hvA⟩
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvA (Finset.disjoint_right.mp hdisj hzBN.1)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd hvA (Finset.disjoint_right.mp hdisj hyB)
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd hvA (Finset.disjoint_right.mp hdisj hb₂N.1)
            · rintro (⟨hvP, hvA⟩ | (rfl | rfl | rfl))
              · exact ⟨Or.inl hvP, hvA⟩
              · exact ⟨Or.inr (Or.inl rfl), hzAN.1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ha₁N.1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ha₂N.1⟩
          have hPB' : P'.toFinset ∩ B = (P.toFinset ∩ B) ∪ {zB, y, b₂} := by
            ext v; simp only [P', ext6, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
            constructor
            · rintro ⟨hvP | (rfl | rfl | rfl | rfl | rfl | rfl), hvB⟩
              · exact Or.inl ⟨hvP, hvB⟩
              · exact absurd hvB (Finset.disjoint_left.mp hdisj hzAN.1)
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvB (Finset.disjoint_left.mp hdisj ha₁N.1)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd hvB (Finset.disjoint_left.mp hdisj ha₂N.1)
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rintro (⟨hvP, hvB⟩ | (rfl | rfl | rfl))
              · exact ⟨Or.inl hvP, hvB⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hzBN.1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hyB⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hb₂N.1⟩
          have hdA : Disjoint (P.toFinset ∩ A) {zA, a₁, a₂} := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvP := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> exact hdisj6 hvP (by simp [ext6])
          have hdB : Disjoint (P.toFinset ∩ B) {zB, y, b₂} := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvP := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> exact hdisj6 hvP (by simp [ext6])
          have hcA3 : ({zA, a₁, a₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hzAa1, hzAa2]), Finset.card_pair ha12_ne]
          have hcB3 : ({zB, y, b₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hzBy, hzBb2]), Finset.card_pair hyb2]
          rw [hPA', hPB', Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB, hcA3, hcB3]
          omega
        · intro x hx; exact List.mem_append_left ext6 (hPcovLA x hx)
        · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · exact List.mem_append_right P (by simp [ext6])
          · exact List.mem_append_left ext6 (hPcovLB z hzT)
  obtain ⟨P, hP2, hP, hPlen, hPAB, hP0, hPL_G, hPbal, hPcovLA, hPcovLB⟩ := habsorbLB L_B Subset.rfl
  -- Step 4: Close `P` (from `a₀ ∈ GoodA` to `b_end ∈ GoodB`) using `lem_hamconnectedbipartite` on `(A', B')`!
  let b_end := P[P.length - 1]'(by omega)
  have hb_endB : b_end ∈ B := (Finset.mem_sdiff.mp hPL_G).1
  let A' := insert a₀ (A \ P.toFinset)
  let B' := insert b_end (B \ P.toFinset)
  have ha₀_not_diff : a₀ ∉ A \ P.toFinset := by simp [← hP0, List.getElem_mem]
  have hb_not_diff : b_end ∉ B \ P.toFinset := by simp [b_end, List.getElem_mem]
  have hA'_sub : A' ⊆ A := Finset.insert_subset ha₀A Finset.sdiff_subset
  have hB'_sub : B' ⊆ B := Finset.insert_subset hb_endB Finset.sdiff_subset
  have hdisj' : Disjoint A' B' := hdisj.mono hA'_sub hB'_sub
  have hA'_card : A'.card = A.card - (P.toFinset ∩ A).card + 1 := by
    rw [Finset.card_insert_of_notMem ha₀_not_diff]
    have h1 := Finset.card_sdiff_add_card_inter A P.toFinset
    rw [Finset.inter_comm] at h1; omega
  have hB'_card : B'.card = B.card - (P.toFinset ∩ B).card + 1 := by
    rw [Finset.card_insert_of_notMem hb_not_diff]
    have h1 := Finset.card_sdiff_add_card_inter B P.toFinset
    rw [Finset.inter_comm] at h1; omega
  have hPA_le : (P.toFinset ∩ A).card ≤ P.length := (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le P)
  have hPB_le : (P.toFinset ∩ B).card ≤ P.length := (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le P)
  have hm_eq : A'.card = B'.card := by omega
  let m := A'.card
  have hm3 : 3 ≤ m := by omega
  have hA'_deg : ∀ a ∈ A', m + 2 < 2 * degIn G B' a := by
    intro a ha
    have haG : a ∈ GoodA := by
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · exact ha₀G
      · rw [Finset.mem_sdiff, List.mem_toFinset] at ha1
        exact Finset.mem_sdiff.mpr ⟨ha1.1, fun hLA => ha1.2 (hPcovLA a hLA)⟩
    have hda := hGoodA_deg a haG
    have hdiff := degIn_sdiff G hB'_sub a
    have hdiff_le : degIn G (B \ B') a ≤ (B \ B').card := Finset.card_le_card (Finset.filter_subset _ _)
    have hBB' : (B \ B').card = B.card - B'.card := Finset.card_sdiff_of_subset hB'_sub
    omega
  have hB'_deg : ∀ b ∈ B', m + 2 < 2 * degIn G A' b := by
    intro b hb
    have hbG : b ∈ GoodB := by
      rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact hPL_G
      · rw [Finset.mem_sdiff, List.mem_toFinset] at hb1
        exact Finset.mem_sdiff.mpr ⟨hb1.1, fun hLB => hb1.2 (hPcovLB b hLB)⟩
    have hdb := hGoodB_deg b hbG
    have hdiff := degIn_sdiff G hA'_sub b
    have hdiff_le : degIn G (A \ A') b ≤ (A \ A').card := Finset.card_le_card (Finset.filter_subset _ _)
    have hAA' : (A \ A').card = A.card - A'.card := Finset.card_sdiff_of_subset hA'_sub
    omega
  obtain ⟨Q, hQ, hQmem, hQ0, hQL⟩ := lem_hamconnectedbipartite G hdisj' hm3 rfl hm_eq.symm hA'_deg hB'_deg
    (Finset.mem_insert_self a₀ _) (Finset.mem_insert_self b_end _)
  have hQlen : Q.length = 2 * m := by
    rw [← List.toFinset_card_of_nodup hQ.1]
    have heq : Q.toFinset = A' ∪ B' := by ext v; rw [List.mem_toFinset]; exact hQmem v
    rw [heq, Finset.card_union_of_disjoint hdisj']; omega
  have hQ0' : Q[0]'(by omega) = a₀ := by
    rcases List.head?_eq_some_iff.mp hQ0 with ⟨t, ht⟩
    simp [ht]
  have hQL' : Q[Q.length - 1]'(by omega) = b_end := by
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hQlen; omega)] at hQL
    have h1 := Option.some.inj hQL
    rwa [List.getLast_eq_getElem] at h1
  -- Reverse `Q` to go from `b_end` to `a₀`, then glue `P` and `Q.reverse` via `isCycle_glue_two_paths`!
  let Qr := Q.reverse
  have hQr : IsPath G Qr := isPath_reverse hQ
  have hQr_len : Qr.length = Q.length := List.length_reverse
  have hQr0 : Qr[0]'(by omega) = b_end := by
    dsimp [Qr]; rw [List.getElem_reverse (by rw [List.length_reverse]; omega)]; simpa using hQL'
  have hQrL : Qr[Qr.length - 1]'(by omega) = a₀ := by
    dsimp [Qr]; rw [List.getElem_reverse (by rw [List.length_reverse]; omega)]
    have hidx : Q.length - 1 - (Q.reverse.length - 1) = 0 := by rw [List.length_reverse]; omega
    simp only [hidx]; exact hQ0'
  have hinter : ∀ v, v ∈ P → v ∈ Qr → v = a₀ ∨ v = b_end := by
    intro v hvP hvQr
    have hvQ : v ∈ A' ∪ B' := (hQmem v).mp (List.mem_reverse.mp hvQr)
    rcases Finset.mem_union.mp hvQ with hvA' | hvB'
    · rcases Finset.mem_insert.mp hvA' with rfl | hv1
      · exact Or.inl rfl
      · exact absurd (List.mem_toFinset.mpr hvP) (Finset.mem_sdiff.mp hv1).2
    · rcases Finset.mem_insert.mp hvB' with rfl | hv2
      · exact Or.inr rfl
      · exact absurd (List.mem_toFinset.mpr hvP) (Finset.mem_sdiff.mp hv2).2
  obtain ⟨hC, hCmem⟩ := isCycle_glue_two_paths hP hQr hP2 (by omega) (by omega) hP0 rfl hQr0 hQrL hinter
  refine ⟨P.dropLast ++ Qr.dropLast, hC.1, hC.2.1, fun v => ?_, hC.2.2⟩
  rw [hCmem]
  constructor
  · rintro (hvP | hvQr)
    · exact hPAB v hvP
    · rcases Finset.mem_union.mp ((hQmem v).mp (List.mem_reverse.mp hvQr)) with h1 | h2
      · exact Finset.mem_union_left _ (hA'_sub h1)
      · exact Finset.mem_union_right _ (hB'_sub h2)
  · intro hvAB
    by_cases hvP : v ∈ P
    · exact Or.inl hvP
    · right
      rw [List.mem_reverse, hQmem]
      rcases Finset.mem_union.mp hvAB with hvA | hvB
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hvA, by simp [hvP]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hvB, by simp [hvP]⟩))

end Structural

/-!
## Part 4: Three-Case Probabilistic Assembly & Main Theorem `JSP000503.erdos_622`
- `exp_neg_le_inv`, `exp_neg_le_four_div_sq` (elementary exponential tail decay without `Tendsto`)
- `lem_bidense_edge_transfer`, `lem_bidense` (Case 1: bi-dense -> `dirac_stability` + `lem_FK`)
- `lem_near2c` (Case 2: almost two cliques -> `lem_xmatch` + `lem_twocliqueshamilton`)
- `lem_nearbip_conc`, `lem_nearbip_finish`, `lem_nearbip` (Case 3: almost bipartite -> `lem_balancedcutbigmatching` + `lem_bipartitehamilton`)
- `erdos_622` (unconditional Erdős–Faudree conjecture for all `n ≥ 1`)
-/

section ThreeCaseAssembly

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

private lemma exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 4 / x ^ 2 := by
  have hx2 : 0 < x / 2 := by linarith
  have h1 : Real.exp (-(x / 2)) ≤ 1 / (x / 2) := exp_neg_le_inv hx2
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  calc Real.exp (-(x / 2)) * Real.exp (-(x / 2))
      ≤ (1 / (x / 2)) * (1 / (x / 2)) :=
        mul_le_mul h1 h1 (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = 4 / x ^ 2 := by field_simp; ring

private lemma degIn_inter_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A S : Finset V) (v : V) :
    degIn G (A ∩ S) v = (S ∩ (A.filter (G.Adj v))).card := by
  dsimp [degIn]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter]; tauto

private lemma degIn_eq_inter_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degIn G S v = (S ∩ (Finset.univ.filter (G.Adj v))).card := by
  dsimp [degIn]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]

private lemma card_base_sub_bad_le_good {α : Type*} [DecidableEq α]
    (Base Good Bad : Finset α) (h : ∀ x ∈ Base, x ∈ Good ∨ x ∈ Bad) :
    (Base.card : ℝ) - (Bad.card : ℝ) ≤ (Good.card : ℝ) := by
  have hsub : Base ⊆ Good ∪ Bad := fun x hx => Finset.mem_union.mpr (h x hx)
  have hnat : Base.card ≤ Good.card + Bad.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Good Bad)
  have hR : (Base.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hnat
  linarith

private lemma exists_exact_card_near {n : ℕ} (A₀ : Finset (Fin (2 * n))) :
    ∃ A' : Finset (Fin (2 * n)), A'.card = n ∧
      (∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (B : Finset (Fin (2 * n))),
        (dirEdges G A' B : ℝ) ≤ (dirEdges G A₀ B : ℝ) + |(n : ℝ) - (A₀.card : ℝ)| * (2 * (n : ℝ))) := by
  by_cases hle : A₀.card ≤ n
  · have hrem : n - A₀.card ≤ (Finset.univ \ A₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint A₀ T := Finset.disjoint_sdiff.mono_right hTsub
    refine ⟨A₀ ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega, fun G _ B => ?_⟩
    rw [dirEdges_union_left G hdisj, Nat.cast_add]
    have hTB : dirEdges G T B ≤ T.card * (2 * n) := by
      calc dirEdges G T B ≤ T.card * B.card := dirEdges_le_mul G T B
        _ ≤ T.card * (2 * n) := Nat.mul_le_mul_left _ (by simpa [Fintype.card_fin] using Finset.card_le_univ B)
    have hTB_R : (dirEdges G T B : ℝ) ≤ ((n - A₀.card : ℕ) : ℝ) * (2 * (n : ℝ)) := by
      rw [← hTcard]; exact_mod_cast hTB
    have hsubR : ((n - A₀.card : ℕ) : ℝ) = (n : ℝ) - (A₀.card : ℝ) := Nat.cast_sub hle
    have habs : (n : ℝ) - (A₀.card : ℝ) ≤ |(n : ℝ) - (A₀.card : ℝ)| := le_abs_self _
    have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    nlinarith
  · obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (show n ≤ A₀.card by omega)
    refine ⟨A', hA'card, fun G _ B => ?_⟩
    have hmono : (dirEdges G A' B : ℝ) ≤ (dirEdges G A₀ B : ℝ) := by
      exact_mod_cast dirEdges_mono G hA'sub Subset.rfl
    have hnn : (0 : ℝ) ≤ |(n : ℝ) - (A₀.card : ℝ)| * (2 * (n : ℝ)) := by positivity
    linarith

/-- **Frieze–Kannan Bidenseness Transfer Helper (`lem_bidense_edge_transfer`):**
If `G` is `ε`-bidense, `P` is an `η`-regular Frieze–Kannan partition (`η = ε / 1000`), and `S`
roughly halves `Fin (2 * n)` and every large part `X ∈ P_big`, then ANY two subsets
`A', B' ⊆ S` of size `≥ (1 / 2 - ε / 100) * |S|` satisfy `6 * |S| < dirEdges G A' B'`. -/
private lemma lem_bidense_edge_transfer {n : ℕ} (hn : 10 ^ 12 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    {ε : ℝ} (hε_lo : (1 : ℝ) / 10 ^ 9 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (hbid : ∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n → ε * (n : ℝ) ^ 2 ≤ (dirEdges G A B : ℝ))
    (P : Finset (Finset (Fin (2 * n))))
    (hPne : ∀ X ∈ P, X.Nonempty)
    (hPpd : (P : Set (Finset (Fin (2 * n)))).PairwiseDisjoint id)
    (hPcov : P.biUnion id = Finset.univ)
    (hFK : ∀ A B : Finset (Fin (2 * n)),
      |(dirEdges G A B : ℝ) -
        ∑ X ∈ P, ∑ Y ∈ P,
          (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
            (dirEdges G X Y : ℝ)| ≤ (ε / 1000) * (2 * (n : ℝ)) ^ 2)
    {S : Finset (Fin (2 * n))}
    (hS_card : |(S.card : ℝ) - (n : ℝ)| ≤ (ε / 1000) * (n : ℝ))
    (hS_parts : ∀ X ∈ P, (ε / 1000) * (2 * (n : ℝ)) / (P.card : ℝ) ≤ (X.card : ℝ) →
      |((S ∩ X).card : ℝ) - (X.card : ℝ) / 2| ≤ (ε / 1000) * (X.card : ℝ))
    {A' B' : Finset (Fin (2 * n))} (hA'S : A' ⊆ S) (hB'S : B' ⊆ S)
    (hA'_card : (1 / 2 - ε / 100) * (S.card : ℝ) ≤ (A'.card : ℝ))
    (hB'_card : (1 / 2 - ε / 100) * (S.card : ℝ) ≤ (B'.card : ℝ)) :
    6 * S.card < dirEdges G A' B' := by
  classical
  let η : ℝ := ε / 1000
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hnR : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by linarith
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    have hPne' : P.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (Finset.univ : Finset (Fin (2 * n))) = ∅ := by rw [← hPcov, hemp]; simp
      have : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      exact Finset.not_nonempty_empty (h0 ▸ this)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hPne')
  let P_big := P.filter fun X => η * (2 * (n : ℝ)) / (P.card : ℝ) ≤ (X.card : ℝ)
  have hsum_P_card : ∑ X ∈ P, (X.card : ℝ) = 2 * (n : ℝ) := by
    have hnat : ∑ X ∈ P, X.card = 2 * n := by
      have h1 : (P.biUnion id).card = ∑ X ∈ P, X.card := Finset.card_biUnion hPpd
      rw [hPcov, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    exact_mod_cast hnat
  -- Step 1: Trim `A'`, `B'` to exact size `k_t := ceil((1/2 - ε/100) * S.card)`.
  let k_t : ℕ := Nat.ceil ((1 / 2 - ε / 100) * (S.card : ℝ))
  have hkA : k_t ≤ A'.card := Nat.ceil_le.mpr hA'_card
  have hkB : k_t ≤ B'.card := Nat.ceil_le.mpr hB'_card
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hkA
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq hkB
  have hkt_lo : (1 / 2 - ε / 100) * (S.card : ℝ) ≤ (k_t : ℝ) := Nat.le_ceil _
  have hkt_hi : (k_t : ℝ) ≤ (1 / 2 - ε / 100) * (S.card : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  have hS_lo : (1 - η) * (n : ℝ) ≤ (S.card : ℝ) := by dsimp [η]; linarith [(abs_le.mp hS_card).1]
  have hS_hi : (S.card : ℝ) ≤ (1 + η) * (n : ℝ) := by dsimp [η]; linarith [(abs_le.mp hS_card).2]
  have hεn_ge : (1000 : ℝ) ≤ ε * (n : ℝ) := by
    have hmul := mul_le_mul hε_lo hnR (by norm_num) (by linarith)
    norm_num at hmul; linarith
  have h2kt_near : |(n : ℝ) - 2 * (k_t : ℝ)| ≤ 0.025 * ε * (n : ℝ) := by
    rw [abs_le]
    have h1 : (2 : ℝ) ≤ 0.002 * ε * (n : ℝ) := by linarith
    dsimp [η] at hS_lo hS_hi
    constructor <;> nlinarith
  -- Helper: blow up any `C₁ ⊆ S` with `C₁.card = k_t` to `C₀` with `|C₀ ∩ X| ≤ 2 |C₁ ∩ X|` everywhere and `|n - C₀.card| ≤ 0.035 ε n`.
  have hblow : ∀ C₁ : Finset (Fin (2 * n)), C₁ ⊆ S → C₁.card = k_t →
      ∃ C₀ : Finset (Fin (2 * n)),
        (∀ X ∈ P, (C₀ ∩ X).card ≤ 2 * (C₁ ∩ X).card) ∧
        |(n : ℝ) - (C₀.card : ℝ)| ≤ 0.035 * ε * (n : ℝ) := by
    intro C₁ hC₁S hC₁card
    have hex : ∀ X : Finset (Fin (2 * n)),
        ∃ T : Finset (Fin (2 * n)), T ⊆ X ∧
          T.card = if X ∈ P_big then min X.card (2 * (C₁ ∩ X).card) else 0 := by
      intro X
      by_cases hXb : X ∈ P_big
      · obtain ⟨T, hTX, hTc⟩ := Finset.exists_subset_card_eq (min_le_left X.card (2 * (C₁ ∩ X).card))
        exact ⟨T, hTX, by simp [hXb, hTc]⟩
      · exact ⟨∅, Finset.empty_subset X, by simp [hXb]⟩
    let f : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) := fun X => (hex X).choose
    have hf_sub : ∀ X, f X ⊆ X := fun X => (hex X).choose_spec.1
    have hf_card : ∀ X, (f X).card = if X ∈ P_big then min X.card (2 * (C₁ ∩ X).card) else 0 :=
      fun X => (hex X).choose_spec.2
    let C₀ : Finset (Fin (2 * n)) := P.biUnion f
    have hf_pd : (P : Set (Finset (Fin (2 * n)))).PairwiseDisjoint f := fun X hX Y hY hXY =>
      (hPpd hX hY hXY).mono (hf_sub X) (hf_sub Y)
    have hC₀_inter : ∀ X ∈ P, C₀ ∩ X = f X := by
      intro X hX
      ext v
      simp only [C₀, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨Y, hY, hvY⟩, hvX⟩
        by_cases hYX : Y = X
        · subst hYX; exact hvY
        · exact absurd hvX (Finset.disjoint_left.mp (hPpd hY hX hYX) (hf_sub Y hvY))
      · intro hv; exact ⟨⟨X, hX, hv⟩, hf_sub X hv⟩
    have hC₀_le : ∀ X ∈ P, (C₀ ∩ X).card ≤ 2 * (C₁ ∩ X).card := by
      intro X hX; rw [hC₀_inter X hX, hf_card X]
      split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _
    have hC₀_card : (C₀.card : ℝ) = ∑ X ∈ P, ((f X).card : ℝ) := by
      have hnat : C₀.card = ∑ X ∈ P, (f X).card := Finset.card_biUnion hf_pd
      exact_mod_cast hnat
    have hC₁_sum : (C₁.card : ℝ) = ∑ X ∈ P, ((C₁ ∩ X).card : ℝ) := by
      have hnat : C₁.card = ∑ X ∈ P, (C₁ ∩ X).card := by
        have hpart : C₁ = P.biUnion fun X => C₁ ∩ X := by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro hv
            have : v ∈ P.biUnion id := by rw [hPcov]; exact Finset.mem_univ v
            rcases Finset.mem_biUnion.mp this with ⟨X, hX, hvX⟩
            exact ⟨X, hX, hv, hvX⟩
          · rintro ⟨_, _, hv, _⟩; exact hv
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion fun X hX Y hY hXY =>
          (hPpd hX hY hXY).mono Finset.inter_subset_right Finset.inter_subset_right
      exact_mod_cast hnat
    have hle_2C1 : (C₀.card : ℝ) ≤ 2 * (C₁.card : ℝ) := by
      rw [hC₀_card, hC₁_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun X hX => by
        have := hC₀_le X hX; rw [hC₀_inter X hX] at this; exact_mod_cast this
    have hdiff_le : 2 * (C₁.card : ℝ) - (C₀.card : ℝ) ≤ 8 * η * (n : ℝ) := by
      rw [hC₀_card, hC₁_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsplit : P = P_big ∪ (P \ P_big) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hbig : ∑ X ∈ P_big, (2 * ((C₁ ∩ X).card : ℝ) - ((f X).card : ℝ)) ≤ 4 * η * (n : ℝ) := by
        calc ∑ X ∈ P_big, (2 * ((C₁ ∩ X).card : ℝ) - ((f X).card : ℝ))
            ≤ ∑ X ∈ P_big, (2 * η * (X.card : ℝ)) := Finset.sum_le_sum fun X hX => by
              have hXP : X ∈ P := (Finset.mem_filter.mp hX).1
              have hXbig := (Finset.mem_filter.mp hX).2
              have hSX := (abs_le.mp (hS_parts X hXP hXbig)).2
              have hC1X_le : ((C₁ ∩ X).card : ℝ) ≤ ((S ∩ X).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hC₁S)
              rw [hf_card X]; simp only [hX, ↓reduceIte]
              by_cases hm : X.card ≤ 2 * (C₁ ∩ X).card
              · rw [min_eq_left hm]; dsimp [η]; linarith
              · rw [min_eq_right (le_of_not_ge hm)]; push_cast; nlinarith [(Nat.cast_nonneg X.card : (0 : ℝ) ≤ _)]
          _ ≤ ∑ X ∈ P, (2 * η * (X.card : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                mul_nonneg (by linarith) (Nat.cast_nonneg _)
          _ = 2 * η * ∑ X ∈ P, (X.card : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = 4 * η * (n : ℝ) := by rw [hsum_P_card]; ring
      have hsmall : ∑ X ∈ P \ P_big, (2 * ((C₁ ∩ X).card : ℝ) - ((f X).card : ℝ)) ≤ 4 * η * (n : ℝ) := by
        have hconst_nn : (0 : ℝ) ≤ 2 * (η * (2 * (n : ℝ)) / (P.card : ℝ)) :=
          mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (le_of_lt hη_pos) (by linarith)) (le_of_lt hP_pos))
        calc ∑ X ∈ P \ P_big, (2 * ((C₁ ∩ X).card : ℝ) - ((f X).card : ℝ))
            ≤ ∑ X ∈ P \ P_big, (2 * (η * (2 * (n : ℝ)) / (P.card : ℝ))) := Finset.sum_le_sum fun X hX => by
              rw [Finset.mem_sdiff] at hX
              have hXlt : (X.card : ℝ) < η * (2 * (n : ℝ)) / (P.card : ℝ) := by
                have hnf := hX.2; simp only [P_big, Finset.mem_filter, hX.1, true_and, not_le] at hnf; exact hnf
              have hC1X_le : ((C₁ ∩ X).card : ℝ) ≤ (X.card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right
              rw [hf_card X]; simp only [hX.2, ↓reduceIte, Nat.cast_zero, sub_zero]; linarith
          _ = ((P \ P_big).card : ℝ) * (2 * (η * (2 * (n : ℝ)) / (P.card : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (P.card : ℝ) * (2 * (η * (2 * (n : ℝ)) / (P.card : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hconst_nn
          _ = 4 * η * (n : ℝ) := by
              have hPne0 : (P.card : ℝ) ≠ 0 := hP_pos.ne'
              calc (P.card : ℝ) * (2 * (η * (2 * (n : ℝ)) / (P.card : ℝ)))
                  = 4 * η * (n : ℝ) * ((P.card : ℝ) / (P.card : ℝ)) := by ring
                _ = 4 * η * (n : ℝ) := by rw [div_self hPne0, mul_one]
      linarith
    refine ⟨C₀, hC₀_le, ?_⟩
    rw [abs_le] at h2kt_near ⊢
    rw [hC₁card] at hle_2C1 hdiff_le
    dsimp [η] at hdiff_le
    constructor <;> linarith
  obtain ⟨A₀, hA₀_le, hA₀_near⟩ := hblow A₁ (hA₁sub.trans hA'S) hA₁card
  obtain ⟨B₀, hB₀_le, hB₀_near⟩ := hblow B₁ (hB₁sub.trans hB'S) hB₁card
  obtain ⟨Astar, hAstar_card, hAstar_e⟩ := exists_exact_card_near A₀
  obtain ⟨Bstar, hBstar_card, hBstar_e⟩ := exists_exact_card_near B₀
  -- Step 2: Transfer `dirEdges G Astar Bstar ≥ ε n^2` to `dirEdges G A₀ B₀`.
  have hA0B0_ge : 0.86 * ε * (n : ℝ) ^ 2 ≤ (dirEdges G A₀ B₀ : ℝ) := by
    have h1 := hbid Astar Bstar hAstar_card hBstar_card
    have h2 := hAstar_e G Bstar
    have h3 : (dirEdges G A₀ Bstar : ℝ) ≤ (dirEdges G A₀ B₀ : ℝ) + |(n : ℝ) - (B₀.card : ℝ)| * (2 * (n : ℝ)) := by
      rw [dirEdges_symm G A₀ Bstar, dirEdges_symm G A₀ B₀]; exact hBstar_e G A₀
    nlinarith
  -- Step 3: Compare `FK_sum(A₀, B₀)` and `4 * FK_sum(A₁, B₁)` pointwise!
  let FKSum (X₀ Y₀ : Finset (Fin (2 * n))) : ℝ :=
    ∑ X ∈ P, ∑ Y ∈ P,
      (((X₀ ∩ X).card : ℝ) / (X.card : ℝ)) * (((Y₀ ∩ Y).card : ℝ) / (Y.card : ℝ)) * (dirEdges G X Y : ℝ)
  have hFK_0 := (abs_le.mp (hFK A₀ B₀)).2
  have hFK_1 := (abs_le.mp (hFK A₁ B₁)).1
  have hFK_comp : FKSum A₀ B₀ ≤ 4 * FKSum A₁ B₁ := by
    dsimp [FKSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Y hY => ?_
    have hXp : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hPne X hX))
    have hYp : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hPne Y hY))
    have hAX : ((A₀ ∩ X).card : ℝ) / (X.card : ℝ) ≤ 2 * (((A₁ ∩ X).card : ℝ) / (X.card : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hA₀_le X hX) (le_of_lt hXp)
    have hBY : ((B₀ ∩ Y).card : ℝ) / (Y.card : ℝ) ≤ 2 * (((B₁ ∩ Y).card : ℝ) / (Y.card : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hB₀_le Y hY) (le_of_lt hYp)
    have hmul : (((A₀ ∩ X).card : ℝ) / (X.card : ℝ)) * (((B₀ ∩ Y).card : ℝ) / (Y.card : ℝ)) ≤
        4 * ((((A₁ ∩ X).card : ℝ) / (X.card : ℝ)) * (((B₁ ∩ Y).card : ℝ) / (Y.card : ℝ))) := by
      calc (((A₀ ∩ X).card : ℝ) / (X.card : ℝ)) * (((B₀ ∩ Y).card : ℝ) / (Y.card : ℝ))
          ≤ (2 * (((A₁ ∩ X).card : ℝ) / (X.card : ℝ))) * (2 * (((B₁ ∩ Y).card : ℝ) / (Y.card : ℝ))) :=
            mul_le_mul hAX hBY (by positivity) (by positivity)
        _ = 4 * ((((A₁ ∩ X).card : ℝ) / (X.card : ℝ)) * (((B₁ ∩ Y).card : ℝ) / (Y.card : ℝ))) := by ring
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (dirEdges G X Y))
    linarith
  have hA1B1_ge : 0.2 * ε * (n : ℝ) ^ 2 ≤ (dirEdges G A₁ B₁ : ℝ) := by
    dsimp [FKSum] at hFK_comp; linarith
  have hA'B'_ge : (dirEdges G A₁ B₁ : ℝ) ≤ (dirEdges G A' B' : ℝ) := by
    exact_mod_cast dirEdges_mono G hA₁sub hB₁sub
  have hgoalR : (6 * S.card : ℝ) < (dirEdges G A' B' : ℝ) := by
    have h6S : (6 * S.card : ℝ) ≤ 12 * (n : ℝ) := by
      have : (S.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
      linarith
    have h200 : 200 * (n : ℝ) ≤ 0.2 * ε * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hεn_ge (by linarith : (0 : ℝ) ≤ (n : ℝ))
      linarith [show 0.2 * ε * (n : ℝ) ^ 2 = 0.2 * (ε * (n : ℝ) * (n : ℝ)) by ring]
    linarith
  exact_mod_cast hgoalR

/-- Helper for `lem_bidense`: a concentrated subset `S` in an `ε`-bidense graph with Frieze–Kannan
partition `P` is cyclic via `dirac_stability` + `lem_bidense_edge_transfer`. -/
private lemma lem_bidense_good_cyclic {n : ℕ} (hn : 10 ^ 12 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    {ε : ℝ} (hε_lo : (1 : ℝ) / 10 ^ 9 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (hbid : ∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n → ε * (n : ℝ) ^ 2 ≤ (dirEdges G A B : ℝ))
    (P : Finset (Finset (Fin (2 * n))))
    (hPne : ∀ X ∈ P, X.Nonempty)
    (hPpd : (P : Set (Finset (Fin (2 * n)))).PairwiseDisjoint id)
    (hPcov : P.biUnion id = Finset.univ)
    (hFK : ∀ A B : Finset (Fin (2 * n)),
      |(dirEdges G A B : ℝ) -
        ∑ X ∈ P, ∑ Y ∈ P,
          (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
            (dirEdges G X Y : ℝ)| ≤ (ε / 1000) * (2 * (n : ℝ)) ^ 2)
    {S : Finset (Fin (2 * n))}
    (hS_near : |(S.card : ℝ) - (n : ℝ)| ≤ (ε / 1000) * (n : ℝ))
    (hS_deg : ∀ v : Fin (2 * n), |(degIn G S v : ℝ) - ((n + 1 : ℕ) : ℝ) / 2| ≤ (ε / 1000) * (n : ℝ))
    (hS_parts : ∀ X ∈ P, (ε / 1000) * (2 * (n : ℝ)) / (P.card : ℝ) ≤ (X.card : ℝ) →
      |((S ∩ X).card : ℝ) - (X.card : ℝ) / 2| ≤ (ε / 1000) * (X.card : ℝ)) :
    IsCyclicSubset G S := by
  have hnR : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS_lo : (1 - ε / 1000) * (n : ℝ) ≤ (S.card : ℝ) := by linarith [(abs_le.mp hS_near).1]
  have hS_hi : (S.card : ℝ) ≤ (1 + ε / 1000) * (n : ℝ) := by linarith [(abs_le.mp hS_near).2]
  have hS100 : 100 ≤ S.card := by
    have h1 : (100 : ℝ) ≤ (S.card : ℝ) := by nlinarith
    exact_mod_cast h1
  have hdeg_stab : ∀ v ∈ S, (1 / 2 - ε / 100) * (S.card : ℝ) ≤ (degIn G S v : ℝ) := by
    intro v _
    have hdv : ((n + 1 : ℕ) : ℝ) / 2 - (ε / 1000) * (n : ℝ) ≤ (degIn G S v : ℝ) := by
      linarith [(abs_le.mp (hS_deg v)).1]
    have hn1 : (n : ℝ) / 2 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
    have h1 : (1 / 2 - ε / 100) * (S.card : ℝ) ≤ (1 / 2 - ε / 100) * ((1 + ε / 1000) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hS_hi (by linarith)
    have h2 : (1 / 2 - ε / 100) * (1 + ε / 1000) ≤ 1 / 2 - ε / 1000 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (n : ℝ))
    linarith
  have hstab := dirac_stability G hS100 (ε := ε / 100) (by linarith) (by linarith) hdeg_stab
  rcases hstab with hcyc | ⟨A', hA'S, hA'c, hA'ind⟩ | ⟨A', hA'S, B', hB'S, _, hA'c, hB'c, hABe⟩
  · exact hcyc
  · have hgt := lem_bidense_edge_transfer hn G hε_lo hε_hi hbid P hPne hPpd hPcov hFK
      hS_near hS_parts hA'S hA'S hA'c hA'c
    omega
  · have hgt := lem_bidense_edge_transfer hn G hε_lo hε_hi hbid P hPne hPpd hPcov hFK
      hS_near hS_parts hA'S hB'S hA'c hB'c
    omega

/-- **Lemma `lem:bidense` (Case 1 — Bi-dense graphs):**
There exists an absolute threshold `N_bid ≥ 10000` such that for every `n ≥ N_bid`, every
`(n + 1)`-regular graph `G` on `Fin (2 * n)` that is `(1 / 10^9)`-bidense has at least
`(1 / 2) * 2 ^ (2 * n)` cyclic subsets. -/
private lemma lem_bidense :
    ∃ N_bid : ℕ, 10000 ≤ N_bid ∧
      ∀ (n : ℕ), N_bid ≤ n →
        ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
          (∀ v : Fin (2 * n), G.degree v = n + 1) →
          (∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n →
            ((1 : ℝ) / 10 ^ 9) * (n : ℝ) ^ 2 ≤ (dirEdges G A B : ℝ)) →
          (1 : ℝ) / 2 * (2 : ℝ) ^ (2 * n) ≤
            ((@Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let ε : ℝ := (1 : ℝ) / 10 ^ 9
  let η : ℝ := ε / 1000
  obtain ⟨K_FK, hK_def⟩ : ∃ K : ℕ, K = 4 ^ (Nat.floor (1 / η ^ 2) + 1) := ⟨_, rfl⟩
  have hK_pos : (1 : ℝ) ≤ (K_FK : ℝ) := by
    have : 1 ≤ K_FK := by rw [hK_def]; exact Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  obtain ⟨N_bid, hN_def⟩ : ∃ N : ℕ, N = Nat.ceil (1000 * (K_FK : ℝ) ^ 2 / η ^ 4) + 10 ^ 12 := ⟨_, rfl⟩
  refine ⟨N_bid, by rw [hN_def]; omega, ?_⟩
  intro n hn G _ hreg hbid
  have hn12 : 10 ^ 12 ≤ n := by rw [hN_def] at hn; omega
  have hnR : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hη_pos : 0 < η := by dsimp [η, ε]; norm_num
  have hε_lo : (1 : ℝ) / 10 ^ 9 ≤ ε := le_rfl
  have hε_hi : ε ≤ 1 / 1000 := by dsimp [ε]; norm_num
  have hn_K : 1000 * (K_FK : ℝ) ^ 2 / η ^ 4 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (1000 * (K_FK : ℝ) ^ 2 / η ^ 4) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (1000 * (K_FK : ℝ) ^ 2 / η ^ 4) ≤ n by rw [hN_def] at hn; omega)
    exact (Nat.le_ceil _).trans h1
  have hV_pos : 0 < Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPcard, hPne, hPpd, hPcov, hFK⟩ := lem_FK hV_pos G hη_pos
  have hP_le_K : (P.card : ℝ) ≤ (K_FK : ℝ) := by rw [← hK_def] at hPcard; exact_mod_cast hPcard
  let P_big := P.filter fun X => η * (2 * (n : ℝ)) / (P.card : ℝ) ≤ (X.card : ℝ)
  let U := (Finset.univ : Finset (Finset (Fin (2 * n))))
  have hU_card : (U.card : ℝ) = (2 : ℝ) ^ (2 * n) := by
    change ((Finset.univ : Finset (Finset (Fin (2 * n)))).card : ℝ) = (2 : ℝ) ^ (2 * n)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; norm_cast
  -- Bad event 1: `|(S.card : ℝ) - n| ≥ η * n`.
  let BadSize := U.filter fun S => η * (n : ℝ) ≤ |(S.card : ℝ) - (n : ℝ)|
  have hBadSize : (BadSize.card : ℝ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 := card_subset_tail_two_sided (V := Fin (2 * n)) Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; omega) (δ := η * (n : ℝ)) (by positivity)
    have hcard_eq : BadSize = ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
        η * (n : ℝ) ≤ |((S ∩ Finset.univ).card : ℝ) - ((Finset.univ : Finset (Fin (2 * n))).card : ℝ) / 2|) := by
      ext S; simp only [BadSize, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring]
    rw [← hcard_eq, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at h1
    have hexp_eq : -2 * (η * (n : ℝ)) ^ 2 / ((2 * n : ℕ) : ℝ) = -(η ^ 2 * (n : ℝ)) := by
      push_cast; field_simp
    rw [hexp_eq] at h1
    have hdec : Real.exp (-(η ^ 2 * (n : ℝ))) ≤ 1 / (η ^ 2 * (n : ℝ)) := exp_neg_le_inv (by positivity)
    have hsmall : 2 * (1 / (η ^ 2 * (n : ℝ))) ≤ 1 / 8 := by
      have hη_le1 : η ≤ 1 := by dsimp [η, ε]; norm_num
      have h16 : 16 ≤ η ^ 2 * (n : ℝ) := by
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 4)).mp hn_K
        have hK1 : (1 : ℝ) ≤ (K_FK : ℝ) ^ 2 := by nlinarith
        have hηsq1 : η ^ 2 ≤ 1 := by nlinarith
        have hη2_le : η ^ 4 ≤ η ^ 2 := by
          have : η ^ 4 = η ^ 2 * η ^ 2 := by ring
          nlinarith [sq_nonneg η]
        have h1000 : 1000 ≤ (n : ℝ) * η ^ 4 := by linarith
        nlinarith [show (n : ℝ) * η ^ 4 ≤ (n : ℝ) * η ^ 2 from mul_le_mul_of_nonneg_left hη2_le (by linarith)]
      rw [show 2 * (1 / (η ^ 2 * (n : ℝ))) = 2 / (η ^ 2 * (n : ℝ)) by ring,
        div_le_iff₀ (by positivity)]
      have h8 := mul_le_mul_of_nonneg_left h16 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by positivity
    calc (BadSize.card : ℝ)
        ≤ 2 * (2 : ℝ) ^ (2 * n) * Real.exp (-(η ^ 2 * (n : ℝ))) := h1
      _ ≤ 2 * (2 : ℝ) ^ (2 * n) * (1 / (η ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (2 * (1 / (η ^ 2 * (n : ℝ)))) * (2 : ℝ) ^ (2 * n) := by ring
      _ ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_right hsmall h2n_nn
  -- Bad event 2: `∃ v, |degIn G S v - (n + 1) / 2| ≥ η * n`.
  let BadDegV (v : Fin (2 * n)) := U.filter fun S =>
    η * (n : ℝ) ≤ |(degIn G S v : ℝ) - ((n + 1 : ℕ) : ℝ) / 2|
  let BadDeg := Finset.univ.biUnion BadDegV
  have hBadDeg : (BadDeg.card : ℝ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hbi : (BadDeg.card : ℝ) ≤ ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * (4 / (η ^ 2 * (n : ℝ)) ^ 2) := by
      intro v
      let Nv := Finset.univ.filter (G.Adj v)
      have hNv_card : Nv.card = n + 1 := by
        have := degIn_univ G v; rw [hreg v] at this; exact this
      have h1 := card_subset_tail_two_sided (V := Fin (2 * n)) Nv
        (by rw [hNv_card]; omega) (δ := η * (n : ℝ)) (by positivity)
      have hcard_eq : BadDegV v = ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
          η * (n : ℝ) ≤ |((S ∩ Nv).card : ℝ) - (Nv.card : ℝ) / 2|) := by
        ext S; simp only [BadDegV, U, Finset.mem_filter, Finset.mem_univ, true_and,
          degIn_eq_inter_filter, hNv_card]; rfl
      rw [← hcard_eq, Fintype.card_fin, hNv_card] at h1
      have hexp_le : -2 * (η * (n : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ -(η ^ 2 * (n : ℝ)) := by
        have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [show -2 * (η * (n : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ) =
            -(2 * (η * (n : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ)) by ring,
          neg_le_neg_iff, le_div_iff₀ hn1_pos]
        nlinarith
      have hdec := (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_four_div_sq (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
    have hsum_le : ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) := by
      calc ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ)
          ≤ ∑ _v : Fin (2 * n), (2 * (2 : ℝ) ^ (2 * n) * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) := by
            simp [Fintype.card_fin]
    have hcoeff : (2 * (n : ℝ)) * (2 * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) ≤ 1 / 8 := by
      have hsimp : (2 * (n : ℝ)) * (2 * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) = 16 / (η ^ 4 * (n : ℝ)) := by
        field_simp; ring
      rw [hsimp, div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 4)).mp hn_K
      have hK1 : (1 : ℝ) ≤ (K_FK : ℝ) ^ 2 := by nlinarith
      have h1000 : 1000 ≤ η ^ 4 * (n : ℝ) := by linarith
      have h8 := mul_le_mul_of_nonneg_left h1000 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    have hrew : (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / (η ^ 2 * (n : ℝ)) ^ 2)) =
        ((2 * (n : ℝ)) * (2 * (4 / (η ^ 2 * (n : ℝ)) ^ 2))) * (2 : ℝ) ^ (2 * n) := by ring
    exact hbi.trans (hsum_le.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)))
  -- Bad event 3: `∃ X ∈ P_big, |(S ∩ X).card - X.card / 2| ≥ η * X.card`.
  let BadPartX (X : Finset (Fin (2 * n))) := U.filter fun S =>
    η * (X.card : ℝ) ≤ |((S ∩ X).card : ℝ) - (X.card : ℝ) / 2|
  let BadPart := P_big.biUnion BadPartX
  have hBadPart : (BadPart.card : ℝ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hbi : (BadPart.card : ℝ) ≤ ∑ X ∈ P_big, ((BadPartX X).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ X ∈ P_big, ((BadPartX X).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ))) := by
      intro X hX
      have hXP : X ∈ P := (Finset.mem_filter.mp hX).1
      have hXbig := (Finset.mem_filter.mp hX).2
      have hXpos : 0 < X.card := Finset.card_pos.mpr (hPne X hXP)
      have hXposR : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXpos
      have h1 := card_subset_tail_two_sided (V := Fin (2 * n)) X hXpos (δ := η * (X.card : ℝ)) (by positivity)
      rw [Fintype.card_fin] at h1
      have hX_lo : η * (2 * (n : ℝ)) / (K_FK : ℝ) ≤ (X.card : ℝ) := by
        have hPpos : (0 : ℝ) < (P.card : ℝ) := by
          have : 0 < P.card := Finset.card_pos.mpr ⟨X, hXP⟩
          exact Nat.cast_pos.mpr this
        exact (div_le_div_of_nonneg_left (by positivity) hPpos hP_le_K).trans hXbig
      have hexp_eq : -2 * (η * (X.card : ℝ)) ^ 2 / (X.card : ℝ) = -(2 * η ^ 2 * (X.card : ℝ)) := by
        field_simp
      rw [hexp_eq] at h1
      have hexp_le : -(2 * η ^ 2 * (X.card : ℝ)) ≤ -(4 * η ^ 3 * (n : ℝ) / (K_FK : ℝ)) := by
        have hmul : 2 * η ^ 2 * (η * (2 * (n : ℝ)) / (K_FK : ℝ)) ≤ 2 * η ^ 2 * (X.card : ℝ) :=
          mul_le_mul_of_nonneg_left hX_lo (by positivity)
        have : 2 * η ^ 2 * (η * (2 * (n : ℝ)) / (K_FK : ℝ)) = 4 * η ^ 3 * (n : ℝ) / (K_FK : ℝ) := by ring
        linarith
      have hdec := (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_inv (by positivity))
      have hinv : 1 / (4 * η ^ 3 * (n : ℝ) / (K_FK : ℝ)) = (K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)) := by
        field_simp
      rw [hinv] at hdec
      exact h1.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
    have hsum_le : ∑ X ∈ P_big, ((BadPartX X).card : ℝ) ≤
        (K_FK : ℝ) * (2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) := by
      calc ∑ X ∈ P_big, ((BadPartX X).card : ℝ)
          ≤ ∑ _X ∈ P_big, (2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) :=
            Finset.sum_le_sum hterm
        _ = (P_big.card : ℝ) * (2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) := by simp
        _ ≤ (K_FK : ℝ) * (2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) : (P_big.card : ℝ) ≤ (P.card : ℝ)).trans hP_le_K
    have hcoeff : (K_FK : ℝ) * (2 * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) ≤ 1 / 8 := by
      have hsimp : (K_FK : ℝ) * (2 * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) =
          (K_FK : ℝ) ^ 2 / (2 * η ^ 3 * (n : ℝ)) := by ring
      rw [hsimp, div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 4)).mp hn_K
      have hη_le1 : η ≤ 1 := by dsimp [η, ε]; norm_num
      have hη43 : η ^ 4 ≤ η ^ 3 := by
        have h3nn : (0 : ℝ) ≤ η ^ 3 := by positivity
        have : η ^ 4 = η * η ^ 3 := by ring
        nlinarith
      have hle_n : (n : ℝ) * η ^ 4 ≤ (n : ℝ) * η ^ 3 := mul_le_mul_of_nonneg_left hη43 (by linarith)
      have h1000 : 1000 * (K_FK : ℝ) ^ 2 ≤ η ^ 3 * (n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h1000 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hKnn : (0 : ℝ) ≤ (K_FK : ℝ) ^ 2 := by positivity
      linarith
    have hrew : (K_FK : ℝ) * (2 * (2 : ℝ) ^ (2 * n) * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ)))) =
        ((K_FK : ℝ) * (2 * ((K_FK : ℝ) / (4 * η ^ 3 * (n : ℝ))))) * (2 : ℝ) ^ (2 * n) := by ring
    exact hbi.trans (hsum_le.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)))
  -- Combine: every `S ∉ BadSize ∪ BadDeg ∪ BadPart` is cyclic!
  let Bad := BadSize ∪ BadDeg ∪ BadPart
  have hBad_card : (Bad.card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 : Bad.card ≤ BadSize.card + BadDeg.card + BadPart.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1R : (Bad.card : ℝ) ≤ (BadSize.card : ℝ) + (BadDeg.card : ℝ) + (BadPart.card : ℝ) := by exact_mod_cast h1
    linarith
  let Good := @Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ
  have hcover : ∀ S ∈ U, S ∈ Good ∨ S ∈ Bad := by
    intro S _
    by_cases hSbad : S ∈ Bad
    · exact Or.inr hSbad
    · left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hnotSize : S ∉ BadSize := fun h => hSbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotDeg : S ∉ BadDeg := fun h => hSbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotPart : S ∉ BadPart := fun h => hSbad (Finset.mem_union_right _ h)
      have hS_near : |(S.card : ℝ) - (n : ℝ)| ≤ η * (n : ℝ) := by
        simp only [BadSize, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotSize
        exact le_of_lt hnotSize
      have hS_parts : ∀ X ∈ P, η * (2 * (n : ℝ)) / (P.card : ℝ) ≤ (X.card : ℝ) →
          |((S ∩ X).card : ℝ) - (X.card : ℝ) / 2| ≤ η * (X.card : ℝ) := by
        intro X hXP hXbig
        have hXb : X ∈ P_big := Finset.mem_filter.mpr ⟨hXP, hXbig⟩
        have hnotX : S ∉ BadPartX X := fun h => hnotPart (Finset.mem_biUnion.mpr ⟨X, hXb, h⟩)
        simp only [BadPartX, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotX
        exact le_of_lt hnotX
      have hS_deg : ∀ v : Fin (2 * n), |(degIn G S v : ℝ) - ((n + 1 : ℕ) : ℝ) / 2| ≤ η * (n : ℝ) := by
        intro v
        have hnotv : S ∉ BadDegV v := fun h => hnotDeg (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, h⟩)
        simp only [BadDegV, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotv
        exact le_of_lt hnotv
      have hFK' : ∀ A B : Finset (Fin (2 * n)),
          |(dirEdges G A B : ℝ) -
            ∑ X ∈ P, ∑ Y ∈ P,
              (((A ∩ X).card : ℝ) / (X.card : ℝ)) * (((B ∩ Y).card : ℝ) / (Y.card : ℝ)) *
                (dirEdges G X Y : ℝ)| ≤ (ε / 1000) * (2 * (n : ℝ)) ^ 2 := by
        intro A B
        have h1 := hFK A B
        rw [Fintype.card_fin] at h1
        have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
        rwa [h2n] at h1
      exact lem_bidense_good_cyclic hn12 G hε_lo hε_hi hbid P hPne hPpd hPcov hFK' hS_near hS_deg hS_parts
  have hge := card_base_sub_bad_le_good U Good Bad hcover
  rw [hU_card] at hge
  linarith

/-- Helper for `lem_near2c`: a concentrated subset `S` containing at least 2 edges of a cross-matching
`M` between `A` and `univ \ A` is cyclic via `lem_twocliqueshamilton`. -/
private lemma lem_near2c_good_cyclic {n : ℕ} (hn : 10 ^ 14 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    {A : Finset (Fin (2 * n))}
    (hA_lo : n ≤ A.card) (hA_hi : (A.card : ℝ) ≤ (1 + 32 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ))
    (hminA : ∀ a ∈ A, 2 * n / 5 ≤ degIn G A a)
    (hminB : ∀ b ∈ Finset.univ \ A, 2 * n / 5 ≤ degIn G (Finset.univ \ A) b)
    (hLA0_card : ((A.filter fun a => degIn G A a < 19 * A.card / 20).card : ℝ) ≤ 1000 * ((1 : ℝ) / 10 ^ 9) * (n : ℝ))
    (hLB0_card : (((Finset.univ \ A).filter fun b => degIn G (Finset.univ \ A) b < 19 * (Finset.univ \ A).card / 20).card : ℝ) ≤
      1000 * ((1 : ℝ) / 10 ^ 9) * (n : ℝ))
    {M : List (Fin (2 * n) × Fin (2 * n))} (hM : IsMatchingIn G A (Finset.univ \ A) M)
    {S : Finset (Fin (2 * n))}
    (hnotA : |((S ∩ A).card : ℝ) - (A.card : ℝ) / 2| < (n : ℝ) / 200)
    (hnotB : |((S ∩ (Finset.univ \ A)).card : ℝ) - ((Finset.univ \ A).card : ℝ) / 2| < (n : ℝ) / 200)
    (hdegA_S : ∀ a ∈ A, |(degIn G (A ∩ S) a : ℝ) - (degIn G A a : ℝ) / 2| < (n : ℝ) / 200)
    (hdegB_S : ∀ b ∈ Finset.univ \ A, |(degIn G ((Finset.univ \ A) ∩ S) b : ℝ) - (degIn G (Finset.univ \ A) b : ℝ) / 2| < (n : ℝ) / 200)
    (hnotM : (1 : ℝ) < ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ)) :
    IsCyclicSubset G S := by
  let B := Finset.univ \ A
  let L_A0 := A.filter fun a => degIn G A a < 19 * A.card / 20
  let L_B0 := B.filter fun b => degIn G B b < 19 * B.card / 20
  have hnR : (10 ^ 14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAB_card : A.card + B.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ A; rw [Fintype.card_fin] at this; omega
  have hA_cardR : (n : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_lo
  have hB_cardR_lo : (1 - 32 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ) ≤ (B.card : ℝ) := by
    have : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
    linarith
  have hB_cardR_hi : (B.card : ℝ) ≤ (n : ℝ) := by
    have : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
    linarith
  let AS := A ∩ S
  let BS := B ∩ S
  have hAS_eq : AS.card = (S ∩ A).card := by rw [Finset.inter_comm]
  have hBS_eq : BS.card = (S ∩ B).card := by rw [Finset.inter_comm]
  have hAS_lo : (A.card : ℝ) / 2 - (n : ℝ) / 200 ≤ (AS.card : ℝ) := by
    rw [hAS_eq]; linarith [(abs_le.mp (le_of_lt hnotA)).1]
  have hAS_hi : (AS.card : ℝ) ≤ (A.card : ℝ) / 2 + (n : ℝ) / 200 := by
    rw [hAS_eq]; linarith [(abs_le.mp (le_of_lt hnotA)).2]
  have hBS_lo : (B.card : ℝ) / 2 - (n : ℝ) / 200 ≤ (BS.card : ℝ) := by
    rw [hBS_eq]; linarith [(abs_le.mp (le_of_lt hnotB)).1]
  have hBS_hi : (BS.card : ℝ) ≤ (B.card : ℝ) / 2 + (n : ℝ) / 200 := by
    rw [hBS_eq]; linarith [(abs_le.mp (le_of_lt hnotB)).2]
  have hdisj : Disjoint AS BS := Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
  have hunion : AS ∪ BS = S := by
    ext v; simp only [AS, BS, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hv : v ∈ A <;> simp [hv]
  have hAS_1000 : 1000 ≤ AS.card := by
    have : (1000 : ℝ) ≤ (AS.card : ℝ) := by linarith
    exact_mod_cast this
  have hBS_1000 : 1000 ≤ BS.card := by
    have : (1000 : ℝ) ≤ (BS.card : ℝ) := by linarith
    exact_mod_cast this
  have hminAS : ∀ a ∈ AS, AS.card / 5 ≤ degIn G AS a := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_inter.mp ha).1
    have h1 := hminA a haA
    have h1R : (2 * (n : ℝ) / 5) - 1 ≤ (degIn G A a : ℝ) := by
      have : 2 * n ≤ 5 * (2 * n / 5) + 5 := by omega
      have hR : 2 * (n : ℝ) ≤ 5 * ((2 * n / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast this
      have h1' : ((2 * n / 5 : ℕ) : ℝ) ≤ (degIn G A a : ℝ) := by exact_mod_cast h1
      linarith
    have h2 : (degIn G A a : ℝ) / 2 - (n : ℝ) / 200 ≤ (degIn G AS a : ℝ) :=
      by linarith [(abs_le.mp (le_of_lt (hdegA_S a haA))).1]
    have h3 : (AS.card : ℝ) ≤ 5 * (degIn G AS a : ℝ) := by linarith
    have h4 : AS.card ≤ 5 * degIn G AS a := by exact_mod_cast h3
    omega
  have hminBS : ∀ b ∈ BS, BS.card / 5 ≤ degIn G BS b := by
    intro b hb
    have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
    have h1 := hminB b hbB
    have h1R : (2 * (n : ℝ) / 5) - 1 ≤ (degIn G B b : ℝ) := by
      have : 2 * n ≤ 5 * (2 * n / 5) + 5 := by omega
      have hR : 2 * (n : ℝ) ≤ 5 * ((2 * n / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast this
      have h1' : ((2 * n / 5 : ℕ) : ℝ) ≤ (degIn G B b : ℝ) := by exact_mod_cast h1
      linarith
    have h2 : (degIn G B b : ℝ) / 2 - (n : ℝ) / 200 ≤ (degIn G BS b : ℝ) :=
      by linarith [(abs_le.mp (le_of_lt (hdegB_S b hbB))).1]
    have h3 : (BS.card : ℝ) ≤ 5 * (degIn G BS b : ℝ) := by linarith
    have h4 : BS.card ≤ 5 * degIn G BS b := by exact_mod_cast h3
    omega
  have hLA_sub : (AS.filter fun a => degIn G AS a < 9 * AS.card / 10) ⊆ L_A0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have haA : a ∈ A := (Finset.mem_inter.mp ha.1).1
    rw [Finset.mem_filter]; refine ⟨haA, ?_⟩
    by_contra hge; push Not at hge
    have h1 : 19 * (A.card : ℝ) / 20 - 1 ≤ (degIn G A a : ℝ) := by
      have : 19 * A.card ≤ 20 * (19 * A.card / 20) + 20 := by omega
      have hR : 19 * (A.card : ℝ) ≤ 20 * ((19 * A.card / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
      have hgeR : ((19 * A.card / 20 : ℕ) : ℝ) ≤ (degIn G A a : ℝ) := by exact_mod_cast hge
      linarith
    have h2 : (degIn G A a : ℝ) / 2 - (n : ℝ) / 200 ≤ (degIn G AS a : ℝ) :=
      by linarith [(abs_le.mp (le_of_lt (hdegA_S a haA))).1]
    have h3 : 9 * (AS.card : ℝ) ≤ 10 * (degIn G AS a : ℝ) := by linarith
    have h4 : 9 * AS.card ≤ 10 * degIn G AS a := by exact_mod_cast h3
    omega
  have hLB_sub : (BS.filter fun b => degIn G BS b < 9 * BS.card / 10) ⊆ L_B0 := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have hbB : b ∈ B := (Finset.mem_inter.mp hb.1).1
    rw [Finset.mem_filter]; refine ⟨hbB, ?_⟩
    by_contra hge; push Not at hge
    have h1 : 19 * (B.card : ℝ) / 20 - 1 ≤ (degIn G B b : ℝ) := by
      have : 19 * B.card ≤ 20 * (19 * B.card / 20) + 20 := by omega
      have hR : 19 * (B.card : ℝ) ≤ 20 * ((19 * B.card / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
      have hgeR : ((19 * B.card / 20 : ℕ) : ℝ) ≤ (degIn G B b : ℝ) := by exact_mod_cast hge
      linarith
    have h2 : (degIn G B b : ℝ) / 2 - (n : ℝ) / 200 ≤ (degIn G BS b : ℝ) :=
      by linarith [(abs_le.mp (le_of_lt (hdegB_S b hbB))).1]
    have h3 : 9 * (BS.card : ℝ) ≤ 10 * (degIn G BS b : ℝ) := by linarith
    have h4 : 9 * BS.card ≤ 10 * degIn G BS b := by exact_mod_cast h3
    omega
  have hLA_small : 100 * (AS.filter fun a => degIn G AS a < 9 * AS.card / 10).card ≤ AS.card := by
    have h1 : ((AS.filter fun a => degIn G AS a < 9 * AS.card / 10).card : ℝ) ≤ (L_A0.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hLA_sub
    have h2 : 100 * ((AS.filter fun a => degIn G AS a < 9 * AS.card / 10).card : ℝ) ≤ (AS.card : ℝ) := by linarith
    exact_mod_cast h2
  have hLB_small : 100 * (BS.filter fun b => degIn G BS b < 9 * BS.card / 10).card ≤ BS.card := by
    have h1 : ((BS.filter fun b => degIn G BS b < 9 * BS.card / 10).card : ℝ) ≤ (L_B0.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hLB_sub
    have h2 : 100 * ((BS.filter fun b => degIn G BS b < 9 * BS.card / 10).card : ℝ) ≤ (BS.card : ℝ) := by linarith
    exact_mod_cast h2
  let Ms := M.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)
  have hMs_len : 2 ≤ Ms.length := by
    have hcnt : 1 < M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) := by exact_mod_cast hnotM
    rw [List.countP_eq_length_filter] at hcnt; dsimp only [Ms]; omega
  have hMs_nd : (Ms.flatMap fun e => [e.1, e.2]).Nodup :=
    hM.2.sublist (List.filter_sublist.flatMap _)
  let e₁ := Ms[0]'(by omega)
  let e₂ := Ms[1]'(by omega)
  have he1_mem : e₁ ∈ Ms := List.getElem_mem _
  have he2_mem : e₂ ∈ Ms := List.getElem_mem _
  have he1M := (List.mem_filter.mp he1_mem)
  have he2M := (List.mem_filter.mp he2_mem)
  have he1S := of_decide_eq_true he1M.2
  have he2S := of_decide_eq_true he2M.2
  have he1_ne : e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    have hnd1 := nodup_map_fst_of_flatMap_nodup hMs_nd
    have hnd2 := nodup_map_snd_of_flatMap_nodup hMs_nd
    constructor
    · intro h
      have h1 : (Ms.map Prod.fst)[0]'(by simp; omega) = (Ms.map Prod.fst)[1]'(by simp; omega) := by simpa [e₁, e₂] using h
      have := (List.Nodup.getElem_inj_iff hnd1).mp h1; omega
    · intro h
      have h1 : (Ms.map Prod.snd)[0]'(by simp; omega) = (Ms.map Prod.snd)[1]'(by simp; omega) := by simpa [e₁, e₂] using h
      have := (List.Nodup.getElem_inj_iff hnd2).mp h1; omega
  rw [← hunion]
  exact lem_twocliqueshamilton G hdisj hAS_1000 hBS_1000 hLA_small hLB_small hminAS hminBS
    (Finset.mem_inter.mpr ⟨(hM.1 e₁ he1M.1).1, he1S.1⟩)
    (Finset.mem_inter.mpr ⟨(hM.1 e₂ he2M.1).1, he2S.1⟩) he1_ne.1
    (Finset.mem_inter.mpr ⟨(hM.1 e₁ he1M.1).2.1, he1S.2⟩)
    (Finset.mem_inter.mpr ⟨(hM.1 e₂ he2M.1).2.1, he2S.2⟩) he1_ne.2
    (hM.1 e₁ he1M.1).2.2 (hM.1 e₂ he2M.1).2.2

/-- **Lemma `lem:near2c` (Case 2 — Almost two cliques):**
For `n ≥ 10 ^ 14`, every `(n + 1)`-regular graph `G` on `Fin (2 * n)` satisfying Case (ii) of
`lem_casesdirac` with `ε = 1 / 10 ^ 9` has at least `(1 / 2) * 2 ^ (2 * n)` cyclic subsets. -/
private lemma lem_near2c {n : ℕ} (hn : 10 ^ 14 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    {A : Finset (Fin (2 * n))}
    (hA_lo : n ≤ A.card) (hA_hi : (A.card : ℝ) ≤ (1 + 32 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ))
    (hcross : (dirEdges G A (Finset.univ \ A) : ℝ) ≤ 24 * ((1 : ℝ) / 10 ^ 9) * (n : ℝ) ^ 2)
    (hminA : ∀ a ∈ A, 2 * n / 5 ≤ degIn G A a)
    (hminB : ∀ b ∈ Finset.univ \ A, 2 * n / 5 ≤ degIn G (Finset.univ \ A) b) :
    (1 : ℝ) / 2 * (2 : ℝ) ^ (2 * n) ≤
      ((@Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let ε : ℝ := (1 : ℝ) / 10 ^ 9
  let B := Finset.univ \ A
  have hnR : (10 ^ 14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAB_card : A.card + B.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ A; rw [Fintype.card_fin] at this; omega
  have hB_lo : n / 2 ≤ B.card := by
    have hR : (n : ℝ) / 2 ≤ (B.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
      linarith
    have : n ≤ 2 * B.card := by exact_mod_cast (show (n : ℝ) ≤ 2 * (B.card : ℝ) by linarith)
    omega
  -- Step 1: Cross-matching `M` between `A` and `B` of size `≥ √n / 100 ≥ 10 ^ 5`.
  obtain ⟨M, hM, hMlen⟩ := lem_xmatch (by omega) G hreg A hA_lo hB_lo
  have hM_big : 10 ^ 5 ≤ M.length := by
    have hsq : (10 ^ 7 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (10 ^ 7 : ℝ) ^ 2 ≤ (n : ℝ) := by norm_num; linarith
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr this
    have h1 : (10 ^ 5 : ℝ) ≤ (M.length : ℝ) := by
      have hceil : Real.sqrt (n : ℝ) / 100 ≤ (Nat.ceil (Real.sqrt (n : ℝ) / 100) : ℝ) := Nat.le_ceil _
      have hml : (Nat.ceil (Real.sqrt (n : ℝ) / 100) : ℝ) ≤ (M.length : ℝ) := by exact_mod_cast hMlen
      linarith
    exact_mod_cast h1
  -- Step 2: Markov bounds on `L_A0` and `L_B0` (vertices with internal degree `< 19/20 * |side|`).
  let L_A0 := A.filter fun a => degIn G A a < 19 * A.card / 20
  let L_B0 := B.filter fun b => degIn G B b < 19 * B.card / 20
  have hLA0_card : (L_A0.card : ℝ) ≤ 1000 * ε * (n : ℝ) := by
    have hsum : ∑ a ∈ L_A0, (n / 40 : ℕ) ≤ dirEdges G A B := by
      calc ∑ a ∈ L_A0, (n / 40 : ℕ)
          ≤ ∑ a ∈ L_A0, degIn G B a := Finset.sum_le_sum fun a ha => by
            have ha' := Finset.mem_filter.mp ha
            have htot : degIn G A a + degIn G B a = n + 1 := by rw [degIn_compl, hreg]
            have hA_le : 100 * A.card ≤ 101 * n := by
              have : 100 * (A.card : ℝ) ≤ 101 * (n : ℝ) := by linarith
              exact_mod_cast this
            omega
        _ ≤ ∑ a ∈ A, degIn G B a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have hsumR : (L_A0.card : ℝ) * ((n / 40 : ℕ) : ℝ) ≤ 24 * ε * (n : ℝ) ^ 2 := by
      exact (by exact_mod_cast hsum : (L_A0.card : ℝ) * ((n / 40 : ℕ) : ℝ) ≤ (dirEdges G A B : ℝ)).trans hcross
    have hn40 : (n : ℝ) / 41 ≤ ((n / 40 : ℕ) : ℝ) := by
      have : 40 * (n / 40) + 40 ≥ n := by omega
      have hR : 40 * ((n / 40 : ℕ) : ℝ) + 40 ≥ (n : ℝ) := by exact_mod_cast this
      linarith
    have hmul := mul_le_mul_of_nonneg_left hn40 (Nat.cast_nonneg L_A0.card : (0 : ℝ) ≤ _)
    dsimp [ε] at hsumR ⊢; nlinarith
  have hLB0_card : (L_B0.card : ℝ) ≤ 1000 * ε * (n : ℝ) := by
    have hsum : ∑ b ∈ L_B0, (n / 40 : ℕ) ≤ dirEdges G B A := by
      calc ∑ b ∈ L_B0, (n / 40 : ℕ)
          ≤ ∑ b ∈ L_B0, degIn G A b := Finset.sum_le_sum fun b hb => by
            have hb' := Finset.mem_filter.mp hb
            have htot : degIn G A b + degIn G B b = n + 1 := by rw [degIn_compl, hreg]
            have hB_le : B.card ≤ n := by omega
            omega
        _ ≤ ∑ b ∈ B, degIn G A b := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    rw [dirEdges_symm G B A] at hsum
    have hsumR : (L_B0.card : ℝ) * ((n / 40 : ℕ) : ℝ) ≤ 24 * ε * (n : ℝ) ^ 2 :=
      (by exact_mod_cast hsum : (L_B0.card : ℝ) * ((n / 40 : ℕ) : ℝ) ≤ (dirEdges G A B : ℝ)).trans hcross
    have hn40 : (n : ℝ) / 41 ≤ ((n / 40 : ℕ) : ℝ) := by
      have : 40 * (n / 40) + 40 ≥ n := by omega
      have hR : 40 * ((n / 40 : ℕ) : ℝ) + 40 ≥ (n : ℝ) := by exact_mod_cast this
      linarith
    have hmul := mul_le_mul_of_nonneg_left hn40 (Nat.cast_nonneg L_B0.card : (0 : ℝ) ≤ _)
    dsimp [ε] at hsumR ⊢; nlinarith
  -- Step 3: Four bad concentration events over `U = Finset.univ`.
  let U := (Finset.univ : Finset (Finset (Fin (2 * n))))
  have hU_card : (U.card : ℝ) = (2 : ℝ) ^ (2 * n) := by
    change ((Finset.univ : Finset (Finset (Fin (2 * n)))).card : ℝ) = (2 : ℝ) ^ (2 * n)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; norm_cast
  let BadA := U.filter fun S => (n : ℝ) / 200 ≤ |((S ∩ A).card : ℝ) - (A.card : ℝ) / 2|
  let BadB := U.filter fun S => (n : ℝ) / 200 ≤ |((S ∩ B).card : ℝ) - (B.card : ℝ) / 2|
  let BadDegV (v : Fin (2 * n)) :=
    if v ∈ A then U.filter fun S => (n : ℝ) / 200 ≤ |(degIn G (A ∩ S) v : ℝ) - (degIn G A v : ℝ) / 2|
    else U.filter fun S => (n : ℝ) / 200 ≤ |(degIn G (B ∩ S) v : ℝ) - (degIn G B v : ℝ) / 2|
  let BadDeg := Finset.univ.biUnion BadDegV
  let BadMatch := U.filter fun S =>
    ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ) ≤ 1
  have htail_200 : ∀ (W : Finset (Fin (2 * n))), 0 < W.card →
      ((U.filter fun S => (n : ℝ) / 200 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2) := by
    intro W hW
    have h1 := card_subset_tail_two_sided (V := Fin (2 * n)) W hW (δ := (n : ℝ) / 200) (by positivity)
    rw [Fintype.card_fin] at h1
    have hW_le : (W.card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W)
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW
    have hexp_le : -2 * ((n : ℝ) / 200) ^ 2 / (W.card : ℝ) ≤ -((n : ℝ) / 40000) := by
      rw [show -2 * ((n : ℝ) / 200) ^ 2 / (W.card : ℝ) = -(2 * ((n : ℝ) / 200) ^ 2 / (W.card : ℝ)) by ring,
        neg_le_neg_iff, le_div_iff₀ hW_pos]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_four_div_sq (by positivity))) (by positivity))
  have hBadA : (BadA.card : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 := htail_200 A (by omega)
    have hc : 2 * (4 / ((n : ℝ) / 40000) ^ 2) ≤ 1 / 16 := by
      have hsimp : 2 * (4 / ((n : ℝ) / 40000) ^ 2) = 12800000000 / (n : ℝ) ^ 2 := by ring
      rw [hsimp, div_le_iff₀ (by positivity)]; nlinarith
    have hrew : 2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2) =
        (2 * (4 / ((n : ℝ) / 40000) ^ 2)) * (2 : ℝ) ^ (2 * n) := by ring
    exact h1.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have hBadB : (BadB.card : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 := htail_200 B (by omega)
    have hc : 2 * (4 / ((n : ℝ) / 40000) ^ 2) ≤ 1 / 16 := by
      have hsimp : 2 * (4 / ((n : ℝ) / 40000) ^ 2) = 12800000000 / (n : ℝ) ^ 2 := by ring
      rw [hsimp, div_le_iff₀ (by positivity)]; nlinarith
    have hrew : 2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2) =
        (2 * (4 / ((n : ℝ) / 40000) ^ 2)) * (2 : ℝ) ^ (2 * n) := by ring
    exact h1.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have hBadDeg : (BadDeg.card : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hbi : (BadDeg.card : ℝ) ≤ ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2) := by
      intro v
      by_cases hv : v ∈ A
      · simp only [BadDegV, hv, ↓reduceIte]
        let W := A.filter (G.Adj v)
        have hWpos : 0 < W.card := by have := hminA v hv; dsimp [degIn, W] at this ⊢; omega
        have heq : (U.filter fun S => (n : ℝ) / 200 ≤ |(degIn G (A ∩ S) v : ℝ) - (degIn G A v : ℝ) / 2|) =
            (U.filter fun S => (n : ℝ) / 200 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|) := by
          ext S; simp only [Finset.mem_filter, degIn_inter_eq]; rfl
        rw [heq]; exact htail_200 W hWpos
      · simp only [BadDegV, hv, ↓reduceIte]
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        let W := B.filter (G.Adj v)
        have hWpos : 0 < W.card := by have := hminB v hvB; dsimp [degIn, W, B] at this ⊢; omega
        have heq : (U.filter fun S => (n : ℝ) / 200 ≤ |(degIn G (B ∩ S) v : ℝ) - (degIn G B v : ℝ) / 2|) =
            (U.filter fun S => (n : ℝ) / 200 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|) := by
          ext S; simp only [Finset.mem_filter, degIn_inter_eq]; rfl
        rw [heq]; exact htail_200 W hWpos
    have hsum : ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2)) := by
      calc ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ)
          ≤ ∑ _v : Fin (2 * n), (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2)) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2)) := by
            simp [Fintype.card_fin]
    have hc : (2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 40000) ^ 2)) ≤ 1 / 16 := by
      have hsimp : (2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 40000) ^ 2)) = 25600000000 / (n : ℝ) := by
        field_simp; ring
      rw [hsimp, div_le_iff₀ (by positivity)]; linarith
    have hrew : (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 40000) ^ 2)) =
        ((2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 40000) ^ 2))) * (2 : ℝ) ^ (2 * n) := by ring
    exact hbi.trans (hsum.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity)))
  have hBadMatch : (BadMatch.card : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hMR : (10 ^ 5 : ℝ) ≤ (M.length : ℝ) := by exact_mod_cast hM_big
    have h1 := card_matching_survive_tail M hM.2 (by omega) (c := 1) (by linarith)
    rw [Fintype.card_fin] at h1
    have hexp_le : -2 * ((M.length : ℝ) / 4 - 1) ^ 2 / (M.length : ℝ) ≤ -((M.length : ℝ) / 32) := by
      rw [show -2 * ((M.length : ℝ) / 4 - 1) ^ 2 / (M.length : ℝ) =
          -(2 * ((M.length : ℝ) / 4 - 1) ^ 2 / (M.length : ℝ)) by ring,
        neg_le_neg_iff, le_div_iff₀ (by positivity)]; nlinarith
    have hdec := (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_inv (by positivity))
    have hc : 1 / ((M.length : ℝ) / 32) ≤ 1 / 16 := by
      rw [show (1 : ℝ) / ((M.length : ℝ) / 32) = 32 / (M.length : ℝ) by ring, div_le_iff₀ (by positivity)]
      linarith
    calc (BadMatch.card : ℝ)
        ≤ (2 : ℝ) ^ (2 * n) * Real.exp (-2 * ((M.length : ℝ) / 4 - 1) ^ 2 / (M.length : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ (2 * n) * (1 / ((M.length : ℝ) / 32)) := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * n) * (1 / 16) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * n) := by ring
  -- Step 4: Every `S ∉ Bad` is cyclic by `lem_near2c_good_cyclic`!
  let Bad := BadA ∪ BadB ∪ BadDeg ∪ BadMatch
  have hBad_card : (Bad.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 : Bad.card ≤ BadA.card + BadB.card + BadDeg.card + BadMatch.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have h1R : (Bad.card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) + (BadDeg.card : ℝ) + (BadMatch.card : ℝ) := by
      exact_mod_cast h1
    linarith
  let Good := @Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ
  have hcover : ∀ S ∈ U, S ∈ Good ∨ S ∈ Bad := by
    intro S _
    by_cases hSbad : S ∈ Bad
    · exact Or.inr hSbad
    · left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hnotA : S ∉ BadA := fun h => hSbad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotB : S ∉ BadB := fun h => hSbad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotDeg : S ∉ BadDeg := fun h => hSbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotM : S ∉ BadMatch := fun h => hSbad (Finset.mem_union_right _ h)
      simp only [BadA, BadB, BadMatch, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA hnotB hnotM
      have hdegA_S : ∀ a ∈ A, |(degIn G (A ∩ S) a : ℝ) - (degIn G A a : ℝ) / 2| < (n : ℝ) / 200 := by
        intro a ha
        have hnotv : S ∉ BadDegV a := fun h => hnotDeg (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, h⟩)
        simp only [BadDegV, ha, ↓reduceIte, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotv
        exact hnotv
      have hdegB_S : ∀ b ∈ B, |(degIn G (B ∩ S) b : ℝ) - (degIn G B b : ℝ) / 2| < (n : ℝ) / 200 := by
        intro b hb
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
        have hnotv : S ∉ BadDegV b := fun h => hnotDeg (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, h⟩)
        simp only [BadDegV, hbA, ↓reduceIte, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotv
        exact hnotv
      exact lem_near2c_good_cyclic hn G hA_lo hA_hi hminA hminB hLA0_card hLB0_card hM hnotA hnotB hdegA_S hdegB_S hnotM
  have hge := card_base_sub_bad_le_good U Good Bad hcover
  rw [hU_card] at hge
  linarith

/-- **Shared Concentration Event for Almost-Bipartite Graphs (`lem_nearbip_conc`):**
Given `n ≥ 10 ^ 21` and an almost-bipartite partition `(A, univ \ A)` from `lem_casesdirac` Case (iii)
(`ε = 1 / 10 ^ 9`, `γ = 1 / 400`), there is a bad set `BadConc` of size `≤ (1 / 1000) * 2 ^ (2 * n)`
such that every `S ∉ BadConc` satisfies all degree and low-degree-count hypotheses of
`lem_bipartitehamilton` in BOTH directions `(A ∩ S, B ∩ S)` and `(B ∩ S, A ∩ S)`. -/
private lemma lem_nearbip_conc {n : ℕ} (hn : 10 ^ 21 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    {A : Finset (Fin (2 * n))}
    (hA_lo : n ≤ A.card) (hA_hi : (A.card : ℝ) ≤ (1 + 32 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ))
    (hcross : (1 - 56 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ) ^ 2 ≤ (dirEdges G A (Finset.univ \ A) : ℝ))
    (hminA : ∀ a ∈ A, ((1 : ℝ) / 800) * (n : ℝ) ≤ (degIn G (Finset.univ \ A) a : ℝ))
    (hminB : ∀ b ∈ Finset.univ \ A, ((1 : ℝ) / 800) * (n : ℝ) ≤ (degIn G A b : ℝ)) :
    let B := Finset.univ \ A
    ∃ BadConc : Finset (Finset (Fin (2 * n))),
      (BadConc.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * n) ∧
      ∀ S : Finset (Fin (2 * n)), S ∉ BadConc →
        let AS := A ∩ S
        let BS := B ∩ S
        (48 * n / 100 ≤ AS.card ∧ 48 * n / 100 ≤ BS.card) ∧
        100000 * (AS.filter fun a => degIn G BS a < 9 * BS.card / 10).card ≤ min AS.card BS.card ∧
        100000 * (BS.filter fun b => degIn G AS b < 9 * AS.card / 10).card ≤ min AS.card BS.card ∧
        (∀ a ∈ AS, BS.card / 2500 ≤ degIn G BS a) ∧
        (∀ b ∈ BS, AS.card / 2500 ≤ degIn G AS b) := by
  classical
  intro B
  let ε : ℝ := (1 : ℝ) / 10 ^ 9
  have hnR : (10 ^ 21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAB_card : A.card + B.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ A; rw [Fintype.card_fin] at this; omega
  have hA_cardR : (n : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_lo
  have hB_cardR_lo : (1 - 32 * ε) * (n : ℝ) ≤ (B.card : ℝ) := by
    have : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
    dsimp [ε]; linarith
  have hB_cardR_hi : (B.card : ℝ) ≤ (n : ℝ) := by
    have : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
    linarith
  have hAB_prod : (A.card : ℝ) * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hsum : (A.card : ℝ) + (B.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hAB_card
    nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
  -- Markov bounds on `L_A0` and `L_B0` (vertices with cross-degree `< 19/20 * |other|`).
  let L_A0 := A.filter fun a => degIn G B a < 19 * B.card / 20
  let L_B0 := B.filter fun b => degIn G A b < 19 * A.card / 20
  have hLA0_card : (L_A0.card : ℝ) ≤ 1500 * ε * (n : ℝ) := by
    have hsum : ∑ a ∈ L_A0, (B.card - 19 * B.card / 20) ≤ A.card * B.card - dirEdges G A B := by
      have h1 : ∑ a ∈ A, (B.card - degIn G B a) = A.card * B.card - dirEdges G A B := by
        have h2 : (∑ a ∈ A, (B.card - degIn G B a)) + dirEdges G A B = A.card * B.card := by
          dsimp [dirEdges]; rw [← Finset.sum_add_distrib]
          have : ∀ a ∈ A, B.card - degIn G B a + degIn G B a = B.card := fun a _ =>
            Nat.sub_add_cancel (degIn_le_card G B a)
          rw [Finset.sum_congr rfl this]; simp
        omega
      rw [← h1]
      calc ∑ a ∈ L_A0, (B.card - 19 * B.card / 20)
          ≤ ∑ a ∈ L_A0, (B.card - degIn G B a) := Finset.sum_le_sum fun a ha => by
            have := (Finset.mem_filter.mp ha).2; omega
        _ ≤ ∑ a ∈ A, (B.card - degIn G B a) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have hle_AB : dirEdges G A B ≤ A.card * B.card := dirEdges_le_mul G A B
    have hsumR : (L_A0.card : ℝ) * ((B.card - 19 * B.card / 20 : ℕ) : ℝ) ≤ 56 * ε * (n : ℝ) ^ 2 := by
      have h1 : (L_A0.card : ℝ) * ((B.card - 19 * B.card / 20 : ℕ) : ℝ) ≤ ((A.card * B.card - dirEdges G A B : ℕ) : ℝ) := by
        exact_mod_cast hsum
      rw [Nat.cast_sub hle_AB, Nat.cast_mul] at h1
      dsimp [ε] at *; linarith
    have hB20 : (n : ℝ) / 25 ≤ ((B.card - 19 * B.card / 20 : ℕ) : ℝ) := by
      have h1 : 20 * (B.card - 19 * B.card / 20) ≥ B.card := by omega
      have hR : 20 * ((B.card - 19 * B.card / 20 : ℕ) : ℝ) ≥ (B.card : ℝ) := by exact_mod_cast h1
      dsimp [ε] at hB_cardR_lo; linarith
    have hmul := mul_le_mul_of_nonneg_left hB20 (Nat.cast_nonneg L_A0.card : (0 : ℝ) ≤ _)
    dsimp [ε] at hsumR ⊢; nlinarith
  have hLB0_card : (L_B0.card : ℝ) ≤ 1500 * ε * (n : ℝ) := by
    have hsum : ∑ b ∈ L_B0, (A.card - 19 * A.card / 20) ≤ B.card * A.card - dirEdges G B A := by
      have h1 : ∑ b ∈ B, (A.card - degIn G A b) = B.card * A.card - dirEdges G B A := by
        have h2 : (∑ b ∈ B, (A.card - degIn G A b)) + dirEdges G B A = B.card * A.card := by
          dsimp [dirEdges]; rw [← Finset.sum_add_distrib]
          have : ∀ b ∈ B, A.card - degIn G A b + degIn G A b = A.card := fun b _ =>
            Nat.sub_add_cancel (degIn_le_card G A b)
          rw [Finset.sum_congr rfl this]; simp
        omega
      rw [← h1]
      calc ∑ b ∈ L_B0, (A.card - 19 * A.card / 20)
          ≤ ∑ b ∈ L_B0, (A.card - degIn G A b) := Finset.sum_le_sum fun b hb => by
            have := (Finset.mem_filter.mp hb).2; omega
        _ ≤ ∑ b ∈ B, (A.card - degIn G A b) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have hle_BA : dirEdges G B A ≤ B.card * A.card := dirEdges_le_mul G B A
    have hsumR : (L_B0.card : ℝ) * ((A.card - 19 * A.card / 20 : ℕ) : ℝ) ≤ 56 * ε * (n : ℝ) ^ 2 := by
      have h1 : (L_B0.card : ℝ) * ((A.card - 19 * A.card / 20 : ℕ) : ℝ) ≤ ((B.card * A.card - dirEdges G B A : ℕ) : ℝ) := by
        exact_mod_cast hsum
      rw [Nat.cast_sub hle_BA, Nat.cast_mul, dirEdges_symm G B A] at h1
      dsimp [ε] at *; linarith
    have hA20 : (n : ℝ) / 25 ≤ ((A.card - 19 * A.card / 20 : ℕ) : ℝ) := by
      have h1 : 20 * (A.card - 19 * A.card / 20) ≥ A.card := by omega
      have hR : 20 * ((A.card - 19 * A.card / 20 : ℕ) : ℝ) ≥ (A.card : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA20 (Nat.cast_nonneg L_B0.card : (0 : ℝ) ≤ _)
    dsimp [ε] at hsumR ⊢; nlinarith
  -- Bad concentration events with `δ = n / 5000` (beats both `n / 200` and `n / 5000`).
  let U := (Finset.univ : Finset (Finset (Fin (2 * n))))
  let BadA := U.filter fun S => (n : ℝ) / 5000 ≤ |((S ∩ A).card : ℝ) - (A.card : ℝ) / 2|
  let BadB := U.filter fun S => (n : ℝ) / 5000 ≤ |((S ∩ B).card : ℝ) - (B.card : ℝ) / 2|
  let BadDegV (v : Fin (2 * n)) :=
    if v ∈ A then U.filter fun S => (n : ℝ) / 5000 ≤ |(degIn G (B ∩ S) v : ℝ) - (degIn G B v : ℝ) / 2|
    else U.filter fun S => (n : ℝ) / 5000 ≤ |(degIn G (A ∩ S) v : ℝ) - (degIn G A v : ℝ) / 2|
  let BadDeg := Finset.univ.biUnion BadDegV
  have htail_5000 : ∀ (W : Finset (Fin (2 * n))), 0 < W.card →
      ((U.filter fun S => (n : ℝ) / 5000 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2) := by
    intro W hW
    have h1 := card_subset_tail_two_sided (V := Fin (2 * n)) W hW (δ := (n : ℝ) / 5000) (by positivity)
    rw [Fintype.card_fin] at h1
    have hW_le : (W.card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W)
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW
    have hexp_le : -2 * ((n : ℝ) / 5000) ^ 2 / (W.card : ℝ) ≤ -((n : ℝ) / 25000000) := by
      rw [show -2 * ((n : ℝ) / 5000) ^ 2 / (W.card : ℝ) = -(2 * ((n : ℝ) / 5000) ^ 2 / (W.card : ℝ)) by ring,
        neg_le_neg_iff, le_div_iff₀ hW_pos]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_four_div_sq (by positivity))) (by positivity))
  have hBadA : (BadA.card : ℝ) ≤ (1 / 4000 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 := htail_5000 A (by omega)
    have hc : 2 * (4 / ((n : ℝ) / 25000000) ^ 2) ≤ 1 / 4000 := by
      have hsimp : 2 * (4 / ((n : ℝ) / 25000000) ^ 2) = 5 * 10 ^ 15 / (n : ℝ) ^ 2 := by ring
      rw [hsimp, div_le_iff₀ (by positivity)]; nlinarith
    have hrew : 2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2) =
        (2 * (4 / ((n : ℝ) / 25000000) ^ 2)) * (2 : ℝ) ^ (2 * n) := by ring
    exact h1.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have hBadB : (BadB.card : ℝ) ≤ (1 / 4000 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hBpos : 0 < B.card := by
      have : (0 : ℝ) < (B.card : ℝ) := by dsimp [ε] at hB_cardR_lo; linarith
      exact_mod_cast this
    have h1 := htail_5000 B hBpos
    have hc : 2 * (4 / ((n : ℝ) / 25000000) ^ 2) ≤ 1 / 4000 := by
      have hsimp : 2 * (4 / ((n : ℝ) / 25000000) ^ 2) = 5 * 10 ^ 15 / (n : ℝ) ^ 2 := by ring
      rw [hsimp, div_le_iff₀ (by positivity)]; nlinarith
    have hrew : 2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2) =
        (2 * (4 / ((n : ℝ) / 25000000) ^ 2)) * (2 : ℝ) ^ (2 * n) := by ring
    exact h1.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have hBadDeg : (BadDeg.card : ℝ) ≤ (1 / 2000 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hbi : (BadDeg.card : ℝ) ≤ ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2) := by
      intro v
      by_cases hv : v ∈ A
      · simp only [BadDegV, hv, ↓reduceIte]
        let W := B.filter (G.Adj v)
        have hWpos : 0 < W.card := by
          have : (0 : ℝ) < (W.card : ℝ) := by
            have := hminA v hv; dsimp [degIn, B] at this; dsimp [W, B]; linarith
          exact_mod_cast this
        have heq : (U.filter fun S => (n : ℝ) / 5000 ≤ |(degIn G (B ∩ S) v : ℝ) - (degIn G B v : ℝ) / 2|) =
            (U.filter fun S => (n : ℝ) / 5000 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|) := by
          ext S; simp only [Finset.mem_filter, degIn_inter_eq]; rfl
        rw [heq]; exact htail_5000 W hWpos
      · simp only [BadDegV, hv, ↓reduceIte]
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        let W := A.filter (G.Adj v)
        have hWpos : 0 < W.card := by
          have : (0 : ℝ) < (W.card : ℝ) := by
            have := hminB v hvB; dsimp [degIn] at this; dsimp [W]; linarith
          exact_mod_cast this
        have heq : (U.filter fun S => (n : ℝ) / 5000 ≤ |(degIn G (A ∩ S) v : ℝ) - (degIn G A v : ℝ) / 2|) =
            (U.filter fun S => (n : ℝ) / 5000 ≤ |((S ∩ W).card : ℝ) - (W.card : ℝ) / 2|) := by
          ext S; simp only [Finset.mem_filter, degIn_inter_eq]; rfl
        rw [heq]; exact htail_5000 W hWpos
    have hsum : ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ) ≤
        (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2)) := by
      calc ∑ v : Fin (2 * n), ((BadDegV v).card : ℝ)
          ≤ ∑ _v : Fin (2 * n), (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2)) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2)) := by
            simp [Fintype.card_fin]
    have hc : (2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 25000000) ^ 2)) ≤ 1 / 2000 := by
      have hsimp : (2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 25000000) ^ 2)) = 10 ^ 16 / (n : ℝ) := by
        field_simp; ring
      rw [hsimp, div_le_iff₀ (by positivity)]; linarith
    have hrew : (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * n) * (4 / ((n : ℝ) / 25000000) ^ 2)) =
        ((2 * (n : ℝ)) * (2 * (4 / ((n : ℝ) / 25000000) ^ 2))) * (2 : ℝ) ^ (2 * n) := by ring
    exact hbi.trans (hsum.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hc (by positivity)))
  let BadConc := BadA ∪ BadB ∪ BadDeg
  refine ⟨BadConc, ?_, ?_⟩
  · have h1 : BadConc.card ≤ BadA.card + BadB.card + BadDeg.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1R : (BadConc.card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) + (BadDeg.card : ℝ) := by exact_mod_cast h1
    linarith
  · intro S hS
    have hnotA : S ∉ BadA := fun h => hS (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnotB : S ∉ BadB := fun h => hS (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotDeg : S ∉ BadDeg := fun h => hS (Finset.mem_union_right _ h)
    simp only [BadA, BadB, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA hnotB
    let AS := A ∩ S
    let BS := B ∩ S
    have hAS_eq : AS.card = (S ∩ A).card := by rw [Finset.inter_comm]
    have hBS_eq : BS.card = (S ∩ B).card := by rw [Finset.inter_comm]
    have hAS_lo : (A.card : ℝ) / 2 - (n : ℝ) / 5000 ≤ (AS.card : ℝ) := by
      rw [hAS_eq]; linarith [(abs_le.mp (le_of_lt hnotA)).1]
    have hAS_hi : (AS.card : ℝ) ≤ (A.card : ℝ) / 2 + (n : ℝ) / 5000 := by
      rw [hAS_eq]; linarith [(abs_le.mp (le_of_lt hnotA)).2]
    have hBS_lo : (B.card : ℝ) / 2 - (n : ℝ) / 5000 ≤ (BS.card : ℝ) := by
      rw [hBS_eq]; linarith [(abs_le.mp (le_of_lt hnotB)).1]
    have hBS_hi : (BS.card : ℝ) ≤ (B.card : ℝ) / 2 + (n : ℝ) / 5000 := by
      rw [hBS_eq]; linarith [(abs_le.mp (le_of_lt hnotB)).2]
    have hAS_48 : 48 * n / 100 ≤ AS.card := by
      have : 48 * (n : ℝ) ≤ 100 * (AS.card : ℝ) := by linarith
      have hnat : 48 * n ≤ 100 * AS.card := by exact_mod_cast this
      omega
    have hBS_48 : 48 * n / 100 ≤ BS.card := by
      have : 48 * (n : ℝ) ≤ 100 * (BS.card : ℝ) := by dsimp [ε] at hB_cardR_lo; linarith
      have hnat : 48 * n ≤ 100 * BS.card := by exact_mod_cast this
      omega
    have hdegA_S : ∀ a ∈ A, |(degIn G BS a : ℝ) - (degIn G B a : ℝ) / 2| < (n : ℝ) / 5000 := by
      intro a ha
      have hnotv : S ∉ BadDegV a := fun h => hnotDeg (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, h⟩)
      simp only [BadDegV, ha, ↓reduceIte, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotv
      exact hnotv
    have hdegB_S : ∀ b ∈ B, |(degIn G AS b : ℝ) - (degIn G A b : ℝ) / 2| < (n : ℝ) / 5000 := by
      intro b hb
      have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
      have hnotv : S ∉ BadDegV b := fun h => hnotDeg (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, h⟩)
      simp only [BadDegV, hbA, ↓reduceIte, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotv
      exact hnotv
    have hLA_sub : (AS.filter fun a => degIn G BS a < 9 * BS.card / 10) ⊆ L_A0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have haA : a ∈ A := (Finset.mem_inter.mp ha.1).1
      rw [Finset.mem_filter]; refine ⟨haA, ?_⟩
      by_contra hge; push Not at hge
      have h1 : 19 * (B.card : ℝ) / 20 - 1 ≤ (degIn G B a : ℝ) := by
        have : 19 * B.card ≤ 20 * (19 * B.card / 20) + 20 := by omega
        have hR : 19 * (B.card : ℝ) ≤ 20 * ((19 * B.card / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
        have hgeR : ((19 * B.card / 20 : ℕ) : ℝ) ≤ (degIn G B a : ℝ) := by exact_mod_cast hge
        linarith
      have h2 : (degIn G B a : ℝ) / 2 - (n : ℝ) / 5000 ≤ (degIn G BS a : ℝ) :=
        by linarith [(abs_le.mp (le_of_lt (hdegA_S a haA))).1]
      have h3 : 9 * (BS.card : ℝ) ≤ 10 * (degIn G BS a : ℝ) := by dsimp [ε] at hB_cardR_lo; linarith
      have h4 : 9 * BS.card ≤ 10 * degIn G BS a := by exact_mod_cast h3
      omega
    have hLB_sub : (BS.filter fun b => degIn G AS b < 9 * AS.card / 10) ⊆ L_B0 := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have hbB : b ∈ B := (Finset.mem_inter.mp hb.1).1
      rw [Finset.mem_filter]; refine ⟨hbB, ?_⟩
      by_contra hge; push Not at hge
      have h1 : 19 * (A.card : ℝ) / 20 - 1 ≤ (degIn G A b : ℝ) := by
        have : 19 * A.card ≤ 20 * (19 * A.card / 20) + 20 := by omega
        have hR : 19 * (A.card : ℝ) ≤ 20 * ((19 * A.card / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
        have hgeR : ((19 * A.card / 20 : ℕ) : ℝ) ≤ (degIn G A b : ℝ) := by exact_mod_cast hge
        linarith
      have h2 : (degIn G A b : ℝ) / 2 - (n : ℝ) / 5000 ≤ (degIn G AS b : ℝ) :=
        by linarith [(abs_le.mp (le_of_lt (hdegB_S b hbB))).1]
      have h3 : 9 * (AS.card : ℝ) ≤ 10 * (degIn G AS b : ℝ) := by linarith
      have h4 : 9 * AS.card ≤ 10 * degIn G AS b := by exact_mod_cast h3
      omega
    refine ⟨⟨hAS_48, hBS_48⟩, ?_, ?_, ?_, ?_⟩
    · have h1 : ((AS.filter fun a => degIn G BS a < 9 * BS.card / 10).card : ℝ) ≤ (L_A0.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hLA_sub
      have hA_b : 100000 * ((AS.filter fun a => degIn G BS a < 9 * BS.card / 10).card : ℝ) ≤ (AS.card : ℝ) := by
        dsimp [ε] at hLA0_card; linarith
      have hB_b : 100000 * ((AS.filter fun a => degIn G BS a < 9 * BS.card / 10).card : ℝ) ≤ (BS.card : ℝ) := by
        dsimp [ε] at hLA0_card hB_cardR_lo; linarith
      exact le_min (by exact_mod_cast hA_b) (by exact_mod_cast hB_b)
    · have h1 : ((BS.filter fun b => degIn G AS b < 9 * AS.card / 10).card : ℝ) ≤ (L_B0.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hLB_sub
      have hA_b : 100000 * ((BS.filter fun b => degIn G AS b < 9 * AS.card / 10).card : ℝ) ≤ (AS.card : ℝ) := by
        dsimp [ε] at hLB0_card; linarith
      have hB_b : 100000 * ((BS.filter fun b => degIn G AS b < 9 * AS.card / 10).card : ℝ) ≤ (BS.card : ℝ) := by
        dsimp [ε] at hLB0_card hB_cardR_lo; linarith
      exact le_min (by exact_mod_cast hA_b) (by exact_mod_cast hB_b)
    · intro a ha
      have haA : a ∈ A := (Finset.mem_inter.mp ha).1
      have h1 := hminA a haA
      have h2 : (degIn G B a : ℝ) / 2 - (n : ℝ) / 5000 ≤ (degIn G BS a : ℝ) :=
        by linarith [(abs_le.mp (le_of_lt (hdegA_S a haA))).1]
      have h3 : (BS.card : ℝ) ≤ 2500 * (degIn G BS a : ℝ) := by linarith
      have h4 : BS.card ≤ 2500 * degIn G BS a := by exact_mod_cast h3
      dsimp only [BS] at h4 ⊢; omega
    · intro b hb
      have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
      have h1 := hminB b hbB
      have h2 : (degIn G A b : ℝ) / 2 - (n : ℝ) / 5000 ≤ (degIn G AS b : ℝ) :=
        by linarith [(abs_le.mp (le_of_lt (hdegB_S b hbB))).1]
      have h3 : (AS.card : ℝ) ≤ 2500 * (degIn G AS b : ℝ) := by linarith
      have h4 : AS.card ≤ 2500 * degIn G AS b := by exact_mod_cast h3
      dsimp only [AS] at h4 ⊢; omega

/-- **Shared Assembly Helper for Almost-Bipartite Side (`lem_nearbip_finish`):**
Given a partition `(X, Y)` of `Fin (2 * n)`, a matching `M` inside `G[X, X]` with `M.length ≥ m₀`,
a threshold `c_thr` with `c_thr ≤ (M.length : ℝ) / 4` and `(M.length : ℝ) / 4 - c_thr ≥ 0.01 * (M.length : ℝ)`
(and `10 ^ 7 ≤ M.length`), plus a base family `Base` of size `≥ (1 / 30) * 2 ^ (2 * n)` where every
`S ∈ Base` has `(Y ∩ S).card ≤ (X ∩ S).card`, `((X ∩ S).card - (Y ∩ S).card : ℝ) ≤ c_thr`, and
`100000 * ((X ∩ S).card - (Y ∩ S).card) ≤ 48 * n / 100`, together with `BadConc` from `lem_nearbip_conc`,
concludes `cyc(G) ≥ (1 / 100) * 2 ^ (2 * n)`. -/
private lemma lem_nearbip_finish {n : ℕ} (hn : 10 ^ 21 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    {X Y : Finset (Fin (2 * n))} (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ)
    {M : List (Fin (2 * n) × Fin (2 * n))} (hM : IsMatchingIn G X X M)
    (hM_big : 10 ^ 7 ≤ M.length) {c_thr : ℝ}
    (hc_gap : 0.01 * (M.length : ℝ) ≤ (M.length : ℝ) / 4 - c_thr)
    (Base BadConc : Finset (Finset (Fin (2 * n))))
    (hBase_card : (1 / 30 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (Base.card : ℝ))
    (hBadConc_card : (BadConc.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * n))
    (hBase_diff : ∀ S ∈ Base, (Y ∩ S).card ≤ (X ∩ S).card ∧
      (((X ∩ S).card - (Y ∩ S).card : ℕ) : ℝ) ≤ c_thr ∧
      100000 * ((X ∩ S).card - (Y ∩ S).card) ≤ 48 * n / 100)
    (hConc : ∀ S : Finset (Fin (2 * n)), S ∉ BadConc →
      let XS := X ∩ S
      let YS := Y ∩ S
      (48 * n / 100 ≤ XS.card ∧ 48 * n / 100 ≤ YS.card) ∧
      100000 * (XS.filter fun x => degIn G YS x < 9 * YS.card / 10).card ≤ min XS.card YS.card ∧
      100000 * (YS.filter fun y => degIn G XS y < 9 * XS.card / 10).card ≤ min XS.card YS.card ∧
      (∀ x ∈ XS, YS.card / 2500 ≤ degIn G YS x) ∧
      (∀ y ∈ YS, XS.card / 2500 ≤ degIn G XS y)) :
    (1 : ℝ) / 100 * (2 : ℝ) ^ (2 * n) ≤
      ((@Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let U := (Finset.univ : Finset (Finset (Fin (2 * n))))
  let BadMatch := U.filter fun S =>
    ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ) ≤ c_thr
  have hBadMatch : (BadMatch.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hMR : (10 ^ 7 : ℝ) ≤ (M.length : ℝ) := by exact_mod_cast hM_big
    have hc_le : c_thr ≤ (M.length : ℝ) / 4 := by linarith
    have h1 := card_matching_survive_tail M hM.2 (by omega) hc_le
    rw [Fintype.card_fin] at h1
    have hexp_le : -2 * ((M.length : ℝ) / 4 - c_thr) ^ 2 / (M.length : ℝ) ≤
        -(0.0002 * (M.length : ℝ)) := by
      rw [show -2 * ((M.length : ℝ) / 4 - c_thr) ^ 2 / (M.length : ℝ) =
          -(2 * ((M.length : ℝ) / 4 - c_thr) ^ 2 / (M.length : ℝ)) by ring,
        neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have hsq : (0.01 * (M.length : ℝ)) ^ 2 ≤ ((M.length : ℝ) / 4 - c_thr) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hc_gap 2
      nlinarith
    have hdec := (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_le_inv (by positivity))
    have hsmall : 1 / (0.0002 * (M.length : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (BadMatch.card : ℝ)
        ≤ (2 : ℝ) ^ (2 * n) * Real.exp (-2 * ((M.length : ℝ) / 4 - c_thr) ^ 2 / (M.length : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ (2 * n) * (1 / (0.0002 * (M.length : ℝ))) := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * n) * (1 / 1000) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * n) := by ring
  let Bad := BadConc ∪ BadMatch
  have hBad_card : (Bad.card : ℝ) ≤ (1 / 500 : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have h1 : (Bad.card : ℝ) ≤ (BadConc.card : ℝ) + (BadMatch.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadConc BadMatch
    linarith
  let Good := @Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ
  have hcover : ∀ S ∈ Base, S ∈ Good ∨ S ∈ Bad := by
    intro S hSBase
    by_cases hSbad : S ∈ Bad
    · exact Or.inr hSbad
    · left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hnotC : S ∉ BadConc := fun h => hSbad (Finset.mem_union_left _ h)
      have hnotM : S ∉ BadMatch := fun h => hSbad (Finset.mem_union_right _ h)
      simp only [BadMatch, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotM
      have ⟨hYS_le, hdiff_c, hdiff_small⟩ := hBase_diff S hSBase
      have ⟨⟨hXS48, hYS48⟩, hLX, hLY, hminX, hminY⟩ := hConc S hnotC
      let XS := X ∩ S
      let YS := Y ∩ S
      have hdisjS : Disjoint XS YS := hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hunionS : XS ∪ YS = S := by
        dsimp [XS, YS]; rw [← Finset.union_inter_distrib_right, hcov, Finset.univ_inter]
      let MsAll := M.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)
      have hMsAll_ge : XS.card - YS.card ≤ MsAll.length := by
        have hcntR : ((XS.card - YS.card : ℕ) : ℝ) < ((M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) : ℕ) : ℝ) :=
          lt_of_le_of_lt hdiff_c hnotM
        have hcnt : XS.card - YS.card < M.countP fun e => decide (e.1 ∈ S ∧ e.2 ∈ S) := by
          exact_mod_cast hcntR
        rw [List.countP_eq_length_filter] at hcnt; dsimp only [MsAll]; omega
      let Ms := MsAll.take (XS.card - YS.card)
      have hMs_len : Ms.length = XS.card - YS.card := by
        dsimp [Ms]; rw [List.length_take]; omega
      have hMs_sub : Ms.Sublist M := (List.take_sublist _ _).trans List.filter_sublist
      have hMs_match : IsMatchingIn G XS XS Ms := by
        refine ⟨fun e he => ?_, hM.2.sublist (hMs_sub.flatMap _)⟩
        have heAll : e ∈ MsAll := List.mem_of_mem_take he
        have ⟨heM, heS⟩ := List.mem_filter.mp heAll
        have ⟨he1S, he2S⟩ := of_decide_eq_true heS
        have h1 := hM.1 e heM
        exact ⟨Finset.mem_inter.mpr ⟨h1.1, he1S⟩, Finset.mem_inter.mpr ⟨h1.2.1, he2S⟩, h1.2.2⟩
      have hYS_big : 100000 ≤ YS.card := by dsimp only [YS] at hYS48 ⊢; omega
      have hdiff_YS : 100000 * (XS.card - YS.card) ≤ YS.card := by dsimp only [XS, YS] at hYS48 hdiff_small ⊢; omega
      rw [← hunionS]
      exact lem_bipartitehamilton G hdisjS hYS_big hYS_le hdiff_YS
        (hLX.trans (min_le_right _ _)) (hLY.trans (min_le_right _ _)) hminX hminY hMs_match hMs_len
  have hge := card_base_sub_bad_le_good Base Good Bad hcover
  linarith

/-- **Lemma `lem:nearbip` (Case 3 — Almost bipartite graphs):**
For `n ≥ 10 ^ 21`, every `(n + 1)`-regular graph `G` on `Fin (2 * n)` satisfying Case (iii) of
`lem_casesdirac` with `ε = 1 / 10 ^ 9` and `γ = 1 / 400` has at least `(1 / 100) * 2 ^ (2 * n)`
cyclic subsets. -/
private lemma lem_nearbip {n : ℕ} (hn : 10 ^ 21 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * n), G.degree v = n + 1)
    {A : Finset (Fin (2 * n))}
    (hA_lo : n ≤ A.card) (hA_hi : (A.card : ℝ) ≤ (1 + 32 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ))
    (hcross : (1 - 56 * ((1 : ℝ) / 10 ^ 9)) * (n : ℝ) ^ 2 ≤ (dirEdges G A (Finset.univ \ A) : ℝ))
    (hminA : ∀ a ∈ A, (((1 : ℝ) / 400) / 2) * (n : ℝ) ≤ (degIn G (Finset.univ \ A) a : ℝ))
    (hminB : ∀ b ∈ Finset.univ \ A, (((1 : ℝ) / 400) / 2) * (n : ℝ) ≤ (degIn G A b : ℝ))
    (hmaxA : A.card = n ∨ ∀ a ∈ A, (degIn G A a : ℝ) ≤ ((1 : ℝ) / 400) * (n : ℝ)) :
    (1 : ℝ) / 100 * (2 : ℝ) ^ (2 * n) ≤
      ((@Finset.filter _ (IsCyclicSubset G) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let ε : ℝ := (1 : ℝ) / 10 ^ 9
  let B := Finset.univ \ A
  have hnR : (10 ^ 21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (10 ^ 10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (10 ^ 10 : ℝ) ^ 2 ≤ (n : ℝ) := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr this
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (n : ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at this; linarith
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  have hcovAB : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hAB_card : A.card + B.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ A; rw [Fintype.card_fin] at this; omega
  have hminA' : ∀ a ∈ A, ((1 : ℝ) / 800) * (n : ℝ) ≤ (degIn G B a : ℝ) := by
    intro a ha; have h1 := hminA a ha; dsimp [B]; linarith
  have hminB' : ∀ b ∈ B, ((1 : ℝ) / 800) * (n : ℝ) ≤ (degIn G A b : ℝ) := by
    intro b hb; have h1 := hminB b hb; linarith
  obtain ⟨BadConc, hBadConc_card, hConc⟩ := lem_nearbip_conc hn G hA_lo hA_hi hcross hminA' hminB'
  let k := A.card - n
  have hk_hi : (k : ℝ) ≤ 32 * ε * (n : ℝ) := by
    have : (k : ℝ) = (A.card : ℝ) - (n : ℝ) := Nat.cast_sub hA_lo
    dsimp [ε]; linarith
  let w : ℕ := Nat.floor (Real.sqrt (n : ℝ) / 10)
  have hw_le : (w : ℝ) ≤ Real.sqrt (n : ℝ) / 10 := Nat.floor_le (by positivity)
  -- Subcase 1: `Real.sqrt n / 100 < k` (`A.card > n`, so max internal deg in `A` is `≤ n / 400`).
  by_cases hk_big : Real.sqrt (n : ℝ) / 100 < (k : ℝ)
  · have hA_gt : n < A.card := by
      have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_big
      have : 0 < k := by exact_mod_cast this
      omega
    have hdegA_le : ∀ a ∈ A, degIn G A a ≤ n / 400 := by
      rcases hmaxA with hEq | hmax
      · omega
      · intro a ha
        have h1 : 400 * (degIn G A a : ℝ) ≤ (n : ℝ) := by linarith [hmax a ha]
        have h2 : 400 * degIn G A a ≤ n := by exact_mod_cast h1
        omega
    obtain ⟨M_A, hMA, hMAmax⟩ := exists_maximal_matching G A A
    have hAA_ge : n * k ≤ dirEdges G A A := by
      have htot : dirEdges G A A + dirEdges G A B = A.card * (n + 1) := by
        dsimp [dirEdges]; rw [← Finset.sum_add_distrib]
        have : ∀ a ∈ A, degIn G A a + degIn G B a = n + 1 := fun a _ => by rw [degIn_compl, hreg]
        rw [Finset.sum_congr rfl this]; simp
      have hAB_le : dirEdges G A B ≤ A.card * B.card := dirEdges_le_mul G A B
      have hBc : B.card = n - k := by omega
      have hAc : A.card = n + k := by omega
      have hk_le_n : k ≤ n := by omega
      have h1 : A.card * (n + 1) - A.card * B.card = (n + k) * (k + 1) := by
        rw [hAc, hBc, ← Nat.mul_sub]; congr 1; omega
      have h2 : n * k ≤ (n + k) * (k + 1) := by nlinarith
      omega
    have hAA_le : dirEdges G A A ≤ 2 * (n / 400) * (2 * M_A.length) := by
      have h1 := dirEdges_self_le_of_cover G (matchingVerts_subset hMA) hMAmax hdegA_le
      rwa [card_matchingVerts hMA] at h1
    have hMA_ge : 100 * k ≤ M_A.length := by
      have h1 : n * k ≤ (n / 400) * (4 * M_A.length) := by linarith
      have h2 : 400 * (n / 400) ≤ n := Nat.mul_div_le n 400
      have h3 : n * (100 * k) ≤ n * M_A.length := by nlinarith
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hMA_big : 10 ^ 7 ≤ M_A.length := by
      have : (10 ^ 8 : ℝ) ≤ (M_A.length : ℝ) := by
        have h1 : (100 : ℝ) * (k : ℝ) ≤ (M_A.length : ℝ) := by exact_mod_cast hMA_ge
        linarith
      exact_mod_cast (show (10 ^ 7 : ℝ) ≤ (M_A.length : ℝ) by linarith)
    let Base := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
      n ≤ (S ∩ A).card + B.card - (S ∩ B).card ∧ (S ∩ A).card + B.card - (S ∩ B).card ≤ n + w
    have hBase_card : (1 / 30 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (Base.card : ℝ) := by
      have hbij := card_subset_diff_eq hdisjAB hcovAB (fun d => n ≤ d ∧ d ≤ n + w)
      have hlow := card_binom_interval_lower (n := n) (k := 0) (by omega) (by norm_num; positivity)
      simp only [Nat.add_zero] at hlow
      dsimp [Base]; rw [hbij]; exact hlow
    refine lem_nearbip_finish hn G hdisjAB hcovAB hMA hMA_big (c_thr := (k : ℝ) + (w : ℝ)) ?_
      Base BadConc hBase_card hBadConc_card ?_ hConc
    · have h1 : (100 : ℝ) * (k : ℝ) ≤ (M_A.length : ℝ) := by exact_mod_cast hMA_ge
      have h2 : (w : ℝ) ≤ 10 * (k : ℝ) := by linarith
      linarith
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hSA_eq : (A ∩ S).card = (S ∩ A).card := by rw [Finset.inter_comm]
      have hSB_eq : (B ∩ S).card = (S ∩ B).card := by rw [Finset.inter_comm]
      have hSB_le : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have hBc : B.card = n - k := by omega
      have hYS_le : (B ∩ S).card ≤ (A ∩ S).card := by omega
      have hdiff_le : (A ∩ S).card - (B ∩ S).card ≤ k + w := by omega
      refine ⟨hYS_le, by exact_mod_cast hdiff_le, ?_⟩
      have h1 : 100000 * ((k : ℝ) + (w : ℝ)) ≤ 47 * (n : ℝ) / 100 := by dsimp [ε] at hk_hi; linarith
      have h2 : 100000 * ((A ∩ S).card - (B ∩ S).card : ℕ) ≤ 47 * n / 100 := by
        have h3 : (100000 * ((A ∩ S).card - (B ∩ S).card : ℕ) : ℝ) ≤ 47 * (n : ℝ) / 100 := by
          have : (((A ∩ S).card - (B ∩ S).card : ℕ) : ℝ) ≤ (k : ℝ) + (w : ℝ) := by exact_mod_cast hdiff_le
          linarith
        have h4 : 100 * (100000 * ((A ∩ S).card - (B ∩ S).card)) ≤ 47 * n := by
          exact_mod_cast (show (100 * (100000 * ((A ∩ S).card - (B ∩ S).card : ℕ)) : ℝ) ≤ 47 * (n : ℝ) by linarith)
        omega
      omega
  -- Subcase 2: `(k : ℝ) ≤ Real.sqrt n / 100`! Balance `(A, B)` to `(Ab, Bb)` and use `lem_balancedcutbigmatching`.
  push Not at hk_big
  obtain ⟨S₀, hS₀A, hS₀card⟩ := Finset.exists_subset_card_eq (show k ≤ A.card by omega)
  let Ab := A \ S₀
  let Bb := B ∪ S₀
  have hAb_card : Ab.card = n := by rw [Finset.card_sdiff_of_subset hS₀A, hS₀card]; omega
  have hBb_eq : Bb = Finset.univ \ Ab := by
    ext u; simp only [Bb, Ab, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hu : u ∈ S₀ <;> simp [hu]
  obtain ⟨MbA, hMbA, hMbA_max⟩ := exists_maximal_matching G Ab Ab
  obtain ⟨MbB, hMbB, hMbB_max⟩ := exists_maximal_matching G Bb Bb
  have hcovA : dirEdges G (Ab \ matchingVerts MbA) (Ab \ matchingVerts MbA) = 0 := by
    dsimp [dirEdges, degIn]
    refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv huv => ?_)
    rw [Finset.mem_sdiff] at hu hv
    rcases hMbA_max u hu.1 v hv.1 huv with h1 | h2
    · exact hu.2 h1
    · exact hv.2 h2
  have hcovB : dirEdges G ((Finset.univ \ Ab) \ matchingVerts MbB) ((Finset.univ \ Ab) \ matchingVerts MbB) = 0 := by
    rw [← hBb_eq]; dsimp [dirEdges, degIn]
    refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv huv => ?_)
    rw [Finset.mem_sdiff] at hu hv
    rcases hMbB_max u hu.1 v hv.1 huv with h1 | h2
    · exact hu.2 h1
    · exact hv.2 h2
  have hprod := lem_balancedcutbigmatching G hreg hAb_card (matchingVerts_subset hMbA)
    (by rw [← hBb_eq]; exact matchingVerts_subset hMbB) hcovA hcovB
  rw [card_matchingVerts hMbA, card_matchingVerts hMbB] at hprod
  have hor : Real.sqrt (n : ℝ) ≤ (2 * MbA.length + 1 : ℝ) ∨ Real.sqrt (n : ℝ) ≤ (2 * MbB.length + 1 : ℝ) := by
    by_contra hnot; push Not at hnot
    have hmul : (2 * (MbA.length : ℝ) + 1) * (2 * (MbB.length : ℝ) + 1) < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_lt_mul'' hnot.1 hnot.2 (by positivity) (by positivity)
    rw [Real.mul_self_sqrt (by positivity)] at hmul
    have hprodR : (n : ℝ) + 1 ≤ (2 * (MbA.length : ℝ) + 1) * (2 * (MbB.length : ℝ) + 1) := by exact_mod_cast hprod
    linarith
  rcases hor with hA_branch | hB_branch
  · -- Subcase 2A: `MbA` (inside `Ab ⊆ A`) has `MbA.length ≥ 0.49 * √n`!
    have hMA : IsMatchingIn G A A MbA :=
      ⟨fun e he => ⟨Finset.sdiff_subset (hMbA.1 e he).1, Finset.sdiff_subset (hMbA.1 e he).2.1, (hMbA.1 e he).2.2⟩, hMbA.2⟩
    have hMA_R : 0.49 * Real.sqrt (n : ℝ) ≤ (MbA.length : ℝ) := by linarith
    have hMA_big : 10 ^ 7 ≤ MbA.length := by
      have : (10 ^ 7 : ℝ) ≤ (MbA.length : ℝ) := by linarith
      exact_mod_cast this
    let Base := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
      n ≤ (S ∩ A).card + B.card - (S ∩ B).card ∧ (S ∩ A).card + B.card - (S ∩ B).card ≤ n + w
    have hBase_card : (1 / 30 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (Base.card : ℝ) := by
      have hbij := card_subset_diff_eq hdisjAB hcovAB (fun d => n ≤ d ∧ d ≤ n + w)
      have hlow := card_binom_interval_lower (n := n) (k := 0) (by omega) (by norm_num; positivity)
      simp only [Nat.add_zero] at hlow
      dsimp [Base]; rw [hbij]; exact hlow
    refine lem_nearbip_finish hn G hdisjAB hcovAB hMA hMA_big (c_thr := (k : ℝ) + (w : ℝ)) ?_
      Base BadConc hBase_card hBadConc_card ?_ hConc
    · -- `0.01 * |MbA| ≤ |MbA| / 4 - (k + w)` since `k + w ≤ 0.11 * √n` and `0.24 * |MbA| ≥ 0.24 * 0.49 * √n = 0.1176 * √n`!
      nlinarith
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hSA_eq : (A ∩ S).card = (S ∩ A).card := by rw [Finset.inter_comm]
      have hSB_eq : (B ∩ S).card = (S ∩ B).card := by rw [Finset.inter_comm]
      have hSB_le : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have hBc : B.card = n - k := by omega
      have hYS_le : (B ∩ S).card ≤ (A ∩ S).card := by omega
      have hdiff_le : (A ∩ S).card - (B ∩ S).card ≤ k + w := by omega
      refine ⟨hYS_le, by exact_mod_cast hdiff_le, ?_⟩
      have h1 : 100000 * ((k : ℝ) + (w : ℝ)) ≤ 47 * (n : ℝ) / 100 := by linarith
      have h2 : 100000 * ((A ∩ S).card - (B ∩ S).card : ℕ) ≤ 47 * n / 100 := by
        have h3 : (100000 * ((A ∩ S).card - (B ∩ S).card : ℕ) : ℝ) ≤ 47 * (n : ℝ) / 100 := by
          have : (((A ∩ S).card - (B ∩ S).card : ℕ) : ℝ) ≤ (k : ℝ) + (w : ℝ) := by exact_mod_cast hdiff_le
          linarith
        have h4 : 100 * (100000 * ((A ∩ S).card - (B ∩ S).card)) ≤ 47 * n := by
          exact_mod_cast (show (100 * (100000 * ((A ∩ S).card - (B ∩ S).card : ℕ)) : ℝ) ≤ 47 * (n : ℝ) by linarith)
        omega
      omega
  · -- Subcase 2B: `MbB` (inside `Bb = B ∪ S₀`) has `MbB.length ≥ 0.49 * √n`; remove `≤ k` edges touching `S₀`!
    let M_B := MbB.filter fun e => decide (e.1 ∉ S₀ ∧ e.2 ∉ S₀)
    have hMB : IsMatchingIn G B B M_B := by
      refine ⟨fun e he => ?_, hMbB.2.sublist (List.filter_sublist.flatMap _)⟩
      have ⟨heM, heNot⟩ := List.mem_filter.mp he
      have ⟨h1n, h2n⟩ := of_decide_eq_true heNot
      have h1 := hMbB.1 e heM
      have he1B : e.1 ∈ B := by rcases Finset.mem_union.mp h1.1 with hb | hs; exact hb; exact absurd hs h1n
      have he2B : e.2 ∈ B := by rcases Finset.mem_union.mp h1.2.1 with hb | hs; exact hb; exact absurd hs h2n
      exact ⟨he1B, he2B, h1.2.2⟩
    have hbad_le : (MbB.filter fun e => decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀)).length ≤ k := by
      let BadE := MbB.filter fun e => decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀)
      have hndB : (BadE.flatMap fun e => [e.1, e.2]).Nodup :=
        hMbB.2.sublist (List.filter_sublist.flatMap _)
      let pick : Fin (2 * n) × Fin (2 * n) → Fin (2 * n) := fun e => if e.1 ∈ S₀ then e.1 else e.2
      have hnd_pick : (BadE.map pick).Nodup := by
        have hgen : ∀ L : List (Fin (2 * n) × Fin (2 * n)),
            (L.flatMap fun e => [e.1, e.2]).Nodup → (L.map pick).Nodup := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons e tl ih =>
            intro hnd
            rw [List.flatMap_cons] at hnd
            simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun h => ?_, ih hnd.2.2⟩
            rcases List.mem_map.mp h with ⟨x, hx, hxe⟩
            by_cases he1 : e.1 ∈ S₀ <;> by_cases hx1 : x.1 ∈ S₀
            · simp only [pick, he1, hx1, ↓reduceIte] at hxe; exact hnd.1.2 ⟨x, hx, Or.inl hxe.symm⟩
            · simp only [pick, he1, hx1, ↓reduceIte] at hxe; exact hnd.1.2 ⟨x, hx, Or.inr (Or.inl hxe.symm)⟩
            · simp only [pick, he1, hx1, ↓reduceIte] at hxe; exact hnd.2.1 ⟨x, hx, Or.inl hxe.symm⟩
            · simp only [pick, he1, hx1, ↓reduceIte] at hxe; exact hnd.2.1 ⟨x, hx, Or.inr (Or.inl hxe.symm)⟩
        exact hgen BadE hndB
      have hsubS0 : (BadE.map pick).toFinset ⊆ S₀ := by
        intro v hv
        rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨e, he, rfl⟩
        have hmem := of_decide_eq_true (List.mem_filter.mp he).2
        dsimp [pick]; split_ifs with h1
        · exact h1
        · exact hmem.resolve_left h1
      have h1 := Finset.card_le_card hsubS0
      rw [List.toFinset_card_of_nodup hnd_pick, List.length_map, hS₀card] at h1
      exact h1
    have hsplit_B : M_B.length + (MbB.filter fun e => decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀)).length = MbB.length := by
      have hgen : ∀ L : List (Fin (2 * n) × Fin (2 * n)),
          (L.filter fun e => decide (e.1 ∉ S₀ ∧ e.2 ∉ S₀)).length +
          (L.filter fun e => decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀)).length = L.length := by
        intro L
        induction L with
        | nil => simp
        | cons e tl ih =>
          by_cases h12 : e.1 ∈ S₀ ∨ e.2 ∈ S₀
          · have ha : decide (e.1 ∉ S₀ ∧ e.2 ∉ S₀) = false := decide_eq_false (fun ⟨h1, h2⟩ => h12.elim h1 h2)
            have hb : decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀) = true := decide_eq_true h12
            simp only [List.filter_cons, ha, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have hnot : e.1 ∉ S₀ ∧ e.2 ∉ S₀ := not_or.mp h12
            have ha : decide (e.1 ∉ S₀ ∧ e.2 ∉ S₀) = true := decide_eq_true hnot
            have hb : decide (e.1 ∈ S₀ ∨ e.2 ∈ S₀) = false := decide_eq_false h12
            simp only [List.filter_cons, ha, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      exact hgen MbB
    have hMB_R : 0.48 * Real.sqrt (n : ℝ) ≤ (M_B.length : ℝ) := by
      have h1 : (MbB.length : ℝ) - (k : ℝ) ≤ (M_B.length : ℝ) := by
        have hnat : MbB.length ≤ M_B.length + k := by omega
        have hR : (MbB.length : ℝ) ≤ (M_B.length : ℝ) + (k : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    have hMB_big : 10 ^ 7 ≤ M_B.length := by
      have : (10 ^ 7 : ℝ) ≤ (M_B.length : ℝ) := by linarith
      exact_mod_cast this
    let Base := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter fun S =>
      n + k ≤ (S ∩ B).card + A.card - (S ∩ A).card ∧ (S ∩ B).card + A.card - (S ∩ A).card ≤ n + k + w
    have hBase_card : (1 / 30 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (Base.card : ℝ) := by
      have hbij := card_subset_diff_eq hdisjAB.symm (by rw [Finset.union_comm]; exact hcovAB)
        (fun d => n + k ≤ d ∧ d ≤ n + k + w)
      have hlow := card_binom_interval_lower (n := n) (k := k) (by omega) hk_big
      dsimp [Base]; rw [hbij]; exact hlow
    have hConcBA : ∀ S : Finset (Fin (2 * n)), S ∉ BadConc →
        let BS := B ∩ S
        let AS := A ∩ S
        (48 * n / 100 ≤ BS.card ∧ 48 * n / 100 ≤ AS.card) ∧
        100000 * (BS.filter fun b => degIn G AS b < 9 * AS.card / 10).card ≤ min BS.card AS.card ∧
        100000 * (AS.filter fun a => degIn G BS a < 9 * BS.card / 10).card ≤ min BS.card AS.card ∧
        (∀ b ∈ BS, AS.card / 2500 ≤ degIn G AS b) ∧
        (∀ a ∈ AS, BS.card / 2500 ≤ degIn G BS a) := by
      intro S hS
      have ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hConc S hS
      rw [min_comm] at h3 h4
      exact ⟨⟨h2, h1⟩, h4, h3, h6, h5⟩
    refine lem_nearbip_finish hn G hdisjAB.symm (by rw [Finset.union_comm]; exact hcovAB)
      hMB hMB_big (c_thr := (w : ℝ)) ?_ Base BadConc hBase_card hBadConc_card ?_ hConcBA
    · -- `0.01 * |M_B| ≤ |M_B| / 4 - w` since `w ≤ 0.10 * √n` and `0.24 * |M_B| ≥ 0.24 * 0.48 * √n = 0.1152 * √n`!
      nlinarith
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hSA_eq : (A ∩ S).card = (S ∩ A).card := by rw [Finset.inter_comm]
      have hSB_eq : (B ∩ S).card = (S ∩ B).card := by rw [Finset.inter_comm]
      have hSA_le : (S ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hAc : A.card = n + k := by omega
      have hAS_le : (A ∩ S).card ≤ (B ∩ S).card := by omega
      have hdiff_le : (B ∩ S).card - (A ∩ S).card ≤ w := by omega
      refine ⟨hAS_le, by exact_mod_cast hdiff_le, ?_⟩
      have h1 : 100000 * (w : ℝ) ≤ 47 * (n : ℝ) / 100 := by linarith
      have h2 : 100000 * ((B ∩ S).card - (A ∩ S).card : ℕ) ≤ 47 * n / 100 := by
        have h3 : (100000 * ((B ∩ S).card - (A ∩ S).card : ℕ) : ℝ) ≤ 47 * (n : ℝ) / 100 := by
          have : (((B ∩ S).card - (A ∩ S).card : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hdiff_le
          linarith
        have h4 : 100 * (100000 * ((B ∩ S).card - (A ∩ S).card)) ≤ 47 * n := by
          exact_mod_cast (show (100 * (100000 * ((B ∩ S).card - (A ∩ S).card : ℕ)) : ℝ) ≤ 47 * (n : ℝ) by linarith)
        omega
      omega

open Classical in
/-- **Erdős Problem #622 (JSP-000503) — Erdős–Faudree Conjecture (Draganić–Keevash–Müyesser 2025):**
There exists an absolute constant `c > 0` such that for every `n ≥ 1` and every `(n + 1)`-regular
simple graph `G` on `2 n` vertices, at least `c · 2 ^ (2 n)` subsets of vertices are cyclic
(i.e., span a Hamiltonian cycle in `G`). -/
theorem erdos_622 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
          (∀ v : Fin (2 * n), G.degree v = n + 1) →
            c * (2 : ℝ) ^ (2 * n) ≤
              ((Finset.univ.filter (IsCyclicSubset G)).card : ℝ) := by
  obtain ⟨N_bid, _, hbid_thm⟩ := lem_bidense
  let N₀ : ℕ := max N_bid (10 ^ 21)
  let c : ℝ := min ((1 : ℝ) / 100) (1 / (2 : ℝ) ^ (2 * N₀))
  refine ⟨c, lt_min (by norm_num) (by positivity), ?_⟩
  intro n hn G _ hreg
  have hc_100 : c ≤ 1 / 100 := min_le_left _ _
  have hc_small : c ≤ 1 / (2 : ℝ) ^ (2 * N₀) := min_le_right _ _
  by_cases hbig : N₀ ≤ n
  · have hn_bid : N_bid ≤ n := (le_max_left _ _).trans hbig
    have hn_21 : 10 ^ 21 ≤ n := (le_max_right _ _).trans hbig
    have hcases := lem_casesdirac (by omega : 10000 ≤ n) (ε := (1 : ℝ) / 10 ^ 9) (γ := (1 : ℝ) / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) G hreg
    rcases hcases with h1 | ⟨A, hA_lo, hA_hi, hcr, hmA, hmB⟩ | ⟨A, hA_lo, hA_hi, hcr, hmA, hmB, hmxA⟩
    · have hres := hbid_thm n hn_bid G hreg h1
      calc c * (2 : ℝ) ^ (2 * n) ≤ (1 : ℝ) / 2 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := hres
    · have hres := lem_near2c (by omega : 10 ^ 14 ≤ n) G hreg hA_lo hA_hi hcr hmA hmB
      calc c * (2 : ℝ) ^ (2 * n) ≤ (1 : ℝ) / 2 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := hres
    · have hres := lem_nearbip hn_21 G hreg hA_lo hA_hi hcr hmA hmB hmxA
      calc c * (2 : ℝ) ^ (2 * n) ≤ (1 : ℝ) / 100 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right hc_100 (by positivity)
        _ ≤ _ := hres
  · -- Small `n < N₀`: `n = 1` is impossible (no `2`-regular simple graph on `2` vertices);
    -- for `2 ≤ n < N₀`, `Finset.univ` is cyclic by Dirac's theorem!
    by_cases hn1 : n = 1
    · subst hn1
      let v₀ : Fin (2 * 1) := ⟨0, by omega⟩
      have hdeg2 : G.degree v₀ = 2 := hreg v₀
      have hdeg_le : degIn G Finset.univ v₀ ≤ (Finset.univ : Finset (Fin (2 * 1))).card - 1 :=
        degIn_le_card_sub_one G (Finset.mem_univ v₀)
      rw [degIn_univ, Finset.card_univ, Fintype.card_fin] at hdeg_le
      omega
    · have hcard3 : 3 ≤ (Finset.univ : Finset (Fin (2 * n))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      have hdirac : IsCyclicSubset G Finset.univ := by
        refine dirac_hamiltonian G hcard3 fun v _ => ?_
        rw [degIn_univ, hreg v, Finset.card_univ, Fintype.card_fin]; omega
      have hmem : (Finset.univ : Finset (Fin (2 * n))) ∈ Finset.univ.filter (IsCyclicSubset G) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdirac⟩
      have hcard1 : (1 : ℝ) ≤ ((Finset.univ.filter (IsCyclicSubset G)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨Finset.univ, hmem⟩
      have hpow_le : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * N₀) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hle1 : c * (2 : ℝ) ^ (2 * n) ≤ 1 := by
        calc c * (2 : ℝ) ^ (2 * n)
            ≤ (1 / (2 : ℝ) ^ (2 * N₀)) * (2 : ℝ) ^ (2 * n) :=
              mul_le_mul_of_nonneg_right hc_small (by positivity)
          _ ≤ (1 / (2 : ℝ) ^ (2 * N₀)) * (2 : ℝ) ^ (2 * N₀) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 1 := by field_simp
      exact hle1.trans hcard1

end ThreeCaseAssembly

end JSP000503
