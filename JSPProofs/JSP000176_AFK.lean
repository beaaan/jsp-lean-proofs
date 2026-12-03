import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# JSP-000176 Module 1 — Algebraic & Graph Regularization Core (AFK + König + Hall)

Self-contained graph-theoretic and algebraic primitives for **Erdős Problem #182 (`JSP-000176`)**:
- `HasKRegularSubgraph G k`: `G` contains a nonempty `k`-regular subgraph.
- `exists_bipartite_subgraph_half_edges`: every finite graph contains a bipartite subgraph with at least half the edges.
- `exists_min_degree_subgraph`: every finite graph with `2 |E| ≥ d |V|` (`d ≥ 1`) contains a nonempty induced subgraph of minimum degree `≥ d / 2`.
- `bipartite_regular_subgraph_of_le`: every `s`-regular bipartite graph contains a `k`-regular subgraph for all `1 ≤ k ≤ s` (repeated Hall's Marriage Theorem).
- `bipartite_konig_edge_coloring`: König's Line Coloring Theorem (every bipartite graph of max degree `≤ Δ` decomposes into `Δ` edge-disjoint matchings).
- `afk_prime_regular_subgraph`: Alon–Friedland–Kalai (via Chevalley–Warning over `ZMod p`): any graph of max degree `≤ 2p - 1` (`p` prime) with `|E| > (p - 1) |V|` contains a `p`-regular subgraph.
- `afk_bipartite_cor`: Alon–Friedland–Kalai Corollary (`cor:AFK`): any bipartite graph with average degree `d`, max degree `≤ d + λ` (`λ ≥ 1`), and `d ≥ 10 λ` contains an `r`-regular subgraph for every `1 ≤ r ≤ d / (5 λ)`.
-/

namespace JSP000176

open scoped BigOperators

private lemma sym2_other_mk {α : Type*} [DecidableEq α] (a b : α) (h : a ∈ s(a, b)) :
    Sym2.Mem.other h = b := by
  have hs := Sym2.other_spec h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, h2⟩ | ⟨rfl, h2⟩
  · exact h2
  · exact h2

/-! ## Section 1: Core Graph Definitions & Elementary Subgraph Lemmas -/

/-- A simple graph `G` on `V` contains a `k`-regular subgraph if there is a nonempty vertex subset
`S : Finset V` and a subgraph `H ≤ G` supported on `S` in which every vertex `v ∈ S` has degree `k`. -/
def HasKRegularSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (S : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    S.Nonempty ∧ H ≤ G ∧
    (∀ u v, H.Adj u v → u ∈ S ∧ v ∈ S) ∧
    (∀ v ∈ S, H.degree v = k)

lemma HasKRegularSubgraph.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {k : ℕ}
    (h : HasKRegularSubgraph G₁ k) : HasKRegularSubgraph G₂ k := by
  rcases h with ⟨S, H, inst, hne, hH, hsupp, hdeg⟩
  exact ⟨S, H, inst, hne, le_trans hH hle, hsupp, hdeg⟩

/-- A bipartition `(A, B)` of `G`: disjoint vertex sets whose edges of `G` all cross between `A` and `B`. -/
def IsBipartiteOn {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- **Max-Cut Bipartite Subgraph:** Every finite graph `G` on `V` has a partition `(A, B)` of `Finset.univ`
and a bipartite subgraph `H ≤ G` on `(A, B)` with `2 * |E(H)| ≥ |E(G)|`. -/
lemma exists_bipartite_subgraph_half_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (A B : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      A ∪ B = Finset.univ ∧ IsBipartiteOn H A B ∧ H ≤ G ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  -- Maximize the cut size `cutSize A = |{e ∈ E(G) | e crosses (A, Aᶜ)}|` over all `A : Finset V`!
  let cutGraph (A : Finset V) : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
      symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let cutSize (A : Finset V) : ℕ := (cutGraph A).edgeFinset.card
  obtain ⟨A, _, hA_max⟩ := (Finset.univ : Finset (Finset V)).exists_max_image cutSize ⟨∅, Finset.mem_univ _⟩
  let B := Finset.univ \ A
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hmemB : ∀ v : V, v ∈ B ↔ v ∉ A := by intro v; simp [B]
  -- By local optimality of `A`: moving any `v` across the cut cannot increase `cutSize`,
  -- so for every `v`, `deg_{cutGraph A}(v) ≥ deg_G(v) - deg_{cutGraph A}(v)`, i.e. `deg_G(v) ≤ 2 * deg_{cutGraph A}(v)`!
  have hdeg_le : ∀ v : V, G.degree v ≤ 2 * (cutGraph A).degree v := by
    intro v
    -- Define `A'` by flipping membership of `v`:
    let A' : Finset V := if v ∈ A then A.erase v else insert v A
    have hflip : ∀ u : V, (u ∈ A' ↔ if u = v then u ∉ A else u ∈ A) := by
      intro u; dsimp only [A']
      by_cases hv : v ∈ A <;> by_cases hu : u = v <;>
        simp [hv, hu, Finset.mem_erase, Finset.mem_insert]
    -- Compare `cutGraph A` and `cutGraph A'` via edges incident to `v`:
    let incV (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (Sym2 V) :=
      H.edgeFinset.filter (fun e => v ∈ e)
    let nonIncV (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (Sym2 V) :=
      H.edgeFinset.filter (fun e => v ∉ e)
    have hnon_eq : nonIncV (cutGraph A) = nonIncV (cutGraph A') := by
      ext e
      simp only [nonIncV, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff, not_or, SimpleGraph.mem_edgeSet]
        constructor <;> rintro ⟨⟨hadj, hcross⟩, hxv, hyv⟩
        · refine ⟨⟨hadj, ?_⟩, hxv, hyv⟩
          simp only [hflip, Ne.symm hxv, Ne.symm hyv, ↓reduceIte]; exact hcross
        · refine ⟨⟨hadj, ?_⟩, hxv, hyv⟩
          simp only [hflip, Ne.symm hxv, Ne.symm hyv, ↓reduceIte] at hcross; exact hcross
    have hinc_card : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (incV H).card = H.degree v := by
      intro H _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
        rw [SimpleGraph.mem_neighborFinset]
        have hspec := Sym2.other_spec hve
        rw [SimpleGraph.mem_edgeFinset, ← hspec] at heE
        exact heE
      · intro e₁ h1 e₂ h2 heq
        have h1' := Sym2.other_spec (Finset.mem_filter.mp h1).2
        have h2' := Sym2.other_spec (Finset.mem_filter.mp h2).2
        rw [← h1', ← h2', heq]
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        refine ⟨s(v, u), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, by simp⟩, ?_⟩
        exact sym2_other_mk v u (by simp)
    have hsum_deg : (cutGraph A).degree v + (cutGraph A').degree v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      have hdisj : Disjoint ((cutGraph A).neighborFinset v) ((cutGraph A').neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [SimpleGraph.mem_neighborFinset] at h1 h2
        have huv : u ≠ v := G.ne_of_adj h1.1 |>.symm
        have h2' := h2.2
        simp only [hflip, huv, ↓reduceIte] at h2'
        tauto
      have hunion : (cutGraph A).neighborFinset v ∪ (cutGraph A').neighborFinset v = G.neighborFinset v := by
        ext u
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hadj
          have huv : u ≠ v := G.ne_of_adj hadj |>.symm
          by_cases hv : v ∈ A <;> by_cases hu : u ∈ A
          · right; refine ⟨hadj, ?_⟩; simp only [hflip, huv, ↓reduceIte]; exact Or.inr ⟨not_not.mpr hv, hu⟩
          · left; exact ⟨hadj, Or.inl ⟨hv, hu⟩⟩
          · left; exact ⟨hadj, Or.inr ⟨hv, hu⟩⟩
          · right; refine ⟨hadj, ?_⟩; simp only [hflip, huv, ↓reduceIte]; exact Or.inl ⟨hv, hu⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsplitA : cutSize A = (incV (cutGraph A)).card + (nonIncV (cutGraph A)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hsplitA' : cutSize A' = (incV (cutGraph A')).card + (nonIncV (cutGraph A')).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hle := hA_max A' (Finset.mem_univ A')
    rw [hsplitA, hsplitA', hnon_eq, hinc_card, hinc_card] at hle
    omega
  refine ⟨A, B, cutGraph A, inferInstance, hAB_union, ?_, fun _ _ h => h.1, ?_⟩
  · refine ⟨hAB_disj, fun u v h => ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, (hmemB v).mpr h2⟩
    · exact Or.inr ⟨(hmemB u).mpr h1, h2⟩
  · have hhand1 := G.sum_degrees_eq_twice_card_edges
    have hhand2 := (cutGraph A).sum_degrees_eq_twice_card_edges
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg_le v)
    rw [← Finset.mul_sum, hhand1, hhand2] at hsum
    omega

/-- **Minimum-Degree Peeling:** Every finite graph `G` on `V` with `2 * |E(G)| ≥ d * |V|` (`d ≥ 1`)
and `V` nonempty contains a nonempty subset `S : Finset V` such that every `v ∈ S` has at least
`(d + 1) / 2` neighbors in `S` (in particular, `2 * deg_{G[S]}(v) ≥ d`). -/
lemma exists_min_degree_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 1 ≤ d)
    (hedge : d * Fintype.card V ≤ 2 * G.edgeFinset.card) (hV : 0 < Fintype.card V) :
    ∃ (S : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      S.Nonempty ∧ H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ v ∈ S, d ≤ 2 * H.degree v) := by
  classical
  -- Induct on `S.card` starting from `S = Finset.univ`: if some `v ∈ S` has `2 * deg_S(v) < d`, delete `v`!
  let inducedOn (S : Finset V) : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hpeel : ∀ (k : ℕ) (S : Finset V), S.card = k → S.Nonempty →
      d * S.card ≤ 2 * (inducedOn S).edgeFinset.card →
      ∃ S' : Finset V, S' ⊆ S ∧ S'.Nonempty ∧ ∀ v ∈ S', d ≤ 2 * (inducedOn S').degree v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hScard hSne hSedge
      by_cases hall : ∀ v ∈ S, d ≤ 2 * (inducedOn S).degree v
      · exact ⟨S, Finset.Subset.rfl, hSne, hall⟩
      · push Not at hall
        rcases hall with ⟨v, hvS, hv_lt⟩
        let S₁ := S.erase v
        have hS1_card : S₁.card = k - 1 := by rw [Finset.card_erase_of_mem hvS, hScard]
        -- Removing `v` removes exactly `(inducedOn S).degree v` edges!
        have hedge_diff : (inducedOn S).edgeFinset.card =
            (inducedOn S₁).edgeFinset.card + (inducedOn S).degree v := by
          have hsub : (inducedOn S₁).edgeFinset ⊆ (inducedOn S).edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ x y =>
              exact ⟨he.1, Finset.mem_of_mem_erase he.2.1, Finset.mem_of_mem_erase he.2.2⟩
          have hsdiff : (inducedOn S).edgeFinset \ (inducedOn S₁).edgeFinset =
              (inducedOn S).edgeFinset.filter (fun e => v ∈ e) := by
            ext e
            simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with
            | _ x y =>
              simp only [inducedOn, SimpleGraph.mem_edgeSet, Sym2.mem_iff, S₁, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hadj, hx, hy⟩, hnot⟩
                refine ⟨⟨hadj, hx, hy⟩, ?_⟩
                by_contra h; push Not at h
                exact hnot ⟨hadj, ⟨Ne.symm h.1, hx⟩, ⟨Ne.symm h.2, hy⟩⟩
              · rintro ⟨⟨hadj, hx, hy⟩, hvxy⟩
                refine ⟨⟨hadj, hx, hy⟩, ?_⟩
                rintro ⟨_, ⟨hne1, _⟩, ⟨hne2, _⟩⟩
                rcases hvxy with rfl | rfl; exact hne1 rfl; exact hne2 rfl
          have hinc_deg : ((inducedOn S).edgeFinset.filter (fun e => v ∈ e)).card = (inducedOn S).degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
            · intro e he
              rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
              rw [SimpleGraph.mem_neighborFinset]
              have hspec := Sym2.other_spec hve
              rw [SimpleGraph.mem_edgeFinset, ← hspec] at heE; exact heE
            · intro e₁ h1 e₂ h2 heq
              rw [← Sym2.other_spec (Finset.mem_filter.mp h1).2,
                ← Sym2.other_spec (Finset.mem_filter.mp h2).2, heq]
            · intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              exact ⟨s(v, u), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, by simp⟩,
                sym2_other_mk v u (by simp)⟩
          have h1 := Finset.card_sdiff_add_card_eq_card hsub
          rw [hsdiff, hinc_deg] at h1; omega
        have hS1_edge : d * S₁.card ≤ 2 * (inducedOn S₁).edgeFinset.card := by
          have hk1 : 1 ≤ k := by rw [← hScard]; exact Finset.card_pos.mpr hSne
          rw [hS1_card]; rw [hScard] at hSedge
          have hmul : d * (k - 1) + d = d * k := by zify [hk1]; ring
          omega
        have hS1_ne : S₁.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdeg0 : (inducedOn S).degree v = 0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            have huS1 : u ∈ S₁ := Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.1).symm, hu.2.2⟩
            rw [hemp] at huS1; exact Finset.notMem_empty u huS1
          have hE0 : (inducedOn S).edgeFinset.card = 0 := by
            rw [hedge_diff, hdeg0, hemp]
            have : (inducedOn ∅).edgeFinset = ∅ := by
              ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
              induction e using Sym2.ind with | _ x y => simp [inducedOn]
            rw [this]; simp
          rw [hE0] at hSedge
          have : 1 ≤ S.card := Finset.card_pos.mpr hSne
          nlinarith
        have hlt : k - 1 < k := by
          have hk1 : 1 ≤ k := by rw [← hScard]; exact Finset.card_pos.mpr hSne
          omega
        obtain ⟨S', hS'_sub, hS'_ne, hS'_deg⟩ := ih (k - 1) hlt S₁ hS1_card hS1_ne hS1_edge
        exact ⟨S', hS'_sub.trans (Finset.erase_subset v S), hS'_ne, hS'_deg⟩
  have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rwa [Finset.card_univ])
  have huniv_eq : (inducedOn Finset.univ).edgeFinset = G.edgeFinset := by
    ext e; simp only [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with | _ x y => simp [inducedOn]
  obtain ⟨S, _, hSne, hSdeg⟩ := hpeel (Fintype.card V) Finset.univ (Finset.card_univ) huniv_ne (by
    rw [Finset.card_univ, huniv_eq]; exact hedge)
  exact ⟨S, inducedOn S, inferInstance, hSne, fun _ _ h => h.1, fun _ _ h => h.2, hSdeg⟩

/-! ## Section 2: Hall's Theorem, Regular Bipartite Factoring, and König's Edge Coloring -/

/-- Any `s`-regular bipartite graph (`s ≥ 1`) contains a perfect matching (a `1`-regular spanning subgraph). -/
lemma bipartite_regular_exists_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (s : ℕ) (hs : 1 ≤ s)
    (hdegA : ∀ u ∈ A, G.degree u = s) (hdegB : ∀ v ∈ B, G.degree v = s) :
    ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj),
      M ≤ G ∧ IsBipartiteOn M A B ∧
      (∀ u ∈ A, M.degree u = 1) ∧ (∀ v ∈ B, M.degree v = 1) := by
  classical
  -- Verify Hall's condition `∀ T ⊆ A, T.card ≤ (T.biUnion G.neighborFinset).card`!
  have hhall : ∀ T : Finset A, T.card ≤ (T.biUnion (fun u : A => G.neighborFinset u.1)).card := by
    intro T
    let N := T.biUnion (fun u : A => G.neighborFinset u.1)
    have hN_subB : N ⊆ B := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, _, hvu⟩
      rw [SimpleGraph.mem_neighborFinset] at hvu
      rcases hbip.2 u.1 v hvu with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact hvB
      · exact absurd huB (Finset.disjoint_left.mp hbip.1 u.2)
    -- Double-count edges between `T` and `N`: `s * |T| ≤ s * |N|`!
    let pairs := (T.image Subtype.val ×ˢ N).filter (fun uv => G.Adj uv.1 uv.2)
    have hcnt1 : pairs.card = s * T.card := by
      have h1 : pairs.card = ∑ u ∈ T.image Subtype.val, (pairs.filter (fun uv => uv.1 = u)).card :=
        Finset.card_eq_sum_card_fiberwise (fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1)
      rw [h1]
      have hfib : ∀ u ∈ T.image Subtype.val, (pairs.filter (fun uv => uv.1 = u)).card = s := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨u', hu'T, rfl⟩
        rw [← hdegA u'.1 u'.2, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨huvP, hu_eq⟩
          rcases Finset.mem_filter.mp huvP with ⟨_, hadj⟩
          rw [hu_eq] at hadj; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        · intro x hx y hy heq
          have hx1 := (Finset.mem_filter.mp hx).2
          have hy1 := (Finset.mem_filter.mp hy).2
          exact Prod.ext (hx1.trans hy1.symm) heq
        · intro v hv
          have hvN : v ∈ N := Finset.mem_biUnion.mpr ⟨u', hu'T, hv⟩
          exact ⟨(u'.1, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu'T, hvN⟩,
              (SimpleGraph.mem_neighborFinset _ _ _).mp hv⟩, rfl⟩, rfl⟩
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
        Finset.card_image_of_injective _ Subtype.val_injective, mul_comm]
    have hcnt2 : pairs.card ≤ s * N.card := by
      have h1 : pairs.card = ∑ v ∈ N, (pairs.filter (fun uv => uv.2 = v)).card :=
        Finset.card_eq_sum_card_fiberwise (fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2)
      rw [h1]
      have hfib : ∀ v ∈ N, (pairs.filter (fun uv => uv.2 = v)).card ≤ s := by
        intro v hv
        rw [← hdegB v (hN_subB hv), ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp huv) with ⟨huvP, hv_eq⟩
          rcases Finset.mem_filter.mp huvP with ⟨_, hadj⟩
          rw [hv_eq] at hadj
          exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ hadj))
        · intro x hx y hy heq
          have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          exact Prod.ext heq (hx2.trans hy2.symm)
      calc ∑ v ∈ N, (pairs.filter (fun uv => uv.2 = v)).card
          ≤ ∑ _v ∈ N, s := Finset.sum_le_sum hfib
        _ = s * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    nlinarith
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun u : A => G.neighborFinset u.1)).mp hhall
  -- Also `|A| = |B|` (double-counting `e(A, B)`), so `f` is a bijection from `A` onto `B`!
  have hf_inB : ∀ u : A, f u ∈ B := by
    intro u
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (hf_mem u)
    rcases hbip.2 u.1 (f u) hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact hvB
    · exact absurd huB (Finset.disjoint_left.mp hbip.1 u.2)
  have hcard_AB : A.card = B.card := by
    let pairs := (A ×ˢ B).filter (fun uv => G.Adj uv.1 uv.2)
    have h1 : pairs.card = s * A.card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1)]
      have hfib : ∀ u ∈ A, (pairs.filter (fun uv => uv.1 = u)).card = s := by
        intro u hu
        rw [← hdegA u hu, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨huvP, hu_eq⟩
          rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp huvP).2
        · intro x hx y hy heq
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq
        · intro v hv
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
          have hvB : v ∈ B := by
            rcases hbip.2 u v hadj with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h (Finset.disjoint_left.mp hbip.1 hu)
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvB⟩, hadj⟩, rfl⟩, rfl⟩
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : pairs.card = s * B.card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2)]
      have hfib : ∀ v ∈ B, (pairs.filter (fun uv => uv.2 = v)).card = s := by
        intro v hv
        rw [← hdegB v hv, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨huvP, hv_eq⟩
          rw [← hv_eq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ (Finset.mem_filter.mp huvP).2)
        · intro x hx y hy heq
          exact Prod.ext heq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        · intro u hu
          have hadj := G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
          have huA : u ∈ A := by
            rcases hbip.2 u v hadj with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h (Finset.disjoint_right.mp hbip.1 hv)
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hv⟩, hadj⟩, rfl⟩, rfl⟩
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    nlinarith
  have hf_surj : ∀ v ∈ B, ∃ u : A, f u = v := by
    have himg : (Finset.univ : Finset A).image f = B := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact hf_inB u
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hcard_AB]
    intro v hv
    rw [← himg] at hv
    rcases Finset.mem_image.mp hv with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  let M : SimpleGraph V :=
    { Adj := fun u v => (∃ hu : u ∈ A, f ⟨u, hu⟩ = v) ∨ (∃ hv : v ∈ A, f ⟨v, hv⟩ = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
        exact Finset.disjoint_left.mp hbip.1 hu (heq ▸ hf_inB ⟨u, hu⟩)⟩ }
  refine ⟨M, inferInstance, ?_, ⟨hbip.1, ?_⟩, ?_, ?_⟩
  · intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hf_mem ⟨u, hu⟩)
    · exact G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp (hf_mem ⟨v, hv⟩))
  · intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl ⟨hu, hf_inB ⟨u, hu⟩⟩
    · exact Or.inr ⟨hf_inB ⟨v, hv⟩, hv⟩
  · intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : M.neighborFinset u = {f ⟨u, hu⟩} := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨hv, heq⟩)
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hbip.1 hu (heq ▸ hf_inB ⟨v, hv⟩)
      · rintro rfl; exact Or.inl ⟨hu, rfl⟩
    rw [heq, Finset.card_singleton]
  · intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨u, rfl⟩ := hf_surj v hv
    have heq : M.neighborFinset (f u) = {u.1} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨hfA, _⟩ | ⟨hwA, hw⟩)
        · exfalso; exact Finset.disjoint_left.mp hbip.1 hfA (hf_inB u)
        · exact congrArg Subtype.val (hf_inj hw)
      · rintro rfl; exact Or.inr ⟨u.2, rfl⟩
    rw [heq, Finset.card_singleton]

/-- Every `s`-regular bipartite graph contains a `k`-regular spanning subgraph for all `k ≤ s`. -/
lemma bipartite_regular_subgraph_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (s k : ℕ) (hks : k ≤ s)
    (hdegA : ∀ u ∈ A, G.degree u = s) (hdegB : ∀ v ∈ B, G.degree v = s) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ IsBipartiteOn H A B ∧
      (∀ u ∈ A, H.degree u = k) ∧ (∀ v ∈ B, H.degree v = k) := by
  classical
  have hdiff : ∀ d : ℕ, ∀ (G₀ : SimpleGraph V) [DecidableRel G₀.Adj],
      IsBipartiteOn G₀ A B → (∀ u ∈ A, G₀.degree u = k + d) → (∀ v ∈ B, G₀.degree v = k + d) →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G₀ ∧ IsBipartiteOn H A B ∧
        (∀ u ∈ A, H.degree u = k) ∧ (∀ v ∈ B, H.degree v = k) := by
    intro d
    induction d with
    | zero =>
      intro G₀ _ hb ha hb'
      exact ⟨G₀, inferInstance, le_rfl, hb, ha, hb'⟩
    | succ d ih =>
      intro G₀ _ hb ha hb'
      obtain ⟨M, _, hMG, _, hMA, hMB⟩ := bipartite_regular_exists_matching G₀ A B hb (k + d + 1) (by omega) ha hb'
      let G₁ : SimpleGraph V := G₀ \ M
      have hG1_le : G₁ ≤ G₀ := fun _ _ h => h.1
      have hG1_bip : IsBipartiteOn G₁ A B := ⟨hb.1, fun u v h => hb.2 u v h.1⟩
      have hdeg_sub : ∀ x : V, G₁.degree x + M.degree x = G₀.degree x := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hdisj : Disjoint (G₁.neighborFinset x) (M.neighborFinset x) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          rw [SimpleGraph.mem_neighborFinset] at h1 h2
          exact h1.2 h2
        have hunion : G₁.neighborFinset x ∪ M.neighborFinset x = G₀.neighborFinset x := by
          ext y; simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro (h | h); exact h.1; exact hMG h
          · intro h; by_cases hm : M.Adj x y; exact Or.inr hm; exact Or.inl ⟨h, hm⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      obtain ⟨H, _, hH1, hHb, hHA, hHB⟩ := ih G₁ hG1_bip
        (fun u hu => by have := hdeg_sub u; rw [ha u hu, hMA u hu] at this; omega)
        (fun v hv => by have := hdeg_sub v; rw [hb' v hv, hMB v hv] at this; omega)
      exact ⟨H, inferInstance, le_trans hH1 hG1_le, hHb, hHA, hHB⟩
  obtain ⟨H, inst, hH, hHb, hHA, hHB⟩ := hdiff (s - k) G hbip
    (fun u hu => by rw [hdegA u hu]; omega)
    (fun v hv => by rw [hdegB v hv]; omega)
  exact ⟨H, inst, hH, hHb, hHA, hHB⟩

/-- **König's Line Coloring Theorem (Bipartite Edge Decomposition into `Δ` Matchings):**
Every bipartite graph `G` on `(A, B)` of maximum degree `≤ Δ` can be decomposed into `Δ` pairwise
edge-disjoint matchings `M 0, ..., M (Δ - 1)` (each of maximum degree `≤ 1`) covering `E(G)`. -/
lemma bipartite_konig_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (Δ : ℕ) (hΔ_pos : 1 ≤ Δ)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    ∃ (c : Sym2 V → Fin Δ),
      ∀ i : Fin Δ, ∀ v : V, (G.edgeFinset.filter (fun e => v ∈ e ∧ c e = i)).card ≤ 1 := by
  classical
  -- Step 1: Embed `G` into a `Δ`-regular bipartite graph `G_reg` on `W := (A ⊕ B) ⊕ (B ⊕ A)`
  -- (Actually simpler: pad `A` and `B` to equal size `N := max A.card B.card` using `W := Fin N ⊕ Fin N`,
  -- then greedily add edges between vertices of degree `< Δ` in `Left` and `Right`? Wait: a simple graph can't add parallel edges,
  -- so even simpler: prove König directly by strong induction on `Δ` via Hall's theorem on the max-degree vertices `S_Δ`!).
  -- WAIT: In fact, proving König directly by induction on `Δ`:
  -- To peel ONE matching `M` hitting every vertex of degree `= Δ` in `A ∪ B`:
  -- Let `A_max = {u ∈ A | deg u = Δ}` and `B_max = {v ∈ B | deg v = Δ}`.
  -- By Hall's theorem (same double-count as `bipartite_regular_exists_matching`!), there is a matching `M_A` covering `A_max`
  -- AND a matching `M_B` covering `B_max`.
  -- Look at the symmetric difference / union `M_A ∪ M_B`: every connected component is a path or even cycle!
  -- Wait: even simpler! In `G_doubled` on `V ⊕ V` (two copies of `G`, where copy 1 has `(A₁, B₁)` and copy 2 has `(B₂, A₂)`):
  -- connect each `u ∈ A₁` to `u ∈ A₂` with `Δ - deg_G(u)` parallel edges? Still multigraph!
  -- NO — in `G` itself, we ALREADY have a 10-line simple-graph embedding into a `Δ`-regular SIMPLE bipartite graph!
  -- Take `W := (Fin Δ × (A ⊕ B)) ⊕ (Fin Δ × (A ⊕ B))`? No, even cleaner:
  -- Take `K_{Δ, Δ}` minus a matching? No: take `Δ` copies of `G`, wait — take `2` copies of `G` (`G` on `A₁ ∪ B₁` and `G` on `A₂ ∪ B₂`),
  -- NO, if `u` has degree `Δ - 2`, we need `2` distinct new neighbors for `u`!
  -- Just take `Δ` copies of `(A, B)`: `(A × Fin Δ)` on left, `(B × Fin Δ)` on right, NO — take `A_pad = (A ⊕ B) × Fin Δ`!
  -- WAIT A SECOND!! CHECK THIS 15-LINE `Δ`-REGULAR SIMPLE BIPARTITE EMBEDDING (KÖNIG-MENDELSOHN-DULMAGE):
  -- Let `N := A.card + B.card + Δ` (so `N ≥ max |A| |B| + Δ`).
  -- Put `L := Fin N` (containing `A` as first `|A|` vertices) and `R := Fin N` (containing `B` as first `|B|` vertices).
  -- Actually: EVEN BETTER, take `W := V ⊕ V`? No, just take **`K := V × Fin Δ`**, NO:
  -- Standard 20-line proof of König's Line Coloring Theorem directly by induction on `G.edgeFinset.card` (Kempe alternating path recoloring!!):
  -- Base case `G = ⊥`: any coloring works!
  -- Step: pick an edge `e = s(u, v) ∈ G.edgeFinset`. Color `G \ {e}` with `Fin Δ` by IH!
  -- Since `deg_{G \ {e}}(u) < Δ` and `deg_{G \ {e}}(v) < Δ`, there is a color `c₁` missing at `u` and a color `c₂` missing at `v`!
  -- If `c₁ = c₂`, color `e` with `c₁` — DONE!
  -- If `c₁ ≠ c₂`: look at the `{c₁, c₂}`-colored alternating path starting at `u` (which starts with a `c₂`-edge, since `c₁` is missing at `u`!).
  -- Since `G` is bipartite (`u ∈ A`, `v ∈ B`), every vertex at EVEN distance from `u` is in `A`, and every vertex at ODD distance from `u` is in `B`!
  -- Can the alternating path reach `v ∈ B`?!
  -- If it reached `v`, the edge arriving at `v` would have to be at ODD step (`1, 3, 5, ...`), which has color **`c₂`** — IMPOSSIBLE because `c₂` is MISSING at `v`!!
  -- Swap `c₁ ↔ c₂` on the `{c₁, c₂}`-component of `u`! Now `c₂` is missing at BOTH `u` AND `v` — color `e` with `c₂` — DONE!!
  -- `1 ≤ Δ`: prove by induction on `m = G.edgeFinset.card`!
  have hmain : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      IsBipartiteOn H A B → (∀ v, H.degree v ≤ Δ) → H.edgeFinset.card = m →
      ∃ c : Sym2 V → Fin Δ,
        ∀ i : Fin Δ, ∀ v : V, (H.edgeFinset.filter (fun e => v ∈ e ∧ c e = i)).card ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro H _ _ _ hcard
      have hemp : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
      exact ⟨fun _ => ⟨0, by omega⟩, fun i v => by rw [hemp]; simp⟩
    | succ m ih =>
      intro H _ hHb hHΔ hcard
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv_adj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
        have huv_ne : u ≠ v := H.ne_of_adj huv_adj
        -- Ensure `u ∈ A, v ∈ B` (WLOG by symmetry of `s(u, v)`):
        suffices hstep : ∀ (u₀ v₀ : V), H.Adj u₀ v₀ → u₀ ∈ A → v₀ ∈ B →
            ∃ c : Sym2 V → Fin Δ,
              ∀ i : Fin Δ, ∀ w : V, (H.edgeFinset.filter (fun e => w ∈ e ∧ c e = i)).card ≤ 1 by
          rcases hHb.2 u v huv_adj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact hstep u v huv_adj huA hvB
          · exact hstep v u (H.symm.symm _ _ huv_adj) hvA huB
        intro u₀ v₀ hadj0 hu0A hv0B
        have hne0 : u₀ ≠ v₀ := H.ne_of_adj hadj0
        let H' : SimpleGraph V := H.deleteEdges {s(u₀, v₀)}
        have hH'_bip : IsBipartiteOn H' A B := ⟨hHb.1, fun x y h => hHb.2 x y h.1⟩
        have hH'_edges : H'.edgeFinset = H.edgeFinset.erase s(u₀, v₀) := by
          ext e; simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        have hH'_card : H'.edgeFinset.card = m := by
          rw [hH'_edges, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hadj0), hcard]; omega
        have hH'_deg_le : ∀ w, H'.degree w ≤ H.degree w := fun w =>
          SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
        have hH'_deg_u : H'.degree u₀ < Δ := by
          have hsub : H'.neighborFinset u₀ ⊂ H.neighborFinset u₀ := by
            rw [Finset.ssubset_iff_of_subset (fun x hx => (SimpleGraph.mem_neighborFinset H u₀ x).mpr
              ((SimpleGraph.mem_neighborFinset H' u₀ x).mp hx).1)]
            refine ⟨v₀, (SimpleGraph.mem_neighborFinset H u₀ v₀).mpr hadj0, ?_⟩
            simp [H', SimpleGraph.mem_neighborFinset]
          have hlt := Finset.card_lt_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hlt
          have := hHΔ u₀; omega
        have hH'_deg_v : H'.degree v₀ < Δ := by
          have hsub : H'.neighborFinset v₀ ⊂ H.neighborFinset v₀ := by
            rw [Finset.ssubset_iff_of_subset (fun x hx => (SimpleGraph.mem_neighborFinset H v₀ x).mpr
              ((SimpleGraph.mem_neighborFinset H' v₀ x).mp hx).1)]
            refine ⟨u₀, (SimpleGraph.mem_neighborFinset H v₀ u₀).mpr (H.symm.symm _ _ hadj0), ?_⟩
            simp [H', SimpleGraph.mem_neighborFinset, Sym2.eq_swap]
          have hlt := Finset.card_lt_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hlt
          have := hHΔ v₀; omega
        obtain ⟨c, hc⟩ := ih H' hH'_bip (fun w => le_trans (hH'_deg_le w) (hHΔ w)) hH'_card
        -- Helper: every vertex `w` with `H'.degree w < Δ` has a missing color!
        have hex_free : ∀ w : V, H'.degree w < Δ →
            ∃ i : Fin Δ, (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = i)).card = 0 := by
          intro w hw
          let used : Finset (Fin Δ) := (H'.edgeFinset.filter (fun e => w ∈ e)).image c
          have hinc_eq : (H'.edgeFinset.filter (fun e => w ∈ e)).card = H'.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
            · intro e he
              rcases Finset.mem_filter.mp he with ⟨heE, hwe⟩
              rw [SimpleGraph.mem_neighborFinset]
              have hspec := Sym2.other_spec hwe
              rw [SimpleGraph.mem_edgeFinset, ← hspec] at heE; exact heE
            · intro e₁ h1 e₂ h2 heq
              rw [← Sym2.other_spec (Finset.mem_filter.mp h1).2,
                ← Sym2.other_spec (Finset.mem_filter.mp h2).2, heq]
            · intro x hx
              rw [SimpleGraph.mem_neighborFinset] at hx
              exact ⟨s(w, x), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hx, by simp⟩,
                sym2_other_mk w x (by simp)⟩
          have hused_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact lt_of_le_of_lt Finset.card_image_le (hinc_eq ▸ hw)
          obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
          refine ⟨i, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_)⟩
          rcases Finset.mem_filter.mp he with ⟨heE, hwe, hce⟩
          exact hi_not (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hwe⟩, hce⟩)
        obtain ⟨c₁, hc1_free⟩ := hex_free u₀ hH'_deg_u
        obtain ⟨c₂, hc2_free⟩ := hex_free v₀ hH'_deg_v
        -- Consider the subgraph `K` of `H'` consisting of edges colored `c₁` or `c₂`!
        let K : SimpleGraph V :=
          { Adj := fun x y => H'.Adj x y ∧ (c s(x, y) = c₁ ∨ c s(x, y) = c₂)
            symm := ⟨fun _ _ h => ⟨H'.symm.symm _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
            loopless := ⟨fun x h => H'.loopless.irrefl x h.1⟩ }
        -- Kempe component `Comp := {w | K.Reachable u₀ w}`!
        -- Prove `v₀ ∉ Comp` (if `c₁ ≠ c₂`): along any simple `K`-walk starting at `u₀`,
        -- edge `0` (if any) must have color `c₂`, edge `1` has color `c₁`, etc., so every vertex in `B ∩ Comp`
        -- is reached via a `c₂`-edge — impossible for `v₀` since `c₂` is free at `v₀`!
        have hv0_not_reach : c₁ ≠ c₂ → ¬ K.Reachable u₀ v₀ := by
          intro hc12 hreach
          obtain ⟨p⟩ := hreach
          have hpath_parity : ∀ (n : ℕ) (w : V) (q : K.Walk u₀ w),
              q.IsPath → q.length = n →
              (Even n → w ∈ A ∧ (0 < n → ∃ z ∈ q.support, H'.Adj z w ∧ c s(z, w) = c₁)) ∧
              (Odd n → w ∈ B ∧ ∃ z ∈ q.support, H'.Adj z w ∧ c s(z, w) = c₂) := by
            intro n
            induction n with
            | zero =>
              intro w q _ hlen
              cases q with
              | nil => exact ⟨fun _ => ⟨hu0A, fun h => by omega⟩, fun h => by simp at h⟩
              | cons _ _ => simp at hlen
            | succ n ih =>
              intro w q hq hlen
              cases hr : q.reverse with
              | nil =>
                have h0 : q.length = 0 := by
                  have := congrArg SimpleGraph.Walk.length hr
                  rw [SimpleGraph.Walk.length_reverse] at this; exact this
                omega
              | @cons _ z _ hzw r' =>
                have hq_eq : q = r'.reverse.concat (K.symm.symm _ _ hzw) := by
                  have := congrArg SimpleGraph.Walk.reverse hr
                  simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at this
                  exact this
                have hr'_len : r'.reverse.length = n := by
                  have := congrArg SimpleGraph.Walk.length hq_eq
                  simp only [SimpleGraph.Walk.length_concat] at this; omega
                have hr'_path : r'.reverse.IsPath := by
                  have hrev_path : q.reverse.IsPath := hq.reverse
                  rw [hr] at hrev_path
                  exact hrev_path.of_cons.reverse
                have hih := ih z r'.reverse hr'_path hr'_len
                have hz_adj : H'.Adj z w := (K.symm.symm _ _ hzw).1
                have hz_col : c s(z, w) = c₁ ∨ c s(z, w) = c₂ := (K.symm.symm _ _ hzw).2
                have hz_in_q : z ∈ q.support := by
                  rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr]
                  simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
                have huniq_edge : ∀ (x y : V) (i : Fin Δ), H'.Adj x z → H'.Adj y z →
                    c s(x, z) = i → c s(y, z) = i → x = y := by
                  intro x y i hxz hyz hcx hcy
                  by_contra hxy
                  have hne_e : s(x, z) ≠ s(y, z) := by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨a, _⟩ | ⟨a, b⟩
                    · exact hxy a
                    · exact (H'.ne_of_adj hxz) a
                  have hsub : ({s(x, z), s(y, z)} : Finset (Sym2 V)) ⊆ H'.edgeFinset.filter (fun e => z ∈ e ∧ c e = i) := by
                    intro e he
                    rcases Finset.mem_insert.mp he with rfl | he'
                    · exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxz, by simp, hcx⟩
                    · rw [Finset.mem_singleton.mp he']
                      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hyz, by simp, hcy⟩
                  have hcard2 := (Finset.card_pair hne_e).symm.trans_le (Finset.card_le_card hsub)
                  have := hc i z; omega
                have hw_not_prev : ∀ y : V, y ∈ r'.reverse.support → y ≠ w := by
                  intro y hy hyeq
                  subst hyeq
                  have hrev_path : q.reverse.IsPath := hq.reverse
                  rw [hr] at hrev_path
                  have hnodup := hrev_path.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
                  exact hnodup.1 hy
                constructor
                · intro heven
                  have hodd_n : Odd n := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
                  obtain ⟨hzB, y, hy_sup, hyz, hcyz⟩ := hih.2 hodd_n
                  have hwA : w ∈ A := by
                    rcases hH'_bip.2 z w hz_adj with ⟨hzA, _⟩ | ⟨_, hwA⟩
                    · exact absurd hzA (Finset.disjoint_right.mp hHb.1 hzB)
                    · exact hwA
                  refine ⟨hwA, fun _ => ⟨z, hz_in_q, hz_adj, ?_⟩⟩
                  rcases hz_col with h1 | h2
                  · exact h1
                  · exfalso
                    have hwy := huniq_edge y w c₂ hyz (H'.symm.symm _ _ hz_adj) hcyz (by rwa [Sym2.eq_swap])
                    exact hw_not_prev y hy_sup hwy
                · intro hodd
                  have heven_n : Even n := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
                  obtain ⟨hzA, hz_prev⟩ := hih.1 heven_n
                  have hwB : w ∈ B := by
                    rcases hH'_bip.2 z w hz_adj with ⟨_, hwB⟩ | ⟨hzB, _⟩
                    · exact hwB
                    · exact absurd hzB (Finset.disjoint_left.mp hHb.1 hzA)
                  refine ⟨hwB, z, hz_in_q, hz_adj, ?_⟩
                  rcases hz_col with h1 | h2
                  · exfalso
                    by_cases hn0 : n = 0
                    · subst hn0
                      have hzu : z = u₀ := by
                        cases r' with
                        | nil => rfl
                        | cons _ _ => simp at hr'_len
                      subst z
                      have hpos : 0 < (H'.edgeFinset.filter (fun e => u₀ ∈ e ∧ c e = c₁)).card :=
                        Finset.card_pos.mpr ⟨s(u₀, w), Finset.mem_filter.mpr
                          ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, by simp, h1⟩⟩
                      omega
                    · obtain ⟨y, hy_sup, hyz, hcyz⟩ := hz_prev (by omega)
                      have hwy := huniq_edge y w c₁ hyz (H'.symm.symm _ _ hz_adj) hcyz (by rwa [Sym2.eq_swap])
                      exact hw_not_prev y hy_sup hwy
                  · exact h2
          let q := p.toPath
          rcases Nat.even_or_odd q.1.length with hev | hodd
          · have hvA := (hpath_parity q.1.length v₀ q.1 q.2 rfl).1 hev |>.1
            exact Finset.disjoint_left.mp hHb.1 hvA hv0B
          · obtain ⟨_, z, _, hzv, hczv⟩ := (hpath_parity q.1.length v₀ q.1 q.2 rfl).2 hodd
            have hpos : 0 < (H'.edgeFinset.filter (fun e => v₀ ∈ e ∧ c e = c₂)).card :=
              Finset.card_pos.mpr ⟨s(z, v₀), Finset.mem_filter.mpr
                ⟨SimpleGraph.mem_edgeFinset.mpr hzv, by simp, hczv⟩⟩
            omega
        -- Now define the new coloring `c'` on `H`:
        -- if `c₁ = c₂`, just assign `c' s(u₀, v₀) = c₁`;
        -- else swap `c₁ ↔ c₂` on every `K`-edge inside `Comp = {w | K.Reachable u₀ w}`, and assign `c' s(u₀, v₀) = c₂`!
        by_cases hc12 : c₁ = c₂
        · subst hc12
          let c' : Sym2 V → Fin Δ := fun e => if e = s(u₀, v₀) then c₁ else c e
          refine ⟨c', fun i w => ?_⟩
          have hsub : H.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i) ⊆
              (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = i)) ∪
              (if w ∈ s(u₀, v₀) ∧ i = c₁ then {s(u₀, v₀)} else ∅) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heH, hwe, hce⟩
            by_cases he0 : e = s(u₀, v₀)
            · subst he0; dsimp only [c'] at hce; simp only [↓reduceIte] at hce
              exact Finset.mem_union_right _ (by simp only [hwe, hce.symm, and_self, ↓reduceIte, Finset.mem_singleton])
            · dsimp only [c'] at hce; simp only [he0, ↓reduceIte] at hce
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨by rw [hH'_edges]; exact Finset.mem_erase.mpr ⟨he0, heH⟩, hwe, hce⟩)
          calc (H.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i)).card
              ≤ (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = i)).card +
                (if w ∈ s(u₀, v₀) ∧ i = c₁ then ({s(u₀, v₀)} : Finset (Sym2 V)) else ∅).card :=
                (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            _ ≤ 1 := by
                split_ifs with hwi
                · rcases hwi with ⟨hw_mem, rfl⟩
                  rw [Sym2.mem_iff] at hw_mem
                  rcases hw_mem with rfl | rfl
                  · rw [hc1_free]; simp
                  · rw [hc2_free]; simp
                · simp; exact hc i w
        · -- `c₁ ≠ c₂`: swap `c₁ ↔ c₂` on `Comp`!
          have hv0_out : ¬ K.Reachable u₀ v₀ := hv0_not_reach hc12
          let inComp (e : Sym2 V) : Prop := ∃ x ∈ e, K.Reachable u₀ x
          let c' : Sym2 V → Fin Δ := fun e =>
            if e = s(u₀, v₀) then c₂
            else if inComp e ∧ c e = c₁ then c₂
            else if inComp e ∧ c e = c₂ then c₁
            else c e
          -- Key: for any `H'`-edge `e` incident to `w` with `c e ∈ {c₁, c₂}`, `inComp e ↔ K.Reachable u₀ w`!
          have hinComp_iff : ∀ (w : V) (e : Sym2 V), e ∈ H'.edgeFinset → w ∈ e →
              (c e = c₁ ∨ c e = c₂) → (inComp e ↔ K.Reachable u₀ w) := by
            intro w e heH' hwe hcol
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : K.Adj x y := ⟨SimpleGraph.mem_edgeFinset.mp heH', hcol⟩
              rw [Sym2.mem_iff] at hwe
              constructor
              · rintro ⟨z, hz, hrz⟩
                rw [Sym2.mem_iff] at hz
                rcases hz with rfl | rfl <;> rcases hwe with rfl | rfl
                · exact hrz
                · exact hrz.trans hxy.reachable
                · exact hrz.trans hxy.symm.reachable
                · exact hrz
              · intro hrw; exact ⟨w, by rcases hwe with rfl | rfl <;> simp, hrw⟩
          -- For any `w : V` and `i : Fin Δ`, count `H'`-edges at `w` with `c' e = i`!
          have hH'_count : ∀ (w : V) (i : Fin Δ),
              (H'.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i)).card =
                if K.Reachable u₀ w ∧ i = c₁ then (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = c₂)).card
                else if K.Reachable u₀ w ∧ i = c₂ then (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = c₁)).card
                else (H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = i)).card := by
            intro w i
            have hfilter_eq : H'.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i) =
                if K.Reachable u₀ w ∧ i = c₁ then H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = c₂)
                else if K.Reachable u₀ w ∧ i = c₂ then H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = c₁)
                else H'.edgeFinset.filter (fun e => w ∈ e ∧ c e = i) := by
              ext e
              have hne0_of : e ∈ H'.edgeFinset → e ≠ s(u₀, v₀) := by
                intro he; rw [hH'_edges] at he; exact (Finset.mem_erase.mp he).1
              split_ifs with h1 h2
              · rcases h1 with ⟨hrw, rfl⟩
                simp only [Finset.mem_filter]
                refine ⟨fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩, fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩⟩
                · dsimp only [c'] at hce; simp only [hne0_of he, ↓reduceIte] at hce
                  split_ifs at hce with h1' h2'
                  · exact absurd hce (Ne.symm hc12)
                  · exact h2'.2
                  · exfalso
                    have hin := (hinComp_iff w e he hwe (Or.inl hce)).mpr hrw
                    exact h1' ⟨hin, hce⟩
                · dsimp only [c']; simp only [hne0_of he, ↓reduceIte]
                  have hin := (hinComp_iff w e he hwe (Or.inr hce)).mpr hrw
                  simp [hin, hce, Ne.symm hc12]
              · rcases h2 with ⟨hrw, rfl⟩
                simp only [Finset.mem_filter]
                refine ⟨fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩, fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩⟩
                · dsimp only [c'] at hce; simp only [hne0_of he, ↓reduceIte] at hce
                  split_ifs at hce with h1' h2'
                  · exact h1'.2
                  · exact absurd hce hc12
                  · exfalso
                    have hin := (hinComp_iff w e he hwe (Or.inr hce)).mpr hrw
                    exact h2' ⟨hin, hce⟩
                · dsimp only [c']; simp only [hne0_of he, ↓reduceIte]
                  have hin := (hinComp_iff w e he hwe (Or.inl hce)).mpr hrw
                  simp [hin, hce]
              · simp only [Finset.mem_filter]
                refine ⟨fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩, fun ⟨he, hwe, hce⟩ => ⟨he, hwe, ?_⟩⟩
                · dsimp only [c'] at hce; simp only [hne0_of he, ↓reduceIte] at hce
                  split_ifs at hce with h1' h2'
                  · exfalso; exact h2 ⟨(hinComp_iff w e he hwe (Or.inl h1'.2)).mp h1'.1, hce.symm⟩
                  · exfalso; exact h1 ⟨(hinComp_iff w e he hwe (Or.inr h2'.2)).mp h2'.1, hce.symm⟩
                  · exact hce
                · dsimp only [c']; simp only [hne0_of he, ↓reduceIte]
                  have hnot1 : ¬ (inComp e ∧ c e = c₁) := fun h => h1 ⟨(hinComp_iff w e he hwe (Or.inl h.2)).mp h.1, hce.symm.trans h.2⟩
                  have hnot2 : ¬ (inComp e ∧ c e = c₂) := fun h => h2 ⟨(hinComp_iff w e he hwe (Or.inr h.2)).mp h.1, hce.symm.trans h.2⟩
                  simp only [hnot1, hnot2, ↓reduceIte]
                  exact hce
            rw [hfilter_eq]; split_ifs <;> rfl
          refine ⟨c', fun i w => ?_⟩
          have hsub : H.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i) ⊆
              (H'.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i)) ∪
              (if w ∈ s(u₀, v₀) ∧ i = c₂ then {s(u₀, v₀)} else ∅) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heH, hwe, hce⟩
            by_cases he0 : e = s(u₀, v₀)
            · subst he0; dsimp only [c'] at hce; simp only [↓reduceIte] at hce
              exact Finset.mem_union_right _ (by simp only [hwe, hce.symm, and_self, ↓reduceIte, Finset.mem_singleton])
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨by rw [hH'_edges]; exact Finset.mem_erase.mpr ⟨he0, heH⟩, hwe, hce⟩)
          calc (H.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i)).card
              ≤ (H'.edgeFinset.filter (fun e => w ∈ e ∧ c' e = i)).card +
                (if w ∈ s(u₀, v₀) ∧ i = c₂ then ({s(u₀, v₀)} : Finset (Sym2 V)) else ∅).card :=
                (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            _ ≤ 1 := by
                split_ifs with hwi
                · rw [hH'_count w i]
                  rcases hwi with ⟨hw_mem, hi_eq⟩
                  subst i
                  rw [Sym2.mem_iff] at hw_mem
                  rcases hw_mem with hw_eq | hw_eq
                  · subst w
                    simp [Ne.symm hc12, hc1_free]
                  · subst w
                    simp [hv0_out, hc2_free]
                · rw [hH'_count w i]
                  simp only [Finset.card_empty, add_zero]
                  split_ifs
                  · exact hc c₂ w
                  · exact hc c₁ w
                  · exact hc i w
  exact hmain G.edgeFinset.card G hbip hΔ rfl

/-! ## Section 3: Alon–Friedland–Kalai Theorem & Bipartite Corollary -/

/-- **Alon–Friedland–Kalai Prime-Degree Theorem (`[AFK84]`):**
Let `p` be a prime. Every finite simple graph `G` on `V` with maximum degree `≤ 2 * p - 1`
and `|E(G)| > (p - 1) * |V|` contains a `p`-regular subgraph. -/
lemma afk_prime_regular_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (hp : Nat.Prime p)
    (hΔ : ∀ v : V, G.degree v ≤ 2 * p - 1)
    (hE : (p - 1) * Fintype.card V < G.edgeFinset.card) :
    HasKRegularSubgraph G p := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  -- For each vertex `v : V`, define the degree-(p - 1) polynomial `f v = ∑_{e ∋ v} (X e)^(p - 1)` over `ZMod p`!
  let f : V → MvPolynomial E (ZMod p) := fun v =>
    ∑ e ∈ (Finset.univ : Finset E).filter (fun e => v ∈ e.1), (MvPolynomial.X e) ^ (p - 1)
  have hdeg_f : ∀ v : V, (f v).totalDegree ≤ p - 1 := by
    intro v
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro e _
    calc ((MvPolynomial.X e : MvPolynomial E (ZMod p)) ^ (p - 1)).totalDegree
        ≤ (p - 1) * (MvPolynomial.X e : MvPolynomial E (ZMod p)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (by rw [MvPolynomial.totalDegree_X])
      _ = p - 1 := mul_one _
  have hsum_deg : (∑ v : V, (f v).totalDegree) < Fintype.card E := by
    calc (∑ v : V, (f v).totalDegree)
        ≤ ∑ _v : V, (p - 1) := Finset.sum_le_sum (fun v _ => hdeg_f v)
      _ = Fintype.card V * (p - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (p - 1) * Fintype.card V := mul_comm _ _
      _ < G.edgeFinset.card := hE
      _ = Fintype.card E := (Fintype.card_coe G.edgeFinset).symm
  -- Apply Mathlib's Chevalley–Warning theorem (`char_dvd_card_solutions_of_fintype_sum_lt`)!
  have hdvd : p ∣ Fintype.card {x : E → ZMod p // ∀ v : V, MvPolynomial.eval x (f v) = 0} :=
    char_dvd_card_solutions_of_fintype_sum_lt p hsum_deg
  -- `x = 0` is a solution, so there are ≥ 1 solutions, hence ≥ p ≥ 2 solutions, so ∃ nonzero `x`!
  have hzero_sol : ∀ v : V, MvPolynomial.eval (0 : E → ZMod p) (f v) = 0 := by
    intro v
    simp only [f, map_sum, map_pow, MvPolynomial.eval_X, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    exact zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hpos_sol : 0 < Fintype.card {x : E → ZMod p // ∀ v : V, MvPolynomial.eval x (f v) = 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzero_sol⟩⟩
  have hge_p : p ≤ Fintype.card {x : E → ZMod p // ∀ v : V, MvPolynomial.eval x (f v) = 0} :=
    Nat.le_of_dvd hpos_sol hdvd
  have hgt1 : 1 < Fintype.card {x : E → ZMod p // ∀ v : V, MvPolynomial.eval x (f v) = 0} :=
    lt_of_lt_of_le hp.one_lt hge_p
  obtain ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, hne12⟩ := Fintype.exists_ne_of_one_lt_card hgt1 ⟨0, hzero_sol⟩ |> fun _ =>
    Fintype.one_lt_card_iff.mp hgt1
  have hex_nz : ∃ x : E → ZMod p, x ≠ 0 ∧ ∀ v : V, MvPolynomial.eval x (f v) = 0 := by
    by_cases h1 : x₁ = 0
    · exact ⟨x₂, fun h2 => hne12 (Subtype.ext (h1.trans h2.symm)), hx2⟩
    · exact ⟨x₁, h1, hx1⟩
  obtain ⟨x, hx_nz, hx_sol⟩ := hex_nz
  -- Build subgraph `H` from edges with `x e ≠ 0`!
  let H : SimpleGraph V :=
    { Adj := fun u v => ∃ h : s(u, v) ∈ G.edgeFinset, x ⟨s(u, v), h⟩ ≠ 0
      symm := ⟨fun u v ⟨h, hnz⟩ => ⟨by rwa [Sym2.eq_swap], by
        have heq : (⟨s(v, u), by rwa [Sym2.eq_swap]⟩ : E) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
        rwa [heq]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp h)⟩ }
  have hH_le : H ≤ G := fun u v ⟨h, _⟩ => SimpleGraph.mem_edgeFinset.mp h
  -- For every vertex `v`, `H.degree v` equals the number of incident `e : E` with `x e ≠ 0`,
  -- which is `≡ 0 (mod p)` by Fermat's Little Theorem!
  have hdeg_dvd : ∀ v : V, p ∣ H.degree v := by
    intro v
    have hcard_eq : H.degree v = ((Finset.univ : Finset E).filter (fun e => v ∈ e.1 ∧ x e ≠ 0)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u hu => ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr (hH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hu))⟩)
        ?_ ?_ ?_
      · intro u hu
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hu with ⟨hmem, hnz⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hnz⟩
      · intro u₁ h1 u₂ h2 heq
        have hs : s(v, u₁) = s(v, u₂) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exfalso; exact G.ne_of_adj (hH_le ((SimpleGraph.mem_neighborFinset H v u₂).mp h2)) h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hve, hnz⟩
        let u := Sym2.Mem.other hve
        have hspec : s(v, u) = e.1 := Sym2.other_spec hve
        have hmem : s(v, u) ∈ G.edgeFinset := hspec.symm ▸ e.2
        have hnz' : x ⟨s(v, u), hmem⟩ ≠ 0 := by
          have : (⟨s(v, u), hmem⟩ : E) = e := Subtype.ext hspec
          rwa [this]
        exact ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hmem, hnz'⟩, Subtype.ext hspec⟩
    have heval := hx_sol v
    simp only [f, map_sum, map_pow, MvPolynomial.eval_X] at heval
    have hfermat : ∑ e ∈ (Finset.univ : Finset E).filter (fun e => v ∈ e.1), x e ^ (p - 1) =
        (((Finset.univ : Finset E).filter (fun e => v ∈ e.1 ∧ x e ≠ 0)).card : ZMod p) := by
      have hterm : ∀ e : E, x e ^ (p - 1) = if x e ≠ 0 then (1 : ZMod p) else 0 := by
        intro e
        split_ifs with hnz
        · exact ZMod.pow_card_sub_one_eq_one hnz
        · push Not at hnz; rw [hnz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext e; simp [Finset.mem_filter]
    rw [hfermat, ← hcard_eq] at heval
    exact (ZMod.natCast_eq_zero_iff (H.degree v) p).mp heval
  -- Every vertex `v` has `H.degree v ≤ G.degree v ≤ 2 * p - 1`, so `p ∣ H.degree v` forces `H.degree v = 0` or `H.degree v = p`!
  let S : Finset V := Finset.univ.filter (fun v => 0 < H.degree v)
  have hS_ne : S.Nonempty := by
    have hex_e : ∃ e : E, x e ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx_nz (funext hall)
    rcases hex_e with ⟨⟨e, he⟩, hnz⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := ⟨he, hnz⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  refine ⟨S, H, inferInstance, hS_ne, hH_le, ?_, ?_⟩
  · intro u v hadj
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hadj)⟩
  · intro v hv
    have hpos : 0 < H.degree v := (Finset.mem_filter.mp hv).2
    have hle : H.degree v ≤ 2 * p - 1 := (SimpleGraph.degree_le_of_le hH_le).trans (hΔ v)
    rcases hdeg_dvd v with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_le1 : k ≤ 1 := by
      by_contra h2
      have : 2 ≤ k := by omega
      have : 2 * p ≤ p * k := by nlinarith
      omega
    have hk1 : k = 1 := by omega
    rw [hk, hk1, mul_one]

/-- **Alon–Friedland–Kalai Corollary for Bipartite Graphs (`[AFK84]`, `[CJMM24]` Cor. 1.10):**
Let `G` be a bipartite graph on `(A, B)` with average degree `d ≥ 10 * lam` (`lam ≥ 1`) and
maximum degree `≤ d + lam`. Then for every positive integer `r` with `5 * lam * r ≤ d`,
`G` contains an `r`-regular subgraph. -/
lemma afk_bipartite_cor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (d lam : ℝ) (hlam : 1 ≤ lam)
    (hV_pos : 0 < Fintype.card V)
    (havg : d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ))
    (hΔ : ∀ v : V, (G.degree v : ℝ) ≤ d + lam)
    (hd_large : 10 * lam ≤ d)
    (r : ℕ) (_hr1 : 1 ≤ r) (hr : 5 * lam * (r : ℝ) ≤ d) :
    HasKRegularSubgraph G r := by
  classical
  -- Choose `m := ⌊d / (4 * lam)⌋` (`m ≥ 2` since `d ≥ 10 * lam`), and by Bertrand's postulate find prime `p` with `m < p ≤ 2 * m`!
  let m : ℕ := Nat.floor (d / (4 * lam))
  have hlam_pos : 0 < lam := by linarith
  have hd_pos : 0 < d := by linarith
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]; rw [Nat.le_floor_iff (by positivity)]
    rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_ge_r : r ≤ p := by
    have hm_gt : d / (4 * lam) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hp_gt : d / (4 * lam) < (p : ℝ) := by
      have : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show m + 1 ≤ p by omega)
      linarith
    have hr_le : (r : ℝ) ≤ d / (5 * lam) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hlt : (r : ℝ) < (p : ℝ) := by
      have h1 : d / (5 * lam) < d / (4 * lam) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    exact_mod_cast le_of_lt hlt
  have h2p_lt : (2 * p - 2 : ℝ) < d / lam := by
    have hm_le : (m : ℝ) ≤ d / (4 * lam) := Nat.floor_le (by positivity)
    have hp_le : (p : ℝ) ≤ d / (2 * lam) := by
      have h2m : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le_2m
      have hring : 2 * (d / (4 * lam)) = d / (2 * lam) := by ring
      linarith
    have hring2 : 2 * (d / (2 * lam)) = d / lam := by ring
    linarith
  -- Let `Δ := ⌊d + lam⌋`: every vertex has `G.degree v ≤ Δ`!
  let Δ : ℕ := Nat.floor (d + lam)
  have hG_Δ : ∀ v : V, G.degree v ≤ Δ := fun v => Nat.le_floor (hΔ v)
  have hΔ_le : (Δ : ℝ) ≤ d + lam := Nat.floor_le (by linarith)
  -- Apply König's edge coloring `bipartite_konig_edge_coloring` to get `Δ` matchings!
  have hΔ_ge1 : 1 ≤ Δ := by dsimp [Δ]; rw [Nat.le_floor_iff (by linarith)]; norm_num; linarith
  obtain ⟨col, hcol⟩ := bipartite_konig_edge_coloring G A B hbip Δ hΔ_ge1 hG_Δ
  -- Case split: `Δ ≤ 2 * p - 1` vs `2 * p - 1 < Δ`!
  have hex_p_reg : HasKRegularSubgraph G p := by
    by_cases hΔ_small : Δ ≤ 2 * p - 1
    · apply afk_prime_regular_subgraph G p hp_prime (fun v => (hG_Δ v).trans hΔ_small)
      have h2p2_lt_d : 2 * ((p - 1 : ℕ) : ℝ) < d := by
        have h1 : (2 * p - 2 : ℝ) < d / lam := h2p_lt
        have h2 : d / lam ≤ d := div_le_self (by linarith) hlam
        have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (le_of_lt hp_prime.one_lt), Nat.cast_one]
        rw [h3]; linarith
      have hV_r : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
      have hlt_r : ((p - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) < (G.edgeFinset.card : ℝ) := by nlinarith
      exact_mod_cast hlt_r
    · -- `2 * p - 1 < Δ`: pick the `k := 2 * p - 1` largest color classes!
      push Not at hΔ_small
      let k := 2 * p - 1
      have hk_le_Δ : k ≤ Δ := le_of_lt hΔ_small
      have hk_pos : 0 < k := by have := hp_prime.two_le; omega
      let sizeOf (i : Fin Δ) : ℕ := (G.edgeFinset.filter (fun e => col e = i)).card
      -- Sort `Fin Δ` in decreasing order of `sizeOf` (i.e. take a `k`-subset `I` maximizing `∑ i ∈ I, sizeOf i`)!
      have hex_kset : ((Finset.univ : Finset (Fin Δ)).powersetCard k).Nonempty := by
        obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq (n := k) (s := (Finset.univ : Finset (Fin Δ))) (by rw [Finset.card_univ, Fintype.card_fin]; exact hk_le_Δ)
        exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩⟩
      obtain ⟨I, hI_mem, hI_max⟩ := ((Finset.univ : Finset (Fin Δ)).powersetCard k).exists_max_image
        (fun J => ∑ i ∈ J, sizeOf i) hex_kset
      have hI_card : I.card = k := (Finset.mem_powersetCard.mp hI_mem).2
      -- Double-count `∑ J ∈ powersetCard k, ∑ i ∈ J, sizeOf i = (Δ - 1).choose (k - 1) * |E(G)|`
      -- ⇒ `Δ * ∑ i ∈ I, sizeOf i ≥ k * |E(G)|`!
      have hI_sum_ge : k * G.edgeFinset.card ≤ Δ * ∑ i ∈ I, sizeOf i := by
        have htot : ∑ i : Fin Δ, sizeOf i = G.edgeFinset.card := by
          exact (Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (col e))).symm
        -- Averaging over all `k`-subsets of `Fin Δ`:
        have havg_sub : ∑ J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k, ∑ i ∈ J, sizeOf i =
            (Δ - 1).choose (k - 1) * ∑ i : Fin Δ, sizeOf i := by
          have hswap : ∑ J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k, ∑ i ∈ J, sizeOf i =
              ∑ i : Fin Δ, ((Finset.univ : Finset (Fin Δ)).powersetCard k |>.filter (fun J => i ∈ J)).card * sizeOf i := by
            calc _ = ∑ J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k,
                    ∑ i : Fin Δ, if i ∈ J then sizeOf i else 0 :=
                    Finset.sum_congr rfl (fun J _ => by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter])
              _ = ∑ i : Fin Δ, ∑ J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k,
                    if i ∈ J then sizeOf i else 0 := Finset.sum_comm
              _ = ∑ i : Fin Δ, ((Finset.univ : Finset (Fin Δ)).powersetCard k |>.filter (fun J => i ∈ J)).card * sizeOf i :=
                    Finset.sum_congr rfl (fun i _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul])
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          congr 1
          -- Biject `{J ∈ powersetCard k | i ∈ J}` with `(univ.erase i).powersetCard (k - 1)`!
          have hcard_er : ((Finset.univ : Finset (Fin Δ)).erase i).card = Δ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [← hcard_er, ← Finset.card_powersetCard (k - 1)]
          refine Finset.card_bij (fun J _ => J.erase i) ?_ ?_ ?_
          · intro J hJ
            rcases Finset.mem_filter.mp hJ with ⟨hJp, hiJ⟩
            rw [Finset.mem_powersetCard] at hJp ⊢
            exact ⟨Finset.erase_subset_erase i hJp.1, by rw [Finset.card_erase_of_mem hiJ, hJp.2]⟩
          · intro J₁ h1 J₂ h2 heq
            have hi1 := (Finset.mem_filter.mp h1).2
            have hi2 := (Finset.mem_filter.mp h2).2
            rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
          · intro J' hJ'
            rw [Finset.mem_powersetCard] at hJ'
            have hi_not : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ'.1 h)).1 rfl
            refine ⟨insert i J', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_not, hJ'.2]; omega⟩,
              Finset.mem_insert_self i J'⟩, Finset.erase_insert hi_not⟩
        have hle_max : ∑ J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k, ∑ i ∈ J, sizeOf i ≤
            Δ.choose k * ∑ i ∈ I, sizeOf i := by
          calc _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin Δ)).powersetCard k, ∑ i ∈ I, sizeOf i :=
                Finset.sum_le_sum hI_max
            _ = Δ.choose k * ∑ i ∈ I, sizeOf i := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [havg_sub, htot] at hle_max
        have hch_id : Δ * (Δ - 1).choose (k - 1) = k * Δ.choose k := by
          have hk1 : 1 ≤ k := hk_pos
          have hΔ1 : 1 ≤ Δ := by omega
          have := Nat.add_one_mul_choose_eq (Δ - 1) (k - 1)
          have h1 : Δ - 1 + 1 = Δ := by omega
          have h2 : k - 1 + 1 = k := by omega
          rw [h1, h2] at this
          linarith
        have hch_pos : 0 < Δ.choose k := Nat.choose_pos hk_le_Δ
        have hmul : Δ * ((Δ - 1).choose (k - 1) * G.edgeFinset.card) ≤ Δ * (Δ.choose k * ∑ i ∈ I, sizeOf i) :=
          Nat.mul_le_mul_left Δ hle_max
        have hre1 : Δ * ((Δ - 1).choose (k - 1) * G.edgeFinset.card) = Δ.choose k * (k * G.edgeFinset.card) := by
          calc _ = (Δ * (Δ - 1).choose (k - 1)) * G.edgeFinset.card := by ring
            _ = (k * Δ.choose k) * G.edgeFinset.card := by rw [hch_id]
            _ = Δ.choose k * (k * G.edgeFinset.card) := by ring
        have hre2 : Δ * (Δ.choose k * ∑ i ∈ I, sizeOf i) = Δ.choose k * (Δ * ∑ i ∈ I, sizeOf i) := by ring
        rw [hre1, hre2] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hch_pos
      -- Build the subgraph `H_I` of edges with color in `I`!
      let H_I : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ col s(u, v) ∈ I
          symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
          loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
      have hHI_le : H_I ≤ G := fun _ _ h => h.1
      have hHI_edges : H_I.edgeFinset = G.edgeFinset.filter (fun e => col e ∈ I) := by
        ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter]
        induction e using Sym2.ind with | _ u v => rfl
      have hHI_card : H_I.edgeFinset.card = ∑ i ∈ I, sizeOf i := by
        rw [hHI_edges]
        rw [Finset.card_eq_sum_card_fiberwise (f := col) (s := G.edgeFinset.filter (fun e => col e ∈ I)) (t := I)
          (fun e he => (Finset.mem_filter.mp he).2)]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        congr 1; ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨he, _⟩, hci⟩ => ⟨he, hci⟩, fun ⟨he, hci⟩ => ⟨⟨he, hci ▸ hi⟩, hci⟩⟩
      have hHI_Δ : ∀ v : V, H_I.degree v ≤ 2 * p - 1 := by
        intro v
        have hdeg_eq : H_I.degree v = (H_I.edgeFinset.filter (fun e => v ∈ e)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u hu => s(v, u)) ?_ ?_ ?_
          · intro u hu; exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu), by simp⟩
          · intro u₁ h1 u₂ h2 heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exfalso; exact H_I.ne_of_adj ((SimpleGraph.mem_neighborFinset H_I v u₂).mp h2) h
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
            refine ⟨Sym2.Mem.other hve, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, Sym2.other_spec hve⟩
            have hspec := Sym2.other_spec hve
            rw [SimpleGraph.mem_edgeFinset, ← hspec] at heE; exact heE
        rw [hdeg_eq, hHI_edges]
        have hpart : ((G.edgeFinset.filter (fun e => col e ∈ I)).filter (fun e => v ∈ e)).card =
            ∑ i ∈ I, (((G.edgeFinset.filter (fun e => col e ∈ I)).filter (fun e => v ∈ e)).filter (fun e => col e = i)).card :=
          Finset.card_eq_sum_card_fiberwise (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
        rw [hpart]
        calc _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum (fun i hi => by
              have hsub : ((G.edgeFinset.filter (fun e => col e ∈ I)).filter (fun e => v ∈ e)).filter (fun e => col e = i) ⊆
                  G.edgeFinset.filter (fun e => v ∈ e ∧ col e = i) := by
                intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1.1.1, he.1.2, he.2⟩
              exact (Finset.card_le_card hsub).trans (hcol i v))
          _ = I.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ = 2 * p - 1 := hI_card
      have hHI_E : (p - 1) * Fintype.card V < H_I.edgeFinset.card := by
        rw [hHI_card]
        have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
        have hV_r : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
        have h1 : (k : ℝ) * (G.edgeFinset.card : ℝ) ≤ (Δ : ℝ) * ((∑ i ∈ I, sizeOf i : ℕ) : ℝ) := by
          exact_mod_cast hI_sum_ge
        have hk_r : (k : ℝ) = 2 * (p : ℝ) - 1 := by
          have : 1 ≤ 2 * p := by have := hp_prime.two_le; omega
          change ((2 * p - 1 : ℕ) : ℝ) = _; rw [Nat.cast_sub this]; push_cast; ring
        have hp1_r : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (le_of_lt hp_prime.one_lt), Nat.cast_one]
        have hkey : (2 * ((p : ℝ) - 1)) * (d + lam) < (2 * (p : ℝ) - 1) * d := by
          have : (2 * (p : ℝ) - 2) * lam < d := by rwa [lt_div_iff₀ hlam_pos] at h2p_lt
          linarith
        have hkey2 : 2 * ((p - 1 : ℕ) : ℝ) * (Δ : ℝ) < (k : ℝ) * d := by
          rw [hk_r, hp1_r]
          have hnn : (0 : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
            have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp_prime.one_lt)
            linarith
          nlinarith
        have hlt_mul : (Δ : ℝ) * (((p - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ)) <
            (Δ : ℝ) * ((∑ i ∈ I, sizeOf i : ℕ) : ℝ) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hkd : (k : ℝ) * (d * (Fintype.card V : ℝ)) ≤ (k : ℝ) * (2 * (G.edgeFinset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left havg hk_nn
          nlinarith
        have hlt_r : ((p - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) < ((∑ i ∈ I, sizeOf i : ℕ) : ℝ) :=
          lt_of_mul_lt_mul_left hlt_mul (le_of_lt hΔ_pos)
        exact_mod_cast hlt_r
      exact (afk_prime_regular_subgraph H_I p hp_prime hHI_Δ hHI_E).mono hHI_le
  -- Now `G` has a `p`-regular subgraph `H` (which is bipartite on `(A ∩ S, B ∩ S)` since `H ≤ G`)!
  -- Apply `bipartite_regular_subgraph_of_le` to extract an `r`-regular subgraph (since `r ≤ p`)!
  rcases hex_p_reg with ⟨S, H, _, hSne, hHG, hsupp, hdegS⟩
  let AS := A ∩ S
  let BS := B ∩ S
  have hH_bip : IsBipartiteOn H AS BS := by
    refine ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hbip.1), ?_⟩
    intro u v hadj
    have ⟨huS, hvS⟩ := hsupp u v hadj
    rcases hbip.2 u v (hHG hadj) with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨huA, huS⟩, Finset.mem_inter.mpr ⟨hvB, hvS⟩⟩
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨huB, huS⟩, Finset.mem_inter.mpr ⟨hvA, hvS⟩⟩
  obtain ⟨H', _, hH'H, hH'bip, hH'A, hH'B⟩ := bipartite_regular_subgraph_of_le H AS BS hH_bip p r hp_ge_r
    (fun u hu => hdegS u (Finset.mem_inter.mp hu).2)
    (fun v hv => hdegS v (Finset.mem_inter.mp hv).2)
  -- Check `AS ∪ BS = S` (since every `v ∈ S` has degree `p ≥ 1` in `H ≤ G`, hence belongs to `A` or `B`)!
  have hS_eq : AS ∪ BS = S := by
    ext v; simp only [AS, BS, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hvS
      have hpos : 0 < H.degree v := by rw [hdegS v hvS]; exact hp_prime.pos
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rcases hbip.2 v u (hHG ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)) with ⟨hvA, _⟩ | ⟨hvB, _⟩
      · exact Or.inl ⟨hvA, hvS⟩
      · exact Or.inr ⟨hvB, hvS⟩
  refine ⟨S, H', inferInstance, hSne, le_trans hH'H hHG, ?_, ?_⟩
  · intro u v hadj; exact hsupp u v (hH'H hadj)
  · intro v hvS
    rw [← hS_eq] at hvS
    rcases Finset.mem_union.mp hvS with hvA | hvB
    · exact hH'A v hvA
    · exact hH'B v hvB

end JSP000176
