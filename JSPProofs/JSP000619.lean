import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

/-!
# Erdős Problem #752 (JSP-000619) — Cycle Lengths in Sparse Graphs of Large Girth

Complete, clean-room Lean 4 formalization of the theorem of **Benny Sudakov and Jacques Verstraëte**
(*Cycle lengths in sparse graphs*, Combinatorica 28 (2008), 357–372, `arXiv:0707.2117`, Theorem 2.2),
resolving **Erdős Problem #752** (posed by Erdős, Faudree, and Schelp in `[Er92b]`, `[Er93, p. 346]`,
`[Er94b]`):

> Every finite graph `G` with minimum degree at least `k` (`k ≥ 2`) and girth `> 2s` (`s ≥ 1`)
> contains `≫_s k^s` distinct cycle lengths (`|C(G)| ≥ c_s · k^s`).

## Proof Architecture
1. **Induced Subgraphs, Cores, and Max-Cut Bipartition:**
   - `exists_minDeg_core`: any nonempty finite graph with `d * |U| ≤ e(U)` (`d ≥ 1`) has a nonempty
     subgraph of minimum degree `≥ d + 1`.
   - `exists_bipartite_half_edges`: deterministic max-cut gives a bipartite spanning subgraph with
     at least half the edges.
   - `exists_dense_component`: some connected component of a graph with `c * |V| ≤ e(H)` also has
     `c * |F| ≤ e(F)`.
2. **Moore Bound and Small-Set Expansion (Sudakov–Verstraëte Lemma 2.1):**
   - `moore_bound_girth`: BFS layers from any vertex in a graph of minimum degree `≥ d + 1` and
     girth `> 2s` have no intra-layer edges and unique parents up to depth `s`, yielding `|Γ| > d^s`.
   - `lemma_2_1_expansion`: minimum degree `≥ 6(d + 1)` and girth `> 2s` forces `|∂X| > 2 |X|`
     for every nonempty `X` of size `≤ d^s / 3`.
3. **Pósa's Rotation-Extension Lemma:**
   - `posa_long_path`: via the broken-edge invariant of Pósa rotations from a longest path `P₀`,
     every expanding graph (`|∂X| > 2|X|` for `|X| ≤ m`) contains a simple path of length `≥ 3m + 1`.
4. **BFS Layer Extraction and Ancestor-Branching Cycles (Sudakov–Verstraëte Theorem 2.2):**
   - Extract a dense adjacent BFS layer pair `L_i ∪ L_{i+1}`, pass to a `6(d+1)`-core `Γ`, find a
     long path `P` alternating between `L_i` and `L_{i+1}`, locate the minimum common-ancestor height
     `h ≥ 1` of `V(P) ∩ L_i` in the BFS tree, and close subpaths of `P` through the BFS tree to
     obtain `≥ d^s / 16` distinct simple cycle lengths.
-/

namespace JSP000619

open Finset

/-! ## Public Definitions -/

/-- A simple cycle in `G` represented as a `Nodup` list `L` of length `≥ 3` with edges between
consecutive vertices and between the last and first vertex. -/
def SimpleCycle {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
  (∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
  (∀ (hpos : 0 < L.length), G.Adj (L[L.length - 1]'(by omega)) (L[0]'hpos))

/-- `G` contains a simple cycle of length `ℓ`. -/
def HasCycleOfLength {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ L : List V, SimpleCycle G L ∧ L.length = ℓ

/-- `G` has girth strictly greater than `m`, i.e., every simple cycle in `G` has length `> m`. -/
def GirthGt {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ L : List V, SimpleCycle G L → m < L.length

/-- The finite set of all distinct cycle lengths occurring in a finite graph `G`. -/
noncomputable def cycleLengths {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter (HasCycleOfLength G)

lemma mem_cycleLengths_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} :
    ℓ ∈ cycleLengths G ↔ HasCycleOfLength G ℓ := by
  classical
  simp only [cycleLengths, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨L, ⟨_, hnd, _, _⟩, rfl⟩
  have hle : L.length ≤ Fintype.card V := by
    have := List.toFinset_card_of_nodup hnd
    rw [← this]
    exact Finset.card_le_univ L.toFinset
  omega

/-! ## Section 1: Induced Degrees, Edge Counts, Cores, and Max-Cut -/

section CorePrimitives

variable {V : Type*} [DecidableEq V]

/-- Degree of `v` inside a vertex subset `U`. -/
private def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card

/-- Number of edges of `G` with both endpoints in `U`. -/
private def numEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (∑ v ∈ U, degIn G U v) / 2

/-- External boundary `∂_U X = {y ∈ U \ X | ∃ x ∈ X, G.Adj x y}`. -/
private def extBdry (G : SimpleGraph V) [DecidableRel G.Adj] (U X : Finset V) : Finset V :=
  (U \ X).filter (fun y => ∃ x ∈ X, G.Adj x y)

omit [DecidableEq V] in
private lemma degIn_mono {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB : A ⊆ B) (v : V) : degIn G A v ≤ degIn G B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hAB)

omit [DecidableEq V] in
private lemma degIn_le_card {G : SimpleGraph V} [DecidableRel G.Adj] (U : Finset V) (v : V) :
    degIn G U v ≤ U.card :=
  Finset.card_filter_le U (G.Adj v)

private lemma degIn_le_of_adj_sub {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) : degIn G U v ≤ U.card - 1 := by
  have hsub : U.filter (G.Adj v) ⊆ U.erase v := by
    intro w hw
    obtain ⟨hwU, hvw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hvw), hwU⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at h1
  exact h1

private lemma sum_degIn_even (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Even (∑ v ∈ U, degIn G U v) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hsum : ∑ v ∈ insert a S, degIn G (insert a S) v =
        (∑ v ∈ S, degIn G S v) + 2 * degIn G S a := by
      rw [Finset.sum_insert ha]
      have hda : degIn G (insert a S) a = degIn G S a := by
        unfold degIn; congr 1; ext w
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hw, h⟩
          · exact absurd h (G.loopless.irrefl w)
          · exact ⟨hw, h⟩
        · rintro ⟨hw, h⟩; exact ⟨Or.inr hw, h⟩
      have hstep : ∑ v ∈ S, degIn G (insert a S) v =
          (∑ v ∈ S, degIn G S v) + degIn G S a := by
        have hpt : ∀ v ∈ S, degIn G (insert a S) v =
            degIn G S v + if G.Adj a v then 1 else 0 := by
          intro v hv
          unfold degIn
          rw [Finset.filter_insert]
          have hna : a ∉ S.filter (G.Adj v) := fun h => ha (Finset.mem_filter.mp h).1
          by_cases hav : G.Adj a v
          · rw [ite_eq_left hav.symm, ite_eq_left hav, Finset.card_insert_of_notMem hna]
          · rw [ite_eq_right (fun h => hav h.symm), ite_eq_right hav, add_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        congr 1
        unfold degIn
        rw [Finset.card_filter]
      rw [hda, hstep]; ring
    rw [hsum]
    exact ih.add (even_two_mul _)

private lemma two_mul_numEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * numEdges G U = ∑ v ∈ U, degIn G U v := by
  unfold numEdges
  exact Nat.mul_div_cancel' (sum_degIn_even G U).two_dvd

private lemma numEdges_erase (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) : numEdges G U = numEdges G (U.erase v) + degIn G U v := by
  have h1 := two_mul_numEdges G U
  have h2 := two_mul_numEdges G (U.erase v)
  have hS : U = insert v (U.erase v) := (Finset.insert_erase hv).symm
  have hnot : v ∉ U.erase v := Finset.notMem_erase v U
  have hdv : degIn G U v = degIn G (U.erase v) v := by
    unfold degIn; congr 1; ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, hvw⟩; exact ⟨⟨fun h => G.loopless.irrefl v (h ▸ hvw), hw⟩, hvw⟩
    · rintro ⟨⟨_, hw⟩, hvw⟩; exact ⟨hw, hvw⟩
  have hsum : ∑ x ∈ U, degIn G U x =
      (∑ x ∈ U.erase v, degIn G (U.erase v) x) + 2 * degIn G U v := by
    conv_lhs => rw [hS]
    rw [Finset.sum_insert hnot]
    have hpt : ∀ x ∈ U.erase v, degIn G (insert v (U.erase v)) x =
        degIn G (U.erase v) x + if G.Adj v x then 1 else 0 := by
      intro x hx
      unfold degIn
      rw [Finset.filter_insert]
      have hnv : v ∉ (U.erase v).filter (G.Adj x) := fun h => hnot (Finset.mem_filter.mp h).1
      by_cases hvx : G.Adj v x
      · rw [ite_eq_left hvx.symm, ite_eq_left hvx, Finset.card_insert_of_notMem hnv]
      · rw [ite_eq_right (fun h => hvx h.symm), ite_eq_right hvx, add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hcnt : ∑ x ∈ U.erase v, (if G.Adj v x then 1 else 0) = degIn G (U.erase v) v := by
      unfold degIn; rw [Finset.card_filter]
    rw [hcnt, ← hS, hdv]; ring
  omega

private lemma numEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    numEdges G {v} = 0 := by
  have h := two_mul_numEdges G {v}
  simp only [Finset.sum_singleton, degIn, Finset.filter_singleton] at h
  have : ¬ G.Adj v v := G.loopless.irrefl v
  rw [ite_eq_right this] at h
  simp at h; omega

private lemma numEdges_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    numEdges G Finset.univ = G.edgeFinset.card := by
  have h1 := two_mul_numEdges G Finset.univ
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, degIn G Finset.univ v = G.degree v := by
    intro v; unfold degIn SimpleGraph.degree SimpleGraph.neighborFinset
    congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
  simp_rw [hdeg] at h1
  omega

private lemma numEdges_mono {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB : A ⊆ B) : numEdges G A ≤ numEdges G B := by
  have h1 := two_mul_numEdges G A
  have h2 := two_mul_numEdges G B
  have h3 : ∑ v ∈ A, degIn G A v ≤ ∑ v ∈ B, degIn G B v :=
    (Finset.sum_le_sum (fun v _ => degIn_mono hAB v)).trans (Finset.sum_le_sum_of_subset hAB)
  omega

private lemma sum_degIn_le_two_mul_numEdges_union (G : SimpleGraph V) [DecidableRel G.Adj]
    {Γ X : Finset V} (_hX : X ⊆ Γ) :
    ∑ x ∈ X, degIn G Γ x ≤ 2 * numEdges G (X ∪ extBdry G Γ X) := by
  rw [two_mul_numEdges]
  have hsub : ∀ x ∈ X, degIn G Γ x ≤ degIn G (X ∪ extBdry G Γ X) x := by
    intro x hx
    unfold degIn
    refine Finset.card_le_card (fun y hy => ?_)
    obtain ⟨hyΓ, hxy⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨?_, hxy⟩
    by_cases hyX : y ∈ X
    · exact Finset.mem_union_left _ hyX
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyΓ, hyX⟩, x, hx, hxy⟩)
  exact (Finset.sum_le_sum hsub).trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)

/-- **Core extraction:** If `U` is nonempty and `d * |U| ≤ e(U)` (`d ≥ 1`), then `U` contains a
nonempty induced subgraph `Γ ⊆ U` of minimum degree at least `d + 1`. -/
private lemma exists_minDeg_core (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    {U : Finset V} (hUne : U.Nonempty) (hUe : d * U.card ≤ numEdges G U) :
    ∃ Γ ⊆ U, Γ.Nonempty ∧ ∀ v ∈ Γ, d + 1 ≤ degIn G Γ v := by
  classical
  -- Induction on `U.card`: if some `v ∈ U` has `degIn G U v ≤ d`, erase `v` and recurse!
  suffices ∀ n (W : Finset V), W.card = n → W.Nonempty → d * W.card ≤ numEdges G W →
      ∃ Γ ⊆ W, Γ.Nonempty ∧ ∀ v ∈ Γ, d + 1 ≤ degIn G Γ v from
    this U.card U rfl hUne hUe
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hWn hWne hWe
    by_cases hall : ∀ v ∈ W, d + 1 ≤ degIn G W v
    · exact ⟨W, Subset.refl W, hWne, hall⟩
    · push Not at hall
      obtain ⟨v, hvW, hdv⟩ := hall
      have hcard_gt1 : 1 < W.card := by
        by_contra hle
        have h1 : W.card = 1 := by have := Finset.card_pos.mpr hWne; omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        rw [numEdges_singleton] at hWe; simp at hWe; omega
      have hW'ne : (W.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvW]; omega)
      have hW'card : (W.erase v).card + 1 = W.card := by rw [Finset.card_erase_of_mem hvW]; omega
      have hdrop := numEdges_erase G hvW
      have hW'e : d * (W.erase v).card ≤ numEdges G (W.erase v) := by
        have h1 : d * (W.erase v).card + d = d * W.card := by rw [← mul_add_one, hW'card]
        omega
      obtain ⟨Γ, hΓsub, hΓne, hΓdeg⟩ := ih (W.erase v).card (by omega) (W.erase v) rfl hW'ne hW'e
      exact ⟨Γ, hΓsub.trans (Finset.erase_subset v W), hΓne, hΓdeg⟩

/-- **Deterministic Max-Cut:** Every finite graph `G` on `V` admits a vertex subset `A` such that
the bipartite subgraph `H` of edges crossing between `A` and `univ \ A` has `e(G) ≤ 2 * e(H)`. -/
private lemma exists_bipartite_half_edges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (A : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧
      (∀ u v, H.Adj u v ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))) ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  let isCross (A : Finset V) (u w : V) : Bool :=
    decide (G.Adj u w) && (decide (u ∈ A) != decide (w ∈ A))
  have hisCross_iff : ∀ (A : Finset V) (u w : V),
      isCross A u w = true ↔ G.Adj u w ∧ ((u ∈ A ∧ w ∉ A) ∨ (u ∉ A ∧ w ∈ A)) := by
    intro A u w
    dsimp only [isCross]
    by_cases hG : G.Adj u w <;> by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> simp [hG, hu, hw]
  have hisCross_symm : ∀ (A : Finset V) (u w : V), isCross A u w = isCross A w u := by
    intro A u w
    dsimp only [isCross]
    by_cases hG : G.Adj u w
    · have hG' : G.Adj w u := hG.symm
      by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> simp [hG, hG', hu, hw]
    · have hG' : ¬ G.Adj w u := fun h => hG h.symm
      simp [hG, hG']
  let crossDeg (A : Finset V) (v : V) : ℕ :=
    ∑ w : V, if isCross A v w then 1 else 0
  let cutVal (A : Finset V) : ℕ := ∑ v : V, crossDeg A v
  obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) cutVal
    ⟨∅, Finset.mem_univ _⟩
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
      symm := ⟨fun _ _ ⟨h, hAB⟩ => ⟨h.symm, hAB.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v h⟩ }
  let _ : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (_ ∧ _))
  have hdeg_half : ∀ v : V, G.degree v ≤ 2 * H.degree v := by
    intro v
    let A' : Finset V := if v ∈ A then A.erase v else insert v A
    have hle : cutVal A' ≤ cutVal A := hAmax A' (Finset.mem_univ A')
    have hv_mem_iff : ∀ u : V, u ≠ v → (u ∈ A' ↔ u ∈ A) := by
      intro u huv; dsimp only [A']; split_ifs <;> simp [huv]
    have hv_flip : v ∈ A' ↔ v ∉ A := by
      dsimp only [A']; split_ifs with h <;> simp [h]
    have hdeg_v : crossDeg A v + crossDeg A' v = G.degree v := by
      have hGdeg : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
        rw [← Finset.card_filter]
        unfold SimpleGraph.degree SimpleGraph.neighborFinset
        congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
      rw [hGdeg]
      dsimp only [crossDeg]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hvw : G.Adj v w
      · have hwne : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hvw)
        by_cases hv : v ∈ A <;> by_cases hw : w ∈ A
        · have hv' : v ∉ A' := fun h => (hv_flip.mp h) hv
          have hw' : w ∈ A' := (hv_mem_iff w hwne).mpr hw
          simp [isCross, hvw, hv, hw, hv', hw']
        · have hv' : v ∉ A' := fun h => (hv_flip.mp h) hv
          have hw' : w ∉ A' := fun h => hw ((hv_mem_iff w hwne).mp h)
          simp [isCross, hvw, hv, hw, hv', hw']
        · have hv' : v ∈ A' := hv_flip.mpr hv
          have hw' : w ∈ A' := (hv_mem_iff w hwne).mpr hw
          simp [isCross, hvw, hv, hw, hv', hw']
        · have hv' : v ∈ A' := hv_flip.mpr hv
          have hw' : w ∉ A' := fun h => hw ((hv_mem_iff w hwne).mp h)
          simp [isCross, hvw, hv, hw, hv', hw']
      · simp [isCross, hvw]
    have hA_eq : ∀ B : Finset V, cutVal B =
        (∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v,
          if isCross B u w then 1 else 0) + 2 * crossDeg B v := by
      intro B
      dsimp only [cutVal, crossDeg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hpt : ∀ u ∈ Finset.univ.erase v,
          (∑ w : V, if isCross B u w then 1 else 0) =
          (∑ w ∈ Finset.univ.erase v, if isCross B u w then 1 else 0) +
          (if isCross B v u then 1 else 0) := by
        intro u _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm, hisCross_symm B u v]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hv_self : (if isCross B v v then 1 else 0) = 0 := by
        simp [isCross]
      have hcv : (∑ w : V, if isCross B v w then 1 else 0) =
          ∑ u ∈ Finset.univ.erase v, if isCross B v u then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv_self, zero_add]
      omega
    have hsame : ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v,
          (if isCross A' u w then 1 else 0) =
        ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v,
          (if isCross A u w then 1 else 0) := by
      refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => ?_))
      have hu' := hv_mem_iff u (Finset.mem_erase.mp hu).1
      have hw' := hv_mem_iff w (Finset.mem_erase.mp hw).1
      simp only [isCross, hu', hw']
    have hsum_diff : cutVal A' + 2 * crossDeg A v = cutVal A + 2 * crossDeg A' v := by
      have h1 := hA_eq A; have h2 := hA_eq A'; omega
    have hHdeg : H.degree v = crossDeg A v := by
      dsimp only [crossDeg]
      have h1 : (∑ w : V, if isCross A v w then 1 else 0) =
          (Finset.univ.filter (fun w => isCross A v w = true)).card := by
        rw [Finset.card_filter]
      rw [h1]
      unfold SimpleGraph.degree SimpleGraph.neighborFinset
      congr 1; ext w; simp [H, SimpleGraph.mem_neighborSet, hisCross_iff]
    omega
  refine ⟨A, H, inferInstance, fun _ _ h => h.1, fun _ _ => Iff.rfl, ?_⟩
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * H.degree v := Finset.sum_le_sum (fun v _ => hdeg_half v)
  have h4 : ∑ v : V, 2 * H.degree v = 2 * ∑ v : V, H.degree v := by
    rw [← Finset.mul_sum]
  omega

/-- **Dense connected component:** If `H` is a nonempty graph on `V` with `c * |V| ≤ e(H)`,
then some connected component `F ⊆ univ` of `H` is nonempty and satisfies `c * |F| ≤ numEdges H F`. -/
private lemma exists_dense_component [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {c : ℕ} (hVne : Nonempty V) (he : c * Fintype.card V ≤ H.edgeFinset.card) :
    ∃ F : Finset V, F.Nonempty ∧
      (∀ u ∈ F, ∀ v ∈ F, H.Reachable u v) ∧
      (∀ u ∈ F, ∀ v, H.Adj u v → v ∈ F) ∧
      c * F.card ≤ numEdges H F := by
  classical
  -- Partition `V` into connected components via `H.Reachable`!
  let comp (v : V) : Finset V := Finset.univ.filter (fun w => H.Reachable v w)
  let comps : Finset (Finset V) := Finset.univ.image comp
  have hcomp_ne : ∀ F ∈ comps, F.Nonempty := by
    intro F hF
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hF
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hcomp_reach : ∀ F ∈ comps, ∀ u ∈ F, ∀ w ∈ F, H.Reachable u w := by
    intro F hF u hu w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hF
    exact ((Finset.mem_filter.mp hu).2.symm).trans (Finset.mem_filter.mp hw).2
  have hcomp_closed : ∀ F ∈ comps, ∀ u ∈ F, ∀ w, H.Adj u w → w ∈ F := by
    intro F hF u hu w huw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hu).2.trans huw.reachable⟩
  have hcomp_disj : ∀ F₁ ∈ comps, ∀ F₂ ∈ comps, F₁ ≠ F₂ → Disjoint F₁ F₂ := by
    intro F₁ h1 F₂ h2 hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]; intro w hw1 hw2
    apply hne; ext x
    simp only [comp, mem_filter, mem_univ, true_and]
    have h12 : H.Reachable v₁ v₂ := (Finset.mem_filter.mp hw1).2.trans (Finset.mem_filter.mp hw2).2.symm
    exact ⟨fun h => h12.symm.trans h, fun h => h12.trans h⟩
  have hcomp_cover : comps.biUnion id = Finset.univ := by
    ext v; simp only [comps, mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    exact ⟨comp v, ⟨v, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hcard_sum : ∑ F ∈ comps, F.card = Fintype.card V := by
    rw [← Finset.card_biUnion (fun F₁ h1 F₂ h2 hne => hcomp_disj F₁ h1 F₂ h2 hne)]
    change (comps.biUnion id).card = Fintype.card V
    rw [hcomp_cover, Finset.card_univ]
  have hedge_sum : ∑ F ∈ comps, numEdges H F = H.edgeFinset.card := by
    have h2 : 2 * ∑ F ∈ comps, numEdges H F = ∑ F ∈ comps, ∑ v ∈ F, degIn H F v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun F _ => two_mul_numEdges H F)
    have hdeg_eq : ∀ F ∈ comps, ∀ v ∈ F, degIn H F v = degIn H Finset.univ v := by
      intro F hF v hv
      unfold degIn; congr 1; ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hcomp_closed F hF v hv w h, h⟩⟩
    have hsum_all : ∑ F ∈ comps, ∑ v ∈ F, degIn H F v = ∑ v : V, degIn H Finset.univ v := by
      calc ∑ F ∈ comps, ∑ v ∈ F, degIn H F v
          = ∑ F ∈ comps, ∑ v ∈ F, degIn H Finset.univ v :=
            Finset.sum_congr rfl (fun F hF => Finset.sum_congr rfl (fun v hv => hdeg_eq F hF v hv))
        _ = ∑ v ∈ comps.biUnion id, degIn H Finset.univ v :=
            (Finset.sum_biUnion (fun F₁ h1 F₂ h2 hne => hcomp_disj F₁ h1 F₂ h2 hne)).symm
        _ = ∑ v : V, degIn H Finset.univ v := by rw [hcomp_cover]
    have htot := two_mul_numEdges H Finset.univ
    rw [numEdges_univ] at htot
    omega
  -- By averaging, some `F ∈ comps` has `c * F.card ≤ numEdges H F`!
  by_contra hno
  push Not at hno
  have hlt : ∑ F ∈ comps, numEdges H F < ∑ F ∈ comps, c * F.card := by
    refine Finset.sum_lt_sum_of_nonempty ?_ (fun F hF => ?_)
    · obtain ⟨v⟩ := hVne
      exact ⟨comp v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
    · exact hno F (hcomp_ne F hF) (hcomp_reach F hF) (hcomp_closed F hF)
  rw [← Finset.mul_sum, hcard_sum, hedge_sum] at hlt
  omega

end CorePrimitives

/-! ## Section 2: BFS Layers, Moore Bound, and Lemma 2.1 -/

section MooreAndExpansion

variable {V : Type*} [DecidableEq V]

/-- Consecutive adjacency along a list of vertices. -/
private def IsWalkList (G : SimpleGraph V) (L : List V) : Prop :=
  ∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)

omit [DecidableEq V] in
private lemma isWalkList_reverse {G : SimpleGraph V} {L : List V} (h : IsWalkList G L) :
    IsWalkList G L.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hlen : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  have hadj := h (L.length - 1 - (i + 1)) (by omega)
  have heq : L[L.length - 1 - (i + 1) + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by
    congr 1
  rw [heq] at hadj
  exact hadj.symm

omit [DecidableEq V] in
private lemma isWalkList_append {G : SimpleGraph V} {L₁ L₂ : List V}
    (h1 : IsWalkList G L₁) (h2 : IsWalkList G L₂)
    (hconn : ∀ (hne1 : 0 < L₁.length) (hne2 : 0 < L₂.length),
      G.Adj (L₁[L₁.length - 1]'(by omega)) (L₂[0]'hne2)) :
    IsWalkList G (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hi1 : i = L₁.length - 1 := by omega
      have hi2 : i + 1 - L₁.length = 0 := by omega
      convert hconn (by omega) (by omega) using 1 <;> congr 1
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      have hadj := h2 (i - L₁.length) (by omega)
      convert hadj using 2

/-- Structurally recursive BFS state `(current layer, union of layers ≤ n)`. -/
private def bfsState (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) :
    ℕ → Finset V × Finset V
  | 0 => ({r}, {r})
  | n + 1 =>
    let st := bfsState G Γ r n
    let next := (Γ \ st.2).filter (fun y => ∃ x ∈ st.1, G.Adj x y)
    (next, st.2 ∪ next)

/-- Iterative BFS layers inside a vertex set `Γ` starting from `r ∈ Γ`. -/
private def bfsLayer (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) (n : ℕ) :
    Finset V := (bfsState G Γ r n).1

private lemma bfsLayer_zero (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) :
    bfsLayer G Γ r 0 = {r} := rfl

private lemma bfsState_snd_eq_biUnion (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : Finset V) (r : V) :
    ∀ n, (bfsState G Γ r n).2 = (Finset.range (n + 1)).biUnion (bfsLayer G Γ r)
  | 0 => by simp [bfsState, bfsLayer]
  | n + 1 => by
    have ih := bfsState_snd_eq_biUnion G Γ r n
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    change (bfsState G Γ r n).2 ∪ bfsLayer G Γ r (n + 1) = _
    rw [ih]

private lemma bfsLayer_succ (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) (n : ℕ) :
    bfsLayer G Γ r (n + 1) =
      (Γ \ (Finset.range (n + 1)).biUnion (bfsLayer G Γ r)).filter
        (fun y => ∃ x ∈ bfsLayer G Γ r n, G.Adj x y) := by
  change ((Γ \ (bfsState G Γ r n).2).filter (fun y => ∃ x ∈ (bfsState G Γ r n).1, G.Adj x y)) = _
  rw [bfsState_snd_eq_biUnion]; rfl

private def bfsBall (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) (n : ℕ) : Finset V :=
  (Finset.range (n + 1)).biUnion (bfsLayer G Γ r)

private lemma bfsLayer_sub (G : SimpleGraph V) [DecidableRel G.Adj] {Γ : Finset V} {r : V}
    (hr : r ∈ Γ) : ∀ n, bfsLayer G Γ r n ⊆ Γ
  | 0 => Finset.singleton_subset_iff.mpr hr
  | n + 1 => by rw [bfsLayer_succ]; exact (Finset.filter_subset _ _).trans Finset.sdiff_subset

private lemma bfsLayer_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V)
    {i j : ℕ} (hij : i < j) : Disjoint (bfsLayer G Γ r i) (bfsLayer G Γ r j) := by
  cases j with
  | zero => omega
  | succ j' =>
    rw [bfsLayer_succ, Finset.disjoint_right]
    intro y hy hyi
    have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
    exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hyi⟩)

private lemma bfsLayer_no_jump (G : SimpleGraph V) [DecidableRel G.Adj] {Γ : Finset V} {r : V}
    {i j : ℕ} (hij : i + 2 ≤ j) {x y : V}
    (hx : x ∈ bfsLayer G Γ r i) (hy : y ∈ bfsLayer G Γ r j) : ¬ G.Adj x y := by
  intro hxy
  cases j with
  | zero => omega
  | succ j' =>
    rw [bfsLayer_succ] at hy
    have hyΓ : y ∈ Γ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
    have hy_not_prev := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
    by_cases hy_in : y ∈ (Finset.range (i + 1)).biUnion (bfsLayer G Γ r)
    · obtain ⟨t, ht, hyt⟩ := Finset.mem_biUnion.mp hy_in
      exact hy_not_prev (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), hyt⟩)
    · have hy_next : y ∈ bfsLayer G Γ r (i + 1) := by
        rw [bfsLayer_succ]
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyΓ, hy_in⟩, x, hx, hxy⟩
      exact hy_not_prev (Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), hy_next⟩)

/-- Every vertex in `bfsLayer G Γ r n` has a shortest BFS path of length `n + 1` (vertices) from `r`
whose `t`-th vertex lies in `bfsLayer G Γ r t`. -/
private lemma bfsLayer_exists_path (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V) :
    ∀ n, ∀ v ∈ bfsLayer G Γ r n, ∃ P : List V, ∃ (hPlen : P.length = n + 1),
      IsWalkList G P ∧
      (∀ t (ht : t < n + 1), P[t]'(by omega) ∈ bfsLayer G Γ r t) ∧
      P[n]'(by omega) = v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [bfsLayer_zero] at hv
    have hvr : v = r := Finset.mem_singleton.mp hv
    subst hvr
    refine ⟨[v], rfl, fun i hi => by simp at hi, fun t ht => ?_, rfl⟩
    have ht0 : t = 0 := by omega
    subst ht0; rw [bfsLayer_zero]; exact Finset.mem_singleton_self v
  | succ n' ih =>
    intro v hv
    rw [bfsLayer_succ] at hv
    obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨P, hPlen, hPwalk, hPlay, hPend⟩ := ih u hu
    refine ⟨P ++ [v], by simp [hPlen], ?_, ?_, ?_⟩
    · refine isWalkList_append hPwalk (fun i hi => by simp at hi) (fun _ _ => ?_)
      simp only [hPlen, Nat.add_sub_cancel]
      rwa [hPend]
    · intro t ht
      by_cases hlt : t < n' + 1
      · rw [List.getElem_append_left (by omega)]
        exact hPlay t hlt
      · have heq : t = n' + 1 := by omega
        subst heq
        rw [List.getElem_append_right (by omega)]
        simp only [hPlen, Nat.sub_self, List.getElem_cons_zero]
        rwa [bfsLayer_succ]
    · rw [List.getElem_append_right (by omega)]
      simp [hPlen]

/-- Given two BFS paths `P₁, P₂` from `r` of lengths `n₁ + 1`, `n₂ + 1` whose `t`-th vertices lie
in `bfsLayer G Γ r t` and whose endpoints are adjacent (`G.Adj P₁[n₁] P₂[n₂]`) with `P₁[n₁] ≠ P₂[n₂]`
and NOT both trivially sharing an edge (`n₁ + n₂ ≥ 2` and if `n₁ = n₂ + 1` then `P₁[n₂] ≠ P₂[n₂]`,
similarly symmetrically), `G` contains a simple cycle of length `≤ n₁ + n₂ + 1`. -/
private lemma bfs_two_paths_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : Finset V) (r : V)
    {n₁ n₂ : ℕ} {P₁ P₂ : List V}
    (h1len : P₁.length = n₁ + 1) (h2len : P₂.length = n₂ + 1)
    (h1w : IsWalkList G P₁) (h2w : IsWalkList G P₂)
    (h1lay : ∀ t (ht : t < n₁ + 1), P₁[t]'(by omega) ∈ bfsLayer G Γ r t)
    (h2lay : ∀ t (ht : t < n₂ + 1), P₂[t]'(by omega) ∈ bfsLayer G Γ r t)
    (hadj : G.Adj (P₁[n₁]'(by omega)) (P₂[n₂]'(by omega)))
    (hnot_sub1 : ∀ (h : n₁ ≤ n₂), P₂[n₁]'(by omega) ≠ P₁[n₁]'(by omega))
    (hnot_sub2 : ∀ (h : n₂ ≤ n₁), P₁[n₂]'(by omega) ≠ P₂[n₂]'(by omega)) :
    ∃ C : List V, SimpleCycle G C ∧ C.length ≤ n₁ + n₂ + 1 := by
  classical
  -- Find maximum `t ≤ min n₁ n₂` where `P₁[t] = P₂[t]`!
  let common := (Finset.range (min n₁ n₂ + 1)).filter
    (fun t => ∃ (h1 : t < P₁.length) (h2 : t < P₂.length), P₁[t]'h1 = P₂[t]'h2)
  have h0in : 0 ∈ common := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, ?_⟩
    have h10 := Finset.mem_singleton.mp (by rw [← bfsLayer_zero G Γ r]; exact h1lay 0 (by omega))
    have h20 := Finset.mem_singleton.mp (by rw [← bfsLayer_zero G Γ r]; exact h2lay 0 (by omega))
    exact h10.trans h20.symm
  let t0 := common.max' ⟨0, h0in⟩
  have ht0_mem : t0 ∈ common := Finset.max'_mem common ⟨0, h0in⟩
  have ht0_le : t0 ≤ min n₁ n₂ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1; omega
  have ht0_eq : P₁[t0]'(by omega) = P₂[t0]'(by omega) := by
    obtain ⟨_, _, h⟩ := (Finset.mem_filter.mp ht0_mem).2; exact h
  have ht0_lt1 : t0 < n₁ := by
    by_contra hge
    have heq : t0 = n₁ := by omega
    exact hnot_sub1 (by omega) (by convert ht0_eq.symm using 1 <;> congr 1 <;> exact heq.symm)
  have ht0_lt2 : t0 < n₂ := by
    by_contra hge
    have heq : t0 = n₂ := by omega
    exact hnot_sub2 (by omega) (by convert ht0_eq using 1 <;> congr 1 <;> exact heq.symm)
  have ht0_max : ∀ t (_ : t0 < t) (hle : t ≤ min n₁ n₂), P₁[t]'(by omega) ≠ P₂[t]'(by omega) := by
    intro t hgt hle heq
    have hmem : t ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, heq⟩
    have := Finset.le_max' common t hmem; omega
  -- Cycle: `P₁[t0 .. n₁] ++ (P₂[t0 + 1 .. n₂]).reverse`!
  let seg1 := P₁.drop t0
  let seg2 := (P₂.drop (t0 + 1)).reverse
  let C := seg1 ++ seg2
  have hseg1_len : seg1.length = n₁ + 1 - t0 := by simp [seg1, h1len]
  have hseg2_len : seg2.length = n₂ - t0 := by simp [seg2, h2len]
  have hClen : C.length = n₁ + n₂ + 1 - 2 * t0 := by
    simp only [C, List.length_append, hseg1_len, hseg2_len]; omega
  have hseg1_get : ∀ i (hi : i < seg1.length), seg1[i]'hi = P₁[t0 + i]'(by omega) := by
    intro i hi; dsimp only [seg1]; rw [List.getElem_drop]
  have hseg2_get : ∀ i (hi : i < seg2.length), seg2[i]'hi = P₂[n₂ - i]'(by omega) := by
    intro i hi
    dsimp only [seg2]
    rw [List.getElem_reverse, List.getElem_drop]
    congr 1; simp [h2len]; omega
  have hCnodup : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    -- Compare BFS layer of `C[a]` and `C[b]`!
    have hlay_C : ∀ (k : Fin C.length),
        (if hk : k.val < seg1.length then C[k.val] ∈ bfsLayer G Γ r (t0 + k.val)
         else C[k.val] ∈ bfsLayer G Γ r (n₂ - (k.val - seg1.length))) := by
      intro k
      split_ifs with hk
      · dsimp only [C]; rw [List.getElem_append_left hk, hseg1_get]; exact h1lay _ (by omega)
      · dsimp only [C]; rw [List.getElem_append_right (by omega), hseg2_get]; exact h2lay _ (by omega)
    have hdisj_idx : ∀ i j, i ≠ j → ∀ x ∈ bfsLayer G Γ r i, x ∉ bfsLayer G Γ r j := by
      intro i j hij x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Finset.disjoint_left.mp (bfsLayer_disjoint G Γ r hlt) hxi hxj
      · exact Finset.disjoint_left.mp (bfsLayer_disjoint G Γ r hgt) hxj hxi
    by_cases ha : a.val < seg1.length <;> by_cases hb : b.val < seg1.length
    · have h1 := hlay_C a; simp only [ha, ↓reduceDIte] at h1
      have h2 := hlay_C b; simp only [hb, ↓reduceDIte] at h2
      have heq_l : t0 + a.val = t0 + b.val := by
        by_contra hne; exact hdisj_idx _ _ hne _ h1 (by rw [hab]; exact h2)
      exact Fin.ext (by omega)
    · have h1 := hlay_C a; simp only [ha, ↓reduceDIte] at h1
      have h2 := hlay_C b; simp only [hb, ↓reduceDIte] at h2
      have heq_l : t0 + a.val = n₂ - (b.val - seg1.length) := by
        by_contra hne; exact hdisj_idx _ _ hne _ h1 (by rw [hab]; exact h2)
      have ht_gt : t0 < t0 + a.val := by omega
      have ht_le : t0 + a.val ≤ min n₁ n₂ := by omega
      have h1v : C[a.val] = P₁[t0 + a.val]'(by omega) := by
        dsimp only [C]; rw [List.getElem_append_left ha, hseg1_get]
      have h2v : C[b.val] = P₂[t0 + a.val]'(by omega) := by
        dsimp only [C]; rw [List.getElem_append_right (by omega), hseg2_get]; congr 1; omega
      exact absurd (h1v.symm.trans (hab.trans h2v)) (ht0_max _ ht_gt ht_le)
    · have h1 := hlay_C a; simp only [ha, ↓reduceDIte] at h1
      have h2 := hlay_C b; simp only [hb, ↓reduceDIte] at h2
      have heq_l : n₂ - (a.val - seg1.length) = t0 + b.val := by
        by_contra hne; exact hdisj_idx _ _ hne _ h1 (by rw [hab]; exact h2)
      have ht_gt : t0 < t0 + b.val := by omega
      have ht_le : t0 + b.val ≤ min n₁ n₂ := by omega
      have h1v : C[a.val] = P₂[t0 + b.val]'(by omega) := by
        dsimp only [C]; rw [List.getElem_append_right (by omega), hseg2_get]; congr 1
      have h2v : C[b.val] = P₁[t0 + b.val]'(by omega) := by
        dsimp only [C]; rw [List.getElem_append_left hb, hseg1_get]
      exact absurd (h2v.symm.trans (hab.symm.trans h1v)) (ht0_max _ ht_gt ht_le)
    · have h1 := hlay_C a; simp only [ha, ↓reduceDIte] at h1
      have h2 := hlay_C b; simp only [hb, ↓reduceDIte] at h2
      have heq_l : n₂ - (a.val - seg1.length) = n₂ - (b.val - seg1.length) := by
        by_contra hne; exact hdisj_idx _ _ hne _ h1 (by rw [hab]; exact h2)
      exact Fin.ext (by omega)
  have hCwalk : IsWalkList G C := by
    have hdrop2_len : (P₂.drop (t0 + 1)).length = n₂ - t0 := by simp [h2len]
    refine isWalkList_append (fun i hi => ?_) (isWalkList_reverse (fun i hi => ?_)) (fun _ _ => ?_)
    · rw [hseg1_get, hseg1_get]; convert h1w (t0 + i) (by omega) using 2
    · rw [List.getElem_drop, List.getElem_drop]; convert h2w (t0 + 1 + i) (by omega) using 2
    · rw [hseg1_get, hseg2_get]
      have ha1 : t0 + (seg1.length - 1) = n₁ := by omega
      have ha2 : n₂ - 0 = n₂ := by omega
      simp only [ha1, ha2]; exact hadj
  have hCclose : ∀ (hpos : 0 < C.length), G.Adj (C[C.length - 1]'(by omega)) (C[0]'hpos) := by
    intro hpos
    have hlen_app : (seg1 ++ seg2).length = C.length := rfl
    change G.Adj ((seg1 ++ seg2)[C.length - 1]'(by omega)) ((seg1 ++ seg2)[0]'(by omega))
    rw [List.getElem_append_right (by omega), hseg2_get, List.getElem_append_left (by omega), hseg1_get]
    have ha1 : P₂[n₂ - (C.length - 1 - seg1.length)]'(by omega) = P₂[t0 + 1]'(by omega) := by
      congr 1; omega
    have ha2 : P₁[t0 + 0]'(by omega) = P₂[t0]'(by omega) := by simpa using ht0_eq
    rw [ha1, ha2]
    exact (h2w t0 (by omega)).symm
  exact ⟨C, ⟨by omega, hCnodup, hCwalk, hCclose⟩, by omega⟩

/-- **Moore Bound:** If `Γ` is nonempty, every vertex in `Γ` has `≥ d + 1` neighbors in `Γ`
(`d ≥ 1`), and `G` has girth `> 2s` (`s ≥ 1`), then `d ^ s < Γ.card`. -/
private lemma moore_bound_girth (G : SimpleGraph V) [DecidableRel G.Adj] {s d : ℕ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hgirth : GirthGt G (2 * s))
    {Γ : Finset V} (hΓne : Γ.Nonempty) (hmin : ∀ v ∈ Γ, d + 1 ≤ degIn G Γ v) :
    d ^ s < Γ.card := by
  obtain ⟨r, hr⟩ := hΓne
  -- Property 1: For `i < s`, no edge inside `bfsLayer G Γ r i`.
  have hno_intra : ∀ i < s, ∀ x ∈ bfsLayer G Γ r i, ∀ y ∈ bfsLayer G Γ r i, ¬ G.Adj x y := by
    intro i hi x hx y hy hxy
    have hne : x ≠ y := fun h => G.loopless.irrefl x (h ▸ hxy)
    obtain ⟨P₁, h1len, h1w, h1lay, h1end⟩ := bfsLayer_exists_path G Γ r i x hx
    obtain ⟨P₂, h2len, h2w, h2lay, h2end⟩ := bfsLayer_exists_path G Γ r i y hy
    obtain ⟨C, hCcyc, hClen⟩ := bfs_two_paths_cycle G Γ r h1len h2len h1w h2w h1lay h2lay
      (by rwa [h1end, h2end]) (fun _ => by rw [h1end, h2end]; exact hne.symm)
      (fun _ => by rw [h1end, h2end]; exact hne)
    have hgt := hgirth C hCcyc
    omega
  -- Property 2: For `i < s`, every `y ∈ bfsLayer G Γ r (i + 1)` has AT MOST ONE neighbor in `bfsLayer G Γ r i`!
  have huniq_parent : ∀ i < s, ∀ y ∈ bfsLayer G Γ r (i + 1),
      (bfsLayer G Γ r i |>.filter (G.Adj y)).card ≤ 1 := by
    intro i hi y hy
    refine Finset.card_le_one.mpr (fun x₁ h1 x₂ h2 => ?_)
    by_contra hne
    have hx₁ : x₁ ∈ bfsLayer G Γ r i := (Finset.mem_filter.mp h1).1
    have hx₂ : x₂ ∈ bfsLayer G Γ r i := (Finset.mem_filter.mp h2).1
    have hyx₁ : G.Adj y x₁ := (Finset.mem_filter.mp h1).2
    have hyx₂ : G.Adj y x₂ := (Finset.mem_filter.mp h2).2
    obtain ⟨P₁, h1len, h1w, h1lay, h1end⟩ := bfsLayer_exists_path G Γ r i x₁ hx₁
    obtain ⟨P₂, h2len, h2w, h2lay, h2end⟩ := bfsLayer_exists_path G Γ r i x₂ hx₂
    -- Append `y` to `P₁`: now `P₁' = P₁ ++ [y]` (length `i + 2`) and `P₂` (length `i + 1`) have adjacent endpoints!
    let P₁' := P₁ ++ [y]
    have h1'len : P₁'.length = (i + 1) + 1 := by simp [P₁', h1len]
    have h1'w : IsWalkList G P₁' := isWalkList_append h1w (fun _ h => by simp at h)
      (fun _ _ => by simp only [h1len, Nat.add_sub_cancel]; rw [h1end]; exact hyx₁.symm)
    have h1'lay : ∀ t (ht : t < (i + 1) + 1), P₁'[t]'(by omega) ∈ bfsLayer G Γ r t := by
      intro t ht
      by_cases hlt : t < i + 1
      · dsimp only [P₁']; rw [List.getElem_append_left (by omega)]; exact h1lay t hlt
      · have heq : t = i + 1 := by omega
        subst heq; dsimp only [P₁']; rw [List.getElem_append_right (by omega)]
        simp [h1len]; exact hy
    have h1'end : P₁'[i + 1]'(by omega) = y := by
      dsimp only [P₁']; rw [List.getElem_append_right (by omega)]; simp [h1len]
    have h1'prev : P₁'[i]'(by omega) = x₁ := by
      dsimp only [P₁']; rw [List.getElem_append_left (by omega)]; exact h1end
    obtain ⟨C, hCcyc, hClen⟩ := bfs_two_paths_cycle G Γ r h1'len h2len h1'w h2w h1'lay h2lay
      (by rw [h1'end, h2end]; exact hyx₂) (fun h => by omega) (fun _ => by rw [h1'prev, h2end]; exact hne)
    have hgt := hgirth C hCcyc
    omega
  -- Layer size lower bound: for `1 ≤ i ≤ s`, `(d + 1) * d ^ (i - 1) ≤ (bfsLayer G Γ r i).card`!
  have hlayer_card : ∀ i, 1 ≤ i → i ≤ s → (d + 1) * d ^ (i - 1) ≤ (bfsLayer G Γ r i).card := by
    intro i hi1 his
    induction i, hi1 using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      have heq : bfsLayer G Γ r 1 = Γ.filter (G.Adj r) := by
        rw [bfsLayer_succ, show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.singleton_biUnion,
          bfsLayer_zero]
        ext y; simp only [mem_filter, mem_sdiff, mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨⟨hyΓ, _⟩, hry⟩; exact ⟨hyΓ, hry⟩
        · rintro ⟨hyΓ, hry⟩; exact ⟨⟨hyΓ, fun h => by rw [h] at hry; exact G.loopless.irrefl r hry⟩, hry⟩
      rw [heq]; exact hmin r hr
    | succ i' hi' ih =>
      -- Double-count edges between `L i'` and `L (i' + 1)`!
      have heach_fwd : ∀ x ∈ bfsLayer G Γ r i', d ≤ (bfsLayer G Γ r (i' + 1) |>.filter (G.Adj x)).card := by
        intro x hx
        have hxΓ : x ∈ Γ := bfsLayer_sub G hr i' hx
        -- Partition `Γ.filter (G.Adj x)` into neighbors in `L (i' - 1)` and neighbors in `L (i' + 1)`!
        have hsub_u : Γ.filter (G.Adj x) ⊆
            (bfsLayer G Γ r (i' - 1)).filter (G.Adj x) ∪ (bfsLayer G Γ r (i' + 1)).filter (G.Adj x) := by
          intro y hy
          obtain ⟨hyΓ, hxy⟩ := Finset.mem_filter.mp hy
          by_cases hyprev : y ∈ (Finset.range (i' + 1)).biUnion (bfsLayer G Γ r)
          · obtain ⟨t, ht, hyt⟩ := Finset.mem_biUnion.mp hyprev
            have ht_lt : t < i' + 1 := Finset.mem_range.mp ht
            by_cases ht_eq : t = i'
            · subst ht_eq; exact absurd hxy (hno_intra t (by omega) x hx y hyt)
            · by_cases ht_prev : t = i' - 1
              · subst ht_prev; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyt, hxy⟩)
              · exact absurd hxy.symm (bfsLayer_no_jump G (by omega : t + 2 ≤ i') hyt hx)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxy⟩)
            rw [bfsLayer_succ]
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyΓ, hyprev⟩, x, hx, hxy⟩
        have h1 := (hmin x hxΓ).trans ((Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _))
        have h2 : ((bfsLayer G Γ r (i' - 1)).filter (G.Adj x)).card ≤ 1 := by
          have := huniq_parent (i' - 1) (by omega) x (by rwa [show i' - 1 + 1 = i' by omega])
          exact this
        omega
      have hdouble : d * (bfsLayer G Γ r i').card ≤ (bfsLayer G Γ r (i' + 1)).card := by
        calc d * (bfsLayer G Γ r i').card
            = ∑ _x ∈ bfsLayer G Γ r i', d := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ x ∈ bfsLayer G Γ r i', ((bfsLayer G Γ r (i' + 1)).filter (G.Adj x)).card :=
              Finset.sum_le_sum heach_fwd
          _ = ∑ y ∈ bfsLayer G Γ r (i' + 1), ((bfsLayer G Γ r i').filter (G.Adj y)).card := by
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
              simp [G.adj_comm]
          _ ≤ ∑ _y ∈ bfsLayer G Γ r (i' + 1), 1 :=
              Finset.sum_le_sum (fun y hy => huniq_parent i' (by omega) y hy)
          _ = (bfsLayer G Γ r (i' + 1)).card := by simp
      have hprev := ih (by omega)
      have hpow : (d + 1) * d ^ (i' + 1 - 1) = d * ((d + 1) * d ^ (i' - 1)) := by
        rw [show i' + 1 - 1 = (i' - 1) + 1 by omega, pow_succ]; ring
      rw [hpow]
      exact (Nat.mul_le_mul_left d hprev).trans hdouble
  -- `L 0` and `L s` are disjoint subsets of `Γ`, so `|Γ| ≥ 1 + (d + 1) * d^(s - 1) > d^s`!
  have hsub : bfsLayer G Γ r 0 ∪ bfsLayer G Γ r s ⊆ Γ :=
    Finset.union_subset (bfsLayer_sub G hr 0) (bfsLayer_sub G hr s)
  have hdisj : Disjoint (bfsLayer G Γ r 0) (bfsLayer G Γ r s) := bfsLayer_disjoint G Γ r (by omega)
  have hcard_ge : 1 + (d + 1) * d ^ (s - 1) ≤ Γ.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h0 : (bfsLayer G Γ r 0).card = 1 := by rw [bfsLayer_zero]; simp
    have hs_c := hlayer_card s hs (le_refl s)
    omega
  have hpow : d ^ s = d * d ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    ring
  have hpos : 1 ≤ d ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- **Sudakov–Verstraëte Lemma 2.1:** If `G` has girth `> 2s` and `Γ` has minimum degree `≥ 6(d + 1)`
(`d ≥ 1, s ≥ 1`), then every nonempty `X ⊆ Γ` with `3 * |X| ≤ d ^ s` has `|∂_Γ X| > 2 * |X|`. -/
private lemma lemma_2_1_expansion (G : SimpleGraph V) [DecidableRel G.Adj] {s d : ℕ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hgirth : GirthGt G (2 * s))
    {Γ : Finset V} (hmin : ∀ v ∈ Γ, 6 * (d + 1) ≤ degIn G Γ v)
    {X : Finset V} (hXsub : X ⊆ Γ) (hXne : X.Nonempty) (hXsz : 3 * X.card ≤ d ^ s) :
    2 * X.card < (extBdry G Γ X).card := by
  by_contra hle
  push Not at hle
  let Y := X ∪ extBdry G Γ X
  have hYne : Y.Nonempty := hXne.mono Finset.subset_union_left
  have hYcard : Y.card ≤ 3 * X.card := by
    have h1 : Y.card ≤ X.card + (extBdry G Γ X).card := Finset.card_union_le X (extBdry G Γ X)
    omega
  have hYe : (d + 1) * Y.card ≤ numEdges G Y := by
    have hsum := sum_degIn_le_two_mul_numEdges_union G hXsub
    have hlow : 6 * (d + 1) * X.card ≤ ∑ x ∈ X, degIn G Γ x := by
      calc 6 * (d + 1) * X.card = ∑ _x ∈ X, 6 * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ x ∈ X, degIn G Γ x := Finset.sum_le_sum (fun x hx => hmin x (hXsub hx))
    have hY3 : 2 * (d + 1) * Y.card ≤ 6 * (d + 1) * X.card := by nlinarith
    have h2Y : 2 * ((d + 1) * Y.card) ≤ 2 * numEdges G Y := by
      calc 2 * ((d + 1) * Y.card) = 2 * (d + 1) * Y.card := by ring
        _ ≤ 6 * (d + 1) * X.card := hY3
        _ ≤ ∑ x ∈ X, degIn G Γ x := hlow
        _ ≤ 2 * numEdges G Y := hsum
    omega
  obtain ⟨Γ', hΓ'sub, hΓ'ne, hΓ'min⟩ := exists_minDeg_core G (by omega : 1 ≤ d + 1) hYne hYe
  have hmoore := moore_bound_girth G hs hd hgirth hΓ'ne (fun v hv => by have := hΓ'min v hv; omega)
  have hleY : Γ'.card ≤ Y.card := Finset.card_le_card hΓ'sub
  omega

end MooreAndExpansion

/-! ## Section 3: Pósa's Rotation-Extension Lemma -/

section PosaLemma

variable {V : Type*} [DecidableEq V]

/-- A simple path in `G` contained in vertex set `Γ`. -/
private def SimplePath (G : SimpleGraph V) (Γ : Finset V) (P : List V) : Prop :=
  0 < P.length ∧ P.Nodup ∧ (∀ v ∈ P, v ∈ Γ) ∧ IsWalkList G P

/-- Two vertices `{u, v}` appear consecutively (in either order) in list `P`. -/
private def ConsecIn (P : List V) (u v : V) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < P.length),
    (P[i]'(by omega) = u ∧ P[i + 1]'hi = v) ∨ (P[i]'(by omega) = v ∧ P[i + 1]'hi = u)

/-- Pósa rotation of `P` at index `j`: keeps `P[0 .. j]` and reverses `P[j + 1 .. L - 1]`. -/
private def posaRotate (P : List V) (j : ℕ) : List V :=
  P.take (j + 1) ++ (P.drop (j + 1)).reverse

omit [DecidableEq V] in
private lemma posaRotate_length (P : List V) (j : ℕ) : (posaRotate P j).length = P.length := by
  unfold posaRotate
  rw [List.length_append, List.length_reverse, List.length_take, List.length_drop]
  omega

omit [DecidableEq V] in
private lemma posaRotate_perm (P : List V) (j : ℕ) : (posaRotate P j).Perm P := by
  unfold posaRotate
  have h1 : (P.take (j + 1) ++ (P.drop (j + 1)).reverse).Perm (P.take (j + 1) ++ P.drop (j + 1)) :=
    List.Perm.append_left _ (List.reverse_perm _)
  rwa [List.take_append_drop] at h1

omit [DecidableEq V] in
private lemma posaRotate_get_last {P : List V} {j : ℕ} (hj : j + 1 < P.length) :
    (posaRotate P j)[(posaRotate P j).length - 1]'(by rw [posaRotate_length]; omega) = P[j + 1]'hj := by
  have hlen : (posaRotate P j).length = P.length := posaRotate_length P j
  have htake_len : (P.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (P.drop (j + 1)).length = P.length - (j + 1) := List.length_drop
  change (P.take (j + 1) ++ (P.drop (j + 1)).reverse)[(posaRotate P j).length - 1]'(by
    rw [List.length_append, List.length_reverse, htake_len, hdrop_len, hlen]; omega) = P[j + 1]'hj
  rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_drop]
  congr 1; omega

omit [DecidableEq V] in
private lemma posaRotate_simplePath {G : SimpleGraph V} {Γ : Finset V} {P : List V}
    (hP : SimplePath G Γ P) {j : ℕ} (hj : j + 1 < P.length)
    (hadj : G.Adj (P[P.length - 1]'(by omega)) (P[j]'(by omega))) :
    SimplePath G Γ (posaRotate P j) := by
  have hperm := posaRotate_perm P j
  have hlen := posaRotate_length P j
  refine ⟨by omega, hperm.nodup_iff.mpr hP.2.1, fun v hv => hP.2.2.1 v (hperm.mem_iff.mp hv), ?_⟩
  unfold posaRotate
  have htake_len : (P.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (P.drop (j + 1)).length = P.length - (j + 1) := List.length_drop
  refine isWalkList_append (fun i hi => ?_) (isWalkList_reverse (fun i hi => ?_)) (fun _ _ => ?_)
  · rw [List.getElem_take, List.getElem_take]; exact hP.2.2.2 i (by omega)
  · rw [List.getElem_drop, List.getElem_drop]; convert hP.2.2.2 (j + 1 + i) (by omega) using 2
  · rw [List.getElem_take, List.getElem_reverse, List.getElem_drop]
    have ha1 : (P.take (j + 1)).length - 1 = j := by omega
    have ha2 : j + 1 + ((P.drop (j + 1)).length - 1 - 0) = P.length - 1 := by omega
    simp only [ha1, ha2]; exact hadj.symm

omit [DecidableEq V] in
/-- Every consecutive pair `{u, v}` of `P` OTHER than `{P[j], P[j + 1]}` remains consecutive in `posaRotate P j`. -/
private lemma posaRotate_preserves_consec {P : List V} {j : ℕ} (hj : j + 1 < P.length)
    {u v : V} (huv : ConsecIn P u v)
    (hne1 : u ≠ P[j + 1]'hj) (hne2 : v ≠ P[j + 1]'hj) :
    ConsecIn (posaRotate P j) u v := by
  obtain ⟨i, hi, hcase⟩ := huv
  have hne_ij : i ≠ j := by
    intro heq; subst heq
    rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hne2 h2.symm
    · exact hne1 h2.symm
  have htake_len : (P.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (P.drop (j + 1)).length = P.length - (j + 1) := List.length_drop
  have hlen := posaRotate_length P j
  by_cases hlt : i < j
  · refine ⟨i, by omega, ?_⟩
    unfold posaRotate
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, List.getElem_take]
    exact hcase
  · -- `j + 1 ≤ i`, so `i, i + 1` both lie in `P.drop (j + 1)` and appear reversed in `posaRotate P j`!
    let k := P.length - 1 - (i + 1)
    refine ⟨j + 1 + k, by omega, ?_⟩
    unfold posaRotate
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_reverse, List.getElem_reverse, List.getElem_drop, List.getElem_drop]
    have ha1 : j + 1 + ((P.drop (j + 1)).length - 1 - (j + 1 + k - (P.take (j + 1)).length)) = i + 1 := by omega
    have ha2 : j + 1 + ((P.drop (j + 1)).length - 1 - (j + 1 + k + 1 - (P.take (j + 1)).length)) = i := by omega
    simp only [ha1, ha2]
    exact hcase.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)

/-- Inductive closure of Pósa rotations starting from `P₀`. -/
private inductive PosaReach (G : SimpleGraph V) (P₀ : List V) : List V → Prop
  | base : PosaReach G P₀ P₀
  | rot {P : List V} (h : PosaReach G P₀ P) (j : ℕ) (hj : j + 1 < P.length)
      (hadj : G.Adj (P[P.length - 1]'(by omega)) (P[j]'(by omega))) :
      PosaReach G P₀ (posaRotate P j)

omit [DecidableEq V] in
private lemma posaReach_props {G : SimpleGraph V} {Γ : Finset V} {P₀ : List V}
    (hP₀ : SimplePath G Γ P₀) {P : List V} (hR : PosaReach G P₀ P) :
    SimplePath G Γ P ∧ P.Perm P₀ ∧ P.length = P₀.length := by
  induction hR with
  | base => exact ⟨hP₀, List.Perm.refl _, rfl⟩
  | rot _ j hj hadj ih =>
    exact ⟨posaRotate_simplePath ih.1 hj hadj, (posaRotate_perm _ j).trans ih.2.1,
      (posaRotate_length _ j).trans ih.2.2⟩

omit [DecidableEq V] in
private lemma posaReach_head {G : SimpleGraph V} {P₀ : List V} (hpos : 0 < P₀.length)
    {P : List V} (hR : PosaReach G P₀ P) :
    P[0]'(by
      induction hR with
      | base => exact hpos
      | rot _ j _ _ ih => rw [posaRotate_length]; exact ih) = P₀[0]'hpos := by
  have hlen_eq : ∀ Q, PosaReach G P₀ Q → Q.length = P₀.length := by
    intro Q hQ
    induction hQ with
    | base => rfl
    | rot _ _ _ _ ih' => exact (posaRotate_length _ _).trans ih'
  induction hR with
  | base => rfl
  | @rot P' h j hj _ ih =>
    have hPpos : 0 < P'.length := by rw [hlen_eq P' h]; exact hpos
    have htake_pos : 0 < (P'.take (j + 1)).length := by rw [List.length_take]; omega
    unfold posaRotate
    rw [List.getElem_append_left htake_pos, List.getElem_take]
    exact ih

/-- **Pósa's Rotation-Extension Lemma:** If `Γ` is nonempty and `|∂_Γ X| > 2 |X|` for every
nonempty `X ⊆ Γ` of size `≤ m`, then `Γ` contains a simple path on at least `3m + 1` vertices. -/
private lemma posa_long_path (G : SimpleGraph V) [DecidableRel G.Adj] {Γ : Finset V} (hΓne : Γ.Nonempty)
    {m : ℕ} (hexp : ∀ X ⊆ Γ, X.Nonempty → X.card ≤ m → 2 * X.card < (extBdry G Γ X).card) :
    ∃ P : List V, SimplePath G Γ P ∧ 3 * m + 1 ≤ P.length := by
  classical
  -- Existence of a maximum-length simple path in `Γ`!
  have hex_len : ∃ L, (∃ P : List V, SimplePath G Γ P ∧ P.length = L) ∧
      ∀ Q : List V, SimplePath G Γ Q → Q.length ≤ L := by
    let lens := (Finset.range (Γ.card + 1)).filter (fun L => ∃ P : List V, SimplePath G Γ P ∧ P.length = L)
    have h1in : 1 ∈ lens := by
      obtain ⟨v, hv⟩ := hΓne
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.card_pos.mpr ⟨v, hv⟩; omega),
        [v], ⟨by simp, List.nodup_singleton v, fun u hu => by simp at hu; rwa [hu],
        fun i hi => by simp at hi⟩, rfl⟩
    let Lmax := lens.max' ⟨1, h1in⟩
    refine ⟨Lmax, (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1in⟩)).2, fun Q hQ => ?_⟩
    have hQle : Q.length ≤ Γ.card := by
      rw [← List.toFinset_card_of_nodup hQ.2.1]
      exact Finset.card_le_card (fun u hu => hQ.2.2.1 u (List.mem_toFinset.mp hu))
    exact Finset.le_max' lens Q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Q, hQ, rfl⟩)
  obtain ⟨L, ⟨P₀, hP₀, hL⟩, hLmax⟩ := hex_len
  -- If `m = 0`, `1 ≤ P₀.length` suffices!
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨P₀, hP₀, by have := hP₀.1; omega⟩
  -- Define `S_end`: set of all endpoints of Pósa-reachable paths from `P₀`!
  let S_end : Finset V := Γ.filter (fun x =>
    ∃ P : List V, PosaReach G P₀ P ∧ ∃ hpos : 0 < P.length, P[P.length - 1]'(by omega) = x)
  have hS_sub_P0 : S_end ⊆ P₀.toFinset := by
    intro x hx
    obtain ⟨P, hR, hpos, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact List.mem_toFinset.mpr ((posaReach_props hP₀ hR).2.1.mem_iff.mp (List.getElem_mem _))
  have hS_ne : S_end.Nonempty := by
    refine ⟨P₀[P₀.length - 1]'(by have := hP₀.1; omega), Finset.mem_filter.mpr
      ⟨hP₀.2.2.1 _ (List.getElem_mem _), P₀, PosaReach.base, hP₀.1, rfl⟩⟩
  -- Every neighbor in `Γ` of any `x ∈ S_end` lies in `P₀` (by maximality of `L`)!
  have hnbr_in_P0 : ∀ x ∈ S_end, ∀ y ∈ Γ, G.Adj x y → y ∈ P₀ := by
    intro x hx y hyΓ hxy
    obtain ⟨P, hR, hpos, rfl⟩ := (Finset.mem_filter.mp hx).2
    have hP := posaReach_props hP₀ hR
    by_contra hyn
    have hynP : y ∉ P := fun h => hyn (hP.2.1.mem_iff.mp h)
    have hP' : SimplePath G Γ (P ++ [y]) := by
      refine ⟨by simp, ?_, fun u hu => ?_, isWalkList_append hP.1.2.2.2 (fun _ h => by simp at h) (fun _ _ => hxy)⟩
      · rw [List.nodup_append]; exact ⟨hP.1.2.1, List.nodup_singleton y, fun a ha b hb => by
          simp at hb; subst hb; intro h; exact hynP (h ▸ ha)⟩
      · rcases List.mem_append.mp hu with h | h
        · exact hP.1.2.2.1 u h
        · simp at h; rwa [h]
    have hbad := hLmax (P ++ [y]) hP'
    simp only [List.length_append, List.length_singleton, hP.2.2, hL] at hbad; omega
  -- Broken-edge invariant: if `u, v ∉ S_end` and `ConsecIn P₀ u v`, then `ConsecIn P u v` for all reachable `P`!
  have hbroken : ∀ P, PosaReach G P₀ P → ∀ u v, u ∉ S_end → v ∉ S_end → ConsecIn P₀ u v → ConsecIn P u v := by
    intro P hR
    induction hR with
    | base => intro _ _ _ _ h; exact h
    | @rot P' hR' j hj hadj ih =>
      intro u v hu hv hcon
      have hP' := posaReach_props hP₀ hR'
      have hnew_end : P'[j + 1]'hj ∈ S_end := by
        refine Finset.mem_filter.mpr ⟨hP'.1.2.2.1 _ (List.getElem_mem _), posaRotate P' j,
          PosaReach.rot hR' j hj hadj, by rw [posaRotate_length]; omega, posaRotate_get_last hj⟩
      exact posaRotate_preserves_consec hj (ih u v hu hv hcon) (fun h => hu (h ▸ hnew_end))
        (fun h => hv (h ▸ hnew_end))
  -- Every `y ∈ extBdry G Γ S_end` is consecutive in `P₀` with some `z ∈ S_end`!
  have hbdry_sub : extBdry G Γ S_end ⊆
      P₀.toFinset.filter (fun y => ∃ z ∈ S_end, ConsecIn P₀ y z) := by
    intro y hy
    obtain ⟨hyS, x, hxS, hxy⟩ := Finset.mem_filter.mp hy
    have hyΓ : y ∈ Γ := (Finset.mem_sdiff.mp hyS).1
    have hynS : y ∉ S_end := (Finset.mem_sdiff.mp hyS).2
    have hyP0 : y ∈ P₀ := hnbr_in_P0 x hxS y hyΓ hxy
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyP0, ?_⟩
    obtain ⟨P, hR, hpos, rfl⟩ := (Finset.mem_filter.mp hxS).2
    have hP := posaReach_props hP₀ hR
    have hyP : y ∈ P := hP.2.1.symm.mem_iff.mp hyP0
    obtain ⟨j, hjP, hj_eq⟩ := List.getElem_of_mem hyP
    have hj_lt : j + 1 < P.length := by
      by_contra hge
      have heq : j = P.length - 1 := by omega
      subst heq; exact G.loopless.irrefl _ (hj_eq ▸ hxy)
    have hnext_in_S : P[j + 1]'hj_lt ∈ S_end := by
      refine Finset.mem_filter.mpr ⟨hP.1.2.2.1 _ (List.getElem_mem _), posaRotate P j,
        PosaReach.rot hR j hj_lt (hj_eq ▸ hxy), by rw [posaRotate_length]; omega, posaRotate_get_last hj_lt⟩
    -- Locate `y` in `P₀`:
    obtain ⟨i, hiP0, hi_eq⟩ := List.getElem_of_mem hyP0
    have hi_lt : i + 1 < P₀.length := by
      by_contra hge
      have heq : i = P₀.length - 1 := by omega
      subst heq
      exact hynS (Finset.mem_filter.mpr ⟨hyΓ, P₀, PosaReach.base, hP₀.1, hi_eq⟩)
    by_contra hno_nb
    push Not at hno_nb
    -- Then `P₀[i + 1] ∉ S_end` (and if `i > 0`, `P₀[i - 1] ∉ S_end`)!
    have h1_not : P₀[i + 1]'hi_lt ∉ S_end := fun h =>
      hno_nb _ h ⟨i, hi_lt, Or.inl ⟨hi_eq, rfl⟩⟩
    have hcon1 : ConsecIn P y (P₀[i + 1]'hi_lt) :=
      hbroken P hR y (P₀[i + 1]'hi_lt) hynS h1_not ⟨i, hi_lt, Or.inl ⟨hi_eq, rfl⟩⟩
    -- Extract index of `P₀[i + 1]` in `P` (must be `j - 1` or `j + 1`)!
    have h_nbr_P : ∀ w, ConsecIn P y w →
        (∃ (h : 0 < j), P[j - 1]'(by omega) = w) ∨ P[j + 1]'hj_lt = w := by
      intro w ⟨r, hr, hcase⟩
      rcases hcase with ⟨hry, hrw⟩ | ⟨hrw, hry⟩
      · have hreq : r = j := (List.Nodup.getElem_inj_iff hP.1.2.1).mp (hry.trans hj_eq.symm)
        subst hreq; exact Or.inr hrw
      · have hreq : r + 1 = j := (List.Nodup.getElem_inj_iff hP.1.2.1).mp (hry.trans hj_eq.symm)
        exact Or.inl ⟨by omega, by convert hrw using 2; omega⟩
    by_cases hi0 : i = 0
    · -- `y = P₀[0] = P[0]`, so `j = 0`, forcing `P[1] = P₀[1]` ⇒ `P₀[1] ∈ S_end`, contradiction!
      have hj0 : j = 0 := by
        have hhead := posaReach_head hP₀.1 hR
        have h0eq : P₀[0]'hP₀.1 = y := by subst hi0; exact hi_eq
        have hjeq : P[j]'hjP = P[0]'hP.1.1 := by rw [hj_eq, ← h0eq, hhead]
        exact (List.Nodup.getElem_inj_iff hP.1.2.1).mp hjeq
      rcases h_nbr_P _ hcon1 with ⟨hpos, _⟩ | heq
      · omega
      · exact h1_not (heq ▸ hnext_in_S)
    · -- `i > 0`: BOTH `P₀[i - 1]` and `P₀[i + 1]` are distinct `P`-neighbors of `y = P[j]`,
      -- so one of them MUST equal `P[j + 1] ∈ S_end`!
      have h0_not : P₀[i - 1]'(by omega) ∉ S_end := fun h =>
        hno_nb _ h ⟨i - 1, by omega, Or.inr ⟨rfl, by convert hi_eq using 2; omega⟩⟩
      have hcon0 : ConsecIn P y (P₀[i - 1]'(by omega)) :=
        hbroken P hR y (P₀[i - 1]'(by omega)) hynS h0_not
          ⟨i - 1, by omega, Or.inr ⟨rfl, by convert hi_eq using 2; omega⟩⟩
      have hne01 : P₀[i - 1]'(by omega) ≠ P₀[i + 1]'hi_lt := by
        intro heq
        have hidx : i - 1 = i + 1 := (List.Nodup.getElem_inj_iff hP₀.2.1).mp heq
        omega
      rcases h_nbr_P _ hcon0 with ⟨_, h0m⟩ | h0p
      · rcases h_nbr_P _ hcon1 with ⟨_, h1m⟩ | h1p
        · exact hne01 (h0m.symm.trans h1m)
        · exact h1_not (h1p ▸ hnext_in_S)
      · exact h0_not (h0p ▸ hnext_in_S)
  -- Count `|P₀.filter (∃ z ∈ S_end, ConsecIn P₀ y z)| ≤ 2 * |S_end|`!
  have hbdry_le : (extBdry G Γ S_end).card ≤ 2 * S_end.card := by
    have hsub2 : P₀.toFinset.filter (fun y => ∃ z ∈ S_end, ConsecIn P₀ y z) ⊆
        S_end.biUnion (fun z => P₀.toFinset.filter (fun y => ConsecIn P₀ y z)) := by
      intro y hy
      obtain ⟨hyP, z, hzS, hcon⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨hyP, hcon⟩⟩
    have h2each : ∀ z ∈ S_end, (P₀.toFinset.filter (fun y => ConsecIn P₀ y z)).card ≤ 2 := by
      intro z hz
      have hzP : z ∈ P₀ := List.mem_toFinset.mp (hS_sub_P0 hz)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzP
      let nbrs : Finset V :=
        (if hk0 : 0 < k then {P₀[k - 1]'(by omega)} else ∅) ∪
        (if hk1 : k + 1 < P₀.length then {P₀[k + 1]'hk1} else ∅)
      have hsub_n : P₀.toFinset.filter (fun y => ConsecIn P₀ y (P₀[k]'hk)) ⊆ nbrs := by
        intro y hy
        obtain ⟨_, i, hi, hcase⟩ := Finset.mem_filter.mp hy
        have hinj := List.nodup_iff_injective_getElem.mp hP₀.2.1
        dsimp only [nbrs]
        rcases hcase with ⟨hiy, hik⟩ | ⟨hik, hiy⟩
        · have heq : i + 1 = k := congrArg Fin.val (@hinj ⟨i + 1, hi⟩ ⟨k, hk⟩ hik)
          refine Finset.mem_union_left _ ?_
          rw [dite_eq_left (by omega), Finset.mem_singleton]
          rw [← hiy]; congr 1; omega
        · have heq : i = k := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨k, hk⟩ hik)
          refine Finset.mem_union_right _ ?_
          rw [dite_eq_left (by omega), Finset.mem_singleton]
          rw [← hiy]; congr 1; omega
      have hnc : nbrs.card ≤ 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 : (if hk0 : 0 < k then ({P₀[k - 1]'(by omega)} : Finset V) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h2 : (if hk1 : k + 1 < P₀.length then ({P₀[k + 1]'hk1} : Finset V) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      exact (Finset.card_le_card hsub_n).trans hnc
    calc (extBdry G Γ S_end).card
        ≤ (S_end.biUnion (fun z => P₀.toFinset.filter (fun y => ConsecIn P₀ y z))).card :=
          Finset.card_le_card (hbdry_sub.trans hsub2)
      _ ≤ ∑ z ∈ S_end, (P₀.toFinset.filter (fun y => ConsecIn P₀ y z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ S_end, 2 := Finset.sum_le_sum h2each
      _ = 2 * S_end.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  -- Hence `m < S_end.card`! Take `X ⊆ S_end` of size `m`, then `X ∪ extBdry G Γ X ⊆ P₀.toFinset`!
  have hS_gt : m < S_end.card := by
    by_contra hle; push Not at hle
    have := hexp S_end (Finset.filter_subset _ _) hS_ne hle
    omega
  obtain ⟨X, hXS, hXcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ S_end.card)
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hXexp := hexp X (hXS.trans (Finset.filter_subset _ _)) hXne (by omega)
  have hXU_sub : X ∪ extBdry G Γ X ⊆ P₀.toFinset := by
    refine Finset.union_subset (hXS.trans hS_sub_P0) (fun y hy => ?_)
    obtain ⟨hyS, x, hxX, hxy⟩ := Finset.mem_filter.mp hy
    exact List.mem_toFinset.mpr (hnbr_in_P0 x (hXS hxX) y (Finset.mem_sdiff.mp hyS).1 hxy)
  have hXdisj : Disjoint X (extBdry G Γ X) :=
    Finset.disjoint_of_subset_right ((Finset.filter_subset _ _)) disjoint_sdiff_self_right
  have hP0_card := Finset.card_le_card hXU_sub
  rw [Finset.card_union_of_disjoint hXdisj, List.toFinset_card_of_nodup hP₀.2.1] at hP0_card
  exact ⟨P₀, hP₀, by omega⟩

end PosaLemma

/-! ## Section 4: BFS Tree Ancestors and Sudakov–Verstraëte Theorem 2.2 -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nonempty finite graph with minimum degree `≥ 2` contains a simple cycle. -/
private lemma exists_cycle_of_minDeg2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hVne : Nonempty V) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ L : List V, SimpleCycle G L := by
  classical
  let lens := (Finset.range (Fintype.card V + 1)).filter
    (fun L => ∃ P : List V, SimplePath G Finset.univ P ∧ P.length = L)
  have h1in : 1 ∈ lens := by
    obtain ⟨v⟩ := hVne
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega),
      [v], ⟨by simp, List.nodup_singleton v, fun _ _ => Finset.mem_univ _, fun _ h => by simp at h⟩, rfl⟩
  let Lmax := lens.max' ⟨1, h1in⟩
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1in⟩)).2
  have hLmax : ∀ Q : List V, SimplePath G Finset.univ Q → Q.length ≤ P.length := by
    intro Q hQ
    have hQle : Q.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hQ.2.1]; exact Finset.card_le_univ _
    have := Finset.le_max' lens Q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Q, hQ, rfl⟩)
    omega
  let x := P[P.length - 1]'(by have := hP.1; omega)
  have hnbr_in : ∀ y, G.Adj x y → y ∈ P := by
    intro y hxy; by_contra hyn
    have hP' : SimplePath G Finset.univ (P ++ [y]) := by
      refine ⟨by simp, ?_, fun _ _ => Finset.mem_univ _,
        isWalkList_append hP.2.2.2 (fun _ h => by simp at h) (fun _ _ => hxy)⟩
      rw [List.nodup_append]; exact ⟨hP.2.1, List.nodup_singleton y, fun a ha b hb => by
        simp at hb; subst hb; intro h; exact hyn (h ▸ ha)⟩
    have := hLmax (P ++ [y]) hP'; simp at this
  have hge2 : 2 ≤ (G.neighborFinset x).card := hmin x
  have hPge2 : 2 ≤ P.length := by
    have hsub : G.neighborFinset x ⊆ P.toFinset := fun y hy =>
      List.mem_toFinset.mpr (hnbr_in y ((G.mem_neighborFinset x y).mp hy))
    have := (hge2.trans (Finset.card_le_card hsub))
    rw [List.toFinset_card_of_nodup hP.2.1] at this; omega
  -- `x` has a neighbor `y` in `P` other than `P[P.length - 2]`!
  obtain ⟨y, hyN, hy_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset x).card)
    (P[P.length - 2]'(by omega))
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
  obtain ⟨j, hjP, hj_eq⟩ := List.getElem_of_mem (hnbr_in y hxy)
  have hj_lt : j + 2 < P.length := by
    have hne1 : j ≠ P.length - 1 := fun h => by
      have hxy' : x = y := by rw [← hj_eq]; dsimp only [x]; congr 1; exact h.symm
      exact G.loopless.irrefl x (hxy' ▸ hxy)
    have hne2 : j ≠ P.length - 2 := fun h => hy_ne (by rw [← hj_eq]; congr 1)
    omega
  let C := P.drop j
  have hClen : C.length = P.length - j := List.length_drop
  refine ⟨C, by omega, hP.2.1.sublist (List.drop_sublist j P), fun i hi => ?_, fun hpos => ?_⟩
  · dsimp only [C]; rw [List.getElem_drop, List.getElem_drop]
    convert hP.2.2.2 (j + i) (by omega) using 2
  · dsimp only [C]; rw [List.getElem_drop, List.getElem_drop]
    have ha1 : P[j + (C.length - 1)]'(by omega) = x := by
      dsimp only [x]; congr 1; omega
    have ha2 : P[j + 0]'(by omega) = y := by simpa using hj_eq
    rw [ha1, ha2]; exact hxy

/-- **Sudakov–Verstraëte Theorem 2.2 (2008, *Combinatorica*, `arXiv:0707.2117`):**
Every nonempty finite graph `G` with girth `> 2s` (`s ≥ 1`) and average degree at least `48(d + 1)`
(i.e. `24 * (d + 1) * |V| ≤ e(G)`, `d ≥ 1`) contains at least `d ^ s / 16` distinct cycle lengths
(written cleanly as `d ^ s ≤ 16 * (cycleLengths G).card`). -/
theorem sudakov_verstraete_theorem_2_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hVne : Nonempty V) (hgirth : GirthGt G (2 * s))
    (he : 24 * (d + 1) * Fintype.card V ≤ G.edgeFinset.card) :
    d ^ s ≤ 16 * (cycleLengths G).card := by
  classical
  -- Small case `d ^ s ≤ 16`: any nonempty graph with `e(G) ≥ 24(d+1)|V|` has a 2-core, hence a cycle!
  by_cases hsmall : d ^ s ≤ 16
  · have hUe : 2 * (Finset.univ : Finset V).card ≤ numEdges G Finset.univ := by
      rw [Finset.card_univ, numEdges_univ]; nlinarith
    obtain ⟨Γ, _, hΓne, hΓdeg⟩ := exists_minDeg_core G (by omega : 1 ≤ 2)
      (Finset.univ_nonempty_iff.mpr hVne) hUe
    let HΓ : SimpleGraph {x : V // x ∈ Γ} :=
      { Adj := fun a b => G.Adj a.1 b.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩ }
    have : DecidableRel HΓ.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
    obtain ⟨x₀, hx₀⟩ := hΓne
    have hHΓ_min : ∀ a : {x : V // x ∈ Γ}, 2 ≤ HΓ.degree a := by
      intro a
      have hcard : HΓ.degree a = degIn G Γ a.1 := by
        unfold SimpleGraph.degree degIn
        refine Finset.card_bij (fun b _ => b.1)
          (fun b hb => Finset.mem_filter.mpr ⟨b.2, (HΓ.mem_neighborFinset a b).mp hb⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
            (HΓ.mem_neighborFinset a ⟨w, (Finset.mem_filter.mp hw).1⟩).mpr (Finset.mem_filter.mp hw).2, rfl⟩)
      rw [hcard]; have := hΓdeg a.1 a.2; omega
    obtain ⟨L, hLcyc⟩ := exists_cycle_of_minDeg2 HΓ ⟨⟨x₀, hx₀⟩⟩ hHΓ_min
    have hL_G : SimpleCycle G (L.map Subtype.val) := by
      refine ⟨by simpa using hLcyc.1, hLcyc.2.1.map Subtype.val_injective, fun i hi => ?_, fun hpos => ?_⟩
      · simp only [List.length_map] at hi; rw [List.getElem_map, List.getElem_map]; exact hLcyc.2.2.1 i hi
      · simp only [List.length_map] at hpos ⊢; rw [List.getElem_map, List.getElem_map]; exact hLcyc.2.2.2 hpos
    have hmem : (L.map Subtype.val).length ∈ cycleLengths G :=
      mem_cycleLengths_iff.mpr ⟨L.map Subtype.val, hL_G, rfl⟩
    have hpos_c : 1 ≤ (cycleLengths G).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  -- Main case: `17 ≤ d ^ s`!
  push Not at hsmall
  -- Step 1: Max-cut bipartite subgraph `H ≤ G` with `12(d + 1)|V| ≤ e(H)`.
  obtain ⟨A, H, hHdec, hHG, hHiff, hHhalf⟩ := exists_bipartite_half_edges G
  have : DecidableRel H.Adj := hHdec
  have hHe : 12 * (d + 1) * Fintype.card V ≤ H.edgeFinset.card := by
    have h2 : 2 * (12 * (d + 1) * Fintype.card V) ≤ 2 * H.edgeFinset.card := by
      calc 2 * (12 * (d + 1) * Fintype.card V)
          = 24 * (d + 1) * Fintype.card V := by ring
        _ ≤ G.edgeFinset.card := he
        _ ≤ 2 * H.edgeFinset.card := by convert hHhalf
    omega
  -- Step 2: Connected component `F` of `H` with `12(d + 1)|F| ≤ numEdges H F`.
  obtain ⟨F, hFne, hFreach, hFclosed, hFe⟩ := exists_dense_component H hVne hHe
  obtain ⟨r, hrF⟩ := hFne
  -- Step 3: BFS layers `L i := bfsLayer H F r i` partition `F`, and every edge of `H` in `F`
  -- connects `L i` to `L (i + 1)` (because `H` is bipartite!).
  let L := bfsLayer H F r
  have hL_sub : ∀ i, L i ⊆ F := bfsLayer_sub H hrF
  -- Every `v ∈ F` lies in some `L i` with `i < F.card`!
  have hF_cover : F = (Finset.range F.card).biUnion L := by
    ext v; constructor
    · intro hvF
      -- Clean direct induction on walk length from `r`!
      have hwalk_layer : ∀ n (w : V) (p : H.Walk r w), p.length = n →
          ∃ i ≤ n, w ∈ L i := by
        intro n
        induction n with
        | zero =>
          intro w p hp
          cases p with
          | nil => exact ⟨0, le_refl 0, by rw [show L 0 = {r} from bfsLayer_zero H F r]; exact Finset.mem_singleton_self r⟩
          | cons _ _ => simp at hp
        | succ n' ih =>
          intro w p hp
          -- Reverse `p` to peel the last edge!
          have hp_rev : p.reverse.length = n' + 1 := by rw [SimpleGraph.Walk.length_reverse, hp]
          cases hrp : p.reverse with
          | nil => rw [hrp] at hp_rev; simp at hp_rev
          | @cons _ u _ hwu q =>
            have hqlen : q.reverse.length = n' := by
              rw [hrp] at hp_rev; simp at hp_rev; rw [SimpleGraph.Walk.length_reverse]; omega
            obtain ⟨i, hile, huLi⟩ := ih u q.reverse hqlen
            by_cases hwprev : w ∈ (Finset.range (i + 1)).biUnion L
            · obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.mp hwprev
              exact ⟨t, by have := Finset.mem_range.mp ht; omega, hwt⟩
            · have hwF : w ∈ F := hFclosed u (hL_sub i huLi) w hwu.symm
              refine ⟨i + 1, by omega, ?_⟩
              dsimp only [L]
              rw [bfsLayer_succ]
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hwprev⟩, u, huLi, hwu.symm⟩
      obtain ⟨p⟩ := hFreach r hrF v hvF
      obtain ⟨i, _, hvLi⟩ := hwalk_layer p.length v p rfl
      -- Since every layer `L 0, ..., L i` is nonempty (`i < F.card`), `i ∈ range F.card`!
      have hi_lt : i < F.card := by
        have hne_all : ∀ t ≤ i, (L t).Nonempty := by
          intro t ht
          obtain ⟨P, hPlen, _, hPlay, _⟩ := bfsLayer_exists_path H F r i v hvLi
          exact ⟨P[t]'(by omega), hPlay t (by omega)⟩
        have hsub_bi : (Finset.range (i + 1)).biUnion L ⊆ F :=
          Finset.biUnion_subset.mpr (fun t _ => hL_sub t)
        have hcard_bi : i + 1 ≤ ((Finset.range (i + 1)).biUnion L).card := by
          rw [Finset.card_biUnion (fun a _ b _ hab => by
            rcases lt_or_gt_of_ne hab with h | h
            · exact bfsLayer_disjoint H F r h
            · exact (bfsLayer_disjoint H F r h).symm)]
          calc i + 1 = ∑ _t ∈ Finset.range (i + 1), 1 := by simp
            _ ≤ ∑ t ∈ Finset.range (i + 1), (L t).card :=
                Finset.sum_le_sum (fun t ht => Finset.card_pos.mpr (hne_all t (by have := Finset.mem_range.mp ht; omega)))
        have := Finset.card_le_card hsub_bi; omega
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, hvLi⟩
    · intro hv
      obtain ⟨i, _, hvLi⟩ := Finset.mem_biUnion.mp hv
      exact hL_sub i hvLi
  -- Bipartiteness of `H` implies parity of `v ∈ A` is determined by layer parity, so NO intra-layer edges!
  have hL_parity : ∀ i, ∀ v ∈ L i, (v ∈ A ↔ (if Even i then r ∈ A else r ∉ A)) := by
    intro i
    induction i with
    | zero =>
      intro v hv
      have hvr : v = r := Finset.mem_singleton.mp (by rwa [show L 0 = {r} from bfsLayer_zero H F r] at hv)
      rw [hvr]; simp
    | succ i' ih =>
      intro v hv
      dsimp only [L] at hv
      rw [bfsLayer_succ] at hv
      obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp hv).2
      have huA := ih u hu
      have hcross := (hHiff u v).mp huv |>.2
      by_cases he : Even i'
      · have hnot : ¬ Even (i' + 1) := by simp [Nat.even_add_one, he]
        simp only [he, ↓reduceIte, hnot] at huA ⊢
        tauto
      · have hye : Even (i' + 1) := by simp [Nat.even_add_one, he]
        simp only [he, ↓reduceIte, hye] at huA ⊢
        tauto
  have hL_no_intra : ∀ i, ∀ u ∈ L i, ∀ v ∈ L i, ¬ H.Adj u v := by
    intro i u hu v hv huv
    have huA := hL_parity i u hu
    have hvA := hL_parity i v hv
    have hcross := (hHiff u v).mp huv |>.2
    tauto
  -- Step 4: Averaging over consecutive layer pairs `L i ∪ L (i + 1)`:
  -- `∑_{i < F.card} numEdges H (L i ∪ L (i + 1)) ≥ numEdges H F ≥ 12(d + 1)|F| ≥ 6(d + 1) ∑ (|L i| + |L (i + 1)|)`!
  have hL_disj_all : ∀ i j, i ≠ j → Disjoint (L i) (L j) := fun i j hij =>
    (lt_or_gt_of_ne hij).elim (bfsLayer_disjoint H F r) (fun h => (bfsLayer_disjoint H F r h).symm)
  have hsum_L_card : ∑ i ∈ Finset.range F.card, (L i).card = F.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => hL_disj_all a b hab), ← hF_cover]
  have hL_last_empty : L F.card = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    have hvF : v ∈ F := hL_sub F.card hv
    rw [hF_cover] at hvF
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvF
    exact Finset.disjoint_left.mp (bfsLayer_disjoint H F r (Finset.mem_range.mp hi)) hvi hv
  have hsum_pair_card : ∑ i ∈ Finset.range F.card, (L i ∪ L (i + 1)).card ≤ 2 * F.card := by
    have hpt : ∀ i ∈ Finset.range F.card, (L i ∪ L (i + 1)).card = (L i).card + (L (i + 1)).card :=
      fun i _ => Finset.card_union_of_disjoint (hL_disj_all i (i + 1) (by omega))
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hsum_L_card]
    have hshift : ∑ i ∈ Finset.range F.card, (L (i + 1)).card ≤ ∑ i ∈ Finset.range F.card, (L i).card := by
      have h1 : ∑ i ∈ Finset.range (F.card + 1), (L i).card =
          (L 0).card + ∑ i ∈ Finset.range F.card, (L (i + 1)).card :=
        (Finset.sum_range_succ' (fun i => (L i).card) F.card).trans (add_comm _ _)
      have h2 : ∑ i ∈ Finset.range (F.card + 1), (L i).card =
          (∑ i ∈ Finset.range F.card, (L i).card) + (L F.card).card := Finset.sum_range_succ _ _
      rw [hL_last_empty, Finset.card_empty, add_zero] at h2
      omega
    omega
  have hsum_pair_edges : numEdges H F ≤ ∑ i ∈ Finset.range F.card, numEdges H (L i ∪ L (i + 1)) := by
    -- Every `v ∈ L i` has ALL its `F`-neighbors in `L (i - 1) ∪ L (i + 1)`!
    have hdeg_split : ∀ i ∈ Finset.range F.card, ∀ v ∈ L i,
        degIn H F v = (if i = 0 then 0 else degIn H (L (i - 1)) v) + degIn H (L (i + 1)) v := by
      intro i hi v hv
      have hsub : F.filter (H.Adj v) =
          (if i = 0 then ∅ else (L (i - 1)).filter (H.Adj v)) ∪ (L (i + 1)).filter (H.Adj v) := by
        ext w; simp only [mem_union, mem_filter]
        constructor
        · rintro ⟨hwF, hvw⟩
          rw [hF_cover] at hwF
          obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwF
          by_cases hje : j = i
          · subst hje; exact absurd hvw (hL_no_intra j v hv w hwj)
          · by_cases hjp : j = i + 1
            · subst hjp; exact Or.inr ⟨hwj, hvw⟩
            · by_cases hjm : i ≠ 0 ∧ j = i - 1
              · refine Or.inl ?_; rw [ite_eq_right hjm.1]; rw [hjm.2] at hwj; exact Finset.mem_filter.mpr ⟨hwj, hvw⟩
              · rcases lt_or_gt_of_ne hje with hlt | hgt
                · exact absurd hvw.symm (bfsLayer_no_jump H (by omega : j + 2 ≤ i) hwj hv)
                · exact absurd hvw (bfsLayer_no_jump H (by omega : i + 2 ≤ j) hv hwj)
        · rintro (h1 | ⟨hw, hvw⟩)
          · split_ifs at h1 with hi0
            · simp at h1
            · exact ⟨hL_sub _ (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2⟩
          · exact ⟨hL_sub _ hw, hvw⟩
      have hdisj : Disjoint (if i = 0 then ∅ else (L (i - 1)).filter (H.Adj v)) ((L (i + 1)).filter (H.Adj v)) := by
        split_ifs
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hL_disj_all (i - 1) (i + 1) (by omega)))
      unfold degIn
      rw [hsub, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hpair_eq : ∀ i, 2 * numEdges H (L i ∪ L (i + 1)) =
        (∑ v ∈ L i, degIn H (L (i + 1)) v) + ∑ v ∈ L (i + 1), degIn H (L i) v := by
      intro i
      rw [two_mul_numEdges, Finset.sum_union (hL_disj_all i (i + 1) (by omega))]
      congr 1
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        unfold degIn; congr 1; ext w
        simp only [mem_filter, mem_union]
        exact ⟨fun ⟨h, hadj⟩ => ⟨h.elim (fun h1 => absurd hadj (hL_no_intra i v hv w h1)) id, hadj⟩,
          fun ⟨h, hadj⟩ => ⟨Or.inr h, hadj⟩⟩
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        unfold degIn; congr 1; ext w
        simp only [mem_filter, mem_union]
        exact ⟨fun ⟨h, hadj⟩ => ⟨h.elim id (fun h2 => absurd hadj (hL_no_intra (i + 1) v hv w h2)), hadj⟩,
          fun ⟨h, hadj⟩ => ⟨Or.inl h, hadj⟩⟩
    have h2F : 2 * numEdges H F = ∑ i ∈ Finset.range F.card, 2 * numEdges H (L i ∪ L (i + 1)) := by
      rw [two_mul_numEdges]
      conv_lhs => rw [hF_cover]
      rw [Finset.sum_biUnion (fun a _ b _ hab => hL_disj_all a b hab)]
      have h1 : ∑ i ∈ Finset.range F.card, ∑ v ∈ L i, degIn H F v =
          (∑ i ∈ Finset.range F.card, if i = 0 then 0 else ∑ v ∈ L i, degIn H (L (i - 1)) v) +
          ∑ i ∈ Finset.range F.card, ∑ v ∈ L i, degIn H (L (i + 1)) v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_congr rfl (fun v hv => hdeg_split i hi v hv), Finset.sum_add_distrib]
        split_ifs <;> simp
      have hshift_back : (∑ i ∈ Finset.range F.card, if i = 0 then 0 else ∑ v ∈ L i, degIn H (L (i - 1)) v) =
          ∑ i ∈ Finset.range F.card, ∑ v ∈ L (i + 1), degIn H (L i) v := by
        have hposF : 0 < F.card := Finset.card_pos.mpr ⟨r, hrF⟩
        rw [show F.card = (F.card - 1) + 1 by omega]
        rw [Finset.sum_range_succ' (fun i => if i = 0 then 0 else ∑ v ∈ L i, degIn H (L (i - 1)) v)]
        rw [Finset.sum_range_succ (fun i => ∑ v ∈ L (i + 1), degIn H (L i) v)]
        have hemp : L ((F.card - 1) + 1) = ∅ := by
          rw [show F.card - 1 + 1 = F.card by omega]; exact hL_last_empty
        simp [hemp]
      have h2F_eq : ∑ i ∈ Finset.range F.card, ∑ v ∈ L i, degIn H F v =
          ∑ i ∈ Finset.range F.card, 2 * numEdges H (L i ∪ L (i + 1)) := by
        rw [h1, hshift_back, add_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => (hpair_eq i).symm)
      rw [← hF_cover]
      exact h2F_eq
    rw [← Finset.mul_sum] at h2F
    omega
  -- Pick index `i₀ < F.card` with `6 * (d + 1) * |L i₀ ∪ L (i₀ + 1)| ≤ numEdges H (L i₀ ∪ L (i₀ + 1))`!
  have hex_layer : ∃ i₀ < F.card, (L i₀ ∪ L (i₀ + 1)).Nonempty ∧
      6 * (d + 1) * (L i₀ ∪ L (i₀ + 1)).card ≤ numEdges H (L i₀ ∪ L (i₀ + 1)) := by
    by_contra hno
    push Not at hno
    have hle_all : ∀ i ∈ Finset.range F.card,
        numEdges H (L i ∪ L (i + 1)) ≤ 6 * (d + 1) * (L i ∪ L (i + 1)).card := by
      intro i hi
      by_cases hne : (L i ∪ L (i + 1)).Nonempty
      · exact le_of_lt (hno i (Finset.mem_range.mp hi) hne)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [numEdges]
    have h0ne : (L 0 ∪ L 1).Nonempty := ⟨r, Finset.mem_union_left _ (by rw [show L 0 = {r} from bfsLayer_zero H F r]; exact Finset.mem_singleton_self r)⟩
    have hlt0 : numEdges H (L 0 ∪ L 1) < 6 * (d + 1) * (L 0 ∪ L 1).card :=
      hno 0 (Finset.card_pos.mpr ⟨r, hrF⟩) h0ne
    have hlt := Finset.sum_lt_sum hle_all ⟨0, Finset.mem_range.mpr (Finset.card_pos.mpr ⟨r, hrF⟩), hlt0⟩
    rw [← Finset.mul_sum] at hlt
    have h1 := Nat.mul_le_mul_left (6 * (d + 1)) hsum_pair_card
    nlinarith
  obtain ⟨i₀, _, hpair_ne, hpair_e⟩ := hex_layer
  -- Step 5: Extract core `Γ ⊆ L i₀ ∪ L (i₀ + 1)` of minimum degree `≥ 6(d + 1) + 1` in `H`!
  obtain ⟨Γ, hΓsub, hΓne, hΓdeg⟩ := exists_minDeg_core H (by omega : 1 ≤ 6 * (d + 1)) hpair_ne hpair_e
  have hHgirth : GirthGt H (2 * s) := fun C hC =>
    hgirth C ⟨hC.1, hC.2.1, fun i hi => hHG (hC.2.2.1 i hi), fun hpos => hHG (hC.2.2.2 hpos)⟩
  -- Step 6: Apply Lemma 2.1 + Pósa's Lemma to get a long simple path `P` in `Γ`!
  let m := d ^ s / 3
  have hexp : ∀ X ⊆ Γ, X.Nonempty → X.card ≤ m → 2 * X.card < (extBdry H Γ X).card :=
    fun X hXsub hXne hXle => lemma_2_1_expansion H hs hd hHgirth
      (fun v hv => by have := hΓdeg v hv; omega) hXsub hXne (by dsimp only [m] at hXle; omega)
  obtain ⟨P, hP, hPlen⟩ := posa_long_path H hΓne hexp
  -- Step 7: Count `U := P.toFinset ∩ L i₀`: since `P` alternates between `L i₀` and `L (i₀ + 1)`, `|U| ≥ (P.length - 1) / 2`!
  -- Actually `P` has indices `t < P.length`; either all even indices are in `L i₀` or all odd indices are in `L i₀`!
  have hP_alt : ∀ t (ht : t + 1 < P.length),
      (P[t]'(by omega) ∈ L i₀ ↔ P[t + 1]'ht ∈ L (i₀ + 1)) := by
    intro t ht
    have h1 := hΓsub (hP.2.2.1 _ (List.getElem_mem (by omega : t < P.length)))
    have h2 := hΓsub (hP.2.2.1 _ (List.getElem_mem ht))
    have hadj := hP.2.2.2 t ht
    constructor
    · intro h
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · exact absurd hadj (hL_no_intra i₀ _ h _ h2a)
      · exact h2b
    · intro h
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact h1a
      · exact absurd hadj (hL_no_intra (i₀ + 1) _ h1b _ h)
  let U := P.toFinset.filter (fun v => v ∈ L i₀)
  have hU_card : P.length / 2 ≤ U.card := by
    -- Wait: if `P.length` is odd and `P[0] ∈ L (i₀ + 1)`, `U` gets `(P.length - 1) / 2 = P.length / 2`!
    -- Wait: in `ℕ`, `(2q + 1) / 2 = q` AND `(2q) / 2 = q`, so `P.length / 2` ALWAYS holds!!
    have hpar : ∀ t (ht : t < P.length),
        (P[t]'ht ∈ L i₀ ↔ if Even t then P[0]'hP.1 ∈ L i₀ else P[0]'hP.1 ∉ L i₀) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t' ih =>
        intro ht
        have hprev := ih (by omega)
        have halt := hP_alt t' ht
        have ht1 := hΓsub (hP.2.2.1 _ (List.getElem_mem ht))
        have hdisj := hL_disj_all i₀ (i₀ + 1) (by omega)
        have hnot_both : P[t' + 1]'ht ∈ L (i₀ + 1) ↔ P[t' + 1]'ht ∉ L i₀ := by
          constructor
          · intro h h0; exact Finset.disjoint_left.mp hdisj h0 h
          · intro h0; rcases Finset.mem_union.mp ht1 with h | h
            · exact absurd h h0
            · exact h
        rw [hnot_both] at halt
        by_cases he : Even t'
        · have hnot : ¬ Even (t' + 1) := by simp [Nat.even_add_one, he]
          simp only [he, ↓reduceIte, hnot] at hprev ⊢; tauto
        · have hye : Even (t' + 1) := by simp [Nat.even_add_one, he]
          simp only [he, ↓reduceIte, hye] at hprev ⊢; tauto
    -- Inject `Fin (P.length / 2)` into `U` via `k ↦ P[2*k]` (if `P[0] ∈ L i₀`) or `k ↦ P[2*k + 1]` (otherwise)!
    by_cases h0 : P[0]'hP.1 ∈ L i₀
    · let f : Fin (P.length / 2) → V := fun k => P[2 * k.val]'(by omega)
      have hf_in : ∀ k : Fin (P.length / 2), f k ∈ U := by
        intro k
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        have := (hpar (2 * k.val) (by omega)).mpr (by simp [h0])
        exact this
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval : 2 * a.val = 2 * b.val := (List.Nodup.getElem_inj_iff hP.2.1).mp hab
        exact Fin.ext (by omega)
      have h1 : (Finset.univ.image f).card ≤ U.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr (fun k _ => hf_in k))
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at h1
      exact h1
    · let f : Fin (P.length / 2) → V := fun k => P[2 * k.val + 1]'(by omega)
      have hf_in : ∀ k : Fin (P.length / 2), f k ∈ U := by
        intro k
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        have hnotE : ¬ Even (2 * k.val + 1) := by rw [Nat.even_add_one]; simp
        have := (hpar (2 * k.val + 1) (by omega)).mpr (by simp [hnotE, h0])
        exact this
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval : 2 * a.val + 1 = 2 * b.val + 1 := (List.Nodup.getElem_inj_iff hP.2.1).mp hab
        exact Fin.ext (by omega)
      have h1 : (Finset.univ.image f).card ≤ U.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr (fun k _ => hf_in k))
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at h1
      exact h1
  -- Since `17 ≤ d ^ s`, `m ≥ 5`, `P.length ≥ 16`, `U.card ≥ 8 ≥ 2`, so `i₀ ≥ 1`!
  have hU_ge8 : 8 ≤ U.card := by dsimp only [m] at hPlen; omega
  have hi0_pos : 1 ≤ i₀ := by
    by_contra h0
    have heq : i₀ = 0 := by omega
    have hsub1 : U ⊆ {r} := fun v hv => by
      have h1 := (Finset.mem_filter.mp hv).2
      rw [heq, show L 0 = {r} from bfsLayer_zero H F r] at h1
      exact h1
    have := Finset.card_le_card hsub1; simp at this; omega
  -- Step 8: Build BFS parent function `par : V → V` sending every `v ∈ L (t + 1)` to a neighbor in `L t`!
  have hex_par : ∀ v : V, ∃ w : V, ∀ t, v ∈ L (t + 1) → w ∈ L t ∧ H.Adj v w := by
    intro v
    by_cases hex : ∃ t, v ∈ L (t + 1)
    · obtain ⟨t, hvt⟩ := hex
      have hvt' := hvt
      dsimp only [L] at hvt'
      rw [bfsLayer_succ] at hvt'
      obtain ⟨w, hw, hvw⟩ := (Finset.mem_filter.mp hvt').2
      refine ⟨w, fun t' hvt'' => ?_⟩
      have ht_eq : t = t' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hL_disj_all (t + 1) (t' + 1) (by omega)) hvt hvt''
      subst ht_eq; exact ⟨hw, hvw.symm⟩
    · push Not at hex; exact ⟨v, fun t h => absurd h (hex t)⟩
  choose par hpar_spec using hex_par
  have hpar_iter_layer : ∀ k, ∀ t, k ≤ t → ∀ v ∈ L t, par^[k] v ∈ L (t - k) := by
    intro k
    induction k with
    | zero => intro t _ v hv; simpa using hv
    | succ k' ih =>
      intro t hkt v hv
      rw [Function.iterate_succ_apply']
      have h1 := ih t (by omega) v hv
      have h2 := hpar_spec (par^[k'] v) (t - k' - 1) (by rwa [show t - k' - 1 + 1 = t - k' by omega])
      convert h2.1 using 2
  have hpar_iter_adj : ∀ k, ∀ t, k < t → ∀ v ∈ L t, H.Adj (par^[k] v) (par^[k + 1] v) := by
    intro k t hkt v hv
    rw [Function.iterate_succ_apply']
    have h1 := hpar_iter_layer k t (by omega) v hv
    exact (hpar_spec (par^[k] v) (t - k - 1) (by rwa [show t - k - 1 + 1 = t - k by omega])).2
  -- Find minimum `h ∈ [1, i₀]` such that `par^[h]` is constant on `U`!
  have hex_const : ∃ h, h ≤ i₀ ∧ ∀ u ∈ U, ∀ w ∈ U, par^[h] u = par^[h] w := by
    refine ⟨i₀, le_refl i₀, fun u hu w hw => ?_⟩
    have h1 := hpar_iter_layer i₀ i₀ (le_refl _) u (Finset.mem_filter.mp hu).2
    have h2 := hpar_iter_layer i₀ i₀ (le_refl _) w (Finset.mem_filter.mp hw).2
    rw [Nat.sub_self] at h1 h2
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  let h := Nat.find hex_const
  have hh_le : h ≤ i₀ := (Nat.find_spec hex_const).1
  have hh_const : ∀ u ∈ U, ∀ w ∈ U, par^[h] u = par^[h] w := (Nat.find_spec hex_const).2
  have hh_pos : 1 ≤ h := by
    by_contra h0
    have heq : h = 0 := by omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have := hh_const u₁ hu₁ u₂ hu₂
    rw [heq] at this; simp at this; exact hne this
  have hh_min : ¬ ∀ u ∈ U, ∀ w ∈ U, par^[h - 1] u = par^[h - 1] w := fun hall =>
    Nat.find_min hex_const (by omega : h - 1 < h) ⟨by omega, hall⟩
  push Not at hh_min
  obtain ⟨uA0, huA0, uB0, huB0, hne_anc⟩ := hh_min
  -- Partition `U` into `U1 = {v ∈ U | par^[h-1] v = par^[h-1] uA0}` and `U2 = U \ U1`!
  let U1 := U.filter (fun v => par^[h - 1] v = par^[h - 1] uA0)
  let U2 := U.filter (fun v => par^[h - 1] v ≠ par^[h - 1] uA0)
  have hU1_ne : U1.Nonempty := ⟨uA0, Finset.mem_filter.mpr ⟨huA0, rfl⟩⟩
  have hU2_ne : U2.Nonempty := ⟨uB0, Finset.mem_filter.mpr ⟨huB0, hne_anc.symm⟩⟩
  have hU12_card : U1.card + U2.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (p := fun v => par^[h - 1] v = par^[h - 1] uA0)
  -- Pick `a` in the smaller part and `B` as the larger part (`|B| ≥ (U.card + 1) / 2`, and `∀ b ∈ B, par^[h-1] a ≠ par^[h-1] b`)!
  have hex_aB : ∃ (a : V) (B : Finset V), a ∈ U ∧ B ⊆ U ∧
      (U.card + 1) / 2 ≤ B.card ∧ ∀ b ∈ B, par^[h - 1] a ≠ par^[h - 1] b := by
    by_cases hle : U1.card ≤ U2.card
    · exact ⟨uA0, U2, huA0, Finset.filter_subset _ _, by omega,
        fun b hb => (Finset.mem_filter.mp hb).2.symm⟩
    · exact ⟨uB0, U1, huB0, Finset.filter_subset _ _, by omega,
        fun b hb => (Finset.mem_filter.mp hb).2 ▸ hne_anc.symm⟩
  obtain ⟨a, B, haU, hBU, hBcard, haB_diff⟩ := hex_aB
  -- Index function along `P`: every `v ∈ U` has a unique index `idx v < P.length` with `P[idx v] = v`!
  have hex_idx : ∀ v : V, ∃ t : ℕ, v ∈ P → ∃ ht : t < P.length, P[t]'ht = v := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hv
      exact ⟨t, fun _ => ⟨ht, heq⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose idx hidx_spec using hex_idx
  have hidx_get : ∀ v ∈ U, ∃ ht : idx v < P.length, P[idx v]'ht = v := fun v hv =>
    hidx_spec v (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
  have hidx_inj : ∀ u ∈ U, ∀ w ∈ U, idx u = idx w → u = w := by
    intro u hu w hw heq
    obtain ⟨h1, e1⟩ := hidx_get u hu
    obtain ⟨h2, e2⟩ := hidx_get w hw
    rw [← e1, ← e2]; congr 1
  -- Split `B` into `B_hi = {b ∈ B | idx a < idx b}` and `B_lo = {b ∈ B | idx b < idx a}`!
  let B_hi := B.filter (fun b => idx a < idx b)
  let B_lo := B.filter (fun b => idx b < idx a)
  have hB_split : B_hi.card + B_lo.card = B.card := by
    have hdisj : Disjoint B_hi B_lo := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : B_hi ∪ B_lo = B := by
      ext b; simp only [B_hi, B_lo, mem_union, mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        have hne : b ≠ a := fun heq => haB_diff b hb (heq ▸ rfl)
        have hne_i : idx a ≠ idx b := fun heq => hne (hidx_inj a haU b (hBU hb) heq).symm
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · exact Or.inl ⟨hb, hlt⟩
        · exact Or.inr ⟨hb, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  -- Helper: for ANY `b ∈ B`, closing the subpath of `P` between `a` and `b` via the BFS tree
  -- gives a simple cycle in `G` of length `|idx b - idx a| + 2 * h`!
  have hmake_cycle : ∀ b ∈ B, HasCycleOfLength G
      ((if idx a < idx b then idx b - idx a else idx a - idx b) + 2 * h) := by
    intro b hbB
    have hbU : b ∈ U := hBU hbB
    obtain ⟨hia, eia⟩ := hidx_get a haU
    obtain ⟨hib, eib⟩ := hidx_get b hbU
    have hne_ab : a ≠ b := fun heq => haB_diff b hbB (heq ▸ rfl)
    have hne_idx : idx a ≠ idx b := fun heq => hne_ab (hidx_inj a haU b hbU heq)
    -- Let `(x, y)` be `(a, b)` if `idx a < idx b` else `(b, a)`, with `p1 = idx x < p2 = idx y`!
    let x := if idx a < idx b then a else b
    let y := if idx a < idx b then b else a
    have hxU : x ∈ U := by dsimp only [x]; split_ifs <;> assumption
    have hyU : y ∈ U := by dsimp only [y]; split_ifs <;> assumption
    have hxy_anc_eq : par^[h] x = par^[h] y := hh_const x hxU y hyU
    have hxy_anc_ne : par^[h - 1] x ≠ par^[h - 1] y := by
      dsimp only [x, y]; split_ifs
      · exact haB_diff b hbB
      · exact (haB_diff b hbB).symm
    obtain ⟨hix, eix⟩ := hidx_get x hxU
    obtain ⟨hiy, eiy⟩ := hidx_get y hyU
    have hlt_xy : idx x < idx y := by
      dsimp only [x, y]; split_ifs with hlt <;> omega
    have hdiff_eq : idx y - idx x = if idx a < idx b then idx b - idx a else idx a - idx b := by
      dsimp only [x, y]; split_ifs <;> rfl
    -- Subpath `Q` of `P` from `idx x` to `idx y` (length `idx y - idx x + 1`), all inside `L i₀ ∪ L (i₀ + 1)`!
    let Q := (P.drop (idx x)).take (idx y - idx x + 1)
    have hQlen : Q.length = idx y - idx x + 1 := by
      dsimp only [Q]; rw [List.length_take, List.length_drop]; omega
    have hQget : ∀ t (ht : t < Q.length), Q[t]'ht = P[idx x + t]'(by omega) := by
      intro t ht; dsimp only [Q]; rw [List.getElem_take, List.getElem_drop]
    -- Tree path `R` from `par y` up to `par^[h] y = par^[h] x` and back down to `par x` (length `2 * h - 1`)!
    let R_up := (List.range h).map (fun t => par^[t + 1] y)
    let R_dn := (List.range (h - 1)).reverse.map (fun t => par^[t + 1] x)
    let R := R_up ++ R_dn
    have hRup_len : R_up.length = h := by simp [R_up]
    have hRdn_len : R_dn.length = h - 1 := by simp [R_dn]
    have hRlen : R.length = 2 * h - 1 := by simp [R, hRup_len, hRdn_len]; omega
    have hRup_get : ∀ t (ht : t < h), R_up[t]'(by omega) = par^[t + 1] y := fun t ht => by
      dsimp only [R_up]; rw [List.getElem_map, List.getElem_range]
    have hRdn_get : ∀ t (ht : t < h - 1), R_dn[t]'(by omega) = par^[h - 1 - t] x := fun t ht => by
      dsimp only [R_dn]; rw [List.getElem_map, List.getElem_reverse, List.getElem_range]
      congr 1; simp; omega
    -- Every vertex of `R` lies in BFS layer `< i₀`, whereas every vertex of `Q` lies in `L i₀ ∪ L (i₀ + 1)`!
    have hR_layer_lt : ∀ w ∈ R, ∃ t < i₀, w ∈ L t := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
        have ht' : t < h := List.mem_range.mp ht
        exact ⟨i₀ - (t + 1), by omega, hpar_iter_layer (t + 1) i₀ (by omega) y (Finset.mem_filter.mp hyU).2⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        have ht' : t < h - 1 := List.mem_range.mp (List.mem_reverse.mp ht)
        exact ⟨i₀ - (t + 1), by omega, hpar_iter_layer (t + 1) i₀ (by omega) x (Finset.mem_filter.mp hxU).2⟩
    have hQ_disj_R : ∀ w ∈ Q, w ∉ R := by
      intro w hwQ hwR
      obtain ⟨t, hti, hwt⟩ := hR_layer_lt w hwR
      have hwP : w ∈ P := List.mem_of_mem_drop (List.mem_of_mem_take hwQ)
      rcases Finset.mem_union.mp (hΓsub (hP.2.2.1 w hwP)) with h0 | h1
      · exact Finset.disjoint_left.mp (bfsLayer_disjoint H F r hti) hwt h0
      · exact Finset.disjoint_left.mp (bfsLayer_disjoint H F r (by omega : t < i₀ + 1)) hwt h1
    -- `R` is `Nodup`!
    have hRnodup : R.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_iff_injective_getElem]; intro p q hpq
        dsimp only at hpq
        rw [hRup_get p.val (by omega), hRup_get q.val (by omega)] at hpq
        have h1 := hpar_iter_layer (p.val + 1) i₀ (by omega) y (Finset.mem_filter.mp hyU).2
        have h2 := hpar_iter_layer (q.val + 1) i₀ (by omega) y (Finset.mem_filter.mp hyU).2
        have heq : i₀ - (p.val + 1) = i₀ - (q.val + 1) := by
          by_contra hne; exact Finset.disjoint_left.mp (hL_disj_all _ _ hne) h1 (hpq ▸ h2)
        exact Fin.ext (by omega)
      · rw [List.nodup_iff_injective_getElem]; intro p q hpq
        dsimp only at hpq
        rw [hRdn_get p.val (by omega), hRdn_get q.val (by omega)] at hpq
        have h1 := hpar_iter_layer (h - 1 - p.val) i₀ (by omega) x (Finset.mem_filter.mp hxU).2
        have h2 := hpar_iter_layer (h - 1 - q.val) i₀ (by omega) x (Finset.mem_filter.mp hxU).2
        have heq : i₀ - (h - 1 - p.val) = i₀ - (h - 1 - q.val) := by
          by_contra hne; exact Finset.disjoint_left.mp (hL_disj_all _ _ hne) h1 (hpq ▸ h2)
        exact Fin.ext (by omega)
      · intro u hu w hw heq; subst heq
        obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hu
        obtain ⟨t₂, ht₂, heq2⟩ := List.mem_map.mp hw
        have h1lt : t₁ < h := List.mem_range.mp ht₁
        have h2lt : t₂ < h - 1 := List.mem_range.mp (List.mem_reverse.mp ht₂)
        have h1l := hpar_iter_layer (t₁ + 1) i₀ (by omega) y (Finset.mem_filter.mp hyU).2
        have h2l := hpar_iter_layer (t₂ + 1) i₀ (by omega) x (Finset.mem_filter.mp hxU).2
        have ht_eq : t₁ = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hL_disj_all _ _ (by omega : i₀ - (t₁ + 1) ≠ i₀ - (t₂ + 1))) h1l (heq2 ▸ h2l)
        subst ht_eq
        -- Apply `par^[h - 1 - (t₁ + 1)]` to `par^[t₁ + 1] x = par^[t₁ + 1] y` ⇒ `par^[h - 1] x = par^[h - 1] y`!
        have hcol := congrArg (par^[h - 1 - (t₁ + 1)]) heq2
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show h - 1 - (t₁ + 1) + (t₁ + 1) = h - 1 by omega] at hcol
        exact hxy_anc_ne hcol
    -- `Q ++ R` is a simple cycle in `H` (hence in `G`) of length `(idx y - idx x) + 2 * h`!
    let C := Q ++ R
    have hClen : C.length = (idx y - idx x) + 2 * h := by
      simp only [C, List.length_append, hQlen, hRlen]; omega
    have hQnodup : Q.Nodup := (hP.2.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    have hCnodup : C.Nodup := by
      rw [List.nodup_append]; exact ⟨hQnodup, hRnodup, fun u hu w hw h => hQ_disj_R u hu (h ▸ hw)⟩
    have hQwalk : IsWalkList G Q := fun i hi => by
      rw [hQget i (by omega), hQget (i + 1) hi]
      exact hHG (by convert hP.2.2.2 (idx x + i) (by omega) using 2)
    have hRwalk : IsWalkList G R := by
      refine isWalkList_append (fun i hi => ?_) (fun i hi => ?_) (fun _ hdn => ?_)
      · rw [hRup_get i (by omega), hRup_get (i + 1) (by omega)]
        exact hHG (hpar_iter_adj (i + 1) i₀ (by omega) y (Finset.mem_filter.mp hyU).2)
      · rw [hRdn_get i (by omega), hRdn_get (i + 1) (by omega)]
        have hadj := hpar_iter_adj (h - 1 - (i + 1)) i₀ (by omega) x (Finset.mem_filter.mp hxU).2
        have : h - 1 - (i + 1) + 1 = h - 1 - i := by omega
        rw [this] at hadj; exact hHG hadj.symm
      · rw [hRup_get (R_up.length - 1) (by omega), hRdn_get 0 (by omega)]
        have ha1 : R_up.length - 1 + 1 = h := by omega
        have ha2 : h - 1 - 0 = h - 1 := by omega
        simp only [ha1, ha2, ← hxy_anc_eq]
        have hadj := hpar_iter_adj (h - 1) i₀ (by omega) x (Finset.mem_filter.mp hxU).2
        rw [show h - 1 + 1 = h by omega] at hadj; exact hHG hadj.symm
    have hCwalk : IsWalkList G C := by
      refine isWalkList_append hQwalk hRwalk (fun _ _ => ?_)
      rw [hQget (Q.length - 1) (by omega)]
      dsimp only [R]
      rw [List.getElem_append_left (by omega), hRup_get 0 (by omega)]
      have ha1 : idx x + (Q.length - 1) = idx y := by omega
      simp only [ha1, eiy]
      exact hHG (hpar_iter_adj 0 i₀ (by omega) y (Finset.mem_filter.mp hyU).2)
    have hCclose : ∀ (hpos : 0 < C.length), G.Adj (C[C.length - 1]'(by omega)) (C[0]'hpos) := by
      intro hpos
      have hlen_app : (Q ++ R).length = C.length := rfl
      have hQpos : 0 < Q.length := by rw [hQlen]; omega
      have hQleC : Q.length ≤ C.length - 1 := by rw [hClen, hQlen]; omega
      change G.Adj ((Q ++ R)[C.length - 1]'(by omega)) ((Q ++ R)[0]'(by omega))
      rw [List.getElem_append_right hQleC, List.getElem_append_left hQpos, hQget 0 hQpos]
      have ha0 : idx x + 0 = idx x := by omega
      simp only [ha0, eix]
      by_cases hh1 : h = 1
      · dsimp only [R]
        rw [List.getElem_append_left (by omega)]
        have hidx0 : C.length - 1 - Q.length = 0 := by omega
        simp only [hidx0, hRup_get 0 (by omega)]
        have h1eq : par^[1] y = par^[1] x := by rw [← hh1]; exact hxy_anc_eq.symm
        rw [h1eq]
        exact hHG (hpar_iter_adj 0 i₀ (by omega) x (Finset.mem_filter.mp hxU).2).symm
      · dsimp only [R]
        rw [List.getElem_append_right (by omega), hRdn_get _ (by omega)]
        have ha1 : h - 1 - (C.length - 1 - Q.length - R_up.length) = 1 := by omega
        simp only [ha1]
        exact hHG (hpar_iter_adj 0 i₀ (by omega) x (Finset.mem_filter.mp hxU).2).symm
    exact ⟨C, ⟨by omega, hCnodup, hCwalk, hCclose⟩, by rw [hClen, hdiff_eq]⟩
  -- Finally, map the larger of `B_hi`, `B_lo` injectively into `cycleLengths G`!
  by_cases hside : B_lo.card ≤ B_hi.card
  · let f : V → ℕ := fun b => (idx b - idx a) + 2 * h
    have hf_sub : B_hi.image f ⊆ cycleLengths G := by
      intro ℓ hℓ
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hℓ
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
      have hlt : idx a < idx b := (Finset.mem_filter.mp hb).2
      have hc := hmake_cycle b hbB
      simp only [hlt, ↓reduceIte] at hc
      exact mem_cycleLengths_iff.mpr hc
    have hf_inj : Set.InjOn f B_hi := by
      intro b₁ h1 b₂ h2 heq
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      dsimp only [f] at heq
      exact hidx_inj b₁ (hBU (Finset.mem_filter.mp h1).1) b₂ (hBU (Finset.mem_filter.mp h2).1) (by omega)
    have hcard_im := Finset.card_le_card hf_sub
    rw [Finset.card_image_of_injOn hf_inj] at hcard_im
    dsimp only [m] at hPlen; omega
  · let f : V → ℕ := fun b => (idx a - idx b) + 2 * h
    have hf_sub : B_lo.image f ⊆ cycleLengths G := by
      intro ℓ hℓ
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hℓ
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
      have hlt : idx b < idx a := (Finset.mem_filter.mp hb).2
      have hnot : ¬ idx a < idx b := by omega
      have hc := hmake_cycle b hbB
      simp only [hnot, ↓reduceIte] at hc
      exact mem_cycleLengths_iff.mpr hc
    have hf_inj : Set.InjOn f B_lo := by
      intro b₁ h1 b₂ h2 heq
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      dsimp only [f] at heq
      exact hidx_inj b₁ (hBU (Finset.mem_filter.mp h1).1) b₂ (hBU (Finset.mem_filter.mp h2).1) (by omega)
    have hcard_im := Finset.card_le_card hf_sub
    rw [Finset.card_image_of_injOn hf_inj] at hcard_im
    dsimp only [m] at hPlen; omega

/-- **Erdős Problem #752 (JSP-000619) — Resolved by Sudakov and Verstraëte (2008):**
For every `s ≥ 1`, there exists a constant `c > 0` (explicitly `c = 1 / (16 * 144 ^ s)`) such that
every nonempty finite graph `G` of minimum degree at least `k` (`k ≥ 2`) and girth `> 2s` has at
least `c * k ^ s` distinct cycle lengths. -/
theorem erdos_752 (s : ℕ) (hs : 1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → ∀ k : ℕ, 2 ≤ k → (∀ v : V, k ≤ G.degree v) → GirthGt G (2 * s) →
        c * (k : ℝ) ^ s ≤ ((cycleLengths G).card : ℝ) := by
  refine ⟨1 / (16 * (144 : ℝ) ^ s), by positivity, fun {V} _ _ G _ hVne k hk hmin hgirth => ?_⟩
  have hpos144 : (0 : ℝ) < 16 * (144 : ℝ) ^ s := by positivity
  by_cases hk96 : k < 96
  · -- For `2 ≤ k < 96`, `G` has minimum degree `≥ 2`, hence at least 1 cycle, while `c * k^s < 1`!
    obtain ⟨L, hLcyc⟩ := exists_cycle_of_minDeg2 G hVne (fun v => (by omega : 2 ≤ k).trans (hmin v))
    have h1 : 1 ≤ (cycleLengths G).card :=
      Finset.card_pos.mpr ⟨L.length, mem_cycleLengths_iff.mpr ⟨L, hLcyc, rfl⟩⟩
    have hks : (k : ℝ) ^ s ≤ (144 : ℝ) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast (by omega : k ≤ 144)) s
    have h1R : (1 : ℝ) ≤ ((cycleLengths G).card : ℝ) := by exact_mod_cast h1
    rw [one_div_mul_eq_div, div_le_iff₀ hpos144]
    nlinarith
  · -- For `k ≥ 96`, set `d = k / 48 - 1 ≥ 1`: then `24(d + 1)|V| ≤ e(G)` and `k ≤ 144 * d`!
    let d := k / 48 - 1
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have h48 : 48 * (d + 1) ≤ k := by dsimp only [d]; omega
    have h144 : k ≤ 144 * d := by dsimp only [d]; omega
    have he : 24 * (d + 1) * Fintype.card V ≤ G.edgeFinset.card := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hlow : k * Fintype.card V ≤ ∑ v : V, G.degree v := by
        calc k * Fintype.card V = ∑ _v : V, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hmin v)
      have hle : 48 * (d + 1) * Fintype.card V ≤ k * Fintype.card V :=
        Nat.mul_le_mul_right _ h48
      have h2 : 2 * (24 * (d + 1) * Fintype.card V) ≤ 2 * G.edgeFinset.card := by
        calc 2 * (24 * (d + 1) * Fintype.card V)
            = 48 * (d + 1) * Fintype.card V := by ring
          _ ≤ k * Fintype.card V := hle
          _ ≤ ∑ v : V, G.degree v := hlow
          _ = 2 * G.edgeFinset.card := hsum
      omega
    have hsv := sudakov_verstraete_theorem_2_2 G hs hd1 hVne hgirth he
    have hks : (k : ℝ) ^ s ≤ (144 : ℝ) ^ s * (d : ℝ) ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast h144) s
    have hsvR : (d : ℝ) ^ s ≤ 16 * ((cycleLengths G).card : ℝ) := by exact_mod_cast hsv
    rw [one_div_mul_eq_div, div_le_iff₀ hpos144]
    nlinarith

end MainTheorem

end JSP000619
