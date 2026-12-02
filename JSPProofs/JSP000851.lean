import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# JSP-000851 / Erdős Problem #1021: Extremal Number of the 1-Subdivision of `K_t`

For `t ≥ 3`, let `G_t` be the 1-subdivision of the complete graph `K_t`: the bipartite graph
between `t` branch vertices `{y₁, ..., y_t}` and `C(t, 2)` subdivision vertices `{z_{i,j}}`,
where each `z_{i,j}` is adjacent to `y_i` and `y_j`.

Erdős and Simonovits (1971, 1974) conjectured that for every `t ≥ 3`, there exists `c_t > 0`
such that `ex(n, G_t) ≪_t n^{3/2 - c_t}`. Conlon and Lee (2021) proved this with `c_t = 6^{-t}`,
and Janzer (2019, *Electron. J. Combin.* 26(3), P3.3) proved the sharp linear-denominator bound
`ex(n, G_t) ≤ C_t · n^{3/2 - 1/(4t - 6)}`.

In this file we formalize a 100% deterministic, self-contained proof of Janzer's theorem:
1. A deterministic extremal regularization lemma producing a `K'`-almost-regular bipartite
   subgraph on disjoint sets `A, B` (via maximizing `2 e(W) / |W|^{1 + α}`, deterministic
   max-cut, and maximizing `e(A, B) - δ (|A| + |B|)` — avoiding Chernoff bounds entirely).
2. Janzer's neighborhood-codegree + Turán light-edge lemma and recursive `t`-tuple selection
   avoiding triple intersections in `B`.
3. Main theorems `erdos_1021_janzer_bound` (`ex(n, G_t) ≤ C_t · n^{3/2 - 1/(4t - 6)}`) and
   `erdos_1021_erdos_simonovits` (`∃ c > 0, ∃ C > 0, ex(n, G_t) ≤ C · n^{3/2 - c}`).
-/

namespace JSP000851

open Finset SimpleGraph

/-- Vertex type of the 1-subdivision of `K_t`: `t` branch vertices and `C(t, 2)` subdivision
    vertices `subdiv i j hij` (`i < j`). -/
inductive SubdivCliqueVertex (t : ℕ) : Type
  | branch : Fin t → SubdivCliqueVertex t
  | subdiv : (i j : Fin t) → i < j → SubdivCliqueVertex t
  deriving DecidableEq

/-- The 1-subdivision `G_t` of `K_t`: each `subdiv i j hij` is adjacent to `branch i` and
    `branch j`. -/
def SubdivCliqueGraph (t : ℕ) : SimpleGraph (SubdivCliqueVertex t) where
  Adj u v :=
    match u, v with
    | .branch r, .subdiv i j _ => r = i ∨ r = j
    | .subdiv i j _, .branch r => r = i ∨ r = j
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

section EmbeddingHelpers

/-- Number of ordered pairs `(i, j) : Fin t × Fin t` with `i < j` is `t.choose 2`. -/
private lemma card_lt_pairs (t : ℕ) :
    Fintype.card { p : Fin t × Fin t // p.1 < p.2 } = t.choose 2 := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter (fun p : Fin t × Fin t => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin t))) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hp)]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := by rw [← heq]; simp
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at h1 h2
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], by ext z; simp [or_comm]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A `t`-clique of heavy pairs (codegree in `B` at least `t.choose 2`) inside `A` (disjoint from
    `B`) yields a copy of `SubdivCliqueGraph t` in `G`. -/
private lemma exists_copy_of_heavy_clique {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (Y : Finset (Fin n)) (hY_sub : Y ⊆ A) (hY_card : Y.card = t)
    (hheavy : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v →
      t.choose 2 ≤ (B.filter (fun b => G.Adj u b ∧ G.Adj v b)).card) :
    Nonempty (SimpleGraph.Copy (SubdivCliqueGraph t) G) := by
  classical
  have eY : Fin t ≃ Y := (Fintype.equivFinOfCardEq (by simp [hY_card])).symm
  let y : Fin t → Fin n := fun i => (eY i).1
  have hy_mem : ∀ i, y i ∈ Y := fun i => (eY i).2
  have hy_inj : Function.Injective y := fun i j h => eY.injective (Subtype.ext h)
  let P := { p : Fin t × Fin t // p.1 < p.2 }
  have eP : Fin (t.choose 2) ≃ P := (Fintype.equivFinOfCardEq (card_lt_pairs t)).symm
  -- Greedily pick distinct subdivision vertices in `B`.
  have hgreedy : ∀ m : ℕ, (hm : m ≤ t.choose 2) →
      ∃ z : Fin m → Fin n,
        Function.Injective z ∧
        (∀ r : Fin m, z r ∈ B) ∧
        (∀ r : Fin m,
          let p := eP ⟨r.1, lt_of_lt_of_le r.2 hm⟩
          G.Adj (y p.1.1) (z r) ∧ G.Adj (y p.1.2) (z r)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨z, hz_inj, hz_B, hz_adj⟩ := ih (Nat.le_of_succ_le hm)
      let p : P := eP ⟨m, hm⟩
      let used : Finset (Fin n) := Finset.univ.image z
      have hused_card : used.card ≤ m := by
        calc used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
      let cand := B.filter (fun b => G.Adj (y p.1.1) b ∧ G.Adj (y p.1.2) b)
      have hcand : t.choose 2 ≤ cand.card :=
        hheavy _ (hy_mem p.1.1) _ (hy_mem p.1.2) (fun h => ne_of_lt p.2 (hy_inj h))
      have hdiff_pos : 0 < (cand \ used).card := by
        have h1 := Finset.card_sdiff_add_card_inter cand used
        have h2 : (cand ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
      rw [Finset.mem_sdiff] at hw
      have hw_cand := Finset.mem_filter.mp hw.1
      have hw_not_z : ∀ r : Fin m, z r ≠ w := fun r hr =>
        hw.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      refine ⟨Fin.snoc z w, ?_, ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hw_not_z b')
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd hab (hw_not_z a')
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hz_inj hab)
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simpa using hw_cand.1
        · simpa using hz_B r'
      · intro r
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simpa [p] using hw_cand.2
        · simpa using hz_adj r'
  obtain ⟨z, hz_inj, hz_B, hz_adj⟩ := hgreedy (t.choose 2) le_rfl
  let fFun : SubdivCliqueVertex t → Fin n
    | .branch i => y i
    | .subdiv i j hij => z (eP.symm ⟨(i, j), hij⟩)
  have hf_inj : Function.Injective fFun := by
    intro u v huv
    cases u with
    | branch i =>
      cases v with
      | branch j =>
        change y i = y j at huv
        exact congrArg SubdivCliqueVertex.branch (hy_inj huv)
      | subdiv a b hab =>
        change y i = z (eP.symm ⟨(a, b), hab⟩) at huv
        have hA : y i ∈ A := hY_sub (hy_mem i)
        have hB : y i ∈ B := huv ▸ hz_B (eP.symm ⟨(a, b), hab⟩)
        exact absurd hB (Finset.disjoint_left.mp hAB hA)
    | subdiv i j hij =>
      cases v with
      | branch r =>
        change z (eP.symm ⟨(i, j), hij⟩) = y r at huv
        have hA : y r ∈ A := hY_sub (hy_mem r)
        have hB : y r ∈ B := huv.symm ▸ hz_B (eP.symm ⟨(i, j), hij⟩)
        exact absurd hB (Finset.disjoint_left.mp hAB hA)
      | subdiv a b hab =>
        change z (eP.symm ⟨(i, j), hij⟩) = z (eP.symm ⟨(a, b), hab⟩) at huv
        have hp : (⟨(i, j), hij⟩ : P) = ⟨(a, b), hab⟩ := eP.symm.injective (hz_inj huv)
        have h1 : i = a := congrArg (fun q : P => q.1.1) hp
        have h2 : j = b := congrArg (fun q : P => q.1.2) hp
        subst h1; subst h2; rfl
  have hf_adj : ∀ {u v : SubdivCliqueVertex t},
      (SubdivCliqueGraph t).Adj u v → G.Adj (fFun u) (fFun v) := by
    intro u v huv
    cases u with
    | branch r =>
      cases v with
      | subdiv i j hij =>
        simp only [SubdivCliqueGraph] at huv
        have hadj := hz_adj (eP.symm ⟨(i, j), hij⟩)
        have h1 : G.Adj (y i) (z (eP.symm ⟨(i, j), hij⟩)) := by simpa using hadj.1
        have h2 : G.Adj (y j) (z (eP.symm ⟨(i, j), hij⟩)) := by simpa using hadj.2
        rcases huv with rfl | rfl
        · exact h1
        · exact h2
      | _ => simp [SubdivCliqueGraph] at huv
    | subdiv i j hij =>
      cases v with
      | branch r =>
        simp only [SubdivCliqueGraph] at huv
        have hadj := hz_adj (eP.symm ⟨(i, j), hij⟩)
        have h1 : G.Adj (y i) (z (eP.symm ⟨(i, j), hij⟩)) := by simpa using hadj.1
        have h2 : G.Adj (y j) (z (eP.symm ⟨(i, j), hij⟩)) := by simpa using hadj.2
        rcases huv with rfl | rfl
        · exact h1.symm
        · exact h2.symm
      | _ => simp [SubdivCliqueGraph] at huv
  exact ⟨⟨⟨fFun, hf_adj⟩, hf_inj⟩⟩

/-- `t` distinct vertices in `A` whose pairwise `B`-neighborhoods are nonempty and whose triple
    `B`-neighborhoods are empty immediately yield a copy of `SubdivCliqueGraph t`. -/
private lemma exists_copy_of_triple_disjoint {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (w : Fin t → Fin n) (hw_mem : ∀ i, w i ∈ A) (hw_inj : Function.Injective w)
    (hpair : ∀ i j : Fin t, i < j → ∃ b ∈ B, G.Adj (w i) b ∧ G.Adj (w j) b)
    (htriple : ∀ i j l : Fin t, i ≠ j → i ≠ l → j ≠ l →
      ∀ b ∈ B, ¬ (G.Adj (w i) b ∧ G.Adj (w j) b ∧ G.Adj (w l) b)) :
    Nonempty (SimpleGraph.Copy (SubdivCliqueGraph t) G) := by
  classical
  let z : (i j : Fin t) → i < j → Fin n := fun i j hij => (hpair i j hij).choose
  have hz_spec : ∀ i j (hij : i < j),
      z i j hij ∈ B ∧ G.Adj (w i) (z i j hij) ∧ G.Adj (w j) (z i j hij) :=
    fun i j hij => (hpair i j hij).choose_spec
  let fFun : SubdivCliqueVertex t → Fin n
    | .branch i => w i
    | .subdiv i j hij => z i j hij
  have hf_inj : Function.Injective fFun := by
    intro u v huv
    cases u with
    | branch i =>
      cases v with
      | branch j =>
        change w i = w j at huv
        exact congrArg SubdivCliqueVertex.branch (hw_inj huv)
      | subdiv a b hab =>
        change w i = z a b hab at huv
        exact absurd (huv ▸ (hz_spec a b hab).1) (Finset.disjoint_left.mp hAB (hw_mem i))
    | subdiv i j hij =>
      cases v with
      | branch r =>
        change z i j hij = w r at huv
        exact absurd (huv.symm ▸ (hz_spec i j hij).1) (Finset.disjoint_left.mp hAB (hw_mem r))
      | subdiv a b hab =>
        change z i j hij = z a b hab at huv
        have h1 := hz_spec i j hij
        have h2 := hz_spec a b hab
        have ha : a = i ∨ a = j := by
          by_contra hne
          push Not at hne
          exact htriple i j a (ne_of_lt hij) hne.1.symm hne.2.symm (z i j hij) h1.1
            ⟨h1.2.1, h1.2.2, huv ▸ h2.2.1⟩
        have hb : b = i ∨ b = j := by
          by_contra hne
          push Not at hne
          exact htriple i j b (ne_of_lt hij) hne.1.symm hne.2.symm (z i j hij) h1.1
            ⟨h1.2.1, h1.2.2, huv ▸ h2.2.2⟩
        have hia : i = a := by omega
        have hjb : j = b := by omega
        subst hia; subst hjb; rfl
  have hf_adj : ∀ {u v : SubdivCliqueVertex t},
      (SubdivCliqueGraph t).Adj u v → G.Adj (fFun u) (fFun v) := by
    intro u v huv
    cases u with
    | branch r =>
      cases v with
      | subdiv i j hij =>
        simp only [SubdivCliqueGraph] at huv
        rcases huv with hri | hrj
        · rw [hri]; exact (hz_spec i j hij).2.1
        · rw [hrj]; exact (hz_spec i j hij).2.2
      | _ => simp [SubdivCliqueGraph] at huv
    | subdiv i j hij =>
      cases v with
      | branch r =>
        simp only [SubdivCliqueGraph] at huv
        rcases huv with hri | hrj
        · rw [hri]; exact (hz_spec i j hij).2.1.symm
        · rw [hrj]; exact (hz_spec i j hij).2.2.symm
      | _ => simp [SubdivCliqueGraph] at huv
  exact ⟨⟨⟨fFun, hf_adj⟩, hf_inj⟩⟩

end EmbeddingHelpers

section Regularization

/-- Sum of induced degrees in `W` (equals `2 * e(G[W])`). -/
private def twiceInduced {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) : ℕ :=
  ∑ v ∈ W, (W.filter (G.Adj v)).card

/-- Number of edges between disjoint subsets `A` and `B`. -/
private def crossEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

private lemma crossEdges_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : crossEdges G A B = crossEdges G B A := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun hba => h hba.symm
    simp [h, h']

private lemma twiceInduced_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    twiceInduced G Finset.univ = 2 * G.edgeFinset.card := by
  unfold twiceInduced
  have : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [mem_neighborFinset]
  simp_rw [this]
  exact G.sum_degrees_eq_twice_card_edges

private lemma twiceInduced_union_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    twiceInduced G (S ∪ T) = twiceInduced G S + twiceInduced G T + 2 * crossEdges G S T := by
  unfold twiceInduced crossEdges
  rw [Finset.sum_union hST]
  have hsplit : ∀ v : Fin n,
      ((S ∪ T).filter (G.Adj v)).card = (S.filter (G.Adj v)).card + (T.filter (G.Adj v)).card := by
    intro v
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hST
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcomm : ∑ t ∈ T, (S.filter (G.Adj t)).card = ∑ s ∈ S, (T.filter (G.Adj s)).card :=
    crossEdges_comm G T S
  rw [hcomm]
  ring

private lemma twiceInduced_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) : twiceInduced G W ≤ W.card ^ 2 := by
  unfold twiceInduced
  calc ∑ v ∈ W, (W.filter (G.Adj v)).card
      ≤ ∑ _v ∈ W, W.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
    _ = W.card ^ 2 := by simp [sq]

/-- Deterministic subset averaging: if `S` and `T` are disjoint with `1 ≤ |S| ≤ |T|`,
    there exists `T' ⊆ T` of size `|S|` with `|S| * e(S, T) ≤ |T| * e(S, T')`. -/
private lemma exists_subset_crossEdges_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) (hS : 1 ≤ S.card) (hST : S.card ≤ T.card) :
    ∃ T' ∈ T.powersetCard S.card, S.card * crossEdges G S T ≤ T.card * crossEdges G S T' := by
  classical
  -- Compute `∑ T' ∈ T.powersetCard S.card, crossEdges G S T'` by swapping sums.
  have hsum : ∑ T' ∈ T.powersetCard S.card, crossEdges G S T' =
      (T.card - 1).choose (S.card - 1) * crossEdges G S T := by
    simp_rw [crossEdges_comm G S]
    unfold crossEdges
    calc ∑ T' ∈ T.powersetCard S.card, ∑ b ∈ T', (S.filter (G.Adj b)).card
        = ∑ T' ∈ T.powersetCard S.card, ∑ b ∈ T,
            if b ∈ T' then (S.filter (G.Adj b)).card else 0 := by
            refine Finset.sum_congr rfl (fun T' hT' => ?_)
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT').1]
      _ = ∑ b ∈ T, ∑ T' ∈ T.powersetCard S.card,
            if b ∈ T' then (S.filter (G.Adj b)).card else 0 := Finset.sum_comm
      _ = ∑ b ∈ T, (T.card - 1).choose (S.card - 1) * (S.filter (G.Adj b)).card := by
            refine Finset.sum_congr rfl (fun b hb => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 1
            -- Biject `{T' ∈ T.powersetCard k | b ∈ T'}` with `(T.erase b).powersetCard (k - 1)`.
            have hbij : ((T.powersetCard S.card).filter (fun T' => b ∈ T')).card =
                ((T.erase b).powersetCard (S.card - 1)).card := by
              refine Finset.card_bij (fun T' _ => T'.erase b) ?_ ?_ ?_
              · intro T' hT'
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hT'
                rw [Finset.mem_powersetCard]
                refine ⟨Finset.erase_subset_erase b hT'.1.1, ?_⟩
                rw [Finset.card_erase_of_mem hT'.2, hT'.1.2]
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [Finset.mem_filter] at hT₁ hT₂
                rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
              · intro U hU
                rw [Finset.mem_powersetCard] at hU
                have hbU : b ∉ U := fun h => (Finset.mem_erase.mp (hU.1 h)).1 rfl
                refine ⟨insert b U, ?_, Finset.erase_insert hbU⟩
                rw [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨Finset.insert_subset hb (hU.1.trans (Finset.erase_subset b T)), ?_⟩,
                  Finset.mem_insert_self b U⟩
                rw [Finset.card_insert_of_notMem hbU, hU.2]
                omega
            rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hb]
      _ = (T.card - 1).choose (S.card - 1) * ∑ b ∈ T, (S.filter (G.Adj b)).card := by
            rw [← Finset.mul_sum]
  have hne : (T.powersetCard S.card).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, Finset.card_powersetCard]
    exact ne_of_gt (Nat.choose_pos hST)
  obtain ⟨T', hT'mem, hT'max⟩ :=
    Finset.exists_max_image (T.powersetCard S.card) (fun U => crossEdges G S U) hne
  refine ⟨T', hT'mem, ?_⟩
  have hsum_le : (T.card - 1).choose (S.card - 1) * crossEdges G S T ≤
      T.card.choose S.card * crossEdges G S T' := by
    rw [← hsum]
    calc ∑ U ∈ T.powersetCard S.card, crossEdges G S U
        ≤ ∑ _U ∈ T.powersetCard S.card, crossEdges G S T' :=
          Finset.sum_le_sum (fun U hU => hT'max U hU)
      _ = T.card.choose S.card * crossEdges G S T' := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  -- Use `S.card * T.card.choose S.card = T.card * (T.card - 1).choose (S.card - 1)`.
  have hchoose_id : S.card * T.card.choose S.card = T.card * (T.card - 1).choose (S.card - 1) := by
    have haux : ∀ a b : ℕ, (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
      intro a
      induction a with
      | zero =>
        intro b
        cases b with
        | zero => simp
        | succ b' => simp [Nat.choose_eq_zero_of_lt]
      | succ a ih =>
        intro b
        cases b with
        | zero => simp
        | succ b' =>
          have h1 := ih (b' + 1)
          have h2 := ih b'
          have hch1 : (a + 1 + 1).choose (b' + 1 + 1) =
              (a + 1).choose (b' + 1) + (a + 1).choose (b' + 1 + 1) :=
            Nat.choose_succ_succ (a + 1) (b' + 1)
          have hch2 : (a + 1).choose (b' + 1) = a.choose b' + a.choose (b' + 1) :=
            Nat.choose_succ_succ a b'
          rw [hch1]
          nlinarith
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.card ≠ 0)
    rw [hs', ht']
    exact haux t' s'
  have hpos_ch : 0 < T.card.choose S.card := Nat.choose_pos hST
  have hmul : T.card.choose S.card * (S.card * crossEdges G S T) ≤
      T.card.choose S.card * (T.card * crossEdges G S T') := by
    calc T.card.choose S.card * (S.card * crossEdges G S T)
        = (S.card * T.card.choose S.card) * crossEdges G S T := by ring
      _ = T.card * ((T.card - 1).choose (S.card - 1) * crossEdges G S T) := by
          rw [hchoose_id]; ring
      _ ≤ T.card * (T.card.choose S.card * crossEdges G S T') :=
          Nat.mul_le_mul_left T.card hsum_le
      _ = T.card.choose S.card * (T.card * crossEdges G S T') := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos_ch

/-- Deterministic max-cut: any vertex subset `T` admits a bipartition `A ∪ B = T` with
    `4 * crossEdges G A B ≥ twiceInduced G T`. -/
private lemma exists_max_cut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) :
    ∃ A ⊆ T, twiceInduced G T ≤ 4 * crossEdges G A (T \ A) := by
  classical
  have hne : T.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset T⟩
  obtain ⟨A, hA_pow, hA_max⟩ :=
    Finset.exists_max_image T.powerset (fun X => crossEdges G X (T \ X)) hne
  have hA_sub : A ⊆ T := Finset.mem_powerset.mp hA_pow
  let B := T \ A
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = T := Finset.union_sdiff_of_subset hA_sub
  -- For every `a ∈ A`, moving `a` from `A` to `B` cannot increase `crossEdges`.
  have hdegA : ∀ a ∈ A, (A.filter (G.Adj a)).card ≤ (B.filter (G.Adj a)).card := by
    intro a ha
    let A' := A.erase a
    have hA'_sub : A' ⊆ T := (Finset.erase_subset a A).trans hA_sub
    have hB' : T \ A' = insert a B := by
      ext x
      simp only [A', B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [hA_sub ha]
      · simp [hxa]
    have hle : crossEdges G A' (T \ A') ≤ crossEdges G A B :=
      hA_max A' (Finset.mem_powerset.mpr hA'_sub)
    rw [hB'] at hle
    -- Expand both `crossEdges G A' (insert a B)` and `crossEdges G A B`.
    have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
    have h1 : crossEdges G A' (insert a B) =
        crossEdges G A' B + (A'.filter (G.Adj a)).card := by
      unfold crossEdges
      have hterm : ∀ x ∈ A', ((insert a B).filter (G.Adj x)).card =
          (B.filter (G.Adj x)).card + (if G.Adj x a then 1 else 0) := by
        intro x _
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm => haB (Finset.mem_filter.mp hm).1)]
        · omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : G.Adj x a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a x := fun hax => h hax.symm
        simp [h, h']
    have h2 : crossEdges G A B = crossEdges G A' B + (B.filter (G.Adj a)).card := by
      unfold crossEdges
      have hA_eq : A = insert a A' := (Finset.insert_erase ha).symm
      conv_lhs => rw [hA_eq]
      rw [Finset.sum_insert (Finset.notMem_erase a A), add_comm]
    have h3 : (A'.filter (G.Adj a)).card = (A.filter (G.Adj a)).card := by
      congr 1
      ext x
      simp only [A', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hadj⟩ => ⟨hx, hadj⟩,
             fun ⟨hx, hadj⟩ => ⟨⟨fun hxa => G.loopless.irrefl a (hxa ▸ hadj), hx⟩, hadj⟩⟩
    omega
  -- Symmetrically for every `b ∈ B`.
  have hdegB : ∀ b ∈ B, (B.filter (G.Adj b)).card ≤ (A.filter (G.Adj b)).card := by
    intro b hb
    let A' := insert b A
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
    have hA'_sub : A' ⊆ T := Finset.insert_subset hbT hA_sub
    have hB' : T \ A' = B.erase b := by
      ext x
      simp only [A', B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hle : crossEdges G A' (T \ A') ≤ crossEdges G A B :=
      hA_max A' (Finset.mem_powerset.mpr hA'_sub)
    rw [hB', crossEdges_comm G A' (B.erase b), crossEdges_comm G A B] at hle
    have h1 : crossEdges G (B.erase b) (insert b A) =
        crossEdges G (B.erase b) A + ((B.erase b).filter (G.Adj b)).card := by
      unfold crossEdges
      have hterm : ∀ x ∈ B.erase b, ((insert b A).filter (G.Adj x)).card =
          (A.filter (G.Adj x)).card + (if G.Adj x b then 1 else 0) := by
        intro x _
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm => hbA (Finset.mem_filter.mp hm).1)]
        · omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : G.Adj x b
      · simp [h, h.symm]
      · have h' : ¬ G.Adj b x := fun hbx => h hbx.symm
        simp [h, h']
    have h2 : crossEdges G B A = crossEdges G (B.erase b) A + (A.filter (G.Adj b)).card := by
      unfold crossEdges
      have hB_eq : B = insert b (B.erase b) := (Finset.insert_erase hb).symm
      conv_lhs => rw [hB_eq]
      rw [Finset.sum_insert (Finset.notMem_erase b B), add_comm]
    have h3 : ((B.erase b).filter (G.Adj b)).card = (B.filter (G.Adj b)).card := by
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hadj⟩ => ⟨hx, hadj⟩,
             fun ⟨hx, hadj⟩ => ⟨⟨fun hxb => G.loopless.irrefl b (hxb ▸ hadj), hx⟩, hadj⟩⟩
    have hle' : crossEdges G (B.erase b) (insert b A) ≤ crossEdges G B A := hle
    omega
  refine ⟨A, hA_sub, ?_⟩
  have hunion : twiceInduced G T = twiceInduced G A + twiceInduced G B + 2 * crossEdges G A B := by
    rw [← hAB_union, twiceInduced_union_disjoint G hAB]
  have hA_le : twiceInduced G A ≤ crossEdges G A B :=
    Finset.sum_le_sum (fun a ha => hdegA a ha)
  have hB_le : twiceInduced G B ≤ crossEdges G A B := by
    rw [crossEdges_comm]
    exact Finset.sum_le_sum (fun b hb => hdegB b hb)
  change twiceInduced G T ≤ 4 * crossEdges G A B
  omega

/-- Deterministic regularization (replaces Erdős–Simonovits + Chernoff):
    any `n`-vertex graph with `e(G) ≥ C * n^{1 + α}` (`1/3 ≤ α < 1/2`, `C > 0`) contains
    disjoint nonempty `A, B ⊆ Fin n` and `δ > 0` with `K' = 262144` such that:
    - `(C / 8) * |B|^α ≤ δ`,
    - every `a ∈ A` has at least `δ` neighbors in `B`,
    - every `b ∈ B` has at most `K' * δ` neighbors in `A`,
    - `|B| ≤ K' * |A|`. -/
private lemma exists_almost_regular_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α C : ℝ} (hα_lo : (1 : ℝ) / 3 ≤ α) (hα_hi : α < (1 : ℝ) / 2)
    (hC : 0 < C) (hedge : C * (n : ℝ) ^ (1 + α) ≤ (G.edgeFinset.card : ℝ)) (hn : 1 ≤ n) :
    ∃ (A B : Finset (Fin n)) (δ : ℝ),
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ 0 < δ ∧
      (C / 8) * (B.card : ℝ) ^ α ≤ δ ∧
      (∀ a ∈ A, δ ≤ ((B.filter (G.Adj a)).card : ℝ)) ∧
      (∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ (262144 : ℝ) * δ) ∧
      (B.card : ℝ) ≤ (262144 : ℝ) * (A.card : ℝ) := by
  classical
  -- Step 1: Choose nonempty `W ⊆ univ` maximizing `twiceInduced G W / |W|^(1 + α)`.
  let cands := (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty
  have hcands_ne : cands.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), ?_⟩⟩
    exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let score : Finset (Fin n) → ℝ := fun W => (twiceInduced G W : ℝ) / (W.card : ℝ) ^ (1 + α)
  obtain ⟨W, hW_mem, hW_max⟩ := Finset.exists_max_image cands score hcands_ne
  have hW_ne : W.Nonempty := (Finset.mem_filter.mp hW_mem).2
  have hm_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hW_ge_univ : score Finset.univ ≤ score W :=
    hW_max Finset.univ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _),
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))⟩)
  have hD_ge : 2 * C ≤ score W := by
    have huniv_score : 2 * C ≤ score Finset.univ := by
      unfold score
      rw [twiceInduced_univ, Finset.card_univ, Fintype.card_fin]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_pos : 0 < (n : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hn_pos _
      rw [le_div_iff₀ hpow_pos]
      push_cast
      linarith
    exact huniv_score.trans hW_ge_univ
  set D : ℝ := score W
  set E : ℝ := (twiceInduced G W : ℝ)
  set m : ℝ := (W.card : ℝ)
  have hD_pos : 0 < D := by linarith
  have hE_eq : E = D * m ^ (1 + α) := by
    have hpow_pos : 0 < m ^ (1 + α) := Real.rpow_pos_of_pos hm_pos _
    dsimp only [D, score, E, m]
    exact (div_mul_cancel₀ _ (ne_of_gt hpow_pos)).symm
  have hE_pos : 0 < E := by
    rw [hE_eq]
    exact mul_pos hD_pos (Real.rpow_pos_of_pos hm_pos _)
  set d : ℝ := E / (2 * m)
  have hd_pos : 0 < d := div_pos hE_pos (by linarith)
  -- Step 2: Delete high-degree vertices `S = {v ∈ W | 32768 * d < deg_W(v)}`.
  let K : ℕ := 32768
  let S := W.filter (fun v => (K : ℝ) * d < ((W.filter (G.Adj v)).card : ℝ))
  let T := W \ S
  have hST_disj : Disjoint S T := Finset.disjoint_sdiff
  have hST_union : S ∪ T = W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  -- Bound `|S| ≤ 2 * m / K`.
  have hS_card_le : (S.card : ℝ) ≤ 2 * m / (K : ℝ) := by
    have h1 : (S.card : ℝ) * ((K : ℝ) * d) ≤ ∑ v ∈ S, ((W.filter (G.Adj v)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun v hv => le_of_lt (Finset.mem_filter.mp hv).2)
    have h2 : ∑ v ∈ S, ((W.filter (G.Adj v)).card : ℝ) ≤ E := by
      dsimp only [E]
      have : ∑ v ∈ S, (W.filter (G.Adj v)).card ≤ twiceInduced G W :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact_mod_cast this
    have h3 : (S.card : ℝ) * ((K : ℝ) * d) ≤ 2 * m * d := by
      have : E = 2 * m * d := by dsimp only [d]; field_simp
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    rw [le_div_iff₀ hK_pos]
    nlinarith
  -- Bound `twiceInduced G S ≤ E / 16`.
  have hS_edges : (twiceInduced G S : ℝ) ≤ E / 16 := by
    by_cases hS_empty : S = ∅
    · simp [hS_empty, twiceInduced]; linarith
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hS_max : score S ≤ D :=
        hW_max S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS_ne⟩)
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      have hpowS_pos : 0 < (S.card : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hS_pos _
      have h1 : (twiceInduced G S : ℝ) ≤ D * (S.card : ℝ) ^ (1 + α) :=
        (div_le_iff₀ hpowS_pos).mp hS_max
      have h2 : (S.card : ℝ) ^ (1 + α) ≤ (2 * m / (K : ℝ)) ^ (1 + α) :=
        Real.rpow_le_rpow (le_of_lt hS_pos) hS_card_le (by linarith)
      have h3 : (2 * m / (K : ℝ)) ^ (1 + α) = (2 / (K : ℝ)) ^ (1 + α) * m ^ (1 + α) := by
        rw [show 2 * m / (K : ℝ) = (2 / (K : ℝ)) * m by ring,
          Real.mul_rpow (by positivity) (le_of_lt hm_pos)]
      have h4 : (2 / (K : ℝ)) ^ (1 + α) ≤ (1 : ℝ) / 16 := by
        have hbase : (2 : ℝ) / (K : ℝ) ≤ 1 / 16 := by norm_num [K]
        have hbase_le1 : (2 : ℝ) / (K : ℝ) ≤ 1 := by norm_num [K]
        calc (2 / (K : ℝ)) ^ (1 + α)
            ≤ (2 / (K : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 (by linarith)
          _ = 2 / (K : ℝ) := Real.rpow_one _
          _ ≤ 1 / 16 := hbase
      rw [hE_eq]
      calc (twiceInduced G S : ℝ)
          ≤ D * (S.card : ℝ) ^ (1 + α) := h1
        _ ≤ D * ((2 / (K : ℝ)) ^ (1 + α) * m ^ (1 + α)) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hD_pos)
        _ ≤ D * ((1 / 16) * m ^ (1 + α)) := by
            gcongr
        _ = D * m ^ (1 + α) / 16 := by ring
  -- Bound `2 * crossEdges G S T ≤ E / 4`.
  have hST_edges : (2 * crossEdges G S T : ℝ) ≤ E / 4 := by
    by_cases hS_empty : S = ∅
    · simp [hS_empty, crossEdges]; linarith
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      have hS_le_T : S.card ≤ T.card := by
        have hcard_sum : S.card + T.card = W.card := by
          rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
        have hS_half : (S.card : ℝ) ≤ m / 2 := by
          have : 2 / (K : ℝ) ≤ 1 / 2 := by norm_num [K]
          nlinarith
        have hS_le_m : 2 * S.card ≤ W.card := by
          have : (2 * S.card : ℝ) ≤ (W.card : ℝ) := by linarith
          exact_mod_cast this
        omega
      obtain ⟨T', hT'_mem, hT'_ge⟩ := exists_subset_crossEdges_ge G S T hS_ne.card_pos hS_le_T
      have hT'_sub : T' ⊆ T := (Finset.mem_powersetCard.mp hT'_mem).1
      have hT'_card : T'.card = S.card := (Finset.mem_powersetCard.mp hT'_mem).2
      have hST'_disj : Disjoint S T' := Finset.disjoint_of_subset_right hT'_sub hST_disj
      have hST'_card : (S ∪ T').card = 2 * S.card := by
        rw [Finset.card_union_of_disjoint hST'_disj, hT'_card]; ring
      have hST'_ne : (S ∪ T').Nonempty := hS_ne.mono Finset.subset_union_left
      have hST'_max : score (S ∪ T') ≤ D :=
        hW_max (S ∪ T') (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hST'_ne⟩)
      have h2S_pos : (0 : ℝ) < (2 * (S.card : ℝ)) := by linarith
      have h2cross_le : (2 * crossEdges G S T' : ℝ) ≤ (twiceInduced G (S ∪ T') : ℝ) := by
        have : 2 * crossEdges G S T' ≤ twiceInduced G (S ∪ T') := by
          rw [twiceInduced_union_disjoint G hST'_disj]; omega
        exact_mod_cast this
      have h2cross_bound : (2 * crossEdges G S T' : ℝ) ≤ D * (2 * (S.card : ℝ)) ^ (1 + α) := by
        have hpow_pos : 0 < ((S ∪ T').card : ℝ) ^ (1 + α) :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr hST'_ne.card_pos) _
        have h1 : (twiceInduced G (S ∪ T') : ℝ) ≤ D * ((S ∪ T').card : ℝ) ^ (1 + α) :=
          (div_le_iff₀ hpow_pos).mp hST'_max
        rw [hST'_card] at h1
        push_cast at h1
        exact h2cross_le.trans h1
      have hT_le_m : (T.card : ℝ) ≤ m := by
        dsimp only [m]
        have : T.card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
        exact_mod_cast this
      have hcross_ratio : (S.card : ℝ) * (2 * crossEdges G S T : ℝ) ≤
          m * (D * (2 * (S.card : ℝ)) ^ (1 + α)) := by
        have h1 : (S.card : ℝ) * (2 * crossEdges G S T : ℝ) ≤
            (T.card : ℝ) * (2 * crossEdges G S T' : ℝ) := by
          have : S.card * (2 * crossEdges G S T) ≤ T.card * (2 * crossEdges G S T') := by
            linarith
          exact_mod_cast this
        calc (S.card : ℝ) * (2 * crossEdges G S T : ℝ)
            ≤ (T.card : ℝ) * (2 * crossEdges G S T' : ℝ) := h1
          _ ≤ m * (2 * crossEdges G S T' : ℝ) :=
              mul_le_mul_of_nonneg_right hT_le_m (by positivity)
          _ ≤ m * (D * (2 * (S.card : ℝ)) ^ (1 + α)) :=
              mul_le_mul_of_nonneg_left h2cross_bound (le_of_lt hm_pos)
      -- Divide by `S.card > 0` using `(2 * S.card)^(1+α) = 2^(1+α) * S.card * S.card^α`.
      have hpow_split : (2 * (S.card : ℝ)) ^ (1 + α) =
          (2 : ℝ) ^ (1 + α) * (S.card : ℝ) * (S.card : ℝ) ^ α := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hS_pos),
          Real.rpow_add hS_pos, Real.rpow_one]
        ring
      rw [hpow_split] at hcross_ratio
      have hdiv : (2 * crossEdges G S T : ℝ) ≤
          m * D * (2 : ℝ) ^ (1 + α) * (S.card : ℝ) ^ α := by
        have : (S.card : ℝ) * (2 * crossEdges G S T : ℝ) ≤
            (S.card : ℝ) * (m * D * (2 : ℝ) ^ (1 + α) * (S.card : ℝ) ^ α) := by
          linarith
        exact le_of_mul_le_mul_left this hS_pos
      have hSα : (S.card : ℝ) ^ α ≤ (2 / (K : ℝ)) ^ α * m ^ α := by
        calc (S.card : ℝ) ^ α
            ≤ (2 * m / (K : ℝ)) ^ α := Real.rpow_le_rpow (le_of_lt hS_pos) hS_card_le (by linarith)
          _ = (2 / (K : ℝ)) ^ α * m ^ α := by
              rw [show 2 * m / (K : ℝ) = (2 / (K : ℝ)) * m by ring,
                Real.mul_rpow (by positivity) (le_of_lt hm_pos)]
      -- Show `2^(1 + α) * (2 / K)^α ≤ 1/4` (since `K = 32768 = 32^3`, `α ≥ 1/3`, `α < 1/2`).
      have hconst : (2 : ℝ) ^ (1 + α) * (2 / (K : ℝ)) ^ α ≤ 1 / 4 := by
        have h2a : (2 : ℝ) ^ (1 + α) ≤ 4 := by
          calc (2 : ℝ) ^ (1 + α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
        have hKa : (2 / (K : ℝ)) ^ α ≤ (1 : ℝ) / 16 := by
          have hbase : (2 : ℝ) / (K : ℝ) = (1 / 16 : ℝ) ^ (3 : ℝ) * (1 / 4 : ℝ) := by norm_num [K]
          have hle_cube : (2 : ℝ) / (K : ℝ) ≤ (1 / 16 : ℝ) ^ (3 : ℝ) := by norm_num [K]
          calc (2 / (K : ℝ)) ^ α
              ≤ ((1 / 16 : ℝ) ^ (3 : ℝ)) ^ α :=
                Real.rpow_le_rpow (by positivity) hle_cube (by linarith)
            _ = (1 / 16 : ℝ) ^ (3 * α) := by rw [← Real.rpow_mul (by norm_num)]
            _ ≤ (1 / 16 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
            _ = 1 / 16 := Real.rpow_one _
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α),
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / (K : ℝ)) α]
      have hm_split : m * m ^ α = m ^ (1 + α) := by
        rw [Real.rpow_add hm_pos, Real.rpow_one]
      calc (2 * crossEdges G S T : ℝ)
          ≤ m * D * (2 : ℝ) ^ (1 + α) * ((2 / (K : ℝ)) ^ α * m ^ α) := by
            have hfac : 0 ≤ m * D * (2 : ℝ) ^ (1 + α) := by positivity
            exact hdiv.trans (mul_le_mul_of_nonneg_left hSα hfac)
        _ = ((2 : ℝ) ^ (1 + α) * (2 / (K : ℝ)) ^ α) * (D * (m * m ^ α)) := by ring
        _ ≤ (1 / 4) * (D * m ^ (1 + α)) := by
            rw [hm_split]
            exact mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = E / 4 := by rw [hE_eq]; ring
  -- Hence `twiceInduced G T ≥ E / 2`.
  have hT_edges : E / 2 ≤ (twiceInduced G T : ℝ) := by
    have hunion : (twiceInduced G W : ℝ) =
        (twiceInduced G S : ℝ) + (twiceInduced G T : ℝ) + (2 * crossEdges G S T : ℝ) := by
      have := twiceInduced_union_disjoint G hST_disj
      rw [hST_union] at this
      exact_mod_cast this
    linarith
  -- Step 3: Max-cut on `T` gives `A₀ ⊆ T`, `B₀ = T \ A₀` with `crossEdges G A₀ B₀ ≥ E / 8`.
  obtain ⟨A₀, hA₀_sub, hcut⟩ := exists_max_cut G T
  let B₀ := T \ A₀
  have hAB₀_disj : Disjoint A₀ B₀ := Finset.disjoint_sdiff
  have hcut_real : E / 8 ≤ (crossEdges G A₀ B₀ : ℝ) := by
    have h1 : (twiceInduced G T : ℝ) ≤ 4 * (crossEdges G A₀ B₀ : ℝ) := by exact_mod_cast hcut
    linarith
  -- Step 4: Maximize `Φ(A, B) = crossEdges G A B - δ * (|A| + |B|)` over `A ⊆ A₀, B ⊆ B₀`
  -- with `δ = d / 8 = E / (16 * m)`.
  set δ : ℝ := d / 8
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let pairs := A₀.powerset ×ˢ B₀.powerset
  have hpairs_ne : pairs.Nonempty :=
    ⟨(A₀, B₀), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _),
      Finset.mem_powerset.mpr (Subset.refl _)⟩⟩
  let Φ : Finset (Fin n) × Finset (Fin n) → ℝ :=
    fun p => (crossEdges G p.1 p.2 : ℝ) - δ * ((p.1.card : ℝ) + (p.2.card : ℝ))
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_max⟩ := Finset.exists_max_image pairs Φ hpairs_ne
  have hA_sub : A ⊆ A₀ := Finset.mem_powerset.mp (Finset.mem_product.mp hAB_mem).1
  have hB_sub : B ⊆ B₀ := Finset.mem_powerset.mp (Finset.mem_product.mp hAB_mem).2
  have hAB_disj : Disjoint A B := hAB₀_disj.mono hA_sub hB_sub
  have hΦ_pos : 0 < Φ (A, B) := by
    have hΦ₀ : E / 16 ≤ Φ (A₀, B₀) := by
      dsimp only [Φ]
      have hcard_le : ((A₀.card : ℝ) + (B₀.card : ℝ)) ≤ m := by
        dsimp only [m]
        have h1 : A₀.card + B₀.card = T.card := by
          rw [← Finset.card_union_of_disjoint hAB₀_disj, Finset.union_sdiff_of_subset hA₀_sub]
        have h2 : T.card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
        have h3 : A₀.card + B₀.card ≤ W.card := h1 ▸ h2
        exact_mod_cast h3
      have hδm : δ * m = E / 16 := by dsimp only [δ, d]; field_simp; ring
      nlinarith
    have hle : Φ (A₀, B₀) ≤ Φ (A, B) :=
      hAB_max (A₀, B₀) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _),
        Finset.mem_powerset.mpr (Subset.refl _)⟩)
    linarith
  have hcross_pos : 0 < crossEdges G A B := by
    have h1 : (0 : ℝ) < (crossEdges G A B : ℝ) := by
      dsimp only [Φ] at hΦ_pos
      nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) by positivity]
    exact_mod_cast h1
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h, crossEdges] at hcross_pos
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h, crossEdges] at hcross_pos
  -- Minimum degree on `A` and `B` from maximality of `Φ(A, B)`.
  have hminA : ∀ a ∈ A, δ ≤ ((B.filter (G.Adj a)).card : ℝ) := by
    intro a ha
    have hmem' : (A.erase a, B) ∈ pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a A).trans hA_sub),
        Finset.mem_powerset.mpr hB_sub⟩
    have hle : Φ (A.erase a, B) ≤ Φ (A, B) := hAB_max (A.erase a, B) hmem'
    have hce : crossEdges G A B = crossEdges G (A.erase a) B + (B.filter (G.Adj a)).card := by
      unfold crossEdges
      conv_lhs => rw [← Finset.insert_erase ha]
      rw [Finset.sum_insert (Finset.notMem_erase a A), add_comm]
    have hcardA : (A.erase a).card + 1 = A.card := by
      rw [Finset.card_erase_of_mem ha]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)
    dsimp only [Φ] at hle
    have hceR : (crossEdges G A B : ℝ) =
        (crossEdges G (A.erase a) B : ℝ) + ((B.filter (G.Adj a)).card : ℝ) := by exact_mod_cast hce
    have hcardR : ((A.erase a).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hcardA
    nlinarith
  have hminB : ∀ b ∈ B, δ ≤ ((A.filter (G.Adj b)).card : ℝ) := by
    intro b hb
    have hmem' : (A, B.erase b) ∈ pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA_sub,
        Finset.mem_powerset.mpr ((Finset.erase_subset b B).trans hB_sub)⟩
    have hle : Φ (A, B.erase b) ≤ Φ (A, B) := hAB_max (A, B.erase b) hmem'
    have hce : crossEdges G A B = crossEdges G A (B.erase b) + (A.filter (G.Adj b)).card := by
      rw [crossEdges_comm G A B, crossEdges_comm G A (B.erase b)]
      unfold crossEdges
      conv_lhs => rw [← Finset.insert_erase hb]
      rw [Finset.sum_insert (Finset.notMem_erase b B), add_comm]
    have hcardB : (B.erase b).card + 1 = B.card := by
      rw [Finset.card_erase_of_mem hb]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hb⟩)
    dsimp only [Φ] at hle
    have hceR : (crossEdges G A B : ℝ) =
        (crossEdges G A (B.erase b) : ℝ) + ((A.filter (G.Adj b)).card : ℝ) := by exact_mod_cast hce
    have hcardR : ((B.erase b).card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hcardB
    nlinarith
  -- Maximum degree on `B` (and `A`) from `A ∪ B ⊆ T = W \ S`.
  have hmax_T : ∀ v ∈ T, ((W.filter (G.Adj v)).card : ℝ) ≤ (K : ℝ) * d := by
    intro v hv
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    by_contra hgt
    push Not at hgt
    exact hvS (Finset.mem_filter.mpr ⟨hvW, hgt⟩)
  have hmaxB : ∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ (262144 : ℝ) * δ := by
    intro b hb
    have hbT : b ∈ T := (Finset.mem_sdiff.mp (hB_sub hb)).1
    have hA_W : A ⊆ W := hA_sub.trans (hA₀_sub.trans Finset.sdiff_subset)
    have hle : (A.filter (G.Adj b)).card ≤ (W.filter (G.Adj b)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hA_W)
    have h1 : ((A.filter (G.Adj b)).card : ℝ) ≤ (K : ℝ) * d :=
      (Nat.cast_le.mpr hle).trans (hmax_T b hbT)
    have hK8 : (K : ℝ) * d = (262144 : ℝ) * δ := by dsimp only [K, δ]; ring
    linarith
  have hmaxA : ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ (262144 : ℝ) * δ := by
    intro a ha
    have haT : a ∈ T := hA₀_sub (hA_sub ha)
    have hB_W : B ⊆ W := hB_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
    have hle : (B.filter (G.Adj a)).card ≤ (W.filter (G.Adj a)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hB_W)
    have h1 : ((B.filter (G.Adj a)).card : ℝ) ≤ (K : ℝ) * d :=
      (Nat.cast_le.mpr hle).trans (hmax_T a haT)
    have hK8 : (K : ℝ) * d = (262144 : ℝ) * δ := by dsimp only [K, δ]; ring
    linarith
  -- Bound `δ ≥ (C / 8) * |B|^α` and `|B| ≤ 262144 * |A|`.
  have hδ_lower : (C / 8) * (B.card : ℝ) ^ α ≤ δ := by
    have hB_le_m : (B.card : ℝ) ≤ m := by
      dsimp only [m]
      have : B.card ≤ W.card := Finset.card_le_card (hB_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      exact_mod_cast this
    have hBα_le : (B.card : ℝ) ^ α ≤ m ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le_m (by linarith)
    have hd_eq : δ = (D / 16) * m ^ α := by
      dsimp only [δ, d]
      rw [hE_eq, Real.rpow_add hm_pos, Real.rpow_one]
      field_simp
      ring
    rw [hd_eq]
    have hD16 : C / 8 ≤ D / 16 := by linarith
    calc (C / 8) * (B.card : ℝ) ^ α
        ≤ (C / 8) * m ^ α := mul_le_mul_of_nonneg_left hBα_le (by linarith)
      _ ≤ (D / 16) * m ^ α := mul_le_mul_of_nonneg_right hD16 (Real.rpow_nonneg (le_of_lt hm_pos) _)
  have hBA : (B.card : ℝ) ≤ (262144 : ℝ) * (A.card : ℝ) := by
    have hlo : (B.card : ℝ) * δ ≤ (crossEdges G A B : ℝ) := by
      rw [crossEdges_comm]
      unfold crossEdges
      rw [← nsmul_eq_mul, ← Finset.sum_const, Nat.cast_sum]
      exact Finset.sum_le_sum (fun b hb => hminB b hb)
    have hhi : (crossEdges G A B : ℝ) ≤ (A.card : ℝ) * ((262144 : ℝ) * δ) := by
      unfold crossEdges
      rw [← nsmul_eq_mul, ← Finset.sum_const, Nat.cast_sum]
      exact Finset.sum_le_sum (fun a ha => hmaxA a ha)
    nlinarith
  exact ⟨A, B, δ, hAB_disj, hA_ne, hB_ne, hδ_pos, hδ_lower, hminA, hmaxB, hBA⟩

end Regularization

section JanzerCore

/-- Codegree of `u, v` inside `B`. -/
private def codegB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (u v : Fin n) : ℕ :=
  (B.filter (fun b => G.Adj u b ∧ G.Adj v b)).card

/-- Total ordered codegree weight `∑_{(u,v) ∈ U.offDiag} codegB G B u v`. -/
private def weightU {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B U : Finset (Fin n)) : ℕ :=
  ∑ p ∈ U.offDiag, codegB G B p.1 p.2

/-- Double-counting identity: `weightU G B U = ∑ b ∈ B, d_U(b) * (d_U(b) - 1)`. -/
private lemma weightU_eq_sum_B {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B U : Finset (Fin n)) :
    weightU G B U = ∑ b ∈ B, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1) := by
  classical
  have h1 : weightU G B U = ∑ p ∈ U.offDiag, ∑ b ∈ B, if G.Adj p.1 b ∧ G.Adj p.2 b then 1 else 0 := by
    unfold weightU codegB
    refine Finset.sum_congr rfl (fun p _ => Finset.card_filter _ _)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Finset.card_filter]
  have heq : (U.offDiag.filter (fun p => G.Adj p.1 b ∧ G.Adj p.2 b)) =
      (U.filter (G.Adj b)).offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hu, hv, hne⟩, h1, h2⟩
      exact ⟨⟨hu, h1.symm⟩, ⟨hv, h2.symm⟩, hne⟩
    · rintro ⟨⟨hu, h1⟩, ⟨hv, h2⟩, hne⟩
      exact ⟨⟨hu, hv, hne⟩, h1.symm, h2.symm⟩
  rw [heq, Finset.offDiag_card]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- Janzer Lemma 8 (ordered-pair version): if every `a ∈ U` has at least `δ` neighbors in `B`
    and `δ * |U| ≥ 2 * |B|`, then `weightU G B U ≥ (δ² / (2 * |B|)) * |U|²`. -/
private lemma janzer_lemma8 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B U : Finset (Fin n)) {δ : ℝ} (hB : B.Nonempty) (hδ : 0 < δ)
    (hmin : ∀ u ∈ U, δ ≤ ((B.filter (G.Adj u)).card : ℝ))
    (hU : 2 * (B.card : ℝ) ≤ δ * (U.card : ℝ)) :
    (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 ≤ (weightU G B U : ℝ) := by
  have _ := hδ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let dU : Fin n → ℝ := fun b => ((U.filter (G.Adj b)).card : ℝ)
  have hsum_dU : δ * (U.card : ℝ) ≤ ∑ b ∈ B, dU b := by
    have hswap : ∑ b ∈ B, (U.filter (G.Adj b)).card = ∑ u ∈ U, (B.filter (G.Adj u)).card :=
      crossEdges_comm G B U
    have hswapR : ∑ b ∈ B, dU b = ∑ u ∈ U, ((B.filter (G.Adj u)).card : ℝ) := by
      dsimp only [dU]
      exact_mod_cast hswap
    rw [hswapR]
    calc δ * (U.card : ℝ) = ∑ _u ∈ U, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, ((B.filter (G.Adj u)).card : ℝ) := Finset.sum_le_sum (fun u hu => hmin u hu)
  -- Cauchy–Schwarz: `(∑_{b ∈ B} dU b)^2 ≤ |B| * ∑_{b ∈ B} (dU b)^2`.
  have hcs : (∑ b ∈ B, dU b) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, (dU b) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B dU (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    linarith
  have hwt : (weightU G B U : ℝ) = ∑ b ∈ B, ((dU b) ^ 2 - dU b) := by
    rw [weightU_eq_sum_B, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    dsimp only [dU]
    cases h : (U.filter (G.Adj b)).card with
    | zero => simp
    | succ k => push_cast; ring
  rw [hwt, Finset.sum_sub_distrib]
  set S : ℝ := ∑ b ∈ B, dU b
  have hS_ge : 2 * (B.card : ℝ) ≤ S := hU.trans hsum_dU
  have hS_sq : S ^ 2 / (B.card : ℝ) ≤ ∑ b ∈ B, (dU b) ^ 2 := by
    rw [div_le_iff₀ hB_pos]
    linarith
  have hhalf : S ^ 2 / (2 * (B.card : ℝ)) ≤ S ^ 2 / (B.card : ℝ) - S := by
    have h1 : S ≤ S ^ 2 / (2 * (B.card : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h2 : S ^ 2 / (B.card : ℝ) = 2 * (S ^ 2 / (2 * (B.card : ℝ))) := by ring
    linarith
  have hS2 : (δ * (U.card : ℝ)) ^ 2 ≤ S ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg U.card)]
  have hstep : (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 ≤ S ^ 2 / (2 * (B.card : ℝ)) := by
    have h1 : (δ * (U.card : ℝ)) ^ 2 / (2 * (B.card : ℝ)) ≤ S ^ 2 / (2 * (B.card : ℝ)) :=
      div_le_div_of_nonneg_right hS2 (by linarith)
    linarith [show (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 =
      (δ * (U.card : ℝ)) ^ 2 / (2 * (B.card : ℝ)) by ring]
  linarith

/-- Janzer Lemma 10 + Corollary 11: if `G` is `SubdivCliqueGraph t`-free (`t ≥ 3`) on disjoint
    `A, B` with min degree `≥ δ` on `A`, then for any `U ⊆ A` with `8 * t * |B| ≤ δ * |U|`,
    the number of ordered light pairs `(u, v) ∈ U.offDiag` (`1 ≤ codegB u v < t.choose 2`) is
    at least `(δ² / (4 * t³ * |B|)) * |U|²`. -/
private lemma janzer_corollary11 {n t : ℕ} (ht : 3 ≤ t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B U : Finset (Fin n)) (hAB : Disjoint A B) (hUA : U ⊆ A) (hB : B.Nonempty)
    (hfree : IsEmpty (SimpleGraph.Copy (SubdivCliqueGraph t) G))
    {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ u ∈ U, δ ≤ ((B.filter (G.Adj u)).card : ℝ))
    (hU : 8 * (t : ℝ) * (B.card : ℝ) ≤ δ * (U.card : ℝ)) :
    (δ ^ 2 / (4 * (t : ℝ) ^ 3 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 ≤
      ((U.offDiag.filter (fun p => 1 ≤ codegB G B p.1 p.2 ∧ codegB G B p.1 p.2 < t.choose 2)).card : ℝ) := by
  classical
  let lightPairs := U.offDiag.filter
    (fun p => 1 ≤ codegB G B p.1 p.2 ∧ codegB G B p.1 p.2 < t.choose 2)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hU_2 : 2 * (B.card : ℝ) ≤ δ * (U.card : ℝ) := by nlinarith
  have hW_ge : (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 ≤ (weightU G B U : ℝ) :=
    janzer_lemma8 G B U hB hδ hmin hU_2
  -- Show `weightU G B U ≥ 32 * t^2 * |B|`.
  have hW_big : 32 * (t : ℝ) ^ 2 * (B.card : ℝ) ≤ (weightU G B U : ℝ) := by
    have h1 : (8 * (t : ℝ) * (B.card : ℝ)) ^ 2 ≤ (δ * (U.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hU 2
    have h2 : 32 * (t : ℝ) ^ 2 * (B.card : ℝ) =
        (8 * (t : ℝ) * (B.card : ℝ)) ^ 2 / (2 * (B.card : ℝ)) := by
      field_simp; ring
    have h3 : (8 * (t : ℝ) * (B.card : ℝ)) ^ 2 / (2 * (B.card : ℝ)) ≤
        (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 := by
      have : (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 =
          (δ * (U.card : ℝ)) ^ 2 / (2 * (B.card : ℝ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h1 (by linarith)
    linarith
  -- For each `b ∈ B`, Turán's theorem on the heavy-pair graph inside `N_U(b)` gives a lower bound
  -- on the number of ordered light pairs inside `N_U(b)`.
  let lightAt (b : Fin n) :=
    (U.filter (G.Adj b)).offDiag.filter
      (fun p => 1 ≤ codegB G B p.1 p.2 ∧ codegB G B p.1 p.2 < t.choose 2)
  have hlightAt_bound : ∀ b ∈ B,
      let k := (U.filter (G.Adj b)).card
      2 * (t - 1) ≤ k →
      k * (k - 1) ≤ 2 * t * (lightAt b).card := by
    intro b hb k hk
    let Nb := U.filter (G.Adj b)
    let H : SimpleGraph Nb :=
      { Adj := fun u v => u ≠ v ∧ t.choose 2 ≤ codegB G B u.1 v.1
        symm := ⟨fun u v ⟨hne, hcd⟩ => by
          refine ⟨hne.symm, ?_⟩
          unfold codegB at hcd ⊢
          have : B.filter (fun w => G.Adj v.1 w ∧ G.Adj u.1 w) =
              B.filter (fun w => G.Adj u.1 w ∧ G.Adj v.1 w) := by
            ext w; simp [and_comm]
          rwa [this]⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hcf : H.CliqueFree t := by
      intro s hs
      have hY_sub : s.image Subtype.val ⊆ A := by
        intro v hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        exact hUA (Finset.mem_filter.mp u.2).1
      have hY_card : (s.image Subtype.val).card = t := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq]
      have hheavy : ∀ u ∈ s.image Subtype.val, ∀ v ∈ s.image Subtype.val, u ≠ v →
          t.choose 2 ≤ codegB G B u v := by
        intro u hu v hv huv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact (hs.isClique hu' hv' (fun h => huv (congrArg Subtype.val h))).2
      exact hfree.false (exists_copy_of_heavy_clique G A B hAB (s.image Subtype.val) hY_sub hY_card hheavy).some
    have hcf' : H.CliqueFree ((t - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
    have hTuran1 : H.edgeFinset.card ≤ turanNumber k (t - 1) := by
      have hcard : Fintype.card Nb = k := Fintype.card_coe Nb
      have h1 := hcf'.card_edgeFinset_le
      rwa [hcard] at h1
    have hTuran2 : 2 * (t - 1) * turanNumber k (t - 1) ≤ (t - 2) * k ^ 2 := by
      have hsub : (t - 1) - 1 = t - 2 := by omega
      simpa [hsub] using (mul_turanNumber_le (n := k) (r := t - 1))
    have hTuran : 2 * (t - 1) * H.edgeFinset.card ≤ (t - 2) * k ^ 2 :=
      (Nat.mul_le_mul_left (2 * (t - 1)) hTuran1).trans hTuran2
    have hsplit : 2 * H.edgeFinset.card + (lightAt b).card = k * k - k := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Nb.offDiag)
        (p := fun p => t.choose 2 ≤ codegB G B p.1 p.2)
      have hnot : Nb.offDiag.filter (fun p => ¬ t.choose 2 ≤ codegB G B p.1 p.2) = lightAt b := by
        ext ⟨u, v⟩
        simp only [lightAt, Nb, Finset.mem_filter, Finset.mem_offDiag, not_le]
        constructor
        · rintro ⟨⟨⟨hu, hbu⟩, ⟨hv, hbv⟩, hne⟩, hlt⟩
          refine ⟨⟨⟨hu, hbu⟩, ⟨hv, hbv⟩, hne⟩, ?_, hlt⟩
          exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbu.symm, hbv.symm⟩⟩
        · rintro ⟨hmem, _, hlt⟩
          exact ⟨hmem, hlt⟩
      rw [hnot, Finset.offDiag_card] at hpart
      have hheavy_eq : (Nb.offDiag.filter (fun p => t.choose 2 ≤ codegB G B p.1 p.2)).card =
          2 * H.edgeFinset.card := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p hp =>
          ⟨⟨p.1, (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1⟩,
           ⟨p.2, (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.1⟩⟩) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [mem_neighborFinset]
          exact ⟨fun h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
            (congrArg Subtype.val h), (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (congrArg (fun q : Σ _ : Nb, Nb => q.1.1) heq)
            (congrArg (fun q : Σ _ : Nb, Nb => q.2.1) heq)
        · intro q hq
          rw [Finset.mem_sigma] at hq
          have hadj := (mem_neighborFinset H q.1 q.2).mp hq.2
          refine ⟨(q.1.1, q.2.1), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_offDiag]
            exact ⟨⟨q.1.2, q.2.2, fun h => hadj.1 (Subtype.ext h)⟩, hadj.2⟩
          · cases q; rfl
      rw [← hheavy_eq]
      exact hpart
    -- Combine `hTuran`, `hsplit`, and `2 * (t - 1) ≤ k` in `ℤ`.
    have hmul : (t - 1) * (2 * H.edgeFinset.card) ≤ (t - 2) * k ^ 2 := by
      have : (t - 1) * (2 * H.edgeFinset.card) = 2 * (t - 1) * H.edgeFinset.card := by ring
      rw [this]; exact hTuran
    have hk_le_sq : k ≤ k * k := Nat.le_mul_self k
    have hk_pos : 1 ≤ k := by omega
    have hkk : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hkk]
    zify [hk_le_sq] at hsplit hmul hk ⊢
    have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    have ht2 : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
    rw [ht1, ht2] at hmul
    rw [ht1] at hk
    nlinarith
  -- Double-count `∑ b ∈ B, (lightAt b).card ≤ t.choose 2 * lightPairs.card`.
  have hdouble : ∑ b ∈ B, (lightAt b).card ≤ t.choose 2 * lightPairs.card := by
    have hswap : ∑ b ∈ B, (lightAt b).card = ∑ p ∈ lightPairs, codegB G B p.1 p.2 := by
      unfold codegB
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ b ∈ B, ∑ _p ∈ lightAt b, 1
          = ∑ b ∈ B, ∑ p ∈ lightPairs, if p ∈ lightAt b then 1 else 0 := by
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [← Finset.sum_filter]
              congr 1
              ext ⟨u, v⟩
              simp only [lightAt, lightPairs, Finset.mem_filter, Finset.mem_offDiag]
              tauto
        _ = ∑ p ∈ lightPairs, ∑ b ∈ B, if p ∈ lightAt b then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ lightPairs, ∑ _b ∈ B.filter (fun b => G.Adj p.1 b ∧ G.Adj p.2 b), 1 := by
              refine Finset.sum_congr rfl (fun p hp => ?_)
              rw [← Finset.sum_filter]
              congr 1
              ext b
              have hp1 := Finset.mem_filter.mp hp
              have hp_off := Finset.mem_offDiag.mp hp1.1
              simp only [lightAt, Finset.mem_filter, Finset.mem_offDiag]
              constructor
              · rintro ⟨hb, ⟨⟨_, h1⟩, ⟨_, h2⟩, _⟩, _⟩
                exact ⟨hb, h1.symm, h2.symm⟩
              · rintro ⟨hb, h1, h2⟩
                exact ⟨hb, ⟨⟨hp_off.1, h1.symm⟩, ⟨hp_off.2.1, h2.symm⟩, hp_off.2.2⟩, hp1.2⟩
    rw [hswap]
    calc ∑ p ∈ lightPairs, codegB G B p.1 p.2
        ≤ ∑ _p ∈ lightPairs, t.choose 2 :=
          Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2.2)
      _ = t.choose 2 * lightPairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Split `weightU G B U` into `k_b < 2*(t - 1)` (small) and `k_b ≥ 2*(t - 1)` (large).
  let Bbig := B.filter (fun b => 2 * (t - 1) ≤ (U.filter (G.Adj b)).card)
  let Bsmall := B.filter (fun b => ¬ 2 * (t - 1) ≤ (U.filter (G.Adj b)).card)
  have hW_split : weightU G B U =
      (∑ b ∈ Bbig, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1)) +
      (∑ b ∈ Bsmall, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1)) := by
    rw [weightU_eq_sum_B, ← Finset.sum_filter_add_sum_filter_not B
      (fun b => 2 * (t - 1) ≤ (U.filter (G.Adj b)).card)]
  have hsmall_le : ∑ b ∈ Bsmall, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1) ≤
      4 * t ^ 2 * B.card := by
    calc ∑ b ∈ Bsmall, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1)
        ≤ ∑ _b ∈ Bsmall, (2 * t) * (2 * t) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          have hlt : (U.filter (G.Adj b)).card < 2 * (t - 1) := by
            have := (Finset.mem_filter.mp hb).2; omega
          exact Nat.mul_le_mul (by omega) (by omega)
      _ = Bsmall.card * (4 * t ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ B.card * (4 * t ^ 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 4 * t ^ 2 * B.card := by ring
  have hbig_le : ∑ b ∈ Bbig, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1) ≤
      2 * t * (t.choose 2 * lightPairs.card) := by
    calc ∑ b ∈ Bbig, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1)
        ≤ ∑ b ∈ Bbig, 2 * t * (lightAt b).card :=
          Finset.sum_le_sum (fun b hb =>
            hlightAt_bound b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
      _ = 2 * t * ∑ b ∈ Bbig, (lightAt b).card := by rw [← Finset.mul_sum]
      _ ≤ 2 * t * ∑ b ∈ B, (lightAt b).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ ≤ 2 * t * (t.choose 2 * lightPairs.card) := Nat.mul_le_mul_left _ hdouble
  -- Combine: `weightU G B U / 2 ≤ t^3 * lightPairs.card`.
  have hch_le : 2 * t.choose 2 ≤ t ^ 2 := by
    have h1 : 2 * t.choose 2 = t * (t - 1) :=
      Nat.choose_two_right t ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    rw [h1, sq]
    exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
  have hW_nat_bound : weightU G B U ≤ t ^ 3 * lightPairs.card + 4 * t ^ 2 * B.card := by
    have hbig_nat : ∑ b ∈ Bbig, (U.filter (G.Adj b)).card * ((U.filter (G.Adj b)).card - 1) ≤
        t ^ 3 * lightPairs.card := by
      have h1 : 2 * t * (t.choose 2 * lightPairs.card) ≤ t ^ 3 * lightPairs.card := by
        have : 2 * t * (t.choose 2 * lightPairs.card) = t * (2 * t.choose 2) * lightPairs.card := by ring
        rw [this]
        calc t * (2 * t.choose 2) * lightPairs.card
            ≤ t * t ^ 2 * lightPairs.card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t hch_le)
          _ = t ^ 3 * lightPairs.card := by ring
      exact hbig_le.trans h1
    omega
  have hW_splitR : (weightU G B U : ℝ) ≤
      (t : ℝ) ^ 3 * (lightPairs.card : ℝ) + 4 * (t : ℝ) ^ 2 * (B.card : ℝ) := by
    exact_mod_cast hW_nat_bound
  have hlight_ge : (weightU G B U : ℝ) / (2 * (t : ℝ) ^ 3) ≤ (lightPairs.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hfinal : (δ ^ 2 / (4 * (t : ℝ) ^ 3 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 ≤
      (weightU G B U : ℝ) / (2 * (t : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have : (δ ^ 2 / (4 * (t : ℝ) ^ 3 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 * (2 * (t : ℝ) ^ 3) =
        (δ ^ 2 / (2 * (B.card : ℝ))) * (U.card : ℝ) ^ 2 := by
      field_simp; ring
    linarith
  linarith

/-- Janzer Theorem 7 (specialized to `s = 1`, `K' = 262144`):
    every sufficiently dense almost-regular bipartite graph on `A ∪ B` contains a copy of
    `SubdivCliqueGraph t`. -/
private lemma janzer_theorem7 {n t : ℕ} (ht : 3 ≤ t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀_pos : 0 < c₀)
    (hminA : ∀ a ∈ A, δ ≤ ((B.filter (G.Adj a)).card : ℝ))
    (hmaxB : ∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ (262144 : ℝ) * δ)
    (hBA : (B.card : ℝ) ≤ (262144 : ℝ) * (A.card : ℝ))
    (hδ_lower : c₀ * (B.card : ℝ) ^ (((t : ℝ) - 2) / (2 * (t : ℝ) - 3)) ≤ δ)
    (hc₀_big : (8 * (t : ℝ) * (262144 : ℝ)) ≤ c₀ ∧
      2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) ≤ c₀ ^ (2 * t - 3)) :
    Nonempty (SimpleGraph.Copy (SubdivCliqueGraph t) G) := by
  classical
  by_contra hnot
  have hfree : IsEmpty (SimpleGraph.Copy (SubdivCliqueGraph t) G) := not_nonempty_iff.mp hnot
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB.card_pos
  -- First derive `δ² / (4 * t³ * |B|) ≤ 1` by applying Corollary 11 to `U = A`.
  have hA_thresh : 8 * (t : ℝ) * (B.card : ℝ) ≤ δ * (A.card : ℝ) := by
    have hδ_ge : 8 * (t : ℝ) * (262144 : ℝ) ≤ δ := by
      have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hpow_ge1 : (1 : ℝ) ≤ (B.card : ℝ) ^ (((t : ℝ) - 2) / (2 * (t : ℝ) - 3)) :=
        Real.one_le_rpow hB_ge1 (div_nonneg (by linarith) (by linarith))
      nlinarith [hc₀_big.1]
    nlinarith
  set p : ℝ := δ ^ 2 / (8 * (t : ℝ) ^ 3 * (B.card : ℝ))
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    have hcor := janzer_corollary11 ht G A B A hAB (Subset.refl A) hB hfree hδ hminA hA_thresh
    have hcard_le : ((A.offDiag.filter (fun q =>
        1 ≤ codegB G B q.1 q.2 ∧ codegB G B q.1 q.2 < t.choose 2)).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      have h1 : (A.offDiag.filter (fun q =>
          1 ≤ codegB G B q.1 q.2 ∧ codegB G B q.1 q.2 < t.choose 2)).card ≤ A.offDiag.card :=
        Finset.card_filter_le _ _
      have h2 : A.offDiag.card ≤ A.card ^ 2 := by
        rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
      exact_mod_cast h1.trans h2
    have h2p : 2 * p * (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 := by
      have : 2 * p = δ ^ 2 / (4 * (t : ℝ) ^ 3 * (B.card : ℝ)) := by
        dsimp only [p]; field_simp; ring
      rw [this]
      exact hcor.trans hcard_le
    nlinarith [sq_pos_of_pos hA_pos]
  -- Key exponent identity: `δ^(2t - 3) ≥ c₀^(2t - 3) * |B|^(t - 2)`.
  have hδ_pow : c₀ ^ (2 * t - 3) * (B.card : ℝ) ^ (t - 2) ≤ δ ^ (2 * t - 3) := by
    have hpow := pow_le_pow_left₀ (by positivity) hδ_lower (2 * t - 3)
    rw [mul_pow] at hpow
    have hrexp : ((B.card : ℝ) ^ (((t : ℝ) - 2) / (2 * (t : ℝ) - 3))) ^ (2 * t - 3) =
        (B.card : ℝ) ^ (t - 2) := by
      rw [← Real.rpow_natCast ((B.card : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hB_pos)]
      have h2t3 : ((2 * t - 3 : ℕ) : ℝ) = 2 * (t : ℝ) - 3 := by
        have : 3 ≤ 2 * t := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      have h2t3_ne : 2 * (t : ℝ) - 3 ≠ 0 := by
        have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith
      rw [h2t3, div_mul_cancel₀ _ h2t3_ne]
      have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ t)]; push_cast; ring
      rw [← ht2, Real.rpow_natCast]
    rwa [hrexp] at hpow
  -- Key lower bound: `p^(t - 1) * |A| ≥ 2 * t^4 * 262144 * δ`.
  have hpt1_A : 2 * (t : ℝ) ^ 4 * (262144 : ℝ) * δ ≤ p ^ (t - 1) * (A.card : ℝ) := by
    have hstep1 : p ^ (t - 1) =
        δ ^ (2 * (t - 1)) / ((8 * (t : ℝ) ^ 3) ^ (t - 1) * (B.card : ℝ) ^ (t - 1)) := by
      dsimp only [p]
      rw [div_pow, mul_pow, ← pow_mul]
    rw [hstep1]
    have h2t2 : 2 * (t - 1) = (2 * t - 3) + 1 := by omega
    have ht1 : t - 1 = (t - 2) + 1 := by omega
    have hden_pos : 0 < (8 * (t : ℝ) ^ 3) ^ (t - 1) * (B.card : ℝ) ^ (t - 1) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc 2 * (t : ℝ) ^ 4 * (262144 : ℝ) * δ *
          ((8 * (t : ℝ) ^ 3) ^ (t - 1) * (B.card : ℝ) ^ (t - 1))
        = (2 * (t : ℝ) ^ 4 * (262144 : ℝ) * (8 * (t : ℝ) ^ 3) ^ (t - 1)) *
          (B.card : ℝ) ^ (t - 2) * (B.card : ℝ) * δ := by
            rw [ht1, pow_succ]; ring
      _ ≤ (2 * (t : ℝ) ^ 4 * (262144 : ℝ) * (8 * (t : ℝ) ^ 3) ^ (t - 1)) *
          (B.card : ℝ) ^ (t - 2) * ((262144 : ℝ) * (A.card : ℝ)) * δ := by
            gcongr
      _ = (2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1)) *
          (B.card : ℝ) ^ (t - 2) * δ * (A.card : ℝ) := by ring
      _ ≤ c₀ ^ (2 * t - 3) * (B.card : ℝ) ^ (t - 2) * δ * (A.card : ℝ) := by
            gcongr; exact hc₀_big.2
      _ ≤ δ ^ (2 * t - 3) * δ * (A.card : ℝ) := by gcongr
      _ = δ ^ (2 * (t - 1)) * (A.card : ℝ) := by rw [h2t2, pow_succ]
  -- Also `p^(t - 2) * |A| ≥ 16 * t * |B| / δ`, i.e., `16 * t * |B| ≤ δ * p^(t - 2) * |A|`.
  have hpt2_thresh : 16 * (t : ℝ) * (B.card : ℝ) ≤ δ * (p ^ (t - 2) * (A.card : ℝ)) := by
    -- Multiply `hpt1_A` by `8 * t^3 * |B| / δ`!
    have h1 : p ^ (t - 1) = p ^ (t - 2) * p := by
      have : t - 1 = (t - 2) + 1 := by omega
      rw [this, pow_succ]
    have h2 : p * (8 * (t : ℝ) ^ 3 * (B.card : ℝ)) = δ ^ 2 := by
      dsimp only [p]; field_simp
    have h3 : 2 * (t : ℝ) ^ 4 * (262144 : ℝ) * δ * (8 * (t : ℝ) ^ 3 * (B.card : ℝ)) ≤
        δ ^ 2 * (p ^ (t - 2) * (A.card : ℝ)) := by
      calc 2 * (t : ℝ) ^ 4 * (262144 : ℝ) * δ * (8 * (t : ℝ) ^ 3 * (B.card : ℝ))
          ≤ (p ^ (t - 1) * (A.card : ℝ)) * (8 * (t : ℝ) ^ 3 * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hpt1_A (by positivity)
        _ = (p * (8 * (t : ℝ) ^ 3 * (B.card : ℝ))) * (p ^ (t - 2) * (A.card : ℝ)) := by
            rw [h1]; ring
        _ = δ ^ 2 * (p ^ (t - 2) * (A.card : ℝ)) := by rw [h2]
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have h4 : 16 * (t : ℝ) * (B.card : ℝ) * δ ≤
        2 * (t : ℝ) ^ 4 * (262144 : ℝ) * δ * (8 * (t : ℝ) ^ 3 * (B.card : ℝ)) := by
      have ht6 : (1 : ℝ) ≤ (t : ℝ) ^ 6 := one_le_pow₀ ht_ge1
      have ht7 : (t : ℝ) ≤ (t : ℝ) ^ 4 * (t : ℝ) ^ 3 := by
        have hmul : (t : ℝ) * 1 ≤ (t : ℝ) * (t : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_left ht6 (le_of_lt ht_pos)
        linarith [show (t : ℝ) ^ 4 * (t : ℝ) ^ 3 = (t : ℝ) * (t : ℝ) ^ 6 by ring]
      have hbd : 0 ≤ (B.card : ℝ) * δ := mul_nonneg (le_of_lt hB_pos) (le_of_lt hδ)
      have hscale : 16 * (t : ℝ) * ((B.card : ℝ) * δ) ≤
          (16 * (262144 : ℝ)) * ((t : ℝ) ^ 4 * (t : ℝ) ^ 3) * ((B.card : ℝ) * δ) := by
        have : 16 * (t : ℝ) ≤ (16 * (262144 : ℝ)) * ((t : ℝ) ^ 4 * (t : ℝ) ^ 3) := by linarith
        exact mul_le_mul_of_nonneg_right this hbd
      linarith
    nlinarith
  -- Light-adjacency predicate in `A`.
  let isLight (u v : Fin n) : Prop :=
    u ≠ v ∧ 1 ≤ codegB G B u v ∧ codegB G B u v < t.choose 2
  -- Recursive construction of `i` vertices (`0 ≤ i ≤ t - 1`) with pairwise light edges,
  -- empty triple intersections in `B`, and large common light neighborhood `U₀`.
  have hrec : ∀ i : ℕ, i ≤ t - 1 →
      ∃ w : Fin i → Fin n,
        (∀ a, w a ∈ A) ∧
        Function.Injective w ∧
        (∀ a b : Fin i, a ≠ b → isLight (w a) (w b)) ∧
        (∀ a b c : Fin i, a ≠ b → a ≠ c → b ≠ c →
          ∀ x ∈ B, ¬ (G.Adj (w a) x ∧ G.Adj (w b) x ∧ G.Adj (w c) x)) ∧
        p ^ i * (A.card : ℝ) ≤
          ((A.filter (fun v => ∀ a : Fin i, isLight (w a) v)).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0, ?_⟩
      simp
    | succ i ih =>
      intro hi
      obtain ⟨w, hwA, hw_inj, hw_light, hw_triple, hw_U0⟩ := ih (Nat.le_of_succ_le hi)
      let U₀ := A.filter (fun v => ∀ a : Fin i, isLight (w a) v)
      let badV := U₀.filter (fun v =>
        ∃ a b : Fin i, a < b ∧ ∃ x ∈ B, G.Adj (w a) x ∧ G.Adj (w b) x ∧ G.Adj v x)
      let U := U₀ \ badV
      -- Bound `|badV| ≤ t^4 * 262144 * δ`.
      have hbad_le : (badV.card : ℝ) ≤ (t : ℝ) ^ 4 * (262144 : ℝ) * δ := by
        let pairsI := (Finset.univ : Finset (Fin i × Fin i)).filter (fun q => q.1 < q.2)
        have hsub : badV ⊆ pairsI.biUnion (fun q =>
            (B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
              (fun x => A.filter (G.Adj x))) := by
          intro v hv
          rw [Finset.mem_filter] at hv
          obtain ⟨a, b, hab, x, hxB, hax, hbx, hvx⟩ := hv.2
          rw [Finset.mem_biUnion]
          refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
          rw [Finset.mem_biUnion]
          refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hax, hbx⟩,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv.1).1, hvx.symm⟩⟩
        have hcard1 : (badV.card : ℝ) ≤
            ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
              ((A.filter (G.Adj x)).card : ℝ) := by
          have hnat : badV.card ≤
              ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
                (A.filter (G.Adj x)).card := by
            calc badV.card
                ≤ (pairsI.biUnion (fun q =>
                    (B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
                      (fun x => A.filter (G.Adj x)))).card := Finset.card_le_card hsub
              _ ≤ ∑ q ∈ pairsI,
                    ((B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
                      (fun x => A.filter (G.Adj x))).card := Finset.card_biUnion_le
              _ ≤ ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
                    (A.filter (G.Adj x)).card :=
                  Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
          exact_mod_cast hnat
        have hcard2 : ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
            ((A.filter (G.Adj x)).card : ℝ) ≤
            (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := by
          calc _ ≤ ∑ q ∈ pairsI,
                ∑ _x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
                  ((262144 : ℝ) * δ) := by
                refine Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun x hx =>
                  hmaxB x (Finset.mem_filter.mp hx).1))
            _ = ∑ q ∈ pairsI, (codegB G B (w q.1) (w q.2) : ℝ) * ((262144 : ℝ) * δ) := by
                refine Finset.sum_congr rfl (fun q _ => ?_)
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ ∑ _q ∈ pairsI, (t.choose 2 : ℝ) * ((262144 : ℝ) * δ) := by
                refine Finset.sum_le_sum (fun q hq => ?_)
                have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
                have hcd : codegB G B (w q.1) (w q.2) < t.choose 2 :=
                  (hw_light q.1 q.2 (ne_of_lt hlt)).2.2
                have hcdR : (codegB G B (w q.1) (w q.2) : ℝ) ≤ (t.choose 2 : ℝ) := by
                  exact_mod_cast le_of_lt hcd
                exact mul_le_mul_of_nonneg_right hcdR (by positivity)
            _ = (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hpairs_le : (pairsI.card : ℝ) ≤ (t : ℝ) ^ 2 := by
          have h1 : pairsI.card ≤ i * i := by
            calc pairsI.card ≤ (Finset.univ : Finset (Fin i × Fin i)).card := Finset.card_filter_le _ _
              _ = i * i := by simp
          have h2 : i * i ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
          have h3 : pairsI.card ≤ t ^ 2 := by rw [sq]; exact h1.trans h2
          exact_mod_cast h3
        have hch_le : (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : t.choose 2 ≤ t ^ 2 := by
            have h1 : 2 * t.choose 2 = t * (t - 1) :=
              Nat.choose_two_right t ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
            rw [sq]; nlinarith [Nat.sub_le t 1]
          exact_mod_cast this
        calc (badV.card : ℝ)
            ≤ (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := hcard1.trans hcard2
          _ ≤ (t : ℝ) ^ 2 * ((t : ℝ) ^ 2 * ((262144 : ℝ) * δ)) := by gcongr
          _ = (t : ℝ) ^ 4 * (262144 : ℝ) * δ := by ring
      -- Since `i ≤ t - 2` and `0 < p ≤ 1/2 < 1`, `p^(t - 1) ≤ p^i` and `p^(t - 2) ≤ p^i`.
      have hpi_ge_t1 : p ^ (t - 1) ≤ p ^ i :=
        pow_le_pow_of_le_one (le_of_lt hp_pos) (by linarith) (by omega)
      have hpi_ge_t2 : p ^ (t - 2) ≤ p ^ i :=
        pow_le_pow_of_le_one (le_of_lt hp_pos) (by linarith) (by omega)
      have hU_card : (1 / 2) * p ^ i * (A.card : ℝ) ≤ (U.card : ℝ) := by
        have hsdiff : (U.card : ℝ) = (U₀.card : ℝ) - (badV.card : ℝ) := by
          have h1 : U.card + badV.card = U₀.card := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
          have h2 : (U.card : ℝ) + (badV.card : ℝ) = (U₀.card : ℝ) := by exact_mod_cast h1
          linarith
        have hbad_half : (badV.card : ℝ) ≤ (1 / 2) * p ^ i * (A.card : ℝ) := by
          have : p ^ (t - 1) * (A.card : ℝ) ≤ p ^ i * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpi_ge_t1 (le_of_lt hA_pos)
          linarith
        linarith
      have hU_sub_A : U ⊆ A := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      have hU_thresh : 8 * (t : ℝ) * (B.card : ℝ) ≤ δ * (U.card : ℝ) := by
        have h1 : p ^ (t - 2) * (A.card : ℝ) ≤ p ^ i * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpi_ge_t2 (le_of_lt hA_pos)
        nlinarith [hpt2_thresh, hU_card]
      have hU_ne : U.Nonempty := by
        have hpos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hU_card
        exact Finset.card_pos.mp (by exact_mod_cast hpos)
      -- Apply Corollary 11 to `U` and average over `u ∈ U` to pick `u_i ∈ U` with `≥ 2 * p * |U|`
      -- light neighbors in `U`.
      have hcor := janzer_corollary11 ht G A B U hAB hU_sub_A hB hfree hδ
        (fun u hu => hminA u (hU_sub_A hu)) hU_thresh
      have hsum_light : 2 * p * (U.card : ℝ) ^ 2 ≤
          ∑ u ∈ U, ((U.filter (fun v => isLight u v)).card : ℝ) := by
        have h2p : 2 * p = δ ^ 2 / (4 * (t : ℝ) ^ 3 * (B.card : ℝ)) := by
          dsimp only [p]; field_simp; ring
        have heq_card : (U.offDiag.filter (fun q =>
            1 ≤ codegB G B q.1 q.2 ∧ codegB G B q.1 q.2 < t.choose 2)).card =
            ∑ u ∈ U, (U.filter (fun v => isLight u v)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
          · intro q hq
            rw [Finset.mem_filter, Finset.mem_offDiag] at hq
            rw [Finset.mem_sigma, Finset.mem_filter]
            exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩
          · intro q₁ _ q₂ _ heq
            exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
          · intro p hp
            rw [Finset.mem_sigma, Finset.mem_filter] at hp
            refine ⟨(p.1, p.2), ?_, by cases p; rfl⟩
            rw [Finset.mem_filter, Finset.mem_offDiag]
            exact ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩
        rw [h2p, ← Nat.cast_sum, ← heq_card]
        exact hcor
      obtain ⟨ui, hui_mem, hui_max⟩ :=
        Finset.exists_max_image U (fun u => ((U.filter (fun v => isLight u v)).card : ℝ)) hU_ne
      have hui_deg : p ^ (i + 1) * (A.card : ℝ) ≤
          ((U.filter (fun v => isLight ui v)).card : ℝ) := by
        have havg : (U.card : ℝ) * (2 * p * (U.card : ℝ)) ≤
            (U.card : ℝ) * ((U.filter (fun v => isLight ui v)).card : ℝ) := by
          calc (U.card : ℝ) * (2 * p * (U.card : ℝ))
              = 2 * p * (U.card : ℝ) ^ 2 := by ring
            _ ≤ ∑ u ∈ U, ((U.filter (fun v => isLight u v)).card : ℝ) := hsum_light
            _ ≤ ∑ _u ∈ U, ((U.filter (fun v => isLight ui v)).card : ℝ) :=
                Finset.sum_le_sum (fun u hu => hui_max u hu)
            _ = (U.card : ℝ) * ((U.filter (fun v => isLight ui v)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
        have hdeg1 : 2 * p * (U.card : ℝ) ≤ ((U.filter (fun v => isLight ui v)).card : ℝ) :=
          le_of_mul_le_mul_left havg hU_pos
        calc p ^ (i + 1) * (A.card : ℝ)
            = 2 * p * ((1 / 2) * p ^ i * (A.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ 2 * p * (U.card : ℝ) := mul_le_mul_of_nonneg_left hU_card (by positivity)
          _ ≤ ((U.filter (fun v => isLight ui v)).card : ℝ) := hdeg1
      have hui_U0 : ui ∈ U₀ := (Finset.mem_sdiff.mp hui_mem).1
      have hui_not_bad : ui ∉ badV := (Finset.mem_sdiff.mp hui_mem).2
      have hui_A : ui ∈ A := (Finset.mem_filter.mp hui_U0).1
      have hui_light : ∀ a : Fin i, isLight (w a) ui := (Finset.mem_filter.mp hui_U0).2
      have hlight_symm : ∀ u v, isLight u v → isLight v u := by
        rintro u v ⟨hne, hlo, hhi⟩
        have hcd : codegB G B v u = codegB G B u v := by
          unfold codegB; congr 1; ext x; simp [and_comm]
        exact ⟨hne.symm, hcd ▸ hlo, hcd ▸ hhi⟩
      -- Extend `w` by `Fin.snoc w ui`.
      refine ⟨Fin.snoc w ui, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa using hui_A
        · simpa using hwA a'
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hui_light b').1
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd hab (hui_light a').1
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hw_inj hab)
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro hab; exact absurd rfl hab
        · intro _; simpa using hlight_symm _ _ (hui_light b')
        · intro _; simpa using hui_light a'
        · intro hab; simpa using hw_light a' b' (fun h => hab (congrArg Fin.castSucc h))
      · intro a b c
        refine Fin.lastCases ?_ (fun a' => ?_) a <;>
          refine Fin.lastCases ?_ (fun b' => ?_) b <;>
          refine Fin.lastCases ?_ (fun c' => ?_) c
        · intro hab _ _ _ _ _; exact absurd rfl hab
        · intro hab _ _ _ _ _; exact absurd rfl hab
        · intro _ hac _ _ _ _; exact absurd rfl hac
        · intro _ _ hbc x hxB ⟨hax, hbx, hcx⟩
          rw [Fin.snoc_last] at hax
          rw [Fin.snoc_castSucc] at hbx hcx
          have hnot_triple_ui : ∀ u' v' : Fin i, u' ≠ v' →
              ¬ (G.Adj (w u') x ∧ G.Adj (w v') x ∧ G.Adj ui x) := by
            intro u' v' hne ⟨hu', hv', hui'⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, u', v', hlt, x, hxB, hu', hv', hui'⟩)
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, v', u', hgt, x, hxB, hv', hu', hui'⟩)
          exact hnot_triple_ui b' c' (fun h => hbc (congrArg Fin.castSucc h)) ⟨hbx, hcx, hax⟩
        · intro _ _ hbc _ _ _; exact absurd rfl hbc
        · intro _ hac _ x hxB ⟨hax, hbx, hcx⟩
          rw [Fin.snoc_last] at hbx
          rw [Fin.snoc_castSucc] at hax hcx
          have hnot_triple_ui : ∀ u' v' : Fin i, u' ≠ v' →
              ¬ (G.Adj (w u') x ∧ G.Adj (w v') x ∧ G.Adj ui x) := by
            intro u' v' hne ⟨hu', hv', hui'⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, u', v', hlt, x, hxB, hu', hv', hui'⟩)
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, v', u', hgt, x, hxB, hv', hu', hui'⟩)
          exact hnot_triple_ui a' c' (fun h => hac (congrArg Fin.castSucc h)) ⟨hax, hcx, hbx⟩
        · intro hab _ _ x hxB ⟨hax, hbx, hcx⟩
          rw [Fin.snoc_last] at hcx
          rw [Fin.snoc_castSucc] at hax hbx
          have hnot_triple_ui : ∀ u' v' : Fin i, u' ≠ v' →
              ¬ (G.Adj (w u') x ∧ G.Adj (w v') x ∧ G.Adj ui x) := by
            intro u' v' hne ⟨hu', hv', hui'⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, u', v', hlt, x, hxB, hu', hv', hui'⟩)
            · exact hui_not_bad (Finset.mem_filter.mpr ⟨hui_U0, v', u', hgt, x, hxB, hv', hu', hui'⟩)
          exact hnot_triple_ui a' b' (fun h => hab (congrArg Fin.castSucc h)) ⟨hax, hbx, hcx⟩
        · intro hab hac hbc x hxB ⟨hax, hbx, hcx⟩
          rw [Fin.snoc_castSucc] at hax hbx hcx
          exact hw_triple a' b' c' (fun h => hab (congrArg Fin.castSucc h))
            (fun h => hac (congrArg Fin.castSucc h)) (fun h => hbc (congrArg Fin.castSucc h))
            x hxB ⟨hax, hbx, hcx⟩
      · -- `U.filter (isLight ui)` is a subset of `A.filter (∀ a, isLight (Fin.snoc w ui a))`.
        have hsub : U.filter (fun v => isLight ui v) ⊆
            A.filter (fun v => ∀ a : Fin (i + 1), isLight (Fin.snoc (α := fun _ => Fin n) w ui a) v) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          have hvU0 : v ∈ U₀ := (Finset.mem_sdiff.mp hv.1).1
          refine ⟨(Finset.mem_filter.mp hvU0).1, fun a => ?_⟩
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · simpa using hv.2
          · simpa using (Finset.mem_filter.mp hvU0).2 a'
        exact hui_deg.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  -- Finally, from `i = t - 1`, pick one final vertex `v ∈ U₀ \ badV` to complete a `t`-tuple!
  obtain ⟨w, hwA, hw_inj, hw_light, hw_triple, hw_U0⟩ := hrec (t - 1) le_rfl
  let U₀ := A.filter (fun v => ∀ a : Fin (t - 1), isLight (w a) v)
  let badV := U₀.filter (fun v =>
    ∃ a b : Fin (t - 1), a < b ∧ ∃ x ∈ B, G.Adj (w a) x ∧ G.Adj (w b) x ∧ G.Adj v x)
  have hbad_le : (badV.card : ℝ) ≤ (t : ℝ) ^ 4 * (262144 : ℝ) * δ := by
    let pairsI := (Finset.univ : Finset (Fin (t - 1) × Fin (t - 1))).filter (fun q => q.1 < q.2)
    have hsub : badV ⊆ pairsI.biUnion (fun q =>
        (B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
          (fun x => A.filter (G.Adj x))) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨a, b, hab, x, hxB, hax, hbx, hvx⟩ := hv.2
      rw [Finset.mem_biUnion]
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hax, hbx⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv.1).1, hvx.symm⟩⟩
    have hnat : badV.card ≤
        ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
          (A.filter (G.Adj x)).card := by
      calc badV.card
          ≤ (pairsI.biUnion (fun q =>
              (B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
                (fun x => A.filter (G.Adj x)))).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ pairsI,
              ((B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x)).biUnion
                (fun x => A.filter (G.Adj x))).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
              (A.filter (G.Adj x)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    have hcard1 : (badV.card : ℝ) ≤
        ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
          ((A.filter (G.Adj x)).card : ℝ) := by exact_mod_cast hnat
    have hcard2 : ∑ q ∈ pairsI, ∑ x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
        ((A.filter (G.Adj x)).card : ℝ) ≤
        (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := by
      calc _ ≤ ∑ q ∈ pairsI,
            ∑ _x ∈ B.filter (fun x => G.Adj (w q.1) x ∧ G.Adj (w q.2) x),
              ((262144 : ℝ) * δ) :=
            Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun x hx =>
              hmaxB x (Finset.mem_filter.mp hx).1))
        _ = ∑ q ∈ pairsI, (codegB G B (w q.1) (w q.2) : ℝ) * ((262144 : ℝ) * δ) := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ ∑ _q ∈ pairsI, (t.choose 2 : ℝ) * ((262144 : ℝ) * δ) := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
            have hcdR : (codegB G B (w q.1) (w q.2) : ℝ) ≤ (t.choose 2 : ℝ) := by
              exact_mod_cast le_of_lt (hw_light q.1 q.2 (ne_of_lt hlt)).2.2
            exact mul_le_mul_of_nonneg_right hcdR (by positivity)
        _ = (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpairs_le : (pairsI.card : ℝ) ≤ (t : ℝ) ^ 2 := by
      have h1 : pairsI.card ≤ (t - 1) * (t - 1) := by
        calc pairsI.card ≤ (Finset.univ : Finset (Fin (t - 1) × Fin (t - 1))).card :=
              Finset.card_filter_le _ _
          _ = (t - 1) * (t - 1) := by simp
      have h2 : (t - 1) * (t - 1) ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul (Nat.sub_le t 1) (Nat.sub_le t 1)
      exact_mod_cast h1.trans h2
    have hch_le : (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have : t.choose 2 ≤ t ^ 2 := by
        have h1 : 2 * t.choose 2 = t * (t - 1) :=
          Nat.choose_two_right t ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
        rw [sq]; nlinarith [Nat.sub_le t 1]
      exact_mod_cast this
    calc (badV.card : ℝ)
        ≤ (pairsI.card : ℝ) * ((t.choose 2 : ℝ) * ((262144 : ℝ) * δ)) := hcard1.trans hcard2
      _ ≤ (t : ℝ) ^ 2 * ((t : ℝ) ^ 2 * ((262144 : ℝ) * δ)) := by gcongr
      _ = (t : ℝ) ^ 4 * (262144 : ℝ) * δ := by ring
  have hU_nonempty : (U₀ \ badV).Nonempty := by
    have hcard_pos : 0 < (U₀ \ badV).card := by
      have h1 : (U₀ \ badV).card + badV.card = U₀.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h2 : (badV.card : ℝ) < (U₀.card : ℝ) := by
        have : (0 : ℝ) < (t : ℝ) ^ 4 * (262144 : ℝ) * δ := by positivity
        linarith [hpt1_A, hw_U0, hbad_le]
      have h3 : badV.card < U₀.card := by exact_mod_cast h2
      omega
    exact Finset.card_pos.mp hcard_pos
  obtain ⟨v, hv⟩ := hU_nonempty
  have hv_U0 : v ∈ U₀ := (Finset.mem_sdiff.mp hv).1
  have hv_not_bad : v ∉ badV := (Finset.mem_sdiff.mp hv).2
  have hv_A : v ∈ A := (Finset.mem_filter.mp hv_U0).1
  have hv_light : ∀ a : Fin (t - 1), isLight (w a) v := (Finset.mem_filter.mp hv_U0).2
  -- Assemble the `t`-tuple `w' : Fin t → Fin n` via `Fin.cast (Nat.sub_add_cancel ...)`.
  have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel (by omega)
  let w' : Fin t → Fin n := fun i => Fin.snoc (α := fun _ => Fin n) w v (i.cast ht_eq.symm)
  have hw'_mem : ∀ i : Fin t, w' i ∈ A := by
    intro i
    dsimp only [w']
    refine Fin.lastCases ?_ (fun a' => ?_) (i.cast ht_eq.symm)
    · simpa using hv_A
    · simpa using hwA a'
  have hw'_inj : Function.Injective w' := by
    intro i j hij
    have hcast : i.cast ht_eq.symm = j.cast ht_eq.symm := by
      dsimp only [w'] at hij
      revert hij
      refine Fin.lastCases ?_ (fun a' => ?_) (i.cast ht_eq.symm) <;>
        refine Fin.lastCases ?_ (fun b' => ?_) (j.cast ht_eq.symm)
      · intro _; rfl
      · intro hij
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (hv_light b').1
      · intro hij
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij (hv_light a').1
      · intro hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hw_inj hij)
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  have hw'_pair : ∀ i j : Fin t, i < j → ∃ b ∈ B, G.Adj (w' i) b ∧ G.Adj (w' j) b := by
    intro i j hij
    have hne : i.cast ht_eq.symm ≠ j.cast ht_eq.symm := fun h =>
      ne_of_lt hij (Fin.ext (by simpa using congrArg Fin.val h))
    have hcd_pos : 0 < codegB G B (w' i) (w' j) := by
      dsimp only [w']
      revert hne
      refine Fin.lastCases ?_ (fun a' => ?_) (i.cast ht_eq.symm) <;>
        refine Fin.lastCases ?_ (fun b' => ?_) (j.cast ht_eq.symm)
      · intro hne; exact absurd rfl hne
      · intro _
        have hcd : codegB G B v (w b') = codegB G B (w b') v := by
          unfold codegB; congr 1; ext x; simp [and_comm]
        rw [Fin.snoc_last, Fin.snoc_castSucc, hcd]
        exact (hv_light b').2.1
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hv_light a').2.1
      · intro hne
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (hw_light a' b' (fun h => hne (congrArg Fin.castSucc h))).2.1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcd_pos
    exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  have hw'_triple : ∀ i j l : Fin t, i ≠ j → i ≠ l → j ≠ l →
      ∀ x ∈ B, ¬ (G.Adj (w' i) x ∧ G.Adj (w' j) x ∧ G.Adj (w' l) x) := by
    intro i j l hij hil hjl x hxB ⟨hix, hjx, hlx⟩
    have hnot_v : ∀ a' b' : Fin (t - 1), a' ≠ b' →
        ¬ (G.Adj (w a') x ∧ G.Adj (w b') x ∧ G.Adj v x) := by
      intro a' b' hne ⟨ha', hb', hv'⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hv_not_bad (Finset.mem_filter.mpr ⟨hv_U0, a', b', hlt, x, hxB, ha', hb', hv'⟩)
      · exact hv_not_bad (Finset.mem_filter.mpr ⟨hv_U0, b', a', hgt, x, hxB, hb', ha', hv'⟩)
    have hij' : i.cast ht_eq.symm ≠ j.cast ht_eq.symm := fun h =>
      hij (Fin.ext (by simpa using congrArg Fin.val h))
    have hil' : i.cast ht_eq.symm ≠ l.cast ht_eq.symm := fun h =>
      hil (Fin.ext (by simpa using congrArg Fin.val h))
    have hjl' : j.cast ht_eq.symm ≠ l.cast ht_eq.symm := fun h =>
      hjl (Fin.ext (by simpa using congrArg Fin.val h))
    have hsnoc : ∀ i' j' l' : Fin ((t - 1) + 1), i' ≠ j' → i' ≠ l' → j' ≠ l' →
        G.Adj (Fin.snoc (α := fun _ => Fin n) w v i') x →
        G.Adj (Fin.snoc (α := fun _ => Fin n) w v j') x →
        G.Adj (Fin.snoc (α := fun _ => Fin n) w v l') x → False := by
      intro i' j' l'
      refine Fin.lastCases ?_ (fun a' => ?_) i' <;>
        refine Fin.lastCases ?_ (fun b' => ?_) j' <;>
        refine Fin.lastCases ?_ (fun c' => ?_) l'
      · intro hij' _ _ _ _ _; exact absurd rfl hij'
      · intro hij' _ _ _ _ _; exact absurd rfl hij'
      · intro _ hil' _ _ _ _; exact absurd rfl hil'
      · intro _ _ hjl' hix hjx hlx
        rw [Fin.snoc_last] at hix
        rw [Fin.snoc_castSucc] at hjx hlx
        exact hnot_v b' c' (fun h => hjl' (congrArg Fin.castSucc h)) ⟨hjx, hlx, hix⟩
      · intro _ _ hjl' _ _ _; exact absurd rfl hjl'
      · intro _ hil' _ hix hjx hlx
        rw [Fin.snoc_last] at hjx
        rw [Fin.snoc_castSucc] at hix hlx
        exact hnot_v a' c' (fun h => hil' (congrArg Fin.castSucc h)) ⟨hix, hlx, hjx⟩
      · intro hij' _ _ hix hjx hlx
        rw [Fin.snoc_last] at hlx
        rw [Fin.snoc_castSucc] at hix hjx
        exact hnot_v a' b' (fun h => hij' (congrArg Fin.castSucc h)) ⟨hix, hjx, hlx⟩
      · intro hij' hil' hjl' hix hjx hlx
        rw [Fin.snoc_castSucc] at hix hjx hlx
        exact hw_triple a' b' c' (fun h => hij' (congrArg Fin.castSucc h))
          (fun h => hil' (congrArg Fin.castSucc h)) (fun h => hjl' (congrArg Fin.castSucc h))
          x hxB ⟨hix, hjx, hlx⟩
    exact hsnoc (i.cast ht_eq.symm) (j.cast ht_eq.symm) (l.cast ht_eq.symm) hij' hil' hjl' hix hjx hlx
  exact hfree.false (exists_copy_of_triple_disjoint G A B hAB w' hw'_mem hw'_inj hw'_pair hw'_triple).some

end JanzerCore

/-- **Erdős Problem #1021 (JSP-000851) — Janzer's Sharp Subdivision Bound (2019):**
    For every integer `t ≥ 3`, there exists a constant `C > 0` such that every `n`-vertex graph
    containing no 1-subdivision of `K_t` has at most `C · n^{3/2 - 1/(4t - 6)}` edges. -/
theorem erdos_1021_janzer_bound (t : ℕ) (ht : 3 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsEmpty (SimpleGraph.Copy (SubdivCliqueGraph t) G) →
        (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (4 * (t : ℝ) - 6)) := by
  let c₀ : ℝ :=
    max (8 * (t : ℝ) * (262144 : ℝ))
      (2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) + 1)
  have hc₀_pos : 0 < c₀ := by
    have : (0 : ℝ) < 8 * (t : ℝ) * (262144 : ℝ) := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hc₀_ge1 : 1 ≤ c₀ := by
    have : (1 : ℝ) ≤ 8 * (t : ℝ) * (262144 : ℝ) := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact this.trans (le_max_left _ _)
  have hc₀_big : (8 * (t : ℝ) * (262144 : ℝ)) ≤ c₀ ∧
      2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) ≤ c₀ ^ (2 * t - 3) := by
    refine ⟨le_max_left _ _, ?_⟩
    have hle : 2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) ≤ c₀ := by
      have : 2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) ≤
          2 * (t : ℝ) ^ 4 * (262144 : ℝ) ^ 2 * (8 * (t : ℝ) ^ 3) ^ (t - 1) + 1 := by linarith
      exact this.trans (le_max_right _ _)
    exact hle.trans (le_self_pow₀ hc₀_ge1 (by omega : 2 * t - 3 ≠ 0))
  refine ⟨8 * c₀, by positivity, ?_⟩
  intro n G _ hfree
  by_cases hn : n = 0
  · subst hn
    have he : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ u _ => exact u.elim0
    rw [he]
    simp only [Nat.cast_zero]
    positivity
  by_contra hgt
  push Not at hgt
  let α : ℝ := ((t : ℝ) - 2) / (2 * (t : ℝ) - 3)
  have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hα_lo : (1 : ℝ) / 3 ≤ α := by
    dsimp only [α]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hα_hi : α < (1 : ℝ) / 2 := by
    dsimp only [α]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hexp : 1 + α = (3 : ℝ) / 2 - 1 / (4 * (t : ℝ) - 6) := by
    dsimp only [α]
    have h1 : 2 * (t : ℝ) - 3 ≠ 0 := by linarith
    have h2 : 4 * (t : ℝ) - 6 ≠ 0 := by linarith
    have hmul : (1 + ((t : ℝ) - 2) / (2 * (t : ℝ) - 3)) * (4 * (t : ℝ) - 6) =
        ((3 : ℝ) / 2 - 1 / (4 * (t : ℝ) - 6)) * (4 * (t : ℝ) - 6) := by
      have hdiv1 : ((t : ℝ) - 2) / (2 * (t : ℝ) - 3) * (4 * (t : ℝ) - 6) = 2 * ((t : ℝ) - 2) := by
        rw [show 4 * (t : ℝ) - 6 = (2 * (t : ℝ) - 3) * 2 by ring, ← mul_assoc,
          div_mul_cancel₀ _ h1]; ring
      have hdiv2 : 1 / (4 * (t : ℝ) - 6) * (4 * (t : ℝ) - 6) = 1 :=
        div_mul_cancel₀ 1 h2
      linarith [show (1 + ((t : ℝ) - 2) / (2 * (t : ℝ) - 3)) * (4 * (t : ℝ) - 6) =
          (4 * (t : ℝ) - 6) + ((t : ℝ) - 2) / (2 * (t : ℝ) - 3) * (4 * (t : ℝ) - 6) by ring,
        show ((3 : ℝ) / 2 - 1 / (4 * (t : ℝ) - 6)) * (4 * (t : ℝ) - 6) =
          (3 / 2) * (4 * (t : ℝ) - 6) - 1 / (4 * (t : ℝ) - 6) * (4 * (t : ℝ) - 6) by ring]
    exact mul_right_cancel₀ h2 hmul
  rw [← hexp] at hgt
  obtain ⟨A, B, δ, hAB, hA, hB, hδ, hδ_lower, hminA, hmaxB, hBA⟩ :=
    exists_almost_regular_bipartite G hα_lo hα_hi (by positivity : 0 < 8 * c₀)
      (le_of_lt hgt) (Nat.pos_of_ne_zero hn)
  have hδ_lower' : c₀ * (B.card : ℝ) ^ (((t : ℝ) - 2) / (2 * (t : ℝ) - 3)) ≤ δ := by
    have : 8 * c₀ / 8 = c₀ := by ring
    rwa [this] at hδ_lower
  exact hfree.false
    (janzer_theorem7 ht G A B hAB hA hB hδ hc₀_pos hminA hmaxB hBA hδ_lower' hc₀_big).some

/-- **Erdős Problem #1021 (JSP-000851) — Erdős–Simonovits Conjecture (Conlon–Lee 2021 / Janzer 2019):**
    For every `k ≥ 3`, there exist `c > 0` and `C > 0` such that every `G_k`-free graph on `n`
    vertices has at most `C · n^{3/2 - c}` edges. -/
theorem erdos_1021_erdos_simonovits (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsEmpty (SimpleGraph.Copy (SubdivCliqueGraph k) G) →
          (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - c) := by
  obtain ⟨C, hC, hbound⟩ := erdos_1021_janzer_bound k hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨1 / (4 * (k : ℝ) - 6), div_pos one_pos (by linarith), C, hC, hbound⟩

end JSP000851
