import Mathlib

/-!
# JSP-000096 (Erdős Problem #79): Infinitely Many Minimally Non-Ramsey Size-Linear Graphs

A graph `G` is *Ramsey size-linear* if there exists a constant `C` such that for every
graph `H` with no isolated vertices, the Ramsey number satisfies `r(G, H) ≤ C · e(H)`.
Erdős, Faudree, Rousseau, and Schelp (1993) observed that `K₄` is minimally non-Ramsey
size-linear (not Ramsey size-linear, while every proper subgraph is), and asked whether
there exist infinitely many such graphs (Erdős Problem #79).

Yuval Wigderson (2024, arXiv:2409.05931) proved that there are indeed infinitely many
pairwise non-isomorphic minimally non-Ramsey size-linear graphs.

## Proof overview (self-contained, complete, standard axioms only)

1. **Every forest is Ramsey size-linear (`forest_isRamseySizeLinear`)**:
   Proved via Chvátal's (1977) theorem `r(F, K_n) ≤ (v(F) - 1)(n - 1) + 1` by induction on
   `v(F)` using a maximal independent set and a vertex of degree `≤ 1` (endpoint of a longest
   simple path), combined with `v(H) ≤ 2 e(H)` for any graph `H` without isolated vertices.

2. **Dense graphs are not Ramsey size-linear (`dense_not_isRamseySizeLinear`)**:
   If `e(G) ≥ 3 v(G)` (with `v(G) ≥ 1`), then `G` is not Ramsey size-linear.
   Proved by pure finite counting over edge-colorings `c : E(K_N) → Fin q` with `n = k^4`,
   `q = k^3`, `N = C · e(K_n)`, showing simultaneously that `< 1/2` of colorings contain a
   copy of `G` and `< 1/2` contain an independent set of size `n`.

3. **High-girth dense graphs exist (`exists_high_girth_dense_graph`)**:
   For every `g ≥ 3`, finite counting over `E(K_N) → Fin q` with `N = k^g`, `q = k^{g-1}`
   and `k = 4g + 20`, followed by greedy deletion of one edge per short cycle, yields a
   graph `G₀` with no cycle of length `< g` and `e(G₀) ≥ 3 v(G₀)`.

4. **Main theorem (`erdos_79`)**:
   For every `g ≥ 3`, taking a subgraph `G` of `G₀` minimizing `|V(G)| + |E(G)|` among all
   non-Ramsey size-linear subgraphs yields a minimally non-Ramsey size-linear graph of girth
   `≥ g`. Since every minimally non-Ramsey size-linear graph contains a cycle (by Lemma 1),
   there are infinitely many pairwise non-isomorphic minimally non-Ramsey size-linear graphs.
-/

namespace JSP000096

open scoped BigOperators
open Finset SimpleGraph

/-! ### Core graph-theoretic & Ramsey definitions -/

/-- `HasCopy G H` holds when `G` embeds as a (not necessarily induced) subgraph of `H`. -/
def HasCopy {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V ↪ W, ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)

/-- `IsSubgraphOf G' G` is `HasCopy G' G`. -/
abbrev IsSubgraphOf {V' V : Type*} (G' : SimpleGraph V') (G : SimpleGraph V) : Prop :=
  HasCopy G' G

/-- `IsProperSubgraph G' G` means `G'` embeds as a subgraph of `G` and is not isomorphic to `G`. -/
def IsProperSubgraph {V' V : Type*} (G' : SimpleGraph V') (G : SimpleGraph V) : Prop :=
  HasCopy G' G ∧ ¬ Nonempty (G' ≃g G)

/-- `RamseyProp G H N` holds when every 2-coloring of `E(K_N)` contains a monochromatic copy
of `G` in the first color (`R`) or a monochromatic copy of `H` in the second color (`Rᶜ`). -/
def RamseyProp {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (N : ℕ) : Prop :=
  ∀ R : SimpleGraph (Fin N), HasCopy G R ∨ HasCopy H Rᶜ

/-- A graph has no isolated vertices if every vertex has at least one neighbor. -/
def HasNoIsolatedVerts {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ w : W, ∃ w' : W, H.Adj w w'

/-- The number of edges of a finite simple graph. -/
noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

lemma edgeCount_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeCount G = G.edgeFinset.card := by
  unfold edgeCount
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- A graph `G` is *Ramsey size-linear* if there exists a constant `C` such that
`r(G, H) ≤ C · e(H)` for every finite graph `H` with no isolated vertices. -/
def IsRamseySizeLinear {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ C : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    HasNoIsolatedVerts H → RamseyProp G H (C * edgeCount H)

/-- A graph `G` is *minimally non-Ramsey size-linear* if `G` is not Ramsey size-linear,
yet every finite proper subgraph `G'` (obtained by deleting vertices and/or edges) is
Ramsey size-linear. -/
def IsMinimallyNonRamseySizeLinear {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsRamseySizeLinear G ∧
    ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), IsProperSubgraph G' G → IsRamseySizeLinear G'

/-- A simple cycle of length `ℓ ≥ 3` in `G` is an injection `f : Fin ℓ ↪ V` such that
consecutive vertices (cyclically) are adjacent in `G`. -/
def HasCycleOfLen {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ (h3 : 3 ≤ ℓ) (f : Fin ℓ ↪ V), ∀ i : Fin ℓ,
    G.Adj (f i) (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)

/-- `G` is a *forest* (acyclic) if it contains no simple cycle of length `ℓ ≥ 3`. -/
def IsForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ℓ : ℕ, ¬ HasCycleOfLen G ℓ

/-- `G` has *girth at least `g`* if it contains no simple cycle of length `< g`. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ < g → ¬ HasCycleOfLen G ℓ

/-! ### Basic monotonicity & isomorphism lemmas -/

lemma hasCopy_trans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (h1 : HasCopy G H) (h2 : HasCopy H K) : HasCopy G K := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨f.trans g, fun u v huv => hg _ _ (hf u v huv)⟩

lemma hasCopy_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasCopy G H :=
  ⟨e.toEquiv.toEmbedding, fun _ _ huv => e.map_rel_iff.mpr huv⟩

lemma ramseyProp_mono_N {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (hR : RamseyProp G H N₁) : RamseyProp G H N₂ := by
  intro R
  let inc : Fin N₁ ↪ Fin N₂ := Fin.castLEEmb hN
  let R₁ : SimpleGraph (Fin N₁) := R.comap inc
  rcases hR R₁ with ⟨f, hf⟩ | ⟨f, hf⟩
  · left
    exact ⟨f.trans inc, fun u v huv => hf u v huv⟩
  · right
    refine ⟨f.trans inc, fun u v huv => ?_⟩
    have hcomp := hf u v huv
    simp only [SimpleGraph.compl_adj, R₁, SimpleGraph.comap_adj] at hcomp ⊢
    exact ⟨fun heq => hcomp.1 (inc.injective heq), hcomp.2⟩

lemma ramseyProp_of_hasCopy_left {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} {N : ℕ} (hsub : HasCopy G₁ G₂) (hR : RamseyProp G₂ H N) :
    RamseyProp G₁ H N := by
  intro R
  rcases hR R with hG | hH
  · left; exact hasCopy_trans hsub hG
  · right; exact hH

lemma ramseyProp_of_hasCopy_right {V W₁ W₂ : Type*} {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {N : ℕ} (hsub : HasCopy H₁ H₂) (hR : RamseyProp G H₂ N) :
    RamseyProp G H₁ N := by
  intro R
  rcases hR R with hG | hH
  · left; exact hG
  · right; exact hasCopy_trans hsub hH

lemma isRamseySizeLinear_of_hasCopy {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hsub : HasCopy G₁ G₂) (hRSL : IsRamseySizeLinear G₂) : IsRamseySizeLinear G₁ := by
  rcases hRSL with ⟨C, hC⟩
  exact ⟨C, fun m H hH => ramseyProp_of_hasCopy_left hsub (hC m H hH)⟩

lemma isRamseySizeLinear_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsRamseySizeLinear G ↔ IsRamseySizeLinear H :=
  ⟨isRamseySizeLinear_of_hasCopy (hasCopy_of_iso e.symm),
   isRamseySizeLinear_of_hasCopy (hasCopy_of_iso e)⟩

lemma hasCycleOfLen_of_hasCopy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ}
    (hsub : HasCopy G H) (hc : HasCycleOfLen G ℓ) : HasCycleOfLen H ℓ := by
  rcases hsub with ⟨g, hg⟩
  rcases hc with ⟨h3, f, hf⟩
  exact ⟨h3, f.trans g, fun i => hg _ _ (hf i)⟩

/-! ### Part 1: Every forest is Ramsey size-linear (Chvátal 1977) -/

/-- Every nonempty finite forest has a vertex of degree at most `1`.
Proved by taking an endpoint of a longest simple path. -/
private lemma forest_exists_deg_le_one {v : ℕ} (hv : 1 ≤ v) (F : SimpleGraph (Fin v))
    (hF : IsForest F) :
    ∃ x : Fin v, ∀ y z : Fin v, F.Adj x y → F.Adj x z → y = z := by
  classical
  -- A simple path of length `k` is an injection `p : Fin (k + 1) ↪ Fin v` with consecutive edges.
  let IsPath (k : ℕ) (p : Fin (k + 1) ↪ Fin v) : Prop :=
    ∀ i : Fin k, F.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
  -- The set of lengths `k < v` admitting a simple path is nonempty (0 works) and finite.
  let validLens : Finset ℕ := (Finset.range v).filter (fun k => ∃ p : Fin (k + 1) ↪ Fin v, IsPath k p)
  have h0_mem : 0 ∈ validLens := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Fin.ext (by omega)⟩, fun i => Fin.elim0 i⟩
  let L := validLens.max' ⟨0, h0_mem⟩
  have hL_mem : L ∈ validLens := Finset.max'_mem validLens ⟨0, h0_mem⟩
  have hL_lt : L < v := (Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1)
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hL_mem).2
  -- Show `x = p ⟨L, _⟩` has degree ≤ 1!
  let x : Fin v := p ⟨L, by omega⟩
  -- Every neighbor `w` of `x` must lie in the image of `p` (else we could extend `p` to length `L + 1`).
  have hnbr_in_path : ∀ w : Fin v, F.Adj x w → ∃ idx : Fin (L + 1), p idx = w := by
    intro w hxw
    by_contra hnot
    push Not at hnot
    have hL1_lt : L + 1 < v := by
      -- Since `p` is injective from `Fin (L + 1)` into `Fin v` and misses `w`, `L + 1 < v`.
      have hcard_lt : (Finset.univ.image p).card < (Finset.univ : Finset (Fin v)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hw : w ∈ Finset.univ.image p := by rw [heq]; exact Finset.mem_univ w
        rcases Finset.mem_image.mp hw with ⟨idx, _, hidx⟩
        exact hnot idx hidx
      rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin, Finset.card_fin] at hcard_lt
      exact hcard_lt
    -- Extend `p` by appending `w` at position `L + 1`.
    let qfun : Fin (L + 2) → Fin v := fun i =>
      if h : i.val < L + 1 then p ⟨i.val, h⟩ else w
    have hq_inj : Function.Injective qfun := by
      intro a b hab
      dsimp [qfun] at hab
      split_ifs at hab with ha hb hb
      · have hv_eq := congrArg Fin.val (p.injective hab)
        exact Fin.ext hv_eq
      · exfalso; exact hnot ⟨a.val, ha⟩ hab
      · exfalso; exact hnot ⟨b.val, hb⟩ hab.symm
      · ext; omega
    let q : Fin (L + 2) ↪ Fin v := ⟨qfun, hq_inj⟩
    have hq_path : IsPath (L + 1) q := by
      intro i
      dsimp [q, qfun]
      by_cases hi : i.val < L
      · have h1 : i.val < L + 1 := by omega
        have h2 : i.val + 1 < L + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hp ⟨i.val, hi⟩
      · have hiL : i.val = L := by omega
        have h1 : i.val < L + 1 := by omega
        have h2 : ¬ (i.val + 1 < L + 1) := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        have heq : i = ⟨L, by omega⟩ := Fin.ext hiL
        rw [heq]
        exact hxw
    have hL1_mem : L + 1 ∈ validLens := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hL1_lt, ⟨q, hq_path⟩⟩
    have hle := Finset.le_max' validLens (L + 1) hL1_mem
    omega
  -- If `x` had two distinct neighbors `y, z`, one of them has index `< L - 1` along `p`, forming a cycle!
  refine ⟨x, fun y z hxy hxz => ?_⟩
  obtain ⟨iy, hiy⟩ := hnbr_in_path y hxy
  obtain ⟨iz, hiz⟩ := hnbr_in_path z hxz
  have hiy_lt : iy.val < L := by
    have hne : iy ≠ ⟨L, by omega⟩ := by
      intro heq; rw [heq] at hiy; exact F.ne_of_adj hxy (by dsimp [x]; exact hiy)
    have := iy.isLt
    have : iy.val ≠ L := fun h => hne (Fin.ext h)
    omega
  have hiz_lt : iz.val < L := by
    have hne : iz ≠ ⟨L, by omega⟩ := by
      intro heq; rw [heq] at hiz; exact F.ne_of_adj hxz (by dsimp [x]; exact hiz)
    have := iz.isLt
    have : iz.val ≠ L := fun h => hne (Fin.ext h)
    omega
  -- No neighbor of `x = p(L)` can have index `j ≤ L - 2`, because `p(j), p(j+1), ..., p(L)` forms a cycle!
  have hno_early : ∀ j : Fin (L + 1), j.val + 2 ≤ L → ¬ F.Adj x (p j) := by
    intro j hj hxj
    let ℓ := L - j.val + 1
    have hℓ3 : 3 ≤ ℓ := by dsimp [ℓ]; omega
    let cycFun : Fin ℓ → Fin v := fun i => p ⟨j.val + i.val, by dsimp [ℓ] at *; omega⟩
    have hcyc_inj : Function.Injective cycFun := by
      intro a b hab
      have := p.injective hab
      have hv_eq := congrArg Fin.val this
      ext; dsimp at hv_eq; omega
    apply hF ℓ
    refine ⟨hℓ3, ⟨cycFun, hcyc_inj⟩, fun i => ?_⟩
    dsimp [cycFun]
    by_cases hi : i.val + 1 < ℓ
    · have hmod : (i.val + 1) % ℓ = i.val + 1 := Nat.mod_eq_of_lt hi
      have hidx : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ).val = i.val + 1 := hmod
      have h1 : (⟨j.val + (i.val + 1) % ℓ, by omega⟩ : Fin (L + 1)) =
          ⟨(j.val + i.val) + 1, by dsimp [ℓ] at *; omega⟩ := by
        ext; dsimp; rw [hmod]; omega
      rw [h1]
      exact hp ⟨j.val + i.val, by dsimp [ℓ] at *; omega⟩
    · have hi_last : i.val = ℓ - 1 := by omega
      have hmod : (i.val + 1) % ℓ = 0 := by
        have : i.val + 1 = ℓ := by omega
        rw [this, Nat.mod_self]
      have hleft : (⟨j.val + i.val, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := by
        ext; dsimp [ℓ] at *; omega
      have hright : (⟨j.val + (i.val + 1) % ℓ, by omega⟩ : Fin (L + 1)) = j := by
        ext; dsimp; rw [hmod]; omega
      rw [hleft, hright]
      exact hxj
  have hiy_eq : iy.val = L - 1 := by
    by_contra hne
    exact hno_early iy (by omega) (hiy.symm ▸ hxy)
  have hiz_eq : iz.val = L - 1 := by
    by_contra hne
    exact hno_early iz (by omega) (hiz.symm ▸ hxz)
  have hidx_eq : iy = iz := Fin.ext (by omega)
  rw [← hiy, ← hiz, hidx_eq]

/-- Chvátal's theorem (1977) for forests: for any forest `F` on `Fin v` (`v ≥ 1`) and any
`n ≥ 1`, `r(F, K_n) ≤ (v - 1) * (n - 1) + 1`. -/
private lemma chvatal_forest_clique :
    ∀ (v : ℕ) (F : SimpleGraph (Fin v)), IsForest F →
      ∀ n : ℕ, 1 ≤ v → 1 ≤ n →
        RamseyProp F (⊤ : SimpleGraph (Fin n)) ((v - 1) * (n - 1) + 1) := by
  intro v
  induction v with
  | zero => intro _ _ _ hv; omega
  | succ v ih =>
    intro F hF n hv hn
    by_cases hv0 : v = 0
    · subst hv0
      intro R
      left
      refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Fin.ext (by omega)⟩, fun a b hab => ?_⟩
      exact absurd (Fin.ext (by omega) : a = b) (F.ne_of_adj hab)
    have hv_pos : 1 ≤ v := by omega
    intro R
    -- Either `Rᶜ` contains a copy of `K_n` (an independent set of size `n` in `R`), or not.
    by_cases hKn : HasCopy (⊤ : SimpleGraph (Fin n)) Rᶜ
    · right; exact hKn
    left
    classical
    set N := v * (n - 1) + 1
    -- Pick a maximal independent set `I` of `R` (a clique in `Rᶜ`).
    let indepSets : Finset (Finset (Fin N)) :=
      Finset.univ.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b)
    have hempty_ind : (∅ : Finset (Fin N)) ∈ indepSets := by simp [indepSets]
    obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨∅, hempty_ind⟩
    have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ¬ R.Adj a b := (Finset.mem_filter.mp hI_mem).2
    -- `I.card ≤ n - 1`, because otherwise `I` contains an independent set of size `n`, giving `HasCopy K_n Rᶜ`.
    have hI_card_lt : I.card < n := by
      by_contra hge
      push Not at hge
      obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hge
      have hTeq := Fintype.equivFinOfCardEq (by simpa using hTcard : Fintype.card T = n)
      apply hKn
      refine ⟨hTeq.symm.toEmbedding.trans (Function.Embedding.subtype _), fun a b hab => ?_⟩
      simp only [SimpleGraph.compl_adj, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply]
      have hne_ab : a ≠ b := hab
      refine ⟨fun heq => hne_ab (hTeq.symm.injective (Subtype.ext heq)), ?_⟩
      exact hI_ind _ (hTI (hTeq.symm a).property) _ (hTI (hTeq.symm b).property)
    -- `I` is nonempty since `N ≥ 1`.
    have hI_ne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsing : ({⟨0, by dsimp [N]; omega⟩} : Finset (Fin N)) ∈ indepSets := by
        simp [indepSets]
      have hle := hI_max _ hsing
      rw [hempty] at hle
      simp at hle
    -- Maximality: every `w ∉ I` has an `R`-neighbor in `I`.
    have hI_dom : ∀ w : Fin N, w ∉ I → ∃ z ∈ I, R.Adj w z := by
      intro w hw
      by_contra hno
      push Not at hno
      have hins : insert w I ∈ indepSets := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun a ha b hb => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haI <;>
          rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact R.loopless.irrefl _
        · exact hno b hbI
        · exact fun hadj => hno a haI (R.adj_symm hadj)
        · exact hI_ind a haI b hbI
      have hle := hI_max _ hins
      rw [Finset.card_insert_of_notMem hw] at hle
      omega
    -- Let `W = univ \ I`; then `W.card ≥ (v - 1) * (n - 1) + 1`.
    let W : Finset (Fin N) := Finset.univ \ I
    have hW_card : (v - 1) * (n - 1) + 1 ≤ W.card := by
      have h1 : W.card + I.card = N := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        simpa [W] using this
      have h2 : I.card ≤ n - 1 := by omega
      have hN_eq : N = (v - 1) * (n - 1) + 1 + (n - 1) := by
        dsimp [N]
        have : v = (v - 1) + 1 := by omega
        calc v * (n - 1) + 1 = ((v - 1) + 1) * (n - 1) + 1 := by rw [← this]
          _ = (v - 1) * (n - 1) + 1 + (n - 1) := by ring
      omega
    -- Pick a vertex `x` of degree ≤ 1 in `F`.
    obtain ⟨x, hx_deg⟩ := forest_exists_deg_le_one (by omega : 1 ≤ v + 1) F hF
    -- Delete `x` to obtain a forest `F'` on `Fin v`.
    let eV : Fin v ↪ Fin (v + 1) := x.succAboveEmb
    let F' : SimpleGraph (Fin v) := F.comap eV
    have hF'_forest : IsForest F' := by
      intro ℓ hcyc
      exact hF ℓ (hasCycleOfLen_of_hasCopy ⟨eV, fun _ _ h => h⟩ hcyc)
    -- Apply IH to `F'` inside `R[W]`.
    let eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let incW : Fin W.card ↪ Fin N := eW.toEmbedding.trans (Function.Embedding.subtype _)
    let RW : SimpleGraph (Fin W.card) := R.comap incW
    have hram : RamseyProp F' (⊤ : SimpleGraph (Fin n)) W.card :=
      ramseyProp_mono_N hW_card (ih F' hF'_forest n hv_pos hn)
    rcases hram RW with ⟨φ, hφ⟩ | ⟨ψ, hψ⟩
    · -- Extend `φ : Fin v ↪ Fin W.card` (hence `φ_N : Fin v ↪ Fin N` landing in `W`) to `x`.
      let φN : Fin v ↪ Fin N := φ.trans incW
      have hφN_in_W : ∀ u : Fin v, φN u ∈ W := fun u => (eW (φ u)).property
      have hφN_not_I : ∀ u : Fin v, φN u ∉ I := fun u => (Finset.mem_sdiff.mp (hφN_in_W u)).2
      -- Choose image `z ∈ I` for `x`: if `x` has a neighbor `y` in `F`, pick an `R`-neighbor of `φN y'` in `I`.
      have hz_ex : ∃ z ∈ I, ∀ u : Fin v, F.Adj x (eV u) → R.Adj z (φN u) := by
        by_cases hhas : ∃ u₀ : Fin v, F.Adj x (eV u₀)
        · rcases hhas with ⟨u₀, hu₀⟩
          obtain ⟨z, hzI, hR_adj⟩ := hI_dom (φN u₀) (hφN_not_I u₀)
          refine ⟨z, hzI, fun u hu => ?_⟩
          have heq_eV : eV u = eV u₀ := hx_deg _ _ hu hu₀
          have heq_u : u = u₀ := eV.injective heq_eV
          subst heq_u
          exact R.adj_symm hR_adj
        · push Not at hhas
          obtain ⟨z, hzI⟩ := hI_ne
          exact ⟨z, hzI, fun u hu => absurd hu (hhas u)⟩
      obtain ⟨z, hzI, hz_adj⟩ := hz_ex
      -- Combine `φN` on `Fin (v + 1) \ {x}` with `x ↦ z`.
      have hmem_range : ∀ w : Fin (v + 1), w ≠ x → ∃ u : Fin v, eV u = w := by
        intro w hw
        exact Fin.exists_succAbove_eq hw
      choose pre hpre using hmem_range
      let Ψfun : Fin (v + 1) → Fin N := fun w =>
        if h : w = x then z else φN (pre w h)
      have hΨ_inj : Function.Injective Ψfun := by
        intro a b hab
        dsimp [Ψfun] at hab
        split_ifs at hab with ha hb hb
        · rw [ha, hb]
        · exfalso; exact hφN_not_I (pre b hb) (hab ▸ hzI)
        · exfalso; exact hφN_not_I (pre a ha) (hab.symm ▸ hzI)
        · have hpeq := φN.injective hab
          rw [← hpre a ha, ← hpre b hb, hpeq]
      refine ⟨⟨Ψfun, hΨ_inj⟩, fun a b hab => ?_⟩
      dsimp [Ψfun]
      split_ifs with ha hb hb
      · exfalso; exact F.ne_of_adj hab (ha.trans hb.symm)
      · rw [ha] at hab
        exact hz_adj (pre b hb) (by rwa [hpre b hb])
      · rw [hb] at hab
        exact R.adj_symm (hz_adj (pre a ha) (by rw [hpre a ha]; exact F.adj_symm hab))
      · have hF' : F'.Adj (pre a ha) (pre b hb) := by
          change F.Adj (eV (pre a ha)) (eV (pre b hb))
          rwa [hpre a ha, hpre b hb]
        exact hφ _ _ hF'
    · exfalso
      apply hKn
      refine ⟨ψ.trans incW, fun a b hab => ?_⟩
      have hcomp := hψ a b hab
      simp only [SimpleGraph.compl_adj, RW, SimpleGraph.comap_adj] at hcomp ⊢
      exact ⟨fun heq => hcomp.1 (incW.injective heq), hcomp.2⟩

/-- Every graph `H` on `Fin m` with no isolated vertices satisfies `m ≤ 2 * edgeCount H`. -/
private lemma card_le_two_mul_edgeCount {m : ℕ} {H : SimpleGraph (Fin m)}
    (hno : HasNoIsolatedVerts H) : m ≤ 2 * edgeCount H := by
  classical
  have hdeg : ∀ v : Fin m, 1 ≤ H.degree v := by
    intro v
    obtain ⟨w, hw⟩ := hno v
    exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset v w).mpr hw⟩
  have hsum_ge : m ≤ ∑ v : Fin m, H.degree v := by
    calc m = ∑ _v : Fin m, 1 := by simp
      _ ≤ ∑ v : Fin m, H.degree v := Finset.sum_le_sum fun v _ => hdeg v
  have hhand := H.sum_degrees_eq_twice_card_edges
  dsimp [edgeCount]
  omega

/-- **Lemma 1 (Wigderson 2024, Lemma 2)**: Every finite forest is Ramsey size-linear. -/
theorem forest_isRamseySizeLinear {v : ℕ} (F : SimpleGraph (Fin v)) (hF : IsForest F) :
    IsRamseySizeLinear F := by
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨1, fun m H _ R => ?_⟩
    left
    exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩
  refine ⟨2 * v, fun m H hno => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    intro R
    right
    exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩
  have hm1 : 1 ≤ m := by omega
  have hv1 : 1 ≤ v := by omega
  have h2e : m ≤ 2 * edgeCount H := card_le_two_mul_edgeCount hno
  have he1 : 1 ≤ edgeCount H := by omega
  have hH_sub_Km : HasCopy H (⊤ : SimpleGraph (Fin m)) :=
    ⟨Function.Embedding.refl _, fun u v huv => H.ne_of_adj huv⟩
  have hchv := chvatal_forest_clique v F hF m hv1 hm1
  have hram_H := ramseyProp_of_hasCopy_right hH_sub_Km hchv
  refine ramseyProp_mono_N ?_ hram_H
  have h1 : (v - 1) * (m - 1) + 1 ≤ v * m := by
    have : (v - 1) * (m - 1) + 1 ≤ (v - 1) * m + m := by
      have hm_sub : m - 1 ≤ m := Nat.sub_le m 1
      have : (v - 1) * (m - 1) ≤ (v - 1) * m := Nat.mul_le_mul_left (v - 1) hm_sub
      omega
    have hvm : (v - 1) * m + m = v * m := by
      have : v = (v - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  have h2 : v * m ≤ v * (2 * edgeCount H) := Nat.mul_le_mul_left v h2e
  calc (v - 1) * (m - 1) + 1 ≤ v * m := h1
    _ ≤ v * (2 * edgeCount H) := h2
    _ = 2 * v * edgeCount H := by ring

/-! ### Part 2: Finite counting engine over edge colorings `E → Fin q` -/

/-- Exact count of functions `c : E → Fin q` taking value `0` on every element of `S ⊆ E`. -/
private lemma card_colorings_zero_on {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) [NeZero q] (S : Finset E) :
    (Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ S, (c e).val = 0)).card =
      q ^ (Fintype.card E - S.card) := by
  classical
  let T := (Finset.univ \ S : Finset E)
  let Φ : (T → Fin q) → (E → Fin q) := fun f e =>
    if h : e ∈ T then f ⟨e, h⟩ else ⟨0, NeZero.pos q⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    funext ⟨e, he⟩
    have := congrFun hfg e
    simp only [Φ, dite_eq_left, he] at this
    exact this
  have hΦ_img : Finset.univ.image Φ =
      Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ S, (c e).val = 0) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ e he
      have hnot : e ∉ T := by simp [T, he]
      simp [Φ, hnot]
    · intro hc
      refine ⟨fun ⟨e, _⟩ => c e, ?_⟩
      funext e
      dsimp [Φ]
      split_ifs with h
      · rfl
      · have heS : e ∈ S := by
          simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at h
          exact h
        exact Fin.ext (hc e heS).symm
  rw [← hΦ_img, Finset.card_image_of_injective _ hΦ_inj]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  congr 1
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ] at this
  dsimp [T]
  omega

/-- Exact count of functions `c : E → Fin q` taking nonzero values on every element of `S ⊆ E`. -/
private lemma card_colorings_nonzero_on {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (hq : 1 ≤ q) (S : Finset E) :
    (Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ S, (c e).val ≠ 0)).card =
      (q - 1) ^ S.card * q ^ (Fintype.card E - S.card) := by
  classical
  let T := (Finset.univ \ S : Finset E)
  let Φ : ((S → Fin (q - 1)) × (T → Fin q)) → (E → Fin q) := fun ⟨f, g⟩ e =>
    if h : e ∈ S then ⟨(f ⟨e, h⟩).val + 1, by have := (f ⟨e, h⟩).isLt; omega⟩
    else g ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hfg
    apply Prod.ext
    · funext ⟨e, he⟩
      have := congrFun hfg e
      simp only [Φ, he, ↓reduceDIte] at this
      have hv := congrArg Fin.val this
      exact Fin.ext (by dsimp at hv ⊢; omega)
    · funext ⟨e, he⟩
      have hnot : e ∉ S := (Finset.mem_sdiff.mp he).2
      have := congrFun hfg e
      simp only [Φ, hnot, ↓reduceDIte] at this
      exact this
  have hΦ_img : Finset.univ.image Φ =
      Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ S, (c e).val ≠ 0) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨f, g⟩, rfl⟩ e he
      simp [Φ, he]
    · intro hc
      refine ⟨⟨fun ⟨e, he⟩ => ⟨(c e).val - 1, by have := (c e).isLt; have := hc e he; omega⟩,
               fun ⟨e, _⟩ => c e⟩, ?_⟩
      funext e
      dsimp [Φ]
      split_ifs with h
      · have := hc e h
        apply Fin.ext; dsimp; omega
      · rfl
  rw [← hΦ_img, Finset.card_image_of_injective _ hΦ_inj]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  congr 2
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ] at this
  dsimp [T]
  omega

/-- The non-diagonal unordered pairs of `Fin N` (edges of `K_N`). -/
private abbrev EdgeSet (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

private lemma card_edgeSet (N : ℕ) : Fintype.card (EdgeSet N) = N * (N - 1) / 2 := by
  classical
  have h1 : Fintype.card (EdgeSet N) = (⊤ : SimpleGraph (Fin N)).edgeFinset.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨e, he⟩ => ⟨e, by
          rw [SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ a b => exact Sym2.mk_isDiag_iff.not.mp he⟩
        invFun := fun ⟨e, he⟩ => ⟨e, by
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b => exact Sym2.mk_isDiag_iff.not.mpr he⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- Build a `SimpleGraph (Fin N)` from a coloring `c : EdgeSet N → Fin q` by keeping edges of color `0`. -/
private def graphOfColoring {N q : ℕ} (c : EdgeSet N → Fin q) : SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, (c ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩).val = 0
  symm := ⟨by
    rintro u v ⟨h, hc⟩
    refine ⟨h.symm, ?_⟩
    have hpair : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr h.symm⟩ : EdgeSet N) =
        ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ := Subtype.ext (Sym2.eq_swap)
    rw [hpair]
    exact hc⟩
  loopless := ⟨by rintro u ⟨h, _⟩; exact h rfl⟩

/-! ### Part 3: Dense graphs (`e(G) ≥ 3 v(G)`) are not Ramsey size-linear -/

/-- Bernoulli lower bound in `ℕ`: for `q ≥ 2`, `2 * (q - 1) ^ q ≤ q ^ q`. -/
private lemma two_mul_pred_pow_le_pow {q : ℕ} (hq : 2 ≤ q) :
    2 * (q - 1) ^ q ≤ q ^ q := by
  have hbin : ∀ m a : ℕ, a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ihm =>
      intro a
      cases m with
      | zero => simp
      | succ m =>
        have h1 := ihm a
        simp only [Nat.add_sub_cancel] at h1
        calc a ^ (m + 2) + (m + 2) * a ^ (m + 1)
            = a * (a ^ (m + 1) + (m + 1) * a ^ m) + a ^ (m + 1) := by ring
          _ ≤ a * (a + 1) ^ (m + 1) + (a + 1) ^ (m + 1) := by
              have ha := Nat.mul_le_mul_left a h1
              have hb : a ^ (m + 1) ≤ (a + 1) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
              omega
          _ = (a + 1) ^ (m + 2) := by ring
  have h1 := hbin q (q - 1)
  have hsub : (q - 1) + 1 = q := by omega
  rw [hsub] at h1
  have h2 : (q - 1) ^ q ≤ q * (q - 1) ^ (q - 1) := by
    have hpow : (q - 1) ^ q = (q - 1) * (q - 1) ^ (q - 1) := by
      calc (q - 1) ^ q = (q - 1) ^ ((q - 1) + 1) := by rw [hsub]
        _ = (q - 1) * (q - 1) ^ (q - 1) := by rw [pow_succ']
    rw [hpow]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Exponential beats degree-8 polynomial: for every `C : ℕ`, there exists `k ≥ 2 * C + 4`
such that `2 * (C + 1) * k ^ 8 < 2 ^ (k / 4)`. -/
private lemma exists_k_exp_beats_poly (C : ℕ) :
    ∃ k : ℕ, 2 * C + 4 ≤ k ∧ 2 * (C + 1) * k ^ 8 < 2 ^ (k / 4) := by
  have hpow9 : ∀ m : ℕ, 60 ≤ m → m ^ 9 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (m + 1) ^ 9 ≤ 2 * m ^ 9 := by
        have h1 : 60 * (m + 1) ≤ 61 * m := by omega
        have h2 : (60 * (m + 1)) ^ 9 ≤ (61 * m) ^ 9 := Nat.pow_le_pow_left h1 9
        have h3 : 61 ^ 9 * m ^ 9 ≤ 2 * 60 ^ 9 * m ^ 9 :=
          Nat.mul_le_mul_right (m ^ 9) (by norm_num : 61 ^ 9 ≤ 2 * 60 ^ 9)
        have h4 : 60 ^ 9 * (m + 1) ^ 9 ≤ 60 ^ 9 * (2 * m ^ 9) := by
          calc 60 ^ 9 * (m + 1) ^ 9 = (60 * (m + 1)) ^ 9 := by ring
            _ ≤ (61 * m) ^ 9 := h2
            _ = 61 ^ 9 * m ^ 9 := by ring
            _ ≤ 2 * 60 ^ 9 * m ^ 9 := h3
            _ = 60 ^ 9 * (2 * m ^ 9) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by norm_num : 0 < 60 ^ 9)
      calc (m + 1) ^ 9 ≤ 2 * m ^ 9 := hstep
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (m + 1) := by ring
  let m := max 60 (2 * 4 ^ 8 * (C + 1) + 1)
  refine ⟨4 * m, ?_, ?_⟩
  · have : 2 * 4 ^ 8 * (C + 1) + 1 ≤ m := le_max_right _ _
    omega
  · have hdiv : 4 * m / 4 = m := by omega
    rw [hdiv]
    have hm60 : 60 ≤ m := le_max_left _ _
    have hmC : 2 * 4 ^ 8 * (C + 1) < m := by
      have : 2 * 4 ^ 8 * (C + 1) + 1 ≤ m := le_max_right _ _
      omega
    calc 2 * (C + 1) * (4 * m) ^ 8
        = (2 * 4 ^ 8 * (C + 1)) * m ^ 8 := by ring
      _ < m * m ^ 8 := Nat.mul_lt_mul_of_pos_right hmC (by positivity)
      _ = m ^ 9 := by ring
      _ < 2 ^ m := hpow9 m hm60

/-- **Lemma 2 (Wigderson 2024, dense obstruction via 1st moment)**:
If a finite graph `G` on `Fin v` (`v ≥ 1`) satisfies `edgeCount G ≥ 3 * v`, then `G` is
not Ramsey size-linear. -/
theorem dense_not_isRamseySizeLinear {v : ℕ} (hv : 1 ≤ v) (G : SimpleGraph (Fin v))
    (hdense : 3 * v ≤ edgeCount G) : ¬ IsRamseySizeLinear G := by
  classical
  rintro ⟨C, hC⟩
  -- Pick `k` large enough, set `n = k ^ 4`, `q = k ^ 3`, `N = C * edgeCount (⊤ : SimpleGraph (Fin n))`.
  obtain ⟨k, hk_ge, hk_exp⟩ := exists_k_exp_beats_poly C
  have hk4 : 4 ≤ k := by omega
  set n := k ^ 4
  set q := k ^ 3
  have hn2 : 2 ≤ n := by
    have : 4 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk4 4
    dsimp [n]; omega
  have hq2 : 2 ≤ q := by
    have : 4 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk4 3
    dsimp [q]; omega
  have : NeZero q := ⟨by omega⟩
  -- `K_n` has no isolated vertices and `edgeCount K_n = n * (n - 1) / 2`.
  have hKn_noiso : HasNoIsolatedVerts (⊤ : SimpleGraph (Fin n)) := by
    intro w
    by_cases h0 : w.val = 0
    · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
  have hKn_edges : edgeCount (⊤ : SimpleGraph (Fin n)) = n * (n - 1) / 2 := by
    rw [edgeCount_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, Nat.choose_two_right]
  set t := n * (n - 1) / 2
  set N := C * t
  have hram : RamseyProp G (⊤ : SimpleGraph (Fin n)) N := by
    simpa [N, t, hKn_edges] using hC n (⊤ : SimpleGraph (Fin n)) hKn_noiso
  -- Handle `C = 0` (`N = 0`) immediately!
  by_cases hC0 : C = 0
  · have hN0 : N = 0 := by simp [N, hC0]
    rw [hN0] at hram
    rcases hram ⊥ with ⟨f, _⟩ | ⟨f, _⟩
    · exact Fin.elim0 (f ⟨0, by omega⟩)
    · exact Fin.elim0 (f ⟨0, by omega⟩)
  have hC1 : 1 ≤ C := by omega
  have ht_ge : k ^ 8 / 4 ≤ t := by
    have h1 : n * n ≤ 2 * (n * (n - 1)) := by
      have : n ≤ 2 * (n - 1) := by omega
      calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n this
        _ = 2 * (n * (n - 1)) := by ring
    have h2 : n * n = k ^ 8 := by dsimp [n]; ring
    dsimp [t]; omega
  have hN_le : N ≤ C * k ^ 8 := by
    have ht_le : t ≤ n * n := by
      dsimp [t]
      calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * n = k ^ 8 := by dsimp [n]; ring
    calc N = C * t := rfl
      _ ≤ C * (n * n) := Nat.mul_le_mul_left C ht_le
      _ = C * k ^ 8 := by rw [h2]
  -- Count over `Ω = (EdgeSet N → Fin q)`, size `q ^ M` where `M = Fintype.card (EdgeSet N)`.
  set M := Fintype.card (EdgeSet N)
  let badG : Finset (EdgeSet N → Fin q) :=
    Finset.univ.filter (fun c => HasCopy G (graphOfColoring c))
  let badK : Finset (EdgeSet N → Fin q) :=
    Finset.univ.filter (fun c => HasCopy (⊤ : SimpleGraph (Fin n)) (graphOfColoring c)ᶜ)
  -- Since `RamseyProp G K_n N`, every coloring lies in `badG ∪ badK`, so `q ^ M ≤ badG.card + badK.card`.
  have hcover : q ^ M ≤ badG.card + badK.card := by
    have hunion : (Finset.univ : Finset (EdgeSet N → Fin q)) ⊆ badG ∪ badK := by
      intro c _
      rw [Finset.mem_union]
      rcases hram (graphOfColoring c) with h1 | h2
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩
    calc q ^ M = (Finset.univ : Finset (EdgeSet N → Fin q)).card := by
          simp [M, Fintype.card_fin]
      _ ≤ (badG ∪ badK).card := Finset.card_le_card hunion
      _ ≤ badG.card + badK.card := Finset.card_union_le badG badK
  -- Upper bound 1: `2 * badG.card < q ^ M`
  have hbadG_lt : 2 * badG.card < q ^ M := by
    set e := edgeCount G
    -- Each copy of `G` corresponds to an injection `f : Fin v ↪ Fin N` whose edge image `E_f`
    -- has size `e` and is monochromatic color `0`.
    let edgesOf (f : Fin v ↪ Fin N) : Finset (EdgeSet N) :=
      Finset.univ.filter (fun x => ∃ u v' : Fin v, G.Adj u v' ∧ x.val = s(f u, f v'))
    have hedgesOf_card : ∀ f : Fin v ↪ Fin N, (edgesOf f).card = e := by
      intro f
      let mapE : G.edgeSet → EdgeSet N := fun ⟨x, hx⟩ =>
        ⟨Sym2.map f x, by
          induction x using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at hx
            exact Sym2.mk_isDiag_iff.not.mpr (f.injective.ne (G.ne_of_adj hx))⟩
      have hmapE_inj : Function.Injective mapE := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hval : Sym2.map f x = Sym2.map f y := congrArg Subtype.val hxy
        exact Subtype.ext (Sym2.map.injective f.injective hval)
      have himg : Finset.univ.image mapE = edgesOf f := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, edgesOf, Finset.mem_filter]
        constructor
        · rintro ⟨⟨y, hy⟩, hy_eq⟩
          induction y using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at hy
            refine ⟨a, b, hy, ?_⟩
            have hv_eq := congrArg Subtype.val hy_eq
            exact hv_eq.symm
        · rintro ⟨a, b, hab, rfl⟩
          refine ⟨⟨s(a, b), hab⟩, Subtype.ext rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hmapE_inj]
      simp [e, edgeCount_eq_card_edgeFinset, SimpleGraph.edgeFinset]
    have hbadG_sub : badG ⊆
        (Finset.univ : Finset (Fin v ↪ Fin N)).biUnion
          (fun f => Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ x ∈ edgesOf f, (c x).val = 0)) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rcases hc.2 with ⟨f, hf⟩
      rw [Finset.mem_biUnion]
      refine ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun x hx => ?_⟩⟩
      rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨u, v', huv, hxeq⟩
      have hadj := hf u v' huv
      rcases hadj with ⟨hne, hc0⟩
      have hxsub : x = ⟨s(f u, f v'), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext hxeq
      rw [hxsub]
      exact hc0
    by_cases hem : IsEmpty (Fin v ↪ Fin N)
    · have hbadG_empty : badG = ∅ := by
        ext c; simp only [badG, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, ⟨f, _⟩⟩; exact hem.false f
      rw [hbadG_empty, Finset.card_empty]
      positivity
    rw [not_isEmpty_iff] at hem
    obtain ⟨f₀⟩ := hem
    have he_le_M' : e ≤ M := by
      rw [← hedgesOf_card f₀]
      exact Finset.card_le_univ _
    have hbadG_le : badG.card ≤ N ^ v * q ^ (M - e) := by
      calc badG.card
          ≤ ∑ f : Fin v ↪ Fin N,
              (Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ x ∈ edgesOf f, (c x).val = 0)).card :=
            (Finset.card_le_card hbadG_sub).trans Finset.card_biUnion_le
        _ = ∑ _f : Fin v ↪ Fin N, q ^ (M - e) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [card_colorings_zero_on q (edgesOf f), hedgesOf_card f]
        _ = Fintype.card (Fin v ↪ Fin N) * q ^ (M - e) := by simp
        _ ≤ N ^ v * q ^ (M - e) := by
            apply Nat.mul_le_mul_right
            have h1 : Fintype.card (Fin v ↪ Fin N) ≤ Fintype.card (Fin v → Fin N) :=
              Fintype.card_le_of_injective (fun f : Fin v ↪ Fin N => (f : Fin v → Fin N))
                (fun f g h => Function.Embedding.ext (congrFun h))
            simpa [Fintype.card_fun, Fintype.card_fin] using h1
    -- Show `2 * N ^ v < q ^ e`
    have h2Nv_lt_qe : 2 * N ^ v < q ^ e := by
      have h1 : 2 * C < k := by omega
      have h2 : 2 * N ^ v ≤ 2 * (C * k ^ 8) ^ v :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hN_le v)
      have h3 : 2 * (C * k ^ 8) ^ v < (k ^ 9) ^ v := by
        have hstep : 2 * C * k ^ 8 < k ^ 9 := by
          calc 2 * C * k ^ 8 < k * k ^ 8 := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = k ^ 9 := by ring
        have hv1 : 1 ≤ v := hv
        calc 2 * (C * k ^ 8) ^ v
            = 2 * ((C * k ^ 8) * (C * k ^ 8) ^ (v - 1)) := by
              rw [← pow_succ', Nat.sub_add_cancel hv1]
          _ = (2 * C * k ^ 8) * (C * k ^ 8) ^ (v - 1) := by ring
          _ < k ^ 9 * (C * k ^ 8) ^ (v - 1) := by
              have hpos : 0 < (C * k ^ 8) ^ (v - 1) := by positivity
              exact Nat.mul_lt_mul_of_pos_right hstep hpos
          _ ≤ k ^ 9 * (k ^ 9) ^ (v - 1) := by
              apply Nat.mul_le_mul_left
              apply Nat.pow_le_pow_left
              calc C * k ^ 8 = 1 * (C * k ^ 8) := by ring
                _ ≤ 2 * (C * k ^ 8) := Nat.mul_le_mul_right _ (by omega)
                _ = 2 * C * k ^ 8 := by ring
                _ ≤ k ^ 9 := le_of_lt hstep
          _ = (k ^ 9) ^ v := by rw [← pow_succ', Nat.sub_add_cancel hv1]
      have h4 : (k ^ 9) ^ v ≤ q ^ e := by
        calc (k ^ 9) ^ v = (k ^ 3) ^ (3 * v) := by ring
          _ ≤ q ^ e := Nat.pow_le_pow_right (by omega : 1 ≤ q) hdense
      omega
    calc 2 * badG.card
        ≤ 2 * (N ^ v * q ^ (M - e)) := Nat.mul_le_mul_left 2 hbadG_le
      _ = (2 * N ^ v) * q ^ (M - e) := by ring
      _ < q ^ e * q ^ (M - e) := Nat.mul_lt_mul_of_pos_right h2Nv_lt_qe (by positivity)
      _ = q ^ M := by rw [← pow_add, Nat.add_sub_of_le he_le_M']
  -- Upper bound 2: `2 * badK.card < q ^ M`
  have hbadK_lt : 2 * badK.card < q ^ M := by
    by_cases hem : IsEmpty (Fin n ↪ Fin N)
    · have hbadK_empty : badK = ∅ := by
        ext c; simp only [badK, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, ⟨f, _⟩⟩; exact hem.false f
      rw [hbadK_empty, Finset.card_empty]
      positivity
    rw [not_isEmpty_iff] at hem
    obtain ⟨f₀⟩ := hem
    let edgesOfK (f : Fin n ↪ Fin N) : Finset (EdgeSet N) :=
      Finset.univ.filter (fun x => ∃ u v' : Fin n, u ≠ v' ∧ x.val = s(f u, f v'))
    have hedgesOfK_card : ∀ f : Fin n ↪ Fin N, (edgesOfK f).card = t := by
      intro f
      let mapE : EdgeSet n → EdgeSet N := fun ⟨x, hx⟩ =>
        ⟨Sym2.map f x, by
          induction x using Sym2.ind with
          | _ a b =>
            rw [Sym2.mk_isDiag_iff] at hx
            exact Sym2.mk_isDiag_iff.not.mpr (f.injective.ne hx)⟩
      have hmapE_inj : Function.Injective mapE := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val hxy))
      have himg : Finset.univ.image mapE = edgesOfK f := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, edgesOfK, Finset.mem_filter]
        constructor
        · rintro ⟨⟨y, hy⟩, hy_eq⟩
          induction y using Sym2.ind with
          | _ a b =>
            rw [Sym2.mk_isDiag_iff] at hy
            refine ⟨a, b, hy, ?_⟩
            exact (congrArg Subtype.val hy_eq).symm
        · rintro ⟨a, b, hab, rfl⟩
          refine ⟨⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩, Subtype.ext rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hmapE_inj, Finset.card_univ, card_edgeSet]
    have ht_le_M : t ≤ M := by
      rw [← hedgesOfK_card f₀]
      exact Finset.card_le_univ _
    have hbadK_sub : badK ⊆
        (Finset.univ : Finset (Fin n ↪ Fin N)).biUnion
          (fun f => Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ x ∈ edgesOfK f, (c x).val ≠ 0)) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rcases hc.2 with ⟨f, hf⟩
      rw [Finset.mem_biUnion]
      refine ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun x hx => ?_⟩⟩
      rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨u, v', huv, hxeq⟩
      have hadj := hf u v' huv
      simp only [SimpleGraph.compl_adj, graphOfColoring] at hadj
      intro hc0
      apply hadj.2
      refine ⟨f.injective.ne huv, ?_⟩
      have hxsub : (⟨s(f u, f v'), Sym2.mk_isDiag_iff.not.mpr (f.injective.ne huv)⟩ : EdgeSet N) = x :=
        Subtype.ext hxeq.symm
      rw [hxsub]
      exact hc0
    have hbadK_le : badK.card ≤ N ^ n * (q - 1) ^ t * q ^ (M - t) := by
      calc badK.card
          ≤ ∑ f : Fin n ↪ Fin N,
              (Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ x ∈ edgesOfK f, (c x).val ≠ 0)).card :=
            (Finset.card_le_card hbadK_sub).trans Finset.card_biUnion_le
        _ = ∑ _f : Fin n ↪ Fin N, (q - 1) ^ t * q ^ (M - t) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [card_colorings_nonzero_on q (by omega) (edgesOfK f), hedgesOfK_card f]
        _ = Fintype.card (Fin n ↪ Fin N) * ((q - 1) ^ t * q ^ (M - t)) := by simp
        _ ≤ N ^ n * ((q - 1) ^ t * q ^ (M - t)) := by
            apply Nat.mul_le_mul_right
            have h1 : Fintype.card (Fin n ↪ Fin N) ≤ Fintype.card (Fin n → Fin N) :=
              Fintype.card_le_of_injective (fun f : Fin n ↪ Fin N => (f : Fin n → Fin N))
                (fun f g h => Function.Embedding.ext (congrFun h))
            simpa [Fintype.card_fun, Fintype.card_fin] using h1
        _ = N ^ n * (q - 1) ^ t * q ^ (M - t) := by ring
    -- Show `2 * N ^ n * (q - 1) ^ t < q ^ t` using `2 * (q - 1) ^ q ≤ q ^ q`!
    have h2N_lt : 2 * N ^ n * (q - 1) ^ t < q ^ t := by
      set r := (k / 4) * n
      have hrq_le_t : r * q ≤ t := by
        have h1 : (k / 4) * 4 ≤ k := Nat.div_mul_le_self k 4
        have h2 : r * q * 4 ≤ k ^ 8 := by
          calc r * q * 4 = ((k / 4) * 4) * (k ^ 4 * k ^ 3) := by dsimp [r, n, q]; ring
            _ ≤ k * (k ^ 4 * k ^ 3) := Nat.mul_le_mul_right _ h1
            _ = k ^ 8 := by ring
        have h3 : r * q ≤ k ^ 8 / 4 := by omega
        exact le_trans h3 ht_ge
      have h2r_mul : 2 ^ r * (q - 1) ^ t ≤ q ^ t := by
        have hbase := two_mul_pred_pow_le_pow hq2
        have hpow_r : (2 * (q - 1) ^ q) ^ r ≤ (q ^ q) ^ r := Nat.pow_le_pow_left hbase r
        rw [mul_pow, ← pow_mul, ← pow_mul] at hpow_r
        have hrem : (q - 1) ^ (t - r * q) ≤ q ^ (t - r * q) :=
          Nat.pow_le_pow_left (by omega) _
        calc 2 ^ r * (q - 1) ^ t
            = 2 ^ r * ((q - 1) ^ (q * r) * (q - 1) ^ (t - r * q)) := by
              rw [← pow_add, mul_comm q r, Nat.add_sub_of_le hrq_le_t]
          _ = (2 ^ r * (q - 1) ^ (q * r)) * (q - 1) ^ (t - r * q) := by ring
          _ ≤ q ^ (q * r) * q ^ (t - r * q) := Nat.mul_le_mul hpow_r hrem
          _ = q ^ t := by rw [← pow_add, mul_comm q r, Nat.add_sub_of_le hrq_le_t]
      have h2Nn_lt_2r : 2 * N ^ n < 2 ^ r := by
        have hstep : 2 * N < 2 ^ (k / 4) := by
          calc 2 * N ≤ 2 * (C * k ^ 8) := Nat.mul_le_mul_left 2 hN_le
            _ = (2 * C) * k ^ 8 := by ring
            _ ≤ (2 * (C + 1)) * k ^ 8 := Nat.mul_le_mul_right (k ^ 8) (by omega)
            _ < 2 ^ (k / 4) := hk_exp
        have h2pow : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega : n ≠ 0) 2
        calc 2 * N ^ n
            ≤ 2 ^ n * N ^ n := Nat.mul_le_mul_right (N ^ n) h2pow
          _ = (2 * N) ^ n := (mul_pow 2 N n).symm
          _ < (2 ^ (k / 4)) ^ n := Nat.pow_lt_pow_left hstep (by omega)
          _ = 2 ^ r := by rw [← pow_mul]
      have hq1_pos : 0 < (q - 1) ^ t := Nat.pow_pos (by omega : 0 < q - 1)
      calc 2 * N ^ n * (q - 1) ^ t
          < 2 ^ r * (q - 1) ^ t := Nat.mul_lt_mul_of_pos_right h2Nn_lt_2r hq1_pos
        _ ≤ q ^ t := h2r_mul
    calc 2 * badK.card
        ≤ 2 * (N ^ n * (q - 1) ^ t * q ^ (M - t)) := Nat.mul_le_mul_left 2 hbadK_le
      _ = (2 * N ^ n * (q - 1) ^ t) * q ^ (M - t) := by ring
      _ < q ^ t * q ^ (M - t) := Nat.mul_lt_mul_of_pos_right h2N_lt (by positivity)
      _ = q ^ M := by rw [← pow_add, Nat.add_sub_of_le ht_le_M]
  omega

/-! ### Part 4: High-girth dense graphs via 1st-moment deletion -/

/-- Predicate that `f : Fin ℓ ↪ Fin N` traces a cycle of length `ℓ` in `G`. -/
private def IsCycleEmb {N ℓ : ℕ} (G : SimpleGraph (Fin N)) (f : Fin ℓ ↪ Fin N) : Prop :=
  ∀ i : Fin ℓ, G.Adj (f i) (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 i))⟩)

private noncomputable def countShortCycles {N : ℕ} (G : SimpleGraph (Fin N)) (g : ℕ) : ℕ := by
  classical
  exact ∑ ℓ ∈ Finset.Ico 3 g, (Finset.univ.filter (fun f : Fin ℓ ↪ Fin N => IsCycleEmb G f)).card

private lemma hasGirthAtLeast_of_countShortCycles_zero {N g : ℕ} {G : SimpleGraph (Fin N)}
    (h0 : countShortCycles G g = 0) : HasGirthAtLeast G g := by
  classical
  intro ℓ hℓ_lt ⟨hℓ3, f, hf⟩
  have hmem : ℓ ∈ Finset.Ico 3 g := Finset.mem_Ico.mpr ⟨hℓ3, hℓ_lt⟩
  have hterm0 : (Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G f')).card = 0 := by
    dsimp [countShortCycles] at h0
    exact (Finset.sum_eq_zero_iff.mp h0) ℓ hmem
  have hf_mem : f ∈ Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G f') := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ f, hf⟩
  have hpos : 0 < (Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G f')).card :=
    Finset.card_pos.mpr ⟨f, hf_mem⟩
  omega

/-- Deleting one edge from a short cycle reduces `edgeCount` by 1 and `countShortCycles` by at least 1,
allowing greedy elimination of all short cycles while preserving `edgeCount - countShortCycles`. -/
private lemma delete_short_cycles {N g m : ℕ} :
    ∀ (G : SimpleGraph (Fin N)),
      countShortCycles G g ≤ m →
      ∃ G' : SimpleGraph (Fin N),
        countShortCycles G' g = 0 ∧
        edgeCount G - countShortCycles G g ≤ edgeCount G' := by
  classical
  induction m with
  | zero =>
    intro G hle
    have h0 : countShortCycles G g = 0 := by omega
    exact ⟨G, h0, by omega⟩
  | succ m ih =>
    intro G hle
    by_cases h0 : countShortCycles G g = 0
    · exact ⟨G, h0, by omega⟩
    -- Pick a length `ℓ ∈ Ico 3 g` and a cycle embedding `f : Fin ℓ ↪ Fin N` in `G`.
    have hex : ∃ ℓ ∈ Finset.Ico 3 g, ∃ f : Fin ℓ ↪ Fin N, IsCycleEmb G f := by
      by_contra hno
      push Not at hno
      apply h0
      dsimp [countShortCycles]
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; exact hno ℓ hℓ f
    rcases hex with ⟨ℓ, hℓ_mem, f, hf⟩
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Ico.mp hℓ_mem).1
    let u := f ⟨0, by omega⟩
    let w := f ⟨1 % ℓ, Nat.mod_lt _ (by omega)⟩
    have huw : G.Adj u w := hf ⟨0, by omega⟩
    -- Delete the single edge `s(u, w)` from `G`.
    let G₁ : SimpleGraph (Fin N) := G.deleteEdges {s(u, w)}
    have hG₁_le : G₁ ≤ G := SimpleGraph.deleteEdges_le _
    have hedge_G₁ : edgeCount G₁ + 1 = edgeCount G := by
      rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
      have hmem_e : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
      have hset : G₁.edgeFinset = G.edgeFinset.erase s(u, w) := by
        ext e
        simp only [G₁, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase]
        tauto
      rw [hset, Finset.card_erase_add_one hmem_e]
    have hcyc_G₁ : countShortCycles G₁ g + 1 ≤ countShortCycles G g := by
      dsimp [countShortCycles]
      have hle_all : ∀ k ∈ Finset.Ico 3 g,
          (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G₁ f')).card ≤
          (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G f')).card := by
        intro k _
        apply Finset.card_le_card
        intro f' hf'
        rw [Finset.mem_filter] at hf' ⊢
        exact ⟨Finset.mem_univ _, fun i => hG₁_le (hf'.2 i)⟩
      have hlt_ℓ :
          (Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G₁ f')).card + 1 ≤
          (Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G f')).card := by
        have hss : Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G₁ f') ⊂
            Finset.univ.filter (fun f' : Fin ℓ ↪ Fin N => IsCycleEmb G f') := by
          rw [Finset.ssubset_iff_of_subset (fun f' hf' => by
            rw [Finset.mem_filter] at hf' ⊢
            exact ⟨Finset.mem_univ _, fun i => hG₁_le (hf'.2 i)⟩)]
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩, ?_⟩
          rw [Finset.mem_filter]
          rintro ⟨_, hf1⟩
          have h1 := hf1 ⟨0, by omega⟩
          simp [G₁, SimpleGraph.deleteEdges_adj, u, w] at h1
        exact Finset.card_lt_card hss
      have hsplit1 := (Finset.add_sum_erase (Finset.Ico 3 g)
        (fun k => (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G₁ f')).card) hℓ_mem).symm
      have hsplit2 := (Finset.add_sum_erase (Finset.Ico 3 g)
        (fun k => (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G f')).card) hℓ_mem).symm
      have hrest :
          ∑ k ∈ (Finset.Ico 3 g).erase ℓ,
            (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G₁ f')).card ≤
          ∑ k ∈ (Finset.Ico 3 g).erase ℓ,
            (Finset.univ.filter (fun f' : Fin k ↪ Fin N => IsCycleEmb G f')).card :=
        Finset.sum_le_sum fun k hk => hle_all k (Finset.mem_of_mem_erase hk)
      omega
    obtain ⟨G', hG'0, hG'e⟩ := ih G₁ (by omega)
    refine ⟨G', hG'0, ?_⟩
    omega

/-- **Lemma 3 (Wigderson 2024, high-girth dense graphs)**:
For every `g ≥ 3`, there exists `N ≥ 1` and a graph `G₀ : SimpleGraph (Fin N)` with girth
at least `g` and `edgeCount G₀ ≥ 3 * N`. -/
theorem exists_high_girth_dense_graph {g : ℕ} (hg : 3 ≤ g) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (G₀ : SimpleGraph (Fin N)),
      HasGirthAtLeast G₀ g ∧ 3 * N ≤ edgeCount G₀ := by
  classical
  set k := 4 * g + 20
  have hk_ge : 32 ≤ k := by dsimp [k]; omega
  set N := k ^ g
  set q := k ^ (g - 1)
  have hN_pos : 1 ≤ N := Nat.one_le_pow g k (by omega)
  have hq_pos : 1 ≤ q := Nat.one_le_pow (g - 1) k (by omega)
  have : NeZero q := ⟨by omega⟩
  have hN_eq_kq : N = k * q := by
    dsimp [N, q]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ g)]
  set M := Fintype.card (EdgeSet N)
  have hM_eq : M = N * (N - 1) / 2 := card_edgeSet N
  -- Sum of `edgeCount (graphOfColoring c)` over all `c : EdgeSet N → Fin q` equals `M * q ^ (M - 1)`.
  have hsum_edges :
      ∑ c : EdgeSet N → Fin q, edgeCount (graphOfColoring c) = M * q ^ (M - 1) := by
    have hcard_c : ∀ c : EdgeSet N → Fin q,
        edgeCount (graphOfColoring c) =
          (Finset.univ.filter (fun x : EdgeSet N => (c x).val = 0)).card := by
      intro c
      rw [edgeCount_eq_card_edgeFinset]
      have hbij : (Finset.univ.filter (fun x : EdgeSet N => (c x).val = 0)).image Subtype.val =
          (graphOfColoring c).edgeFinset := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, graphOfColoring]
          constructor
          · rintro ⟨⟨x, hx⟩, hc0, rfl⟩
            have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hx
            exact ⟨hne, hc0⟩
          · rintro ⟨hne, hc0⟩
            exact ⟨⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩, hc0, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    simp_rw [hcard_c, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x : EdgeSet N,
        ∑ c : EdgeSet N → Fin q, (if (c x).val = 0 then 1 else 0) = q ^ (M - 1) := by
      intro x
      rw [← Finset.card_filter]
      have h1 := card_colorings_zero_on q ({x} : Finset (EdgeSet N))
      rw [Finset.card_singleton] at h1
      have hfilt : Finset.univ.filter (fun c : EdgeSet N → Fin q => (c x).val = 0) =
          Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ e ∈ ({x} : Finset (EdgeSet N)), (c e).val = 0) := by
        ext c; simp
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    simp [M]
  -- Upper bound on sum of `countShortCycles (graphOfColoring c) g` over all `c : EdgeSet N → Fin q`:
  -- each cycle embedding `f : Fin ℓ ↪ Fin N` (`3 ≤ ℓ < g`) determines `ℓ` distinct edges in `EdgeSet N`!
  have hsum_cycles :
      ∑ c : EdgeSet N → Fin q, countShortCycles (graphOfColoring c) g ≤
        ∑ ℓ ∈ Finset.Ico 3 g, N ^ ℓ * q ^ (M - ℓ) := by
    dsimp [countShortCycles]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
    have hℓ_lt_g : ℓ < g := (Finset.mem_Ico.mp hℓ).2
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner_f : ∀ f : Fin ℓ ↪ Fin N,
        ∑ c : EdgeSet N → Fin q, (if IsCycleEmb (graphOfColoring c) f then 1 else 0) =
          q ^ (M - ℓ) := by
      intro f
      -- Map each `i : Fin ℓ` to the cycle edge `s(f i, f (i + 1 mod ℓ)) : EdgeSet N`.
      let edgeOf (i : Fin ℓ) : EdgeSet N :=
        ⟨s(f i, f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩), by
          rw [Sym2.mk_isDiag_iff]
          intro heq
          have h1 := f.injective heq
          have h2 := congrArg Fin.val h1
          dsimp at h2
          by_cases hi : i.val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt hi] at h2; omega
          · have hi_last : i.val = ℓ - 1 := by omega
            have : (i.val + 1) % ℓ = 0 := by
              have : i.val + 1 = ℓ := by omega
              rw [this, Nat.mod_self]
            rw [this] at h2; omega⟩
      have hedgeOf_inj : Function.Injective edgeOf := by
        intro i j hij
        have hpair : s(f i, f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) =
            s(f j, f ⟨(j.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) := congrArg Subtype.val hij
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact f.injective h1
        · -- Impossible since `ℓ ≥ 3`: `i = (j + 1) % ℓ` and `(i + 1) % ℓ = j` implies `2 ≡ 0 [MOD ℓ]`.
          exfalso
          have hi1 := congrArg Fin.val (f.injective h1)
          have hj1 := congrArg Fin.val (f.injective h2)
          dsimp at hi1 hj1
          have hmod1 : (i.val + 1) % ℓ = j.val := hj1
          have hmod2 : (j.val + 1) % ℓ = i.val := hi1.symm
          have hi_lt : i.val < ℓ := i.isLt
          have hj_lt : j.val < ℓ := j.isLt
          by_cases h1 : i.val + 1 < ℓ <;> by_cases h2 : j.val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt h1] at hmod1
            rw [Nat.mod_eq_of_lt h2] at hmod2
            omega
          · rw [Nat.mod_eq_of_lt h1] at hmod1
            have : j.val + 1 = ℓ := by omega
            rw [this, Nat.mod_self] at hmod2
            omega
          · have : i.val + 1 = ℓ := by omega
            rw [this, Nat.mod_self] at hmod1
            rw [Nat.mod_eq_of_lt h2] at hmod2
            omega
          · have h1' : i.val + 1 = ℓ := by omega
            have h2' : j.val + 1 = ℓ := by omega
            rw [h1', Nat.mod_self] at hmod1
            rw [h2', Nat.mod_self] at hmod2
            omega
      let S : Finset (EdgeSet N) := Finset.univ.image edgeOf
      have hS_card : S.card = ℓ := by
        rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_fin]
      have hiff : ∀ c : EdgeSet N → Fin q,
          IsCycleEmb (graphOfColoring c) f ↔ ∀ x ∈ S, (c x).val = 0 := by
        intro c
        constructor
        · intro hc x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact (hc i).2
        · intro hc i
          have hmem : edgeOf i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          refine ⟨?_, hc (edgeOf i) hmem⟩
          exact Sym2.mk_isDiag_iff.not.mp (edgeOf i).property
      rw [← Finset.card_filter]
      have hfilt_eq : Finset.univ.filter (fun c : EdgeSet N → Fin q => IsCycleEmb (graphOfColoring c) f) =
          Finset.univ.filter (fun c : EdgeSet N → Fin q => ∀ x ∈ S, (c x).val = 0) := by
        ext c; simp [hiff c]
      rw [hfilt_eq, card_colorings_zero_on q S, hS_card]
    rw [Finset.sum_congr rfl (fun f _ => hinner_f f)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    apply Nat.mul_le_mul_right
    have h1 : Fintype.card (Fin ℓ ↪ Fin N) ≤ Fintype.card (Fin ℓ → Fin N) :=
      Fintype.card_le_of_injective (fun f : Fin ℓ ↪ Fin N => (f : Fin ℓ → Fin N))
        (fun f g h => Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun, Fintype.card_fin] using h1
  -- Compare `∑ edges` vs `∑ cycles + 3 * N * q ^ M`!
  -- Multiply everything by `q ^ (g - 1)`? No, `M ≥ g`, so `q ^ M = q ^ g * q ^ (M - g)`!
  have hg_le_M : g ≤ M := by
    have hN_ge : 32 ≤ N := by
      calc 32 ≤ k := hk_ge
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have hN2 : 2 * g ≤ N * (N - 1) := by
      have : 2 * g ≤ k := by dsimp [k]; omega
      have h1 : k ≤ N := by
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ g := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ N - 1 := by omega
      nlinarith
    rw [hM_eq]; omega
  -- Bound `∑ ℓ ∈ Ico 3 g, N ^ ℓ * q ^ (M - ℓ) ≤ g * k ^ (g - 1) * q ^ M`!
  -- Actually `N ^ ℓ = k ^ ℓ * q ^ ℓ`, so `N ^ ℓ * q ^ (M - ℓ) = k ^ ℓ * q ^ M`!!
  have hsum_cycles_le :
      ∑ c : EdgeSet N → Fin q, countShortCycles (graphOfColoring c) g ≤
        g * k ^ (g - 1) * q ^ M := by
    refine le_trans hsum_cycles ?_
    have hterm : ∀ ℓ ∈ Finset.Ico 3 g, N ^ ℓ * q ^ (M - ℓ) ≤ k ^ (g - 1) * q ^ M := by
      intro ℓ hℓ
      have hℓ_lt : ℓ < g := (Finset.mem_Ico.mp hℓ).2
      have hℓ_le_M : ℓ ≤ M := le_trans (le_of_lt hℓ_lt) hg_le_M
      calc N ^ ℓ * q ^ (M - ℓ)
          = (k * q) ^ ℓ * q ^ (M - ℓ) := by rw [hN_eq_kq]
        _ = k ^ ℓ * (q ^ ℓ * q ^ (M - ℓ)) := by rw [mul_pow]; ring
        _ = k ^ ℓ * q ^ M := by rw [← pow_add, Nat.add_sub_of_le hℓ_le_M]
        _ ≤ k ^ (g - 1) * q ^ M :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    calc ∑ ℓ ∈ Finset.Ico 3 g, N ^ ℓ * q ^ (M - ℓ)
        ≤ ∑ _ℓ ∈ Finset.Ico 3 g, k ^ (g - 1) * q ^ M := Finset.sum_le_sum hterm
      _ = (Finset.Ico 3 g).card * (k ^ (g - 1) * q ^ M) := by simp
      _ ≤ g * (k ^ (g - 1) * q ^ M) := Nat.mul_le_mul_right _ (by simp)
      _ = g * k ^ (g - 1) * q ^ M := by ring
  -- Lower bound on `∑ edges = M * q ^ (M - 1)`:
  have hM_ge : (k / 4) * N * q ≤ M := by
    have hN32 : 32 ≤ N := by
      calc 32 ≤ k := hk_ge
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 2 * ((k / 4) * N * q) ≤ N * (N - 1) := by
      have hk4 : 2 * (k / 4) ≤ k / 2 := by omega
      have hkq : 2 * (k / 4) * q ≤ N - 1 := by
        have h2 : 2 * (k / 4) * q + q ≤ k * q := by
          have : 2 * (k / 4) + 1 ≤ k := by omega
          calc 2 * (k / 4) * q + q = (2 * (k / 4) + 1) * q := by ring
            _ ≤ k * q := Nat.mul_le_mul_right q this
        omega
      calc 2 * ((k / 4) * N * q) = N * (2 * (k / 4) * q) := by ring
        _ ≤ N * (N - 1) := Nat.mul_le_mul_left N hkq
    rw [hM_eq]; omega
  have hsum_edges_ge : (k / 4) * N * q ^ M ≤ ∑ c : EdgeSet N → Fin q, edgeCount (graphOfColoring c) := by
    rw [hsum_edges]
    have hM1 : 1 ≤ M := by omega
    have hpowM : q ^ M = q * q ^ (M - 1) := by
      calc q ^ M = q ^ ((M - 1) + 1) := by rw [Nat.sub_add_cancel hM1]
        _ = q * q ^ (M - 1) := pow_succ' q (M - 1)
    calc (k / 4) * N * q ^ M
        = (k / 4) * N * (q * q ^ (M - 1)) := by rw [hpowM]
      _ = ((k / 4) * N * q) * q ^ (M - 1) := by ring
      _ ≤ M * q ^ (M - 1) := Nat.mul_le_mul_right _ hM_ge
  have hmargin : g * k ^ (g - 1) + 3 * N ≤ (k / 4) * N := by
    have hkdiv : g + 5 ≤ k / 4 := by dsimp [k]; omega
    have h1 : g * k ^ (g - 1) ≤ N := by
      rw [hN_eq_kq]
      exact Nat.mul_le_mul_right (k ^ (g - 1)) (by dsimp [k]; omega)
    calc g * k ^ (g - 1) + 3 * N ≤ N + 3 * N := by omega
      _ = 4 * N := by ring
      _ ≤ (k / 4) * N := Nat.mul_le_mul_right N (by omega)
  have htotal :
      ∑ c : EdgeSet N → Fin q, (countShortCycles (graphOfColoring c) g + 3 * N) ≤
      ∑ c : EdgeSet N → Fin q, edgeCount (graphOfColoring c) := by
    rw [Finset.sum_add_distrib]
    have hconst : ∑ _c : EdgeSet N → Fin q, (3 * N) = 3 * N * q ^ M := by
      simp [M, Fintype.card_fin, mul_comm]
    rw [hconst]
    calc (∑ c : EdgeSet N → Fin q, countShortCycles (graphOfColoring c) g) + 3 * N * q ^ M
        ≤ g * k ^ (g - 1) * q ^ M + 3 * N * q ^ M := Nat.add_le_add_right hsum_cycles_le _
      _ = (g * k ^ (g - 1) + 3 * N) * q ^ M := by ring
      _ ≤ (k / 4) * N * q ^ M := Nat.mul_le_mul_right _ hmargin
      _ ≤ ∑ c : EdgeSet N → Fin q, edgeCount (graphOfColoring c) := hsum_edges_ge
  -- By pigeonhole, some `c` satisfies `countShortCycles (graphOfColoring c) g + 3 * N ≤ edgeCount (graphOfColoring c)`.
  have hex_c : ∃ c : EdgeSet N → Fin q,
      countShortCycles (graphOfColoring c) g + 3 * N ≤ edgeCount (graphOfColoring c) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c : EdgeSet N → Fin q, edgeCount (graphOfColoring c) <
        ∑ c : EdgeSet N → Fin q, (countShortCycles (graphOfColoring c) g + 3 * N) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hno c)
    omega
  obtain ⟨c, hc⟩ := hex_c
  -- Delete one edge from each short cycle of `graphOfColoring c`!
  obtain ⟨G₀, hG₀_cyc, hG₀_edge⟩ :=
    delete_short_cycles (graphOfColoring c) (le_refl (countShortCycles (graphOfColoring c) g))
  refine ⟨N, hN_pos, G₀, hasGirthAtLeast_of_countShortCycles_zero hG₀_cyc, ?_⟩
  omega

/-! ### Part 5: Minimally non-Ramsey size-linear subgraphs and Main Theorem (Erdős #79) -/

/-- Every proper subgraph `G' : SimpleGraph (Fin m)` of `G : SimpleGraph (Fin n)` has
strictly smaller `m + edgeCount G' < n + edgeCount G`. -/
private lemma size_lt_of_isProperSubgraph {m n : ℕ} {G' : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} (hprop : IsProperSubgraph G' G) :
    m + edgeCount G' < n + edgeCount G := by
  classical
  rcases hprop with ⟨⟨f, hf⟩, hnot_iso⟩
  have hm_le_n : m ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  -- Map `G'.edgeSet` injectively into `G.edgeSet`.
  let mapE : G'.edgeSet → G.edgeSet := fun ⟨x, hx⟩ =>
    ⟨Sym2.map f x, by
      induction x using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hx
        exact hf a b hx⟩
  have hmapE_inj : Function.Injective mapE := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val hxy))
  have he_le : edgeCount G' ≤ edgeCount G := by
    rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
    simpa [SimpleGraph.edgeFinset] using Fintype.card_le_of_injective mapE hmapE_inj
  -- If both `m = n` and `edgeCount G' = edgeCount G`, then `f` is a graph isomorphism `G' ≃g G`!
  by_contra hge
  have hm_eq : m = n := by omega
  have he_eq : edgeCount G' = edgeCount G := by omega
  apply hnot_iso
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hm_eq]⟩
  have hmapE_bij : Function.Bijective mapE :=
    (Fintype.bijective_iff_injective_and_card mapE).mpr ⟨hmapE_inj, by
      rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset] at he_eq
      simpa [SimpleGraph.edgeFinset] using he_eq⟩
  refine ⟨⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
  intro a b
  constructor
  · intro hab
    have hmem : (⟨s(f a, f b), hab⟩ : G.edgeSet) ∈ Set.range mapE := hmapE_bij.2 _
    rcases hmem with ⟨⟨y, hy⟩, hy_eq⟩
    have hpair : Sym2.map f y = s(f a, f b) := congrArg Subtype.val hy_eq
    have hyeq : y = s(a, b) := Sym2.map.injective f.injective hpair
    rw [hyeq] at hy
    exact hy
  · exact hf a b

/-- Every non-Ramsey size-linear finite graph contains a minimally non-Ramsey size-linear
subgraph (obtained by minimizing `|V| + |E|`). -/
private lemma exists_minimal_non_RSL_subgraph :
    ∀ (s : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)),
      n + edgeCount G ≤ s → ¬ IsRamseySizeLinear G →
      ∃ (k : ℕ) (M : SimpleGraph (Fin k)),
        HasCopy M G ∧ IsMinimallyNonRamseySizeLinear M := by
  intro s
  induction s with
  | zero =>
    intro n G hle hnot
    have hn0 : n = 0 := by omega
    subst hn0
    exfalso
    apply hnot
    refine ⟨1, fun m H _ R => ?_⟩
    left
    exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩
  | succ s ih =>
    intro n G hle hnot
    by_cases hmin : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)), IsProperSubgraph G' G → IsRamseySizeLinear G'
    · exact ⟨n, G, ⟨Function.Embedding.refl _, fun _ _ h => h⟩, ⟨hnot, hmin⟩⟩
    push Not at hmin
    rcases hmin with ⟨m, G', hprop, hG'_not⟩
    have hlt := size_lt_of_isProperSubgraph hprop
    obtain ⟨k, M, hMG', hM_min⟩ := ih m G' (by omega) hG'_not
    exact ⟨k, M, hasCopy_trans hMG' hprop.1, hM_min⟩

/-- For every `g ≥ 3`, there exists a minimally non-Ramsey size-linear graph of girth at least `g`. -/
theorem exists_minimally_non_RSL_of_girth (g : ℕ) :
    ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
      IsMinimallyNonRamseySizeLinear G ∧ HasGirthAtLeast G g := by
  obtain ⟨N, hN_pos, G₀, hG₀_girth, hG₀_dense⟩ :=
    exists_high_girth_dense_graph (g := max g 3) (le_max_right g 3)
  have hG₀_notRSL : ¬ IsRamseySizeLinear G₀ :=
    dense_not_isRamseySizeLinear hN_pos G₀ hG₀_dense
  obtain ⟨k, G, hG_sub, hG_min⟩ :=
    exists_minimal_non_RSL_subgraph (N + edgeCount G₀) N G₀ (le_refl _) hG₀_notRSL
  refine ⟨k, G, hG_min, fun ℓ hℓ hcyc => ?_⟩
  exact hG₀_girth ℓ (lt_of_lt_of_le hℓ (le_max_left g 3)) (hasCycleOfLen_of_hasCopy hG_sub hcyc)

/-- **Erdős Problem #79 (Wigderson 2024, arXiv:2409.05931, JSP-000096)**:
There exist infinitely many pairwise non-isomorphic minimally non-Ramsey size-linear graphs.
Formally, for every finite list of finite graphs `(n_i, G_i)_{i < t}`, there exists a
minimally non-Ramsey size-linear graph `(k, G)` not isomorphic to any `(n_i, G_i)`. -/
theorem erdos_79 :
    ∀ (t : ℕ) (n : Fin t → ℕ) (Gs : ∀ i : Fin t, SimpleGraph (Fin (n i))),
      ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
        IsMinimallyNonRamseySizeLinear G ∧
        ∀ i : Fin t, ¬ Nonempty (G ≃g Gs i) := by
  classical
  intro t n Gs
  -- Choose `g` strictly larger than the shortest cycle length of every non-forest in `Gs`.
  let cycBound (i : Fin t) : ℕ :=
    if h : ∃ ℓ, HasCycleOfLen (Gs i) ℓ then Classical.choose h else 0
  let g : ℕ := (Finset.univ.sup cycBound) + 1
  obtain ⟨k, G, hG_min, hG_girth⟩ := exists_minimally_non_RSL_of_girth g
  refine ⟨k, G, hG_min, fun i ⟨iso⟩ => ?_⟩
  -- Since `G` is not Ramsey size-linear, `G` is not a forest, so `Gs i` is not a forest either.
  have hG_not_forest : ¬ IsForest G := fun hf => hG_min.1 (forest_isRamseySizeLinear G hf)
  have hGs_has_cyc : ∃ ℓ, HasCycleOfLen (Gs i) ℓ := by
    by_contra hno
    push Not at hno
    apply hG_not_forest
    intro ℓ hc
    exact hno ℓ (hasCycleOfLen_of_hasCopy (hasCopy_of_iso iso) hc)
  have hℓ_cyc : HasCycleOfLen (Gs i) (cycBound i) := by
    dsimp [cycBound]
    rw [dite_eq_left hGs_has_cyc]
    exact Classical.choose_spec hGs_has_cyc
  have hℓ_lt : cycBound i < g := by
    dsimp [g]
    have hle : cycBound i ≤ Finset.univ.sup cycBound :=
      Finset.le_sup (f := cycBound) (Finset.mem_univ i)
    omega
  exact hG_girth (cycBound i) hℓ_lt (hasCycleOfLen_of_hasCopy (hasCopy_of_iso iso.symm) hℓ_cyc)

end JSP000096
