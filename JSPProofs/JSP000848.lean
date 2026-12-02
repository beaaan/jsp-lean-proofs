import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# JSP-000848 (Erdős Problem #1018): Small Non-Planar Subgraphs (`K₅`-Subdivisions) in Dense Graphs

**Original Problem ([Er71], Erdős Problem #1018):**
Let `ε > 0`. Is there a constant `C_ε` such that, for all sufficiently large `n`, every graph
on `n` vertices with at least `n ^ (1 + ε)` edges contains a non-planar subgraph on at most
`C_ε` vertices?

**Resolution (Kostochka–Pyber [KoPy88], Janzer 2019 `arXiv:1905.08001`):**
Yes. Kostochka and Pyber [KoPy88] proved that every `n`-vertex graph with superlinear edge count
`n ^ (1 + ε)` contains a subdivision of `K_5` (which is non-planar by Kuratowski's theorem) on
`O_ε(1)` vertices; in fact, Janzer (Theorem 1.6 / Theorem 2.2) proved that for every `t ≥ 2` and
`k ≥ 1`, every sufficiently large `n`-vertex graph with `ω(n ^ (1 + 1 / (2k)))` edges contains
the balanced `(2k - 1)`-subdivision `K_t ^ (2k - 1)` (on `t + t.choose 2 * (2k - 1)` vertices).

## Self-Contained Proof Overview
1. **Almost-Regularization (`exists_almost_regular_subgraph`, Erdős–Simonovits / Jiang–Seiver):**
   - Given `G` on `Fin n` with `e(G) ≥ n ^ (1 + ε)` (`0 < ε < 1/2`), set `α = ε / 2` and let
     `W* ⊆ Fin n` maximize `Φ(W) = e(G[W]) / |W| ^ (1 + α)`.
   - Letting `B = {v ∈ W* : deg_{W*}(v) > K * d̄}` (with `K > 32 ^ (2 / α)`), maximality of `W*`
     forces both `e(B) < e(W*) / 4` and `e(B, W* \ B) < e(W*) / 4` (otherwise adding the top
     `⌈√K⌉ |B|` neighbors in `W* \ B` increases `Φ`).
   - Deleting `B` and iteratively pruning vertices of degree `< e / |V|` produces a nonempty
     `4K`-almost-regular induced subgraph on `m` vertices with `δ ≥ m ^ α / 2` and `m → ∞`.
2. **Multicolor Ramsey & Turán Non-Edge Bound (`ramsey_multicolor`, `turan_nonedges_ge`):**
   - Self-contained proof of finite `k`-color Ramsey numbers `R_k(t)` and the Turán non-edge
     lower bound for `K_r`-free graphs.
3. **Janzer's `L`-Good Path Machinery (Sections 2–4 of `arXiv:1905.08001`):**
   - Recursive `L`-admissible and `L`-good paths with threshold `f(ℓ, L) = L ^ (5 ^ ℓ)`.
   - Lemma 2.5 (`exists_disjoint_paths_of_bad`): every `(ℓ, L)`-bad pair has `L` pairwise
     internally vertex-disjoint paths of length `ℓ`.
   - Lemmas 3.3, 3.4, 3.1: in a `K_t^(2k-1)`-free `K`-almost-regular graph, at most
     `O_K,k(n δ^k / L)` paths of length `k` fail to be `L`-good.
   - Lemmas 4.2, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9: counting walks of length `2k` via the `K_r`-free
     auxiliary graph `G(v)` yields `Ω(n δ^(2k) / r^2)` `L`-good paths of length `2k`,
     contradicting the `n^2 * f(2k, L)` upper bound once `δ^(2k) ≫ n`.
4. **Main Theorems (`kostochka_pyber_subdivision` and `erdos_1018`):**
   - Choosing `k = ⌈2 / ε⌉ + 1` gives `1 / (2k) < ε / 2 = α`, yielding `K_t^(2k-1)` on at most
     `t + t.choose 2 * (2k - 1)` vertices; specializing to `t = 5` proves `erdos_1018`.
-/

namespace JSP000848

open Classical

/-! ### Part 1: Paths, Subdivisions, and Edge Counting -/

/-- A simple path of length `ℓ` (`ℓ` edges, `ℓ + 1` vertices) in `G` from `u` to `v`. -/
def IsPath {V : Type*} (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ P ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- A simple path of `ℓ` edges (`ℓ + 1` vertices) starting at `u` and ending at `v`. -/
def IsPathBetween {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (u v : V) (P : List V) : Prop :=
  IsPath G P ∧ P.length = ℓ + 1 ∧
  ∃ hne : P ≠ [], P[0]'(List.length_pos_iff.mpr hne) = u ∧ P.getLast hne = v

/-- Internal vertices of a path `P` (all vertices except the first and last). -/
def internalVerts {V : Type*} [DecidableEq V] (P : List V) : Finset V :=
  (P.drop 1).dropLast.toFinset

lemma mem_internalVerts_iff {V : Type*} [DecidableEq V] {P : List V} {x : V} :
    x ∈ internalVerts P ↔ ∃ (i : ℕ) (hi : i < P.length), 0 < i ∧ i + 1 < P.length ∧ P[i]'hi = x := by
  unfold internalVerts
  rw [List.mem_toFinset]
  constructor
  · intro hx
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    rw [List.getElem_dropLast hj, List.getElem_drop] at hget
    rw [List.length_dropLast, List.length_drop] at hj
    exact ⟨1 + j, by omega, by omega, by omega, hget⟩
  · rintro ⟨i, hi, h0, hlast, rfl⟩
    have hj : i - 1 < (P.drop 1).dropLast.length := by
      rw [List.length_dropLast, List.length_drop]; omega
    have hget : ((P.drop 1).dropLast)[i - 1]'hj = P[i]'hi := by
      rw [List.getElem_dropLast hj, List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.getElem_mem hj

lemma card_internalVerts_le {V : Type*} [DecidableEq V] (P : List V) :
    (internalVerts P).card ≤ P.length - 2 := by
  unfold internalVerts
  calc
    ((P.drop 1).dropLast.toFinset).card ≤ (P.drop 1).dropLast.length := List.toFinset_card_le _
    _ = P.length - 2 := by rw [List.length_dropLast, List.length_drop]; omega

/-- `G` contains a balanced `(ℓ - 1)`-subdivision of `K_t` (each edge of `K_t` replaced by a
simple path of `ℓ` edges, pairwise internally vertex-disjoint and avoiding the branch vertices). -/
def HasBalancedSubdivision {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t ℓ : ℕ) : Prop :=
  ∃ (branch : Fin t → V) (path : ∀ i j : Fin t, i < j → List V),
    Function.Injective branch ∧
    (∀ (i j : Fin t) (hij : i < j), IsPathBetween G ℓ (branch i) (branch j) (path i j hij)) ∧
    (∀ (i j : Fin t) (hij : i < j) (a : Fin t), branch a ∉ internalVerts (path i j hij)) ∧
    (∀ (i₁ j₁ i₂ j₂ : Fin t) (h₁ : i₁ < j₁) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) → Disjoint (internalVerts (path i₁ j₁ h₁)) (internalVerts (path i₂ j₂ h₂)))

/-- `G` contains a subdivision of `K_t` on at most `C` vertices in total. -/
def HasSubdivisionBounded {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t C : ℕ) : Prop :=
  ∃ (branch : Fin t → V) (path : ∀ i j : Fin t, i < j → List V),
    Function.Injective branch ∧
    (∀ (i j : Fin t) (hij : i < j), ∃ ℓ ≥ 1, IsPathBetween G ℓ (branch i) (branch j) (path i j hij)) ∧
    (∀ (i j : Fin t) (hij : i < j) (a : Fin t), branch a ∉ internalVerts (path i j hij)) ∧
    (∀ (i₁ j₁ i₂ j₂ : Fin t) (h₁ : i₁ < j₁) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) → Disjoint (internalVerts (path i₁ j₁ h₁)) (internalVerts (path i₂ j₂ h₂))) ∧
    (((Finset.univ : Finset (Fin t)).image branch) ∪
      ((Finset.univ : Finset (Fin t × Fin t)).filter (fun p => p.1 < p.2)).biUnion
        (fun p => if h : p.1 < p.2 then internalVerts (path p.1 p.2 h) else ∅)).card ≤ C

/-- A balanced `(ℓ - 1)`-subdivision of `K_t` (with `ℓ ≥ 1`) has at most `t + t.choose 2 * (ℓ - 1)`
vertices in total. -/
lemma hasSubdivisionBounded_of_balanced {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (h : HasBalancedSubdivision G t ℓ) :
    HasSubdivisionBounded G t (t + t.choose 2 * (ℓ - 1)) := by
  rcases h with ⟨branch, path, hinj, hpaths, hdisjB, hdisjP⟩
  refine ⟨branch, path, hinj, fun i j hij => ⟨ℓ, hℓ, hpaths i j hij⟩, hdisjB, hdisjP, ?_⟩
  set pairs := (Finset.univ : Finset (Fin t × Fin t)).filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = t.choose 2 := by
    have hbij : pairs.card = ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p₁ hp1 p₂ hp2 heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp1).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp2).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
        · exact Prod.ext h11 h22
        · exfalso; exact not_lt.mpr (le_of_lt (h12 ▸ h21 ▸ h1)) h2
        · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    (((Finset.univ : Finset (Fin t)).image branch) ∪
      pairs.biUnion (fun p => if h : p.1 < p.2 then internalVerts (path p.1 p.2 h) else ∅)).card
        ≤ ((Finset.univ : Finset (Fin t)).image branch).card +
          (pairs.biUnion (fun p => if h : p.1 < p.2 then internalVerts (path p.1 p.2 h) else ∅)).card :=
      Finset.card_union_le _ _
    _ ≤ t + ∑ p ∈ pairs, (if h : p.1 < p.2 then internalVerts (path p.1 p.2 h) else ∅).card := by
      refine Nat.add_le_add ?_ Finset.card_biUnion_le
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ t + ∑ _p ∈ pairs, (ℓ - 1) := by
      refine Nat.add_le_add_left (Finset.sum_le_sum (fun p hp => ?_)) t
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [hlt, ↓reduceDIte]
      have hlen := (hpaths p.1 p.2 hlt).2.1
      have hle := card_internalVerts_le (path p.1 p.2 hlt)
      omega
    _ = t + t.choose 2 * (ℓ - 1) := by rw [Finset.sum_const, smul_eq_mul, hpairs_card]

/-- Pushing a balanced subdivision along an injective graph homomorphism `f : H →g G`. -/
lemma hasBalancedSubdivision_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H : SimpleGraph U} {G : SimpleGraph V} {f : U → V}
    (hf_inj : Function.Injective f) (hf_adj : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    {t ℓ : ℕ} (hsub : HasBalancedSubdivision H t ℓ) :
    HasBalancedSubdivision G t ℓ := by
  rcases hsub with ⟨branch, path, hinj, hpaths, hdisjB, hdisjP⟩
  refine ⟨fun i => f (branch i), fun i j hij => (path i j hij).map f,
    hf_inj.comp hinj, fun i j hij => ?_, fun i j hij a => ?_, fun i₁ j₁ i₂ j₂ h₁ h₂ hne => ?_⟩
  · rcases hpaths i j hij with ⟨⟨hnodup, hne, hadj⟩, hlen, _, h0, hlast⟩
    refine ⟨⟨hnodup.map hf_inj, by simp [hne], fun m hm => ?_⟩, by simp [hlen],
      by simp [hne], ?_, ?_⟩
    · rw [List.length_map] at hm
      rw [List.getElem_map, List.getElem_map]
      exact hf_adj _ _ (hadj m hm)
    · rw [List.getElem_map, h0]
    · rw [List.getLast_map, hlast]
  · intro hm
    rw [mem_internalVerts_iff] at hm
    rcases hm with ⟨m, hm, h0, hlast, hget⟩
    rw [List.length_map] at hm hlast
    rw [List.getElem_map] at hget
    have heq : (path i j hij)[m]'hm = branch a := hf_inj hget
    exact hdisjB i j hij a (mem_internalVerts_iff.mpr ⟨m, hm, h0, hlast, heq⟩)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_internalVerts_iff] at hx1 hx2
    rcases hx1 with ⟨m₁, hm1, h01, hl1, hget1⟩
    rcases hx2 with ⟨m₂, hm2, h02, hl2, hget2⟩
    rw [List.length_map] at hm1 hl1 hm2 hl2
    rw [List.getElem_map] at hget1 hget2
    have heq : (path i₁ j₁ h₁)[m₁]'hm1 = (path i₂ j₂ h₂)[m₂]'hm2 := hf_inj (hget1.trans hget2.symm)
    exact Finset.disjoint_left.mp (hdisjP i₁ j₁ i₂ j₂ h₁ h₂ hne)
      (mem_internalVerts_iff.mpr ⟨m₁, hm1, h01, hl1, rfl⟩)
      (mem_internalVerts_iff.mpr ⟨m₂, hm2, h02, hl2, heq.symm⟩)

/-- Number of edges of a `SimpleGraph (Fin n)`: half the sum of degrees (equivalently `G.edgeFinset.card`). -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeFinset.card

/-- Number of edges of `G` induced on a vertex subset `W ⊆ Fin n`. -/
noncomputable def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ W)).card

lemma inducedEdgeCount_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    inducedEdgeCount G Finset.univ = edgeCount G := by
  simp [inducedEdgeCount, edgeCount]

/-- Handshaking identity on an induced subset `W`:
`2 * inducedEdgeCount G W = ∑ v ∈ W, deg_W(v)`. -/
private lemma two_mul_inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    2 * inducedEdgeCount G W = ∑ v ∈ W, (W.filter (fun u => G.Adj v u)).card := by
  let E_W := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)
  let pairs := (W ×ˢ W).filter (fun p => G.Adj p.1 p.2)
  have hpairs_sum : pairs.card = ∑ v ∈ W, (W.filter (fun u => G.Adj v u)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
    · intro ⟨v, u⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  have hpairs_two : pairs.card = 2 * E_W.card := by
    let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
    have hf_maps : ∀ p ∈ pairs, f p ∈ E_W := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨hp.2, fun x hx => ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2
    have hfiber : ∀ e ∈ E_W, (pairs.filter (fun p => f p = e)).card = 2 := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heG, heW⟩
      revert heG heW
      refine Sym2.ind (fun a b => ?_) e
      intro hab hW
      have hne : a ≠ b := G.ne_of_adj hab
      have hfilt : pairs.filter (fun p => f p = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [pairs, f, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · rw [hx, hy]; exact ⟨⟨⟨hW a (by simp), hW b (by simp)⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hx, hy]; exact ⟨⟨⟨hW b (by simp), hW a (by simp)⟩, G.symm.symm _ _ hab⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
    calc
      pairs.card = ∑ e ∈ E_W, (pairs.filter (fun p => f p = e)).card :=
        Finset.card_eq_sum_card_fiberwise hf_maps
      _ = ∑ _e ∈ E_W, 2 := Finset.sum_congr rfl hfiber
      _ = 2 * E_W.card := by simp [mul_comm]
  rw [← hpairs_sum, hpairs_two]
  rfl

lemma inducedEdgeCount_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    2 * inducedEdgeCount G W ≤ W.card ^ 2 := by
  rw [two_mul_inducedEdgeCount]
  calc
    ∑ v ∈ W, (W.filter (fun u => G.Adj v u)).card
        ≤ ∑ _v ∈ W, W.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le W _)
    _ = W.card ^ 2 := by simp [sq]

/-! ### Part 2: Erdős–Simonovits / Jiang–Seiver Almost-Regularization -/

/-- A graph `H` on `Fin m` is `(K, δ)`-almost-regular if every vertex has degree in `[δ, K * δ]`. -/
def IsAlmostRegular {m : ℕ} (H : SimpleGraph (Fin m)) (K δ : ℕ) : Prop :=
  ∀ v : Fin m, δ ≤ (Finset.univ.filter (fun u => H.Adj v u)).card ∧
    (Finset.univ.filter (fun u => H.Adj v u)).card ≤ K * δ

/-- **Min-degree pruning lemma:**
Any graph on a nonempty vertex set `W` with average degree `≥ 2 * d` contains a nonempty subset
`U ⊆ W` such that every `v ∈ U` has at least `d` neighbors in `U`. -/
private lemma exists_min_degree_subset {n : ℕ} (G : SimpleGraph (Fin n)) {W : Finset (Fin n)}
    (hWne : W.Nonempty) {d : ℕ} (havg : d * W.card < inducedEdgeCount G W) :
    ∃ U : Finset (Fin n), U ⊆ W ∧ U.Nonempty ∧
      ∀ v ∈ U, d ≤ (U.filter (fun u => G.Adj v u)).card := by
  -- Take a minimal-cardinality nonempty `U ⊆ W` with `d * U.card < inducedEdgeCount G U`.
  let good : Finset (Finset (Fin n)) :=
    W.powerset.filter (fun U => U.Nonempty ∧ d * U.card < inducedEdgeCount G U)
  have hWmem : W ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hWne, havg⟩
  obtain ⟨U, hUgood, hUmin⟩ := Finset.exists_min_image good Finset.card ⟨W, hWmem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hUgood
  rcases hUgood with ⟨hUW, hUne, hUedge⟩
  refine ⟨U, hUW, hUne, fun v hvU => ?_⟩
  by_contra hlt
  push Not at hlt
  let U' := U.erase v
  -- Deleting `v` removes at most `(U.filter (fun u => G.Adj v u)).card < d` edges!
  have hremove : inducedEdgeCount G U ≤ inducedEdgeCount G U' + (U.filter (fun u => G.Adj v u)).card := by
    have hsub :
        G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U) ⊆
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U')) ∪
        ((U.filter (fun u => G.Adj v u)).image (fun u => s(v, u))) := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      by_cases hv : v ∈ e
      · apply Finset.mem_union_right
        rcases he with ⟨heG, heU⟩
        revert heG heU hv
        refine Sym2.ind (fun a b => ?_) e
        intro hvin hab hU
        rw [Sym2.mem_iff] at hvin
        rcases hvin with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hU b (by simp), hab⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hU a (by simp), G.symm.symm _ _ hab⟩, Sym2.eq_swap⟩
      · apply Finset.mem_union_left
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨he.1, fun x hx => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), he.2 x hx⟩⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hU'card : U'.card + 1 = U.card := by
    rw [Finset.card_erase_of_mem hvU]
    have := Finset.card_pos.mpr hUne; omega
  have hU'edge : d * U'.card < inducedEdgeCount G U' := by
    have h1 : d * U.card = d * U'.card + d := by rw [← hU'card, mul_add, mul_one]
    omega
  have hU'ne : U'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : inducedEdgeCount G U' = 0 := by
      rw [hempty]; unfold inducedEdgeCount
      have : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (∅ : Finset (Fin n))) = ∅ := by
        ext e
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.notMem_empty,
          Finset.notMem_empty, iff_false, not_and]
        intro heG hall
        revert heG hall
        refine Sym2.ind (fun a b => ?_) e
        intro _ hall; exact hall a (by simp)
      rw [this]; simp
    omega
  have hU'mem : U' ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v U).trans hUW), hU'ne, hU'edge⟩
  have hle := hUmin U' hU'mem
  omega

/-- **Almost-Regularization Lemma (Erdős–Simonovits 1970 / Jiang–Seiver 2012):**
Given `0 < α ≤ 1 / 4` and a graph `G` on `Fin n` (`n ≥ 1`) with `(edgeCount G : ℝ) ≥ n ^ (1 + 2 * α)`,
there exists a constant `K` depending ONLY on `α` and a nonempty induced subgraph `H` of `G`
on `m` vertices (`(n : ℝ) ^ α ≤ m`? specifically `m` satisfies `(1 / 4) * (n : ℝ) ^ α ≤ (m : ℝ) ^ (1 - α)`
and `H` is `(K, δ)`-almost-regular with `δ ≥ (1 / 4) * (m : ℝ) ^ α` and `δ ≥ (1 / 4) * (n : ℝ) ^ α`)! -/
private lemma exists_almost_regular_subgraph {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      (n : ℝ) ^ (1 + 2 * α) ≤ (edgeCount G : ℝ) →
      16 ≤ (n : ℝ) ^ α →
      ∃ (m δ : ℕ) (H : SimpleGraph (Fin m)) (emb : Fin m → Fin n),
        Function.Injective emb ∧
        (∀ u v, H.Adj u v → G.Adj (emb u) (emb v)) ∧
        1 ≤ m ∧
        IsAlmostRegular H K δ ∧
        (1 / 4 : ℝ) * (n : ℝ) ^ α ≤ (δ : ℝ) ∧
        (1 / 4 : ℝ) * (m : ℝ) ^ α ≤ (δ : ℝ) := by
  -- Choose `K₀ : ℕ` so that `K₀ ≥ 100` and `(K₀ : ℝ) ^ (α / 2) > 64` (i.e. `K₀ > 64 ^ (2 / α)`).
  let K₀ : ℕ := Nat.ceil ((64 : ℝ) ^ (2 / α)) + 100
  have hK0_ge_100 : 100 ≤ K₀ := by omega
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (show 0 < K₀ by omega)
  have hK0_pow : (64 : ℝ) < (K₀ : ℝ) ^ (α / 2) := by
    have h1 : (64 : ℝ) ^ (2 / α) < (K₀ : ℝ) := by
      have := Nat.le_ceil ((64 : ℝ) ^ (2 / α))
      dsimp only [K₀]; push_cast; linarith
    have h2 : ((64 : ℝ) ^ (2 / α)) ^ (α / 2) < (K₀ : ℝ) ^ (α / 2) :=
      Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)] at h2
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα_pos]
    rw [hmul, Real.rpow_one] at h2
    exact h2
  -- Set `K = 8 * K₀`.
  refine ⟨8 * K₀, by omega, fun {n} G hedge hnα => ?_⟩
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg n))
    subst hn0
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt hα_pos)] at hnα
    linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  -- Maximize `Φ(W) = (inducedEdgeCount G W : ℝ) / (W.card : ℝ) ^ (1 + α)` over nonempty `W ⊆ Fin n`.
  let Φ : Finset (Fin n) → ℝ := fun W => (inducedEdgeCount G W : ℝ) / (W.card : ℝ) ^ (1 + α)
  let nonEmptySubs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty
  have huniv_mem : Finset.univ ∈ nonEmptySubs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩⟩
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_max_image nonEmptySubs Φ ⟨Finset.univ, huniv_mem⟩
  have hWne : W.Nonempty := (Finset.mem_filter.mp hWmem).2
  set w : ℕ := W.card
  have hw_pos : 0 < w := Finset.card_pos.mpr hWne
  have hw_posR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hΦ_ge : (n : ℝ) ^ α ≤ Φ W := by
    have h1 := hWmax Finset.univ huniv_mem
    have h2 : (n : ℝ) ^ α ≤ Φ Finset.univ := by
      dsimp only [Φ]
      rw [inducedEdgeCount_univ, Finset.card_univ, Fintype.card_fin]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos_real (1 + α))]
      have hmul : (n : ℝ) ^ α * (n : ℝ) ^ (1 + α) = (n : ℝ) ^ (1 + 2 * α) := by
        rw [← Real.rpow_add hn_pos_real]; congr 1; ring
      linarith
    exact h2.trans h1
  set eW : ℕ := inducedEdgeCount G W
  have heW_ge : (n : ℝ) ^ α * (w : ℝ) ^ (1 + α) ≤ (eW : ℝ) := by
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hw_posR (1 + α))).mp hΦ_ge
    linarith
  have heW_pos : (0 : ℝ) < (eW : ℝ) := lt_of_lt_of_le (by positivity) heW_ge
  -- High-degree vertices `B = {v ∈ W : deg_W(v) > K₀ * (2 * eW / w)}`.
  let degW : Fin n → ℕ := fun v => (W.filter (fun u => G.Adj v u)).card
  let B : Finset (Fin n) := W.filter (fun v => 2 * K₀ * eW < w * degW v)
  let A : Finset (Fin n) := W \ B
  have hB_card_lt : K₀ * B.card ≤ w := by
    have hsum1 : 2 * K₀ * eW * B.card ≤ w * ∑ v ∈ B, degW v := by
      calc
        2 * K₀ * eW * B.card = ∑ _v ∈ B, (2 * K₀ * eW) := by simp [mul_comm]
        _ ≤ ∑ v ∈ B, (w * degW v) := Finset.sum_le_sum (fun v hv => le_of_lt (Finset.mem_filter.mp hv).2)
        _ = w * ∑ v ∈ B, degW v := (Finset.mul_sum _ _ _).symm
    have hsum2 : ∑ v ∈ B, degW v ≤ 2 * eW := by
      calc
        ∑ v ∈ B, degW v ≤ ∑ v ∈ W, degW v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 2 * eW := (two_mul_inducedEdgeCount G W).symm
    have hchain : (2 * eW) * (K₀ * B.card) ≤ (2 * eW) * w := by
      calc
        (2 * eW) * (K₀ * B.card) = 2 * K₀ * eW * B.card := by ring
        _ ≤ w * ∑ v ∈ B, degW v := hsum1
        _ ≤ w * (2 * eW) := Nat.mul_le_mul_left w hsum2
        _ = (2 * eW) * w := by ring
    have heW_nat_pos : 0 < 2 * eW := by
      have : 0 < eW := by exact_mod_cast heW_pos
      omega
    exact Nat.le_of_mul_le_mul_left hchain heW_nat_pos
  -- Step A: `4 * inducedEdgeCount G B < eW` (otherwise `Φ B > Φ W`, contradicting maximality!).
  have hB_edges : 4 * inducedEdgeCount G B < eW := by
    by_contra hge
    push Not at hge
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : inducedEdgeCount G B = 0 := by
        rw [hempty]; unfold inducedEdgeCount
        have : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (∅ : Finset (Fin n))) = ∅ := by
          ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hall; revert hall; refine Sym2.ind (fun a b => ?_) e; intro hall; exact hall a (by simp)
        rw [this]; simp
      have : 0 < eW := by exact_mod_cast heW_pos
      omega
    have hBmem : B ∈ nonEmptySubs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hBne⟩
    have hΦB := hWmax B hBmem
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
    have hB_le_w : (B.card : ℝ) ≤ (w : ℝ) / (K₀ : ℝ) := by
      rw [le_div_iff₀ hK0_pos]
      have : ((K₀ * B.card : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hB_card_lt
      push_cast at this; linarith
    have hBpow : (B.card : ℝ) ^ (1 + α) ≤ ((w : ℝ) / (K₀ : ℝ)) ^ (1 + α) :=
      Real.rpow_le_rpow (le_of_lt hBpos) hB_le_w (by positivity)
    have hdiv_pow : ((w : ℝ) / (K₀ : ℝ)) ^ (1 + α) = (w : ℝ) ^ (1 + α) / (K₀ : ℝ) ^ (1 + α) :=
      Real.div_rpow (le_of_lt hw_posR) (le_of_lt hK0_pos) (1 + α)
    have hK0_big : (4 : ℝ) < (K₀ : ℝ) ^ (1 + α) := by
      have h1 : (K₀ : ℝ) ≤ (K₀ : ℝ) ^ (1 + α) := by
        calc
          (K₀ : ℝ) = (K₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (K₀ : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K₀ by omega)) (by linarith)
      have h100 : (100 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_ge_100
      linarith
    have hgeR : (eW : ℝ) / 4 ≤ (inducedEdgeCount G B : ℝ) := by
      have : (eW : ℝ) ≤ 4 * (inducedEdgeCount G B : ℝ) := by exact_mod_cast hge
      linarith
    have hlt : Φ W < Φ B := by
      dsimp only [Φ]
      have h1 : (eW : ℝ) / 4 / ((w : ℝ) ^ (1 + α) / (K₀ : ℝ) ^ (1 + α)) ≤
          (inducedEdgeCount G B : ℝ) / (B.card : ℝ) ^ (1 + α) := by
        apply div_le_div₀ (by positivity) hgeR (Real.rpow_pos_of_pos hBpos _)
        rw [← hdiv_pow]; exact hBpow
      have h2 : (eW : ℝ) / 4 / ((w : ℝ) ^ (1 + α) / (K₀ : ℝ) ^ (1 + α)) =
          ((K₀ : ℝ) ^ (1 + α) / 4) * ((eW : ℝ) / (w : ℝ) ^ (1 + α)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hw_posR (1 + α)), ne_of_gt (Real.rpow_pos_of_pos hK0_pos (1 + α))]
      have h3 : (1 : ℝ) < (K₀ : ℝ) ^ (1 + α) / 4 := by linarith
      have hΦpos : 0 < (eW : ℝ) / (w : ℝ) ^ (1 + α) := div_pos heW_pos (Real.rpow_pos_of_pos hw_posR _)
      have h4 : (eW : ℝ) / (w : ℝ) ^ (1 + α) < ((K₀ : ℝ) ^ (1 + α) / 4) * ((eW : ℝ) / (w : ℝ) ^ (1 + α)) :=
        lt_mul_of_one_lt_left hΦpos h3
      linarith
    linarith
  -- Step B: count crossing edges `e(B, A) := ∑ a ∈ A, deg_B(a)` and prove `4 * e(B, A) < eW`.
  let degB : Fin n → ℕ := fun a => (B.filter (fun b => G.Adj a b)).card
  have hBA_edges : 4 * (∑ a ∈ A, degB a) < eW := by
    by_contra hge
    push Not at hge
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ a ∈ A, degB a = 0 := by simp [degB, hempty]
      have : 0 < eW := by exact_mod_cast heW_pos
      omega
    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
    let r : ℕ := Nat.sqrt K₀ + 1
    have hr_ge : (K₀ : ℝ) ^ ((1 / 2 : ℝ)) ≤ (r : ℝ) := by
      have hlt : K₀ < r ^ 2 := by
        dsimp only [r]; exact Nat.lt_succ_sqrt' K₀
      have hltR : (K₀ : ℝ) < ((r : ℝ) ^ 2) := by exact_mod_cast hlt
      have h1 := Real.rpow_le_rpow (le_of_lt hK0_pos) (le_of_lt hltR) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hr_le : (r : ℝ) ≤ 2 * (K₀ : ℝ) ^ ((1 / 2 : ℝ)) := by
      have hsq : Nat.sqrt K₀ ^ 2 ≤ K₀ := by rw [sq]; exact Nat.sqrt_le K₀
      have hsqR : ((Nat.sqrt K₀ : ℝ) ^ 2) ≤ (K₀ : ℝ) := by exact_mod_cast hsq
      have h1 := Real.rpow_le_rpow (by positivity) hsqR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (Nat.sqrt K₀ : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
      simp only [Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h1
      have h10 : (10 : ℝ) ≤ (K₀ : ℝ) ^ ((1 / 2 : ℝ)) := by
        have h100 : (10 : ℝ) ^ 2 ≤ (K₀ : ℝ) := by
          have : (100 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_ge_100
          norm_num; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h100 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at h2
        simpa using h2
      dsimp only [r]; push_cast; linarith
    have hs_le_A : r * B.card ≤ A.card := by
      have hAcard : A.card = w - B.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      -- `r ≤ 2 * √K₀` and `K₀ ≥ 100`, so `r + 1 ≤ K₀`!
      have hr1_le : r + 1 ≤ K₀ := by
        have hsq : Nat.sqrt K₀ * Nat.sqrt K₀ ≤ K₀ := Nat.sqrt_le K₀
        have : Nat.sqrt K₀ + 2 ≤ K₀ := by
          by_cases h10 : Nat.sqrt K₀ ≤ 10
          · omega
          · have : 10 * Nat.sqrt K₀ ≤ Nat.sqrt K₀ * Nat.sqrt K₀ := Nat.mul_le_mul_right _ (by omega)
            omega
        dsimp only [r]; omega
      have h1 : (r + 1) * B.card ≤ K₀ * B.card := Nat.mul_le_mul_right _ hr1_le
      have hadd : (r + 1) * B.card = r * B.card + B.card := by ring
      omega
    -- Choose `A' ⊆ A` of size `s := r * B.card` maximizing `∑ a ∈ A', degB a`.
    let subsA := A.powersetCard (r * B.card)
    obtain ⟨A₀, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq hs_le_A
    have hsubsA_ne : subsA.Nonempty := ⟨A₀, Finset.mem_powersetCard.mpr ⟨hA0sub, hA0card⟩⟩
    obtain ⟨A', hA'mem, hA'max⟩ := Finset.exists_max_image subsA (fun S => ∑ a ∈ S, degB a) hsubsA_ne
    have hA'sub : A' ⊆ A := (Finset.mem_powersetCard.mp hA'mem).1
    have hA'card : A'.card = r * B.card := (Finset.mem_powersetCard.mp hA'mem).2
    -- Averaging over all `A.powersetCard (r * B.card)`: `A.card * (∑ a ∈ A', degB a) ≥ (r * B.card) * (∑ a ∈ A, degB a)`.
    have havg_A' : (r * B.card) * (∑ a ∈ A, degB a) ≤ A.card * (∑ a ∈ A', degB a) := by
      -- Double-count `∑ S ∈ subsA, ∑ a ∈ S, degB a = ((A.card - 1).choose (r * B.card - 1)) * ∑ a ∈ A, degB a`.
      have hrB_pos : 0 < r * B.card := Nat.mul_pos (by dsimp only [r]; omega) hBpos
      have hApos : 0 < A.card := lt_of_lt_of_le hrB_pos hs_le_A
      have hdouble :
          ∑ S ∈ subsA, ∑ a ∈ S, degB a = (A.card - 1).choose (r * B.card - 1) * ∑ a ∈ A, degB a := by
        have h1 : ∑ S ∈ subsA, ∑ a ∈ S, degB a =
            ∑ S ∈ subsA, ∑ a ∈ A, if a ∈ S then degB a else 0 := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
        rw [h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        -- `#{S ∈ A.powersetCard s : a ∈ S} = (A.card - 1).choose (s - 1)`.
        have hbij : (subsA.filter (fun S => a ∈ S)).card = ((A.erase a).powersetCard (r * B.card - 1)).card := by
          refine Finset.card_bij (fun S _ => S.erase a) ?_ ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset_erase a hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
          · intro S₁ h1 S₂ h2 heq
            rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            have haT : a ∉ T := fun hm => (Finset.mem_erase.mp (hT.1 hm)).1 rfl
            refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset ha (hT.1.trans (Finset.erase_subset a A)), ?_⟩,
              Finset.mem_insert_self a T⟩
            rw [Finset.card_insert_of_notMem haT, hT.2]; omega
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]
      have hmax_sum : ∑ S ∈ subsA, ∑ a ∈ S, degB a ≤ subsA.card * (∑ a ∈ A', degB a) := by
        calc
          ∑ S ∈ subsA, ∑ a ∈ S, degB a ≤ ∑ _S ∈ subsA, ∑ a ∈ A', degB a := Finset.sum_le_sum hA'max
          _ = subsA.card * (∑ a ∈ A', degB a) := by simp
      rw [hdouble, Finset.card_powersetCard] at hmax_sum
      -- Multiply by `r * B.card` and use `A.card.choose s * s = A.card * (A.card - 1).choose (s - 1)`.
      have hch_id : A.card.choose (r * B.card) * (r * B.card) =
          A.card * (A.card - 1).choose (r * B.card - 1) := by
        have h := Nat.choose_mul (n := A.card) (k := r * B.card) (s := 1) (by omega)
        simp only [Nat.choose_one_right] at h
        exact h
      have hpos_ch : 0 < (A.card - 1).choose (r * B.card - 1) := Nat.choose_pos (by omega)
      have hmul : (A.card - 1).choose (r * B.card - 1) * ((r * B.card) * (∑ a ∈ A, degB a)) ≤
          (A.card - 1).choose (r * B.card - 1) * (A.card * (∑ a ∈ A', degB a)) := by
        calc
          (A.card - 1).choose (r * B.card - 1) * ((r * B.card) * (∑ a ∈ A, degB a))
              = (r * B.card) * ((A.card - 1).choose (r * B.card - 1) * ∑ a ∈ A, degB a) := by ring
          _ ≤ (r * B.card) * (A.card.choose (r * B.card) * ∑ a ∈ A', degB a) :=
            Nat.mul_le_mul_left _ hmax_sum
          _ = (A.card.choose (r * B.card) * (r * B.card)) * ∑ a ∈ A', degB a := by ring
          _ = (A.card * (A.card - 1).choose (r * B.card - 1)) * ∑ a ∈ A', degB a := by rw [hch_id]
          _ = (A.card - 1).choose (r * B.card - 1) * (A.card * (∑ a ∈ A', degB a)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos_ch
    -- Now consider `W' := B ∪ A'`: `|W'| = (r + 1) * |B|` and `inducedEdgeCount G W' ≥ ∑ a ∈ A', degB a`.
    let W' := B ∪ A'
    have hdisjBA' : Disjoint B A' := disjoint_sdiff_self_right.mono_right hA'sub
    have hW'card : W'.card = (r + 1) * B.card := by
      rw [Finset.card_union_of_disjoint hdisjBA', hA'card]; ring
    have hW'edges : ∑ a ∈ A', degB a ≤ inducedEdgeCount G W' := by
      -- Map each pair `(a, b)` with `a ∈ A', b ∈ B, G.Adj a b` injectively to `s(a, b) ∈ E(W')`.
      let pairs := A'.sigma (fun a => B.filter (fun b => G.Adj a b))
      have hcard_p : pairs.card = ∑ a ∈ A', degB a := by rw [Finset.card_sigma]
      rw [← hcard_p]
      refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hp.2.2, fun x hx => ?_⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_union_right B hp.1
        · exact Finset.mem_union_left A' hp.2.1
      · intro p₁ hp1 p₂ hp2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · exfalso
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp1 hp2
          exact Finset.disjoint_right.mp hdisjBA' hp1.1 (h1 ▸ hp2.2.1)
    have hW'mem : W' ∈ nonEmptySubs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hBne.mono Finset.subset_union_left⟩
    have hΦW' := hWmax W' hW'mem
    -- Compute `Φ W' > Φ W`!
    have hA_le_w : (A.card : ℝ) ≤ (w : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hW'edge_lb : ((r : ℝ) * (B.card : ℝ) / (4 * (w : ℝ))) * (eW : ℝ) ≤ (inducedEdgeCount G W' : ℝ) := by
      have h1 : ((r * B.card : ℕ) : ℝ) * ((∑ a ∈ A, degB a : ℕ) : ℝ) ≤
          (A.card : ℝ) * ((∑ a ∈ A', degB a : ℕ) : ℝ) := by exact_mod_cast havg_A'
      have h2 : (eW : ℝ) / 4 ≤ ((∑ a ∈ A, degB a : ℕ) : ℝ) := by
        have : (eW : ℝ) ≤ 4 * ((∑ a ∈ A, degB a : ℕ) : ℝ) := by exact_mod_cast hge
        linarith
      have h3 : ((∑ a ∈ A', degB a : ℕ) : ℝ) ≤ (inducedEdgeCount G W' : ℝ) := by exact_mod_cast hW'edges
      have hrB_nn : (0 : ℝ) ≤ (r : ℝ) * (B.card : ℝ) := by positivity
      have h4 : (r : ℝ) * (B.card : ℝ) * ((eW : ℝ) / 4) ≤ (w : ℝ) * (inducedEdgeCount G W' : ℝ) := by
        have hstep1 : (r : ℝ) * (B.card : ℝ) * ((eW : ℝ) / 4) ≤
            (r : ℝ) * (B.card : ℝ) * ((∑ a ∈ A, degB a : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hrB_nn
        have hstep1' : ((r * B.card : ℕ) : ℝ) = (r : ℝ) * (B.card : ℝ) := Nat.cast_mul r B.card
        have hstep2 : (A.card : ℝ) * ((∑ a ∈ A', degB a : ℕ) : ℝ) ≤ (w : ℝ) * (inducedEdgeCount G W' : ℝ) :=
          mul_le_mul hA_le_w h3 (Nat.cast_nonneg _) (le_of_lt hw_posR)
        rw [hstep1'] at h1
        exact hstep1.trans (h1.trans hstep2)
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hw_posR)]
      linarith
    have hW'card_ub : (W'.card : ℝ) ≤ 2 * (r : ℝ) * (B.card : ℝ) := by
      have h1 : (W'.card : ℝ) = ((r : ℝ) + 1) * (B.card : ℝ) := by exact_mod_cast hW'card
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by dsimp only [r]; push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (r : ℝ) + 1 ≤ 2 * (r : ℝ)) (by positivity : (0 : ℝ) ≤ (B.card : ℝ))
      linarith
    have hBposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
    have hrposR : (0 : ℝ) < (r : ℝ) := by dsimp only [r]; positivity
    have hW'posR : (0 : ℝ) < (W'.card : ℝ) := by exact_mod_cast (show 0 < W'.card by rw [hW'card]; positivity)
    have hB_le_w : (B.card : ℝ) ≤ (w : ℝ) / (K₀ : ℝ) := by
      rw [le_div_iff₀ hK0_pos]
      have : ((K₀ * B.card : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hB_card_lt
      push_cast at this; linarith
    -- Show `Φ W < Φ W'`, contradiction!
    have hΦ_lt : Φ W < Φ W' := by
      dsimp only [Φ]
      have hden_le : (W'.card : ℝ) ^ (1 + α) ≤ (2 * (r : ℝ) * (B.card : ℝ)) ^ (1 + α) :=
        Real.rpow_le_rpow (le_of_lt hW'posR) hW'card_ub (by positivity)
      have h1 : (((r : ℝ) * (B.card : ℝ) / (4 * (w : ℝ))) * (eW : ℝ)) / (2 * (r : ℝ) * (B.card : ℝ)) ^ (1 + α) ≤
          (inducedEdgeCount G W' : ℝ) / (W'.card : ℝ) ^ (1 + α) :=
        div_le_div₀ (by positivity) hW'edge_lb (Real.rpow_pos_of_pos hW'posR _) hden_le
      have hsplit_pow : (2 * (r : ℝ) * (B.card : ℝ)) ^ (1 + α) =
          (2 : ℝ) ^ (1 + α) * ((r : ℝ) * (B.card : ℝ)) * ((r : ℝ) ^ α * (B.card : ℝ) ^ α) := by
        rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_add (by positivity : 0 < (r : ℝ) * (B.card : ℝ)), Real.rpow_one,
            Real.mul_rpow (le_of_lt hrposR) (le_of_lt hBposR)]
        ring
      have hratio_eq :
          (((r : ℝ) * (B.card : ℝ) / (4 * (w : ℝ))) * (eW : ℝ)) / (2 * (r : ℝ) * (B.card : ℝ)) ^ (1 + α) =
          (((w : ℝ) / (B.card : ℝ)) ^ α / (4 * (2 : ℝ) ^ (1 + α) * (r : ℝ) ^ α)) *
            ((eW : ℝ) / (w : ℝ) ^ (1 + α)) := by
        rw [hsplit_pow, Real.div_rpow (le_of_lt hw_posR) (le_of_lt hBposR),
            Real.rpow_add hw_posR, Real.rpow_one]
        field_simp [ne_of_gt hrposR, ne_of_gt hBposR, ne_of_gt hw_posR,
          ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 + α)),
          ne_of_gt (Real.rpow_pos_of_pos hrposR α),
          ne_of_gt (Real.rpow_pos_of_pos hBposR α),
          ne_of_gt (Real.rpow_pos_of_pos hw_posR α)]
      -- Show the prefactor `((w / B.card) ^ α) / (4 * 2 ^ (1 + α) * r ^ α) > 1`!
      have h2pow : (2 : ℝ) ^ (1 + α) ≤ 4 := by
        calc
          (2 : ℝ) ^ (1 + α) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hrpow : (r : ℝ) ^ α ≤ 2 * (K₀ : ℝ) ^ (α / 2) := by
        have ha : (r : ℝ) ^ α ≤ (2 * (K₀ : ℝ) ^ ((1 / 2 : ℝ))) ^ α :=
          Real.rpow_le_rpow (le_of_lt hrposR) hr_le (le_of_lt hα_pos)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt hK0_pos)] at ha
        have h2a : (2 : ℝ) ^ α ≤ 2 := by
          calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have hhalf : (1 / 2 : ℝ) * α = α / 2 := by ring
        rw [hhalf] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right h2a (by positivity))
      have hwB_pow : (K₀ : ℝ) ^ α ≤ ((w : ℝ) / (B.card : ℝ)) ^ α := by
        apply Real.rpow_le_rpow (le_of_lt hK0_pos) _ (le_of_lt hα_pos)
        rw [le_div_iff₀ hBposR]
        have : ((K₀ * B.card : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hB_card_lt
        push_cast at this; linarith
      have hpref_gt : 1 < ((w : ℝ) / (B.card : ℝ)) ^ α / (4 * (2 : ℝ) ^ (1 + α) * (r : ℝ) ^ α) := by
        rw [one_lt_div (by positivity)]
        have hden : 4 * (2 : ℝ) ^ (1 + α) * (r : ℝ) ^ α ≤ 32 * (K₀ : ℝ) ^ (α / 2) := by
          have h1' : 4 * (2 : ℝ) ^ (1 + α) ≤ 16 := by linarith
          calc
            4 * (2 : ℝ) ^ (1 + α) * (r : ℝ) ^ α ≤ 16 * (2 * (K₀ : ℝ) ^ (α / 2)) :=
              mul_le_mul h1' hrpow (by positivity) (by norm_num)
            _ = 32 * (K₀ : ℝ) ^ (α / 2) := by ring
        have hnum : 32 * (K₀ : ℝ) ^ (α / 2) < (K₀ : ℝ) ^ α := by
          have hsq : (K₀ : ℝ) ^ (α / 2) * (K₀ : ℝ) ^ (α / 2) = (K₀ : ℝ) ^ α := by
            rw [← Real.rpow_add hK0_pos]; congr 1; ring
          rw [← hsq]
          exact mul_lt_mul_of_pos_right (by linarith : (32 : ℝ) < (K₀ : ℝ) ^ (α / 2))
            (Real.rpow_pos_of_pos hK0_pos _)
        linarith
      have hΦpos : 0 < (eW : ℝ) / (w : ℝ) ^ (1 + α) := div_pos heW_pos (Real.rpow_pos_of_pos hw_posR _)
      rw [hratio_eq] at h1
      exact lt_of_lt_of_le (lt_mul_of_one_lt_left hΦpos hpref_gt) h1
    linarith
  -- Step C: `A = W \ B` retains `> eW / 2` edges, and every `v ∈ A` has `deg_A(v) ≤ deg_W(v) ≤ 2 K₀ eW / w`!
  have hA_edges : eW < 2 * inducedEdgeCount G A := by
    -- Every edge of `W` lies in `E(A)` or `E(B)` or crosses `(A, B)`.
    have hsub :
        G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) ⊆
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)) ∪
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ B)) ∪
        ((A.sigma (fun a => B.filter (fun b => G.Adj a b))).image (fun p => s(p.1, p.2))) := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heG, heW⟩
      revert heG heW
      refine Sym2.ind (fun x y => ?_) e
      intro hxy hW
      have hxW : x ∈ W := hW x (by simp)
      have hyW : y ∈ W := hW y (by simp)
      by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hxy, fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
      · apply Finset.mem_union_right
        have hyA : y ∈ A := Finset.mem_sdiff.mpr ⟨hyW, hyB⟩
        exact Finset.mem_image.mpr ⟨⟨y, x⟩, Finset.mem_sigma.mpr
          ⟨hyA, Finset.mem_filter.mpr ⟨hxB, G.symm.symm _ _ hxy⟩⟩, Sym2.eq_swap⟩
      · apply Finset.mem_union_right
        have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hxW, hxB⟩
        exact Finset.mem_image.mpr ⟨⟨x, y⟩, Finset.mem_sigma.mpr
          ⟨hxA, Finset.mem_filter.mpr ⟨hyB, hxy⟩⟩, rfl⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hxW, hxB⟩
        · exact Finset.mem_sdiff.mpr ⟨hyW, hyB⟩
    have hle := Finset.card_le_card hsub
    let sA := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
    let sB := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ B)
    let sAB := (A.sigma (fun a => B.filter (fun b => G.Adj a b))).image (fun p => s(p.1, p.2))
    have h1 := (Finset.card_union_le (sA ∪ sB) sAB).trans (Nat.add_le_add_right (Finset.card_union_le sA sB) _)
    have h2 : sAB.card ≤ ∑ a ∈ A, degB a := by
      exact Finset.card_image_le.trans (by rw [Finset.card_sigma])
    have htot : eW ≤ inducedEdgeCount G A + inducedEdgeCount G B + ∑ a ∈ A, degB a := by
      exact hle.trans (h1.trans (Nat.add_le_add_left h2 _))
    omega
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : inducedEdgeCount G A = 0 := by
      rw [hempty]; unfold inducedEdgeCount
      have : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (∅ : Finset (Fin n))) = ∅ := by
        ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro _ hall; revert hall; refine Sym2.ind (fun a b => ?_) e; intro hall; exact hall a (by simp)
      rw [this]; simp
    have : 0 < eW := by exact_mod_cast heW_pos
    omega
  -- Prune `A` to minimum degree `δ := (eW - 1) / (2 * w)` (so `δ * A.card < inducedEdgeCount G A`)!
  set δ : ℕ := (eW - 1) / (2 * w)
  have havg_A : δ * A.card < inducedEdgeCount G A := by
    have hAle : A.card ≤ w := Finset.card_le_card Finset.sdiff_subset
    have h1 : 2 * w * δ ≤ eW - 1 := Nat.mul_div_le (eW - 1) (2 * w)
    have h2 : 2 * A.card * δ ≤ 2 * w * δ := Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 2 hAle)
    have h3 : 2 * (δ * A.card) = 2 * A.card * δ := by ring
    have heW_nat_pos : 0 < eW := by exact_mod_cast heW_pos
    omega
  obtain ⟨U, hUA, hUne, hUdeg⟩ := exists_min_degree_subset G hAne havg_A
  -- Check `δ` lower bounds: `eW / w ≥ n^α * w^α ≥ 16`, so `δ = (eW - 1) / (2 w) ≥ eW / (4 w) ≥ (1/4) * n^α` and `≥ (1/4) * w^α ≥ (1/4) * m^α`!
  have heW_div_w : (n : ℝ) ^ α * (w : ℝ) ^ α ≤ (eW : ℝ) / (w : ℝ) := by
    rw [le_div_iff₀ hw_posR]
    have h1 : (w : ℝ) ^ (1 + α) = (w : ℝ) ^ α * (w : ℝ) := by
      rw [Real.rpow_add hw_posR, Real.rpow_one, mul_comm]
    linarith [h1 ▸ heW_ge]
  have hwα_ge_1 : (1 : ℝ) ≤ (w : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast hw_pos) (le_of_lt hα_pos)
  have heW_div_ge16 : (16 : ℝ) ≤ (eW : ℝ) / (w : ℝ) := by
    have h1 : (16 : ℝ) * 1 ≤ (n : ℝ) ^ α * (w : ℝ) ^ α :=
      mul_le_mul hnα hwα_ge_1 (by norm_num) (by positivity)
    linarith
  have hδ_ge_eW : (eW : ℝ) / (4 * (w : ℝ)) ≤ (δ : ℝ) := by
    have hnat : eW - 1 < 2 * w * (δ + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := eW - 1) (b := 2 * w) (by omega)
      have hmul : (eW - 1) / (2 * w) * (2 * w) + 2 * w = 2 * w * (δ + 1) := by
        dsimp only [δ]; ring
      omega
    have hR : (eW : ℝ) - 1 < 2 * (w : ℝ) * ((δ : ℝ) + 1) := by
      have heW1 : 1 ≤ eW := by exact_mod_cast (show (0 : ℝ) < (eW : ℝ) from heW_pos)
      have h' : ((eW - 1 : ℕ) : ℝ) < ((2 * w * (δ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub heW1, Nat.cast_one] at h'
      push_cast at h'
      linarith
    have heW_ge_16w : 16 * (w : ℝ) ≤ (eW : ℝ) := (le_div_iff₀ hw_posR).mp heW_div_ge16
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_pos
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (w : ℝ))]
    linarith
  have hδ_ge_nα : (1 / 4 : ℝ) * (n : ℝ) ^ α ≤ (δ : ℝ) := by
    have h1 : (n : ℝ) ^ α ≤ (eW : ℝ) / (w : ℝ) := by
      have := mul_le_mul_of_nonneg_left hwα_ge_1 (by positivity : 0 ≤ (n : ℝ) ^ α)
      linarith
    have h2 : (1 / 4 : ℝ) * ((eW : ℝ) / (w : ℝ)) = (eW : ℝ) / (4 * (w : ℝ)) := by ring
    linarith
  have hUle_w : U.card ≤ w := Finset.card_le_card (hUA.trans Finset.sdiff_subset)
  have hδ_ge_mα : (1 / 4 : ℝ) * (U.card : ℝ) ^ α ≤ (δ : ℝ) := by
    have h1 : (U.card : ℝ) ^ α ≤ (w : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUle_w) (le_of_lt hα_pos)
    have h2 : (w : ℝ) ^ α ≤ (eW : ℝ) / (w : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (n : ℝ) ^ α) (by positivity : 0 ≤ (w : ℝ) ^ α)
      linarith
    have h3 : (1 / 4 : ℝ) * ((eW : ℝ) / (w : ℝ)) = (eW : ℝ) / (4 * (w : ℝ)) := by ring
    linarith
  -- Maximum degree in `U`: every `v ∈ U ⊆ A` has `w * deg_U(v) ≤ w * deg_W(v) ≤ 2 K₀ eW ≤ 8 K₀ w δ`, so `deg_U(v) ≤ 8 K₀ δ`!
  have hU_maxdeg : ∀ v ∈ U, (U.filter (fun u => G.Adj v u)).card ≤ 8 * K₀ * δ := by
    intro v hvU
    have hvA : v ∈ A := hUA hvU
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hvA).1
    have hvNotB : v ∉ B := (Finset.mem_sdiff.mp hvA).2
    have hdeg_le : w * degW v ≤ 2 * K₀ * eW := by
      by_contra hgt
      push Not at hgt
      exact hvNotB (Finset.mem_filter.mpr ⟨hvW, hgt⟩)
    have hdegU_le : (U.filter (fun u => G.Adj v u)).card ≤ degW v :=
      Finset.card_le_card (Finset.filter_subset_filter _ (hUA.trans Finset.sdiff_subset))
    have h4wδ : (eW : ℝ) ≤ 4 * (w : ℝ) * (δ : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (w : ℝ))).mp hδ_ge_eW
      linarith
    have h4wδ_nat : eW ≤ 4 * w * δ := by exact_mod_cast h4wδ
    have hmul : w * (U.filter (fun u => G.Adj v u)).card ≤ w * (8 * K₀ * δ) := by
      calc
        w * (U.filter (fun u => G.Adj v u)).card ≤ w * degW v := Nat.mul_le_mul_left w hdegU_le
        _ ≤ 2 * K₀ * eW := hdeg_le
        _ ≤ 2 * K₀ * (4 * w * δ) := Nat.mul_le_mul_left _ h4wδ_nat
        _ = w * (8 * K₀ * δ) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hw_pos
  -- Package `U` as an induced graph `H` on `Fin U.card` via `U.equivFin.symm`.
  let eU : Fin U.card ≃ U := U.equivFin.symm
  let emb : Fin U.card → Fin n := fun i => (eU i).1
  have hemb_inj : Function.Injective emb := fun i j hij => eU.injective (Subtype.ext hij)
  let H : SimpleGraph (Fin U.card) := {
    Adj := fun i j => G.Adj (emb i) (emb j)
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩
  }
  have hdeg_eq : ∀ i : Fin U.card,
      (Finset.univ.filter (fun j => H.Adj i j)).card = (U.filter (fun u => G.Adj (emb i) u)).card := by
    intro i
    refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(eU j).2, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact hemb_inj h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨eU.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [H, emb, hu.2]
      · simp [emb]
  refine ⟨U.card, δ, H, emb, hemb_inj, fun _ _ h => h, Finset.card_pos.mpr hUne,
    fun i => ⟨by rw [hdeg_eq]; exact hUdeg (emb i) (eU i).2,
              by rw [hdeg_eq]; exact hU_maxdeg (emb i) (eU i).2⟩,
    hδ_ge_nα, hδ_ge_mα⟩

/-! ### Part 3: Multicolor Ramsey Numbers and Turán Non-Edge Lower Bound -/

/-- Two-color Ramsey theorem on `Finset`: for any `a b : ℕ`, there exists `R` such that
any graph on `V` with `|V| ≥ R` contains a clique of size `a` or an independent set of size `b`. -/
private lemma ramsey_two (a b : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      R ≤ S.card →
      (∃ A ⊆ S, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∨
      (∃ B ⊆ S, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ G.Adj x y) := by
  induction a generalizing b with
  | zero => exact ⟨1, le_rfl, fun _ _ _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
  | succ a' iha =>
    induction b with
    | zero => exact ⟨1, le_rfl, fun _ _ _ => Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
    | succ b' ihb =>
      obtain ⟨R₁, _, hR1⟩ := iha (b' + 1)
      obtain ⟨R₂, _, hR2⟩ := ihb
      refine ⟨R₁ + R₂, by omega, fun G S hS => ?_⟩
      obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S₁ := (S.erase v).filter (fun u => G.Adj v u)
      let S₂ := (S.erase v).filter (fun u => ¬ G.Adj v u)
      have hsum : S₁.card + S₂.card = S.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hvS]
      by_cases h1 : R₁ ≤ S₁.card
      · rcases hR1 G S₁ h1 with ⟨A, hAsub, hAcard, hAclique⟩ | ⟨B, hBsub, hBcard, hBindep⟩
        · left
          have hvA : v ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hAsub h)).1).1 rfl
          refine ⟨insert v A, Finset.insert_subset hvS (hAsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))),
            by rw [Finset.card_insert_of_notMem hvA, hAcard], fun x hx y hy hxy => ?_⟩
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hAsub hy)).2
          · exact G.symm.symm _ _ (Finset.mem_filter.mp (hAsub hx)).2
          · exact hAclique x hx y hy hxy
        · exact Or.inr ⟨B, hBsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hBcard, hBindep⟩
      · have h2 : R₂ ≤ S₂.card := by omega
        rcases hR2 G S₂ h2 with ⟨A, hAsub, hAcard, hAclique⟩ | ⟨B, hBsub, hBcard, hBindep⟩
        · exact Or.inl ⟨A, hAsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hAcard, hAclique⟩
        · right
          have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBsub h)).1).1 rfl
          refine ⟨insert v B, Finset.insert_subset hvS (hBsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))),
            by rw [Finset.card_insert_of_notMem hvB, hBcard], fun x hx y hy hxy => ?_⟩
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hBsub hy)).2
          · intro h; exact (Finset.mem_filter.mp (hBsub hx)).2 (G.symm.symm _ _ h)
          · exact hBindep x hx y hy hxy

/-- Multicolor Ramsey theorem: for `k` graphs `G_0, ..., G_{k-1}` on `V` whose union contains a
clique of size `R_k(t)`, some `G_c` contains a clique of size `t`. -/
private lemma ramsey_union_cliques (k t : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ {V : Type*} [DecidableEq V] (Gs : Fin k → SimpleGraph V) (S : Finset V),
      R ≤ S.card →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c : Fin k, (Gs c).Adj x y) →
      ∃ c : Fin k, ∃ A ⊆ S, A.card = t ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (Gs c).Adj x y := by
  induction k with
  | zero =>
    refine ⟨2, by omega, fun Gs S hS hall => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨c, _⟩ := hall x hx y hy hxy
    exact Fin.elim0 c
  | succ k' ih =>
    obtain ⟨R', _, hR'⟩ := ih
    obtain ⟨R, hR1, hR2⟩ := ramsey_two t R'
    refine ⟨R, hR1, fun Gs S hS hall => ?_⟩
    rcases hR2 (Gs 0) S hS with ⟨A, hAsub, hAcard, hAclique⟩ | ⟨B, hBsub, hBcard, hBindep⟩
    · exact ⟨0, A, hAsub, hAcard, hAclique⟩
    · have hall' : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ c : Fin k', (Gs c.succ).Adj x y := by
        intro x hx y hy hxy
        obtain ⟨c, hc⟩ := hall x (hBsub hx) y (hBsub hy) hxy
        refine Fin.cases ?_ (fun c' hc' => ⟨c', hc'⟩) c hc
        intro h0
        exact absurd h0 (hBindep x hx y hy hxy)
      obtain ⟨c', A, hAsub, hAcard, hAclique⟩ := hR' (fun c' => Gs c'.succ) B (by omega) hall'
      exact ⟨c'.succ, A, hAsub.trans hBsub, hAcard, hAclique⟩

/-- Elementary Turán non-edge bound: if `G` on `S` (`|S| ≥ r ≥ 2`) has no `r`-clique, then the
number of ordered non-adjacent pairs `(x, y) ∈ S × S` (`x ≠ y`, `¬ G.Adj x y`) is at least
`|S| ^ 2 / r ^ 2` (in integers: `|S| ^ 2 ≤ r ^ 2 * |nonAdjPairs|`). -/
private lemma turan_ordered_nonedges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {r : ℕ} (hr : 2 ≤ r) (hSr : r ≤ S.card)
    (hfree : ∀ A ⊆ S, A.card = r → ¬ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) :
    S.card ^ 2 ≤ r ^ 2 * ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
  -- Every `r`-subset `A ⊆ S` contains at least one ordered non-edge `(x, y)` (in fact two: `(x, y)` and `(y, x)`).
  -- Each ordered non-edge `(x, y)` belongs to `(S.card - 2).choose (r - 2)` subsets of size `r`.
  let nonEdges := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  have hdouble :
      S.card.choose r ≤ ∑ p ∈ nonEdges, ((S.powersetCard r).filter (fun A => p.1 ∈ A ∧ p.2 ∈ A)).card := by
    have h1 : S.card.choose r = (S.powersetCard r).card := (Finset.card_powersetCard r S).symm
    rw [h1]
    have h2 : (S.powersetCard r).card ≤ ∑ A ∈ S.powersetCard r,
        (nonEdges.filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card := by
      calc
        (S.powersetCard r).card = ∑ _A ∈ S.powersetCard r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun A hA => ?_)
      have hAsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
      have hAcard : A.card = r := (Finset.mem_powersetCard.mp hA).2
      have hnot := hfree A hAsub hAcard
      push Not at hnot
      rcases hnot with ⟨x, hxA, y, hyA, hxy, hnotAdj⟩
      exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAsub hxA, hAsub hyA⟩, hxy, hnotAdj⟩, hxA, hyA⟩⟩
    have hswap :
        ∑ A ∈ S.powersetCard r, (nonEdges.filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card =
        ∑ p ∈ nonEdges, ((S.powersetCard r).filter (fun A => p.1 ∈ A ∧ p.2 ∈ A)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    exact h2.trans (le_of_eq hswap)
  have hfiber : ∀ p ∈ nonEdges,
      ((S.powersetCard r).filter (fun A => p.1 ∈ A ∧ p.2 ∈ A)).card = (S.card - 2).choose (r - 2) := by
    intro p hp
    have hpS := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
    let S' := (S.erase p.1).erase p.2
    have hS'card : S'.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, hpS.2⟩),
          Finset.card_erase_of_mem hpS.1]
      omega
    have hbij : ((S.powersetCard r).filter (fun A => p.1 ∈ A ∧ p.2 ∈ A)).card =
        (S'.powersetCard (r - 2)).card := by
      refine Finset.card_bij (fun A _ => (A.erase p.1).erase p.2) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase p.2 (Finset.erase_subset_erase p.1 hA.1.1), ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, hA.2.2⟩),
            Finset.card_erase_of_mem hA.2.1, hA.1.2]
        omega
      · intro A₁ h1 A₂ h2 heq
        have hp1_1 := (Finset.mem_filter.mp h1).2.1
        have hp2_1 := (Finset.mem_filter.mp h1).2.2
        have hp1_2 := (Finset.mem_filter.mp h2).2.1
        have hp2_2 := (Finset.mem_filter.mp h2).2.2
        have heq1 : A₁.erase p.1 = A₂.erase p.1 := by
          rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hpne.symm, hp2_1⟩),
              ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hpne.symm, hp2_2⟩), heq]
        rw [← Finset.insert_erase hp1_1, ← Finset.insert_erase hp1_2, heq1]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hp1T : p.1 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
        have hp2T : p.2 ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert p.1 (insert p.2 T), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset hpS.1 (Finset.insert_subset hpS.2
            (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩,
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          rw [Finset.card_insert_of_notMem (by simp [hpne, hp1T]),
              Finset.card_insert_of_notMem hp2T, hT.2]; omega
        · rw [Finset.erase_insert (by simp [hpne, hp1T]), Finset.erase_insert hp2T]
    rw [hbij, Finset.card_powersetCard, hS'card]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hdouble
  -- Identity: `S.card.choose r * r * (r - 1) = S.card * (S.card - 1) * (S.card - 2).choose (r - 2)`.
  have hid : S.card.choose r * (r * (r - 1)) = S.card * (S.card - 1) * (S.card - 2).choose (r - 2) := by
    have h1 := Nat.choose_mul (n := S.card) (k := r) (s := 1) (by omega)
    have h2 := Nat.choose_mul (n := S.card - 1) (k := r - 1) (s := 1) (by omega)
    simp only [Nat.choose_one_right] at h1 h2
    have hs2 : S.card - 1 - 1 = S.card - 2 := by omega
    have hr2 : r - 1 - 1 = r - 2 := by omega
    rw [hs2, hr2] at h2
    calc
      S.card.choose r * (r * (r - 1)) = (S.card.choose r * r) * (r - 1) := by ring
      _ = (S.card * (S.card - 1).choose (r - 1)) * (r - 1) := by rw [h1]
      _ = S.card * ((S.card - 1).choose (r - 1) * (r - 1)) := by ring
      _ = S.card * ((S.card - 1) * (S.card - 2).choose (r - 2)) := by rw [h2]
      _ = S.card * (S.card - 1) * (S.card - 2).choose (r - 2) := by ring
  have hpos : 0 < (S.card - 2).choose (r - 2) := Nat.choose_pos (by omega)
  have hstep : S.card * (S.card - 1) ≤ nonEdges.card * (r * (r - 1)) := by
    have hmul : S.card * (S.card - 1) * (S.card - 2).choose (r - 2) ≤
        nonEdges.card * (r * (r - 1)) * (S.card - 2).choose (r - 2) := by
      rw [← hid]
      calc
        S.card.choose r * (r * (r - 1))
            ≤ (nonEdges.card * (S.card - 2).choose (r - 2)) * (r * (r - 1)) :=
          Nat.mul_le_mul_right _ hdouble
        _ = nonEdges.card * (r * (r - 1)) * (S.card - 2).choose (r - 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  -- Since `S.card ≥ r ≥ 2`, `S.card / r ≤ (S.card - 1) / (r - 1)`, i.e. `S.card * (r - 1) ≤ r * (S.card - 1)`.
  have hratio : S.card * (r - 1) ≤ r * (S.card - 1) := by
    have h1 : S.card * (r - 1) + S.card = S.card * r := by
      calc S.card * (r - 1) + S.card = S.card * (r - 1 + 1) := by rw [mul_add, mul_one]
        _ = S.card * r := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : r * (S.card - 1) + r = S.card * r := by
      calc r * (S.card - 1) + r = r * (S.card - 1 + 1) := by rw [mul_add, mul_one]
        _ = r * S.card := by rw [Nat.sub_add_cancel (by omega)]
        _ = S.card * r := mul_comm _ _
    omega
  have hr1_pos : 0 < r - 1 := by omega
  have hfin : (r - 1) * S.card ^ 2 ≤ (r - 1) * (r ^ 2 * nonEdges.card) := by
    calc
      (r - 1) * S.card ^ 2 = S.card * (S.card * (r - 1)) := by rw [sq]; ring
      _ ≤ S.card * (r * (S.card - 1)) := Nat.mul_le_mul_left _ hratio
      _ = r * (S.card * (S.card - 1)) := by ring
      _ ≤ r * (nonEdges.card * (r * (r - 1))) := Nat.mul_le_mul_left r hstep
      _ = (r - 1) * (r ^ 2 * nonEdges.card) := by rw [sq]; ring
  exact Nat.le_of_mul_le_mul_left hfin hr1_pos

/-! ### Part 4: Janzer's `L`-Good Path Machinery (Sections 2–4 of `arXiv:1905.08001`) -/

/-- Threshold function `f(ℓ, L) = L ^ (5 ^ ℓ)`. -/
def fThresh (ℓ L : ℕ) : ℕ := L ^ (5 ^ ℓ)

/-- Recursive finset of all simple paths of `ℓ` edges starting at `x`. -/
noncomputable def pathsFrom {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Fin n → Finset (List (Fin n))
  | 0, x => {[x]}
  | r + 1, x =>
    (pathsFrom G r x).biUnion (fun P =>
      (Finset.univ.filter (fun w => w ∉ P ∧ ∃ hne : P ≠ [], G.Adj (P.getLast hne) w)).image
        (fun w => P ++ [w]))

private lemma mem_pathsFrom_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ ℓ x P, P ∈ pathsFrom G ℓ x ↔
      IsPath G P ∧ P.length = ℓ + 1 ∧ ∃ hne : P ≠ [], P[0]'(List.length_pos_iff.mpr hne) = x := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro x P
    simp only [pathsFrom, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨by simp, by simp, fun i hi => by simp at hi⟩, rfl, by simp, rfl⟩
    · rintro ⟨_, hlen, hne, h0⟩
      cases P with
      | nil => exact absurd rfl hne
      | cons a tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have htl : tl = [] := List.eq_nil_of_length_eq_zero hlen
        subst htl
        simp only [List.getElem_cons_zero] at h0
        rw [h0]
  | succ r ih =>
    intro x P
    simp only [pathsFrom, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨P₀, hP₀, w, ⟨hwNot, hne0, hadj⟩, rfl⟩
      rcases (ih x P₀).mp hP₀ with ⟨⟨hnodup0, _, hadj0⟩, hlen0, _, h0⟩
      refine ⟨⟨?_, by simp, fun i hi => ?_⟩, by simp [hlen0], by simp, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup0, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact fun h => hwNot (h ▸ ha)
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < P₀.length
        · rw [List.getElem_append_left (by omega : i < P₀.length), List.getElem_append_left hlt]
          exact hadj0 i hlt
        · have hi_eq : i = P₀.length - 1 := by omega
          rw [List.getElem_append_left (by omega : i < P₀.length),
              List.getElem_append_right (by omega : P₀.length ≤ i + 1)]
          have hsub : i + 1 - P₀.length = 0 := by omega
          simp only [hsub, List.getElem_singleton]
          have hlast : P₀[i]'(by omega) = P₀.getLast hne0 := by
            rw [List.getLast_eq_getElem hne0]; congr 1
          rw [hlast]; exact hadj
      · rw [List.getElem_append_left (by omega : 0 < P₀.length)]; exact h0
    · rintro ⟨⟨hnodup, hne, hadj⟩, hlen, _, h0⟩
      let P₀ := P.dropLast
      let w := P.getLast hne
      have hP_eq : P₀ ++ [w] = P := List.dropLast_append_getLast hne
      have hP0_len : P₀.length = r + 1 := by rw [List.length_dropLast, hlen]; omega
      have hP0_ne : P₀ ≠ [] := fun h => by rw [h] at hP0_len; simp at hP0_len
      rw [← hP_eq, List.nodup_append] at hnodup
      have hP0_path : IsPath G P₀ := by
        refine ⟨hnodup.1, hP0_ne, fun i hi => ?_⟩
        have hstep := hadj i (by rw [← hP_eq, List.length_append, List.length_singleton]; omega)
        have hg1 : P[i]'(by omega) = P₀[i]'(by omega) := by
          simp only [← hP_eq]
          exact List.getElem_append_left (by omega)
        have hg2 : P[i + 1]'(by omega) = P₀[i + 1]'hi := by
          simp only [← hP_eq]
          exact List.getElem_append_left hi
        rw [← hg1, ← hg2]; exact hstep
      have hP0_0 : P₀[0]'(List.length_pos_iff.mpr hP0_ne) = x := by
        rw [← h0]; simp only [← hP_eq]
        exact (List.getElem_append_left (by omega)).symm
      have hwNot : w ∉ P₀ := fun hm => hnodup.2.2 w hm w (by simp) rfl
      have hlast_adj : G.Adj (P₀.getLast hP0_ne) w := by
        have hstep := hadj r (by omega)
        have hg1 : P[r]'(by omega) = P₀.getLast hP0_ne := by
          rw [List.getLast_eq_getElem hP0_ne]
          simp only [← hP_eq]
          rw [List.getElem_append_left (by omega)]
          congr 1; omega
        have hg2 : P[r + 1]'(by omega) = w := by
          dsimp only [w]
          rw [List.getLast_eq_getElem hne]; congr 1; omega
        rw [← hg1, ← hg2]; exact hstep
      exact ⟨P₀, (ih x P₀).mpr ⟨hP0_path, hP0_len, hP0_ne, hP0_0⟩, w, ⟨hwNot, hP0_ne, hlast_adj⟩, hP_eq⟩

lemma card_pathsFrom_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ) :
    ∀ ℓ x, (pathsFrom G ℓ x).card ≤ Δ ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero => intro x; simp [pathsFrom]
  | succ r ih =>
    intro x
    unfold pathsFrom
    calc
      ((pathsFrom G r x).biUnion (fun P =>
          (Finset.univ.filter (fun w => w ∉ P ∧ ∃ hne : P ≠ [], G.Adj (P.getLast hne) w)).image
            (fun w => P ++ [w]))).card
          ≤ ∑ P ∈ pathsFrom G r x,
              ((Finset.univ.filter (fun w => w ∉ P ∧ ∃ hne : P ≠ [], G.Adj (P.getLast hne) w)).image
                (fun w => P ++ [w])).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ pathsFrom G r x, Δ := by
        refine Finset.sum_le_sum (fun P hP => Finset.card_image_le.trans ?_)
        have hPne : P ≠ [] := ((mem_pathsFrom_iff G r x P).mp hP).1.2.1
        have hsub : Finset.univ.filter (fun w => w ∉ P ∧ ∃ hne : P ≠ [], G.Adj (P.getLast hne) w) ⊆
            Finset.univ.filter (fun w => G.Adj (P.getLast hPne) w) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          rcases hw.2.2 with ⟨_, hadj⟩
          exact ⟨Finset.mem_univ _, hadj⟩
        exact (Finset.card_le_card hsub).trans (hΔ (P.getLast hPne))
      _ = (pathsFrom G r x).card * Δ := by simp
      _ ≤ Δ ^ r * Δ := Nat.mul_le_mul_right Δ (ih x)
      _ = Δ ^ (r + 1) := (pow_succ Δ r).symm

/-- Subpaths of a list `P`: `subpath P a b = (P.drop a).take (b - a + 1)`. -/
def subpath {V : Type*} (P : List V) (a b : ℕ) : List V :=
  (P.drop a).take (b - a + 1)

lemma subpath_length {V : Type*} {P : List V} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (subpath P a b).length = b - a + 1 := by
  unfold subpath
  rw [List.length_take, List.length_drop]
  omega

lemma subpath_getElem {V : Type*} {P : List V} {a b i : ℕ} (hi : i < (subpath P a b).length) :
    (subpath P a b)[i]'hi = P[a + i]'(by
      unfold subpath at hi; rw [List.length_take, List.length_drop] at hi; omega) := by
  simp only [subpath, List.getElem_take, List.getElem_drop]

lemma isPath_subpath {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsPath G P)
    {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsPath G (subpath P a b) := by
  have hlen := subpath_length hab hb
  have hne : subpath P a b ≠ [] := fun h => by rw [h] at hlen; simp at hlen
  refine ⟨?_, hne, fun i hi => ?_⟩
  · unfold subpath
    exact hP.1.drop.take
  · rw [subpath_getElem, subpath_getElem]
    rw [hlen] at hi
    have := hP.2.2 (a + i) (by omega)
    convert this using 2

/-- Mutually defined (by strong recursion on edge-length `ℓ`) `L`-good paths of length `ℓ`
between `u` and `v`, returning the finset of `L`-good paths of length `ℓ` from `u` to `v`. -/
noncomputable def goodPathsBetween {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) :
    (ℓ : ℕ) → Fin n → Fin n → Finset (List (Fin n))
  | 0, u, v =>
    (pathsFrom G 0 u).filter (fun P => ∃ hne : P ≠ [], P.getLast hne = v)
  | 1, u, v =>
    (pathsFrom G 1 u).filter (fun P => ∃ hne : P ≠ [], P.getLast hne = v)
  | ℓ + 2, u, v =>
    let adm := (pathsFrom G (ℓ + 2) u).filter (fun P =>
      (∃ hne : P ≠ [], P.getLast hne = v) ∧
      ∀ (a b : ℕ), a < b → b ≤ ℓ + 2 →
        b - a < ℓ + 2 →
        ∃ (ha : a < P.length) (hb' : b < P.length),
          subpath P a b ∈ goodPathsBetween G L (b - a) (P[a]'ha) (P[b]'hb'))
    if adm.card ≤ fThresh (ℓ + 2) L then adm else ∅
termination_by ℓ => ℓ
decreasing_by
  all_goals (simp_wf; omega)

/-- The finset of `L`-admissible paths of edge-length `ℓ` (`ℓ ≥ 1`) from `u` to `v`. -/
noncomputable def admPathsBetween {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) :
    (ℓ : ℕ) → Fin n → Fin n → Finset (List (Fin n))
  | 0, u, v =>
    (pathsFrom G 0 u).filter (fun P => ∃ hne : P ≠ [], P.getLast hne = v)
  | 1, u, v =>
    (pathsFrom G 1 u).filter (fun P => ∃ hne : P ≠ [], P.getLast hne = v)
  | ℓ + 2, u, v =>
    (pathsFrom G (ℓ + 2) u).filter (fun P =>
      (∃ hne : P ≠ [], P.getLast hne = v) ∧
      ∀ (a b : ℕ), a < b → b ≤ ℓ + 2 →
        b - a < ℓ + 2 →
        ∃ (ha : a < P.length) (hb' : b < P.length),
          subpath P a b ∈ goodPathsBetween G L (b - a) (P[a]'ha) (P[b]'hb'))

lemma goodPathsBetween_eq_ite {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (hℓ : 2 ≤ ℓ) (u v : Fin n) :
    goodPathsBetween G L ℓ u v =
      if (admPathsBetween G L ℓ u v).card ≤ fThresh ℓ L then admPathsBetween G L ℓ u v else ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [goodPathsBetween, admPathsBetween]

lemma card_goodPathsBetween_le {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (hL : 1 ≤ L) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (u v : Fin n) :
    (goodPathsBetween G L ℓ u v).card ≤ fThresh ℓ L := by
  cases ℓ with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      -- `ℓ = 1`: at most 1 path `[u, v]` from `u` to `v`!
      have hsub : goodPathsBetween G L 1 u v ⊆ {[u, v]} := by
        intro P hP
        rw [goodPathsBetween, Finset.mem_filter, mem_pathsFrom_iff] at hP
        rcases hP with ⟨⟨_, hlen, hne, h0⟩, _, hlast⟩
        rw [Finset.mem_singleton]
        match P with
        | [a, b] =>
          simp only [List.getElem_cons_zero] at h0
          simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
          rw [h0, hlast]
        | [] => simp at hlen
        | [_] => simp at hlen
        | _ :: _ :: _ :: _ => simp at hlen
      calc
        (goodPathsBetween G L 1 u v).card ≤ ({[u, v]} : Finset (List (Fin n))).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ L ^ (5 ^ 1) := Nat.one_le_pow _ _ hL
    | succ m =>
      rw [goodPathsBetween_eq_ite G L (m + 2) (by omega) u v]
      split_ifs with h
      · exact h
      · simp

lemma goodPathsBetween_subset_adm {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (u v : Fin n) :
    goodPathsBetween G L ℓ u v ⊆ admPathsBetween G L ℓ u v := by
  cases ℓ with
  | zero => simp [goodPathsBetween, admPathsBetween]
  | succ r =>
    cases r with
    | zero => simp [goodPathsBetween, admPathsBetween]
    | succ m =>
      rw [goodPathsBetween_eq_ite G L (m + 2) (by omega) u v]
      split_ifs
      · exact subset_rfl
      · exact Finset.empty_subset _

lemma admPathsBetween_subset_pathsFrom {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (u v : Fin n) :
    admPathsBetween G L ℓ u v ⊆ pathsFrom G ℓ u := by
  cases ℓ with
  | zero => exact Finset.filter_subset _ _
  | succ r =>
    cases r with
    | zero => exact Finset.filter_subset _ _
    | succ m => exact Finset.filter_subset _ _

/-- A pair `(u, v)` is `(ℓ, L)`-bad (`ℓ ≥ 2`) if `admPathsBetween G L ℓ u v` has cardinality
strictly greater than `fThresh ℓ L`. -/
def IsBadPair {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (u v : Fin n) : Prop :=
  2 ≤ ℓ ∧ fThresh ℓ L < (admPathsBetween G L ℓ u v).card

/-- **Janzer Lemma 2.5 (`exists_disjoint_paths_of_bad`):**
If `(u, v)` is `(ℓ, L)`-bad with `L > ℓ ≥ 2`, then there exist at least `L` pairwise internally
vertex-disjoint paths of edge-length `ℓ` from `u` to `v`. -/
private lemma exists_disjoint_paths_of_bad {n : ℕ} (G : SimpleGraph (Fin n)) {L ℓ : ℕ}
    (hL : ℓ < L) {u v : Fin n} (hbad : IsBadPair G L ℓ u v) :
    ∃ F : Finset (List (Fin n)), F ⊆ admPathsBetween G L ℓ u v ∧ L ≤ F.card ∧
      ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q) := by
  -- Take a maximal pairwise internally vertex-disjoint family `F ⊆ admPathsBetween G L ℓ u v`.
  let validFams := (admPathsBetween G L ℓ u v).powerset.filter (fun F =>
    ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q))
  have hempty_mem : ∅ ∈ validFams := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image validFams Finset.card ⟨∅, hempty_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFmem
  rcases hFmem with ⟨hFsub, hFdisj⟩
  refine ⟨F, hFsub, ?_, hFdisj⟩
  by_contra hlt
  push Not at hlt
  -- Let `B := F.biUnion internalVerts`. Then `|B| ≤ (L - 1) * (ℓ - 1) < L * ℓ`, and every path
  -- `P ∈ admPathsBetween G L ℓ u v` must intersect `B` at some internal index `1 ≤ i ≤ ℓ - 1`.
  let B : Finset (Fin n) := F.biUnion internalVerts
  have hBcard : B.card ≤ F.card * (ℓ - 1) := by
    calc
      B.card ≤ ∑ P ∈ F, (internalVerts P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ F, (ℓ - 1) := by
        refine Finset.sum_le_sum (fun P hP => ?_)
        have hlen := ((mem_pathsFrom_iff G ℓ u P).mp (admPathsBetween_subset_pathsFrom G L ℓ u v (hFsub hP))).2.1
        have := card_internalVerts_le P
        omega
      _ = F.card * (ℓ - 1) := by simp
  -- Every `P ∈ admPathsBetween G L ℓ u v` hits some `(i, x)` with `i ∈ Icc 1 (ℓ - 1)`, `x ∈ B`, `P[i] = x`.
  have hℓ2 : 2 ≤ ℓ := hbad.1
  have hhit : ∀ P ∈ admPathsBetween G L ℓ u v,
      ∃ i ∈ Finset.Icc 1 (ℓ - 1), ∃ x ∈ B, ∃ hi : i < P.length, P[i]'hi = x := by
    intro P hP
    by_contra hno
    push Not at hno
    have hdisjP : ∀ Q ∈ F, Disjoint (internalVerts P) (internalVerts Q) := by
      intro Q hQ
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      rw [mem_internalVerts_iff] at hxP
      rcases hxP with ⟨i, hi, h0, hlast, rfl⟩
      have hlen := ((mem_pathsFrom_iff G ℓ u P).mp (admPathsBetween_subset_pathsFrom G L ℓ u v hP)).2.1
      exact hno i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (P[i]'hi)
        (Finset.mem_biUnion.mpr ⟨Q, hQ, hxQ⟩) hi rfl
    have hPnotF : P ∉ F := by
      intro hPF
      have hdisj_self := hdisjP P hPF
      -- `internalVerts P` is nonempty since `ℓ ≥ 2` (`P[1] ∈ internalVerts P`)!
      have hlen := ((mem_pathsFrom_iff G ℓ u P).mp (admPathsBetween_subset_pathsFrom G L ℓ u v hP)).2.1
      have h1 : 1 < P.length := by omega
      have hm : P[1]'h1 ∈ internalVerts P :=
        mem_internalVerts_iff.mpr ⟨1, h1, by omega, by omega, rfl⟩
      exact Finset.disjoint_left.mp hdisj_self hm hm
    have hins_mem : insert P F ∈ validFams := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hP hFsub, fun A hA C hC hAC => ?_⟩
      simp only [Finset.mem_insert] at hA hC
      rcases hA with rfl | hA <;> rcases hC with rfl | hC
      · exact absurd rfl hAC
      · exact hdisjP C hC
      · exact (hdisjP A hA).symm
      · exact hFdisj A hA C hC hAC
    have hle := hFmax (insert P F) hins_mem
    rw [Finset.card_insert_of_notMem hPnotF] at hle
    omega
  -- Count `admPathsBetween G L ℓ u v` by splitting at `(i, x)` into `subpath P 0 i ∈ good(i, u, x)` and `subpath P i ℓ ∈ good(ℓ - i, x, v)`.
  have hcount_le :
      (admPathsBetween G L ℓ u v).card ≤
      ∑ i ∈ Finset.Icc 1 (ℓ - 1), ∑ x ∈ B, fThresh i L * fThresh (ℓ - i) L := by
    have hsub : admPathsBetween G L ℓ u v ⊆
        (Finset.Icc 1 (ℓ - 1)).biUnion (fun i => B.biUnion (fun x =>
          (admPathsBetween G L ℓ u v).filter (fun P => ∃ hi : i < P.length, P[i]'hi = x))) := by
      intro P hP
      obtain ⟨i, hi, x, hx, hlen, hget⟩ := hhit P hP
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨x, hx,
        Finset.mem_filter.mpr ⟨hP, hlen, hget⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum (fun i hi => Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun x _ => ?_)))
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ ℓ - 1 := (Finset.mem_Icc.mp hi).2
    -- Inject `P` into `goodPathsBetween G L i u x ×ˢ goodPathsBetween G L (ℓ - i) x v` via `(subpath P 0 i, subpath P i ℓ)`.
    have hinj :
        ((admPathsBetween G L ℓ u v).filter (fun P => ∃ hi' : i < P.length, P[i]'hi' = x)).card ≤
        (goodPathsBetween G L i u x ×ˢ goodPathsBetween G L (ℓ - i) x v).card := by
      refine Finset.card_le_card_of_injOn (fun P => (subpath P 0 i, subpath P i ℓ)) ?_ ?_
      · intro P hP
        rw [Finset.mem_coe, Finset.mem_filter] at hP
        rcases hP with ⟨hPadm, hi', hPi⟩
        have hPinfo := (mem_pathsFrom_iff G ℓ u P).mp (admPathsBetween_subset_pathsFrom G L ℓ u v hPadm)
        obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
        rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
        rcases hPadm with ⟨_, ⟨hneP, hlastP⟩, hsubgood⟩
        rw [Finset.mem_coe, Finset.mem_product]
        have h0 := hPinfo.2.2
        rcases h0 with ⟨_, hP0⟩
        have hsub1 := hsubgood 0 i (by omega) (by omega) (by omega)
        rcases hsub1 with ⟨ha1, hb1, hmem1⟩
        have hsub2 := hsubgood i (m + 2) (by omega) (by omega) (by omega)
        rcases hsub2 with ⟨ha2, hb2, hmem2⟩
        have hP0' : P[0]'ha1 = u := hP0
        have hPi' : P[i]'hb1 = x := hPi
        have hPi'' : P[i]'ha2 = x := hPi
        have hPl' : P[m + 2]'hb2 = v := by
          rw [← hlastP, List.getLast_eq_getElem hneP]; congr 1; omega
        rw [Nat.sub_zero, hP0', hPi'] at hmem1
        rw [hPi'', hPl'] at hmem2
        rw [← hℓeq] at hmem2
        exact ⟨hmem1, hmem2⟩
      · intro P₁ h1 P₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        have hlen1 := ((mem_pathsFrom_iff G ℓ u P₁).mp (admPathsBetween_subset_pathsFrom G L ℓ u v (Finset.mem_filter.mp h1).1)).2.1
        have hlen2 := ((mem_pathsFrom_iff G ℓ u P₂).mp (admPathsBetween_subset_pathsFrom G L ℓ u v (Finset.mem_filter.mp h2).1)).2.1
        have hA : subpath P₁ 0 i = subpath P₂ 0 i := (Prod.mk.inj heq).1
        have hB : subpath P₁ i ℓ = subpath P₂ i ℓ := (Prod.mk.inj heq).2
        refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
        by_cases hti : t ≤ i
        · have htA : t < (subpath P₁ 0 i).length := by rw [subpath_length (by omega) (by omega)]; omega
          have htA2 : t < (subpath P₂ 0 i).length := by rw [← hA]; exact htA
          have h1' := subpath_getElem (P := P₁) (a := 0) (b := i) htA
          have h2' := subpath_getElem (P := P₂) (a := 0) (b := i) htA2
          simp only [zero_add] at h1' h2'
          rw [← h1', ← h2']; congr 1
        · have htB : t - i < (subpath P₁ i ℓ).length := by rw [subpath_length (by omega) (by omega)]; omega
          have htB2 : t - i < (subpath P₂ i ℓ).length := by rw [← hB]; exact htB
          have h1' := subpath_getElem (P := P₁) (a := i) (b := ℓ) htB
          have h2' := subpath_getElem (P := P₂) (a := i) (b := ℓ) htB2
          have hadd : i + (t - i) = t := by omega
          have : (subpath P₁ i ℓ)[t - i]'htB = (subpath P₂ i ℓ)[t - i]'htB2 := by congr 1
          rw [h1', h2'] at this
          convert this using 2 <;> omega
    refine hinj.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (card_goodPathsBetween_le G L (by omega) i (by omega) u x)
      (card_goodPathsBetween_le G L (by omega) (ℓ - i) (by omega) x v)
  -- Arithmetic contradiction: `fThresh i L * fThresh (ℓ - i) L ≤ L ^ (2 * 5 ^ (ℓ - 1))`,
  -- while `|Icc 1 (ℓ - 1)| * |B| < L ^ 3` and `2 * 5 ^ (ℓ - 1) + 3 ≤ 5 ^ ℓ`!
  have hterm_le : ∀ i ∈ Finset.Icc 1 (ℓ - 1),
      fThresh i L * fThresh (ℓ - i) L ≤ L ^ (2 * 5 ^ (ℓ - 1)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ ℓ - 1 := (Finset.mem_Icc.mp hi).2
    unfold fThresh
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by omega : 1 ≤ L) ?_
    have h1 : 5 ^ i ≤ 5 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) hi2
    have h2 : 5 ^ (ℓ - i) ≤ 5 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsum_ub : (admPathsBetween G L ℓ u v).card ≤ (ℓ - 1) * (F.card * (ℓ - 1)) * L ^ (2 * 5 ^ (ℓ - 1)) := by
    calc
      (admPathsBetween G L ℓ u v).card
          ≤ ∑ i ∈ Finset.Icc 1 (ℓ - 1), ∑ _x ∈ B, L ^ (2 * 5 ^ (ℓ - 1)) :=
        hcount_le.trans (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun _ _ => hterm_le i hi)))
      _ = (Finset.Icc 1 (ℓ - 1)).card * (B.card * L ^ (2 * 5 ^ (ℓ - 1))) := by simp
      _ ≤ (ℓ - 1) * (F.card * (ℓ - 1) * L ^ (2 * 5 ^ (ℓ - 1))) := by
        rw [Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hBcard)
      _ = (ℓ - 1) * (F.card * (ℓ - 1)) * L ^ (2 * 5 ^ (ℓ - 1)) := by ring
  have hpref : (ℓ - 1) * (F.card * (ℓ - 1)) ≤ L ^ 3 := by
    have h1 : ℓ - 1 ≤ L := by omega
    have h2 : F.card ≤ L := by omega
    calc
      (ℓ - 1) * (F.card * (ℓ - 1)) ≤ L * (L * L) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h1)
      _ = L ^ 3 := by ring
  have hexp_le : 3 + 2 * 5 ^ (ℓ - 1) ≤ 5 ^ ℓ := by
    have h1 : 5 ^ ℓ = 5 * 5 ^ (ℓ - 1) := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have h2 : 5 ≤ 5 ^ (ℓ - 1) := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcontr : (admPathsBetween G L ℓ u v).card ≤ fThresh ℓ L := by
    calc
      (admPathsBetween G L ℓ u v).card
          ≤ L ^ 3 * L ^ (2 * 5 ^ (ℓ - 1)) := hsum_ub.trans (Nat.mul_le_mul_right _ hpref)
      _ = L ^ (3 + 2 * 5 ^ (ℓ - 1)) := (pow_add L _ _).symm
      _ ≤ L ^ (5 ^ ℓ) := Nat.pow_le_pow_right (by omega : 1 ≤ L) hexp_le
  have hgt : fThresh ℓ L < (admPathsBetween G L ℓ u v).card := hbad.2
  omega

/-- Auxiliary reachability set `Γ_r(v)`: vertices reachable from `v` by a simple path of `r` edges. -/
noncomputable def reachSet {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (v : Fin n) : Finset (Fin n) :=
  (pathsFrom G r v).image (fun P => if h : P ≠ [] then P.getLast h else v)

lemma card_reachSet_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ) (r : ℕ) (v : Fin n) :
    (reachSet G r v).card ≤ Δ ^ r :=
  Finset.card_image_le.trans (card_pathsFrom_le hΔ r v)

/-! #### Path Utility Lemmas -/

lemma isPath_reverse {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsPath G P) :
    IsPath G P.reverse := by
  refine ⟨List.nodup_reverse.mpr hP.1, List.reverse_ne_nil_iff.mpr hP.2.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := hP.2.2 (P.length - 1 - (i + 1)) (by omega)
  have h1 : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
  exact (G.adj_comm _ _).mp (by convert hstep using 2; exact h1.symm)

lemma isPathBetween_reverse {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {u v : V} {P : List V}
    (hP : IsPathBetween G ℓ u v P) :
    IsPathBetween G ℓ v u P.reverse := by
  rcases hP with ⟨hp, hlen, hne, h0, hlast⟩
  have hne' : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  refine ⟨isPath_reverse hp, by rw [List.length_reverse, hlen], hne', ?_, ?_⟩
  · rw [List.getElem_reverse, ← hlast, List.getLast_eq_getElem hne]; congr 1
  · rw [List.getLast_eq_getElem hne', List.getElem_reverse, ← h0]; congr 1
    rw [List.length_reverse]; omega

lemma internalVerts_reverse {V : Type*} [DecidableEq V] (P : List V) :
    internalVerts P.reverse = internalVerts P := by
  ext x
  rw [mem_internalVerts_iff, mem_internalVerts_iff]
  constructor
  · rintro ⟨i, hi, h0, hlast, rfl⟩
    rw [List.length_reverse] at hi hlast
    refine ⟨P.length - 1 - i, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_reverse]
  · rintro ⟨i, hi, h0, hlast, rfl⟩
    refine ⟨P.length - 1 - i, by rw [List.length_reverse]; omega, by omega,
      by rw [List.length_reverse]; omega, ?_⟩
    rw [List.getElem_reverse]; congr 1; omega

lemma isPathBetween_append_tail {V : Type*} {G : SimpleGraph V} {a b : ℕ} {u w v : V}
    {P Q : List V} (hP : IsPathBetween G a u w P) (hQ : IsPathBetween G b w v Q)
    (hdisj : ∀ x ∈ P, x ∉ Q.tail) :
    IsPathBetween G (a + b) u v (P ++ Q.tail) := by
  rcases hP with ⟨⟨hPnodup, hPne, hPadj⟩, hPlen, _, hP0, hPlast⟩
  rcases hQ with ⟨⟨hQnodup, hQne, hQadj⟩, hQlen, _, hQ0, hQlast⟩
  cases b with
  | zero =>
    match Q with
    | [q] =>
      simp only [List.getElem_cons_zero] at hQ0
      simp only [List.getLast_singleton] at hQlast
      have hvw : w = v := hQ0.symm.trans hQlast
      subst hvw
      simp only [List.tail_cons, List.append_nil, add_zero]
      exact ⟨⟨hPnodup, hPne, hPadj⟩, hPlen, hPne, hP0, hPlast⟩
    | [] => simp at hQlen
    | _ :: _ :: _ => simp at hQlen
  | succ b' =>
    have hQt_len : Q.tail.length = b' + 1 := by rw [List.length_tail, hQlen]; omega
    have hQt_ne : Q.tail ≠ [] := fun h => by rw [h] at hQt_len; simp at hQt_len
    have hQt_nodup : Q.tail.Nodup := by
      cases Q with
      | nil => exact absurd rfl hQne
      | cons _ tl => exact (List.nodup_cons.mp hQnodup).2
    have hne : P ++ Q.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hPne _
    refine ⟨⟨?_, hne, fun i hi => ?_⟩, by rw [List.length_append, hPlen, hQt_len]; omega, hne, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hPnodup, hQt_nodup, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
    · rw [List.length_append] at hi
      by_cases h1 : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hPadj i h1
      · by_cases h2 : i < P.length
        · have hi_eq : i = P.length - 1 := by omega
          rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          have hidx0 : i + 1 - P.length = 0 := by omega
          have hPget : P[i]'h2 = w := by rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1
          have hQget : Q.tail[i + 1 - P.length]'(by omega) = Q[1]'(by omega) := by
            rw [List.getElem_tail]; congr 1; omega
          rw [hPget, hQget, ← hQ0]
          exact hQadj 0 (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          rw [List.getElem_tail, List.getElem_tail]
          have hstep := hQadj (i - P.length + 1) (by omega)
          convert hstep using 2; omega
    · rw [List.getElem_append_left (by omega)]; exact hP0
    · rw [List.getLast_append_of_ne_nil _ hQt_ne]
      cases Q with
      | nil => exact absurd rfl hQne
      | cons _ tl =>
        simp only [List.tail_cons] at hQt_ne ⊢
        rw [List.getLast_cons hQt_ne] at hQlast
        exact hQlast

/-- Workhorse counting bound: in a graph of max degree `≤ Δ`, for any `1 ≤ ℓ`, `x : Fin n`,
and `S : Finset (Fin n)`, at most `ℓ * |S| * Δ ^ (ℓ - 1)` simple paths of length `ℓ` starting
at `x` hit `S` at some position `1 ≤ m ≤ ℓ`. -/
lemma card_pathsFrom_hitting_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin n) (S : Finset (Fin n)) :
    ((pathsFrom G ℓ x).filter (fun P =>
      ∃ m ∈ Finset.Icc 1 ℓ, ∃ hm : m < P.length, P[m]'hm ∈ S)).card ≤
      ℓ * S.card * Δ ^ (ℓ - 1) := by
  have hsub :
      (pathsFrom G ℓ x).filter (fun P =>
        ∃ m ∈ Finset.Icc 1 ℓ, ∃ hm : m < P.length, P[m]'hm ∈ S) ⊆
      (Finset.Icc 1 ℓ).biUnion (fun m => S.biUnion (fun z =>
        (pathsFrom G ℓ x).filter (fun P => ∃ hm : m < P.length, P[m]'hm = z))) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPmem, m, hmIcc, hmLen, hmS⟩
    exact Finset.mem_biUnion.mpr ⟨m, hmIcc, Finset.mem_biUnion.mpr ⟨P[m]'hmLen, hmS,
      Finset.mem_filter.mpr ⟨hPmem, hmLen, rfl⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ m ∈ Finset.Icc 1 ℓ,
        (S.biUnion (fun z => (pathsFrom G ℓ x).filter (fun P => ∃ hm : m < P.length, P[m]'hm = z))).card
        ≤ ∑ m ∈ Finset.Icc 1 ℓ, ∑ z ∈ S,
            ((pathsFrom G ℓ x).filter (fun P => ∃ hm : m < P.length, P[m]'hm = z)).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _m ∈ Finset.Icc 1 ℓ, ∑ _z ∈ S, Δ ^ (ℓ - 1) := by
      refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun z _ => ?_))
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmℓ : m ≤ ℓ := (Finset.mem_Icc.mp hm).2
      have hinj :
          ((pathsFrom G ℓ x).filter (fun P => ∃ hm' : m < P.length, P[m]'hm' = z)).card ≤
          (pathsFrom G (m - 1) z ×ˢ pathsFrom G (ℓ - m) z).card := by
        refine Finset.card_le_card_of_injOn (fun P => ((subpath P 1 m).reverse, subpath P m ℓ)) ?_ ?_
        · intro P hP
          rw [Finset.mem_coe, Finset.mem_filter] at hP
          rcases hP with ⟨hPmem, hm', hPm⟩
          rcases (mem_pathsFrom_iff G ℓ x P).mp hPmem with ⟨hPpath, hPlen, _, _⟩
          rw [Finset.mem_coe, Finset.mem_product, mem_pathsFrom_iff, mem_pathsFrom_iff]
          have hsub1_len : (subpath P 1 m).length = m := by rw [subpath_length hm1 (by omega)]; omega
          have hsub2_len : (subpath P m ℓ).length = ℓ - m + 1 := subpath_length hmℓ (by omega)
          have hsub1_ne : (subpath P 1 m).reverse ≠ [] := fun h => by
            have := congrArg List.length h; rw [List.length_reverse, hsub1_len, List.length_nil] at this; omega
          have hsub2_ne : subpath P m ℓ ≠ [] := fun h => by
            rw [h] at hsub2_len; simp at hsub2_len
          refine ⟨⟨isPath_reverse (isPath_subpath hPpath hm1 (by omega)),
              by rw [List.length_reverse, hsub1_len]; omega, hsub1_ne, ?_⟩,
            ⟨isPath_subpath hPpath hmℓ (by omega), hsub2_len, hsub2_ne, ?_⟩⟩
          · rw [List.getElem_reverse, subpath_getElem]
            convert hPm using 2; omega
          · rw [subpath_getElem]
            convert hPm using 2
        · intro P₁ h1 P₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          rcases (mem_pathsFrom_iff G ℓ x P₁).mp (Finset.mem_filter.mp h1).1 with ⟨_, hlen1, _, h0_1⟩
          rcases (mem_pathsFrom_iff G ℓ x P₂).mp (Finset.mem_filter.mp h2).1 with ⟨_, hlen2, _, h0_2⟩
          have hA : subpath P₁ 1 m = subpath P₂ 1 m := List.reverse_injective (Prod.mk.inj heq).1
          have hB : subpath P₁ m ℓ = subpath P₂ m ℓ := (Prod.mk.inj heq).2
          refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
          by_cases ht0 : t = 0
          · subst ht0; exact h0_1.trans h0_2.symm
          · by_cases htm : t ≤ m
            · have htA : t - 1 < (subpath P₁ 1 m).length := by rw [subpath_length hm1 (by omega)]; omega
              have htA2 : t - 1 < (subpath P₂ 1 m).length := by rw [← hA]; exact htA
              have h1' := subpath_getElem (P := P₁) (a := 1) (b := m) htA
              have h2' := subpath_getElem (P := P₂) (a := 1) (b := m) htA2
              have : (subpath P₁ 1 m)[t - 1]'htA = (subpath P₂ 1 m)[t - 1]'htA2 := by congr 1
              rw [h1', h2'] at this
              convert this using 2 <;> omega
            · have htB : t - m < (subpath P₁ m ℓ).length := by rw [subpath_length hmℓ (by omega)]; omega
              have htB2 : t - m < (subpath P₂ m ℓ).length := by rw [← hB]; exact htB
              have h1' := subpath_getElem (P := P₁) (a := m) (b := ℓ) htB
              have h2' := subpath_getElem (P := P₂) (a := m) (b := ℓ) htB2
              have : (subpath P₁ m ℓ)[t - m]'htB = (subpath P₂ m ℓ)[t - m]'htB2 := by congr 1
              rw [h1', h2'] at this
              convert this using 2 <;> omega
      refine hinj.trans ?_
      rw [Finset.card_product]
      calc
        (pathsFrom G (m - 1) z).card * (pathsFrom G (ℓ - m) z).card
            ≤ Δ ^ (m - 1) * Δ ^ (ℓ - m) :=
          Nat.mul_le_mul (card_pathsFrom_le hΔ (m - 1) z) (card_pathsFrom_le hΔ (ℓ - m) z)
        _ = Δ ^ (m - 1 + (ℓ - m)) := (pow_add Δ _ _).symm
        _ = Δ ^ (ℓ - 1) := by congr 1; omega
    _ = (Finset.Icc 1 ℓ).card * (S.card * Δ ^ (ℓ - 1)) := by simp
    _ = ℓ * S.card * Δ ^ (ℓ - 1) := by
      have hcard : (Finset.Icc 1 ℓ).card = ℓ := by rw [Nat.card_Icc]; omega
      rw [hcard]; ring

/-- Exact natural-number Cauchy–Schwarz inequality: `(∑ i ∈ s, f i) ^ 2 ≤ |s| * ∑ i ∈ s, (f i) ^ 2`. -/
lemma nat_cauchy_schwarz {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have hR : ((∑ i ∈ s, (f i : ℝ)) ^ 2) ≤ (s.card : ℝ) * ∑ i ∈ s, (f i : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (f i : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hcs
  exact_mod_cast hR

/-- Pigeonhole on internally vertex-disjoint paths: if `F` has `> Forb.card` pairwise internally
vertex-disjoint paths, some `P ∈ F` has `internalVerts P` disjoint from `Forb`. -/
lemma exists_avoiding_path {V : Type*} [DecidableEq V] {F : Finset (List V)}
    {Forb : Finset V} (hcard : Forb.card < F.card)
    (hdisj : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q)) :
    ∃ P ∈ F, Disjoint (internalVerts P) Forb := by
  by_contra hno
  push Not at hno
  have hex : ∀ P ∈ F, ∃ w ∈ Forb, w ∈ internalVerts P := by
    intro P hP
    have hnd := hno P hP
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨w, hwP, hwF⟩
    exact ⟨w, hwF, hwP⟩
  choose f hf using hex
  have hinj : ∀ (P : List V) (hP : P ∈ F) (Q : List V) (hQ : Q ∈ F), f P hP = f Q hQ → P = Q := by
    intro P hP Q hQ heq
    by_contra hne
    have hd := hdisj P hP Q hQ hne
    exact Finset.disjoint_left.mp hd (hf P hP).2 (heq ▸ (hf Q hQ).2)
  obtain ⟨P₀, hP₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hle : F.card ≤ Forb.card := by
    refine Finset.card_le_card_of_injOn (fun P => if h : P ∈ F then f P h else f P₀ hP₀) ?_ ?_
    · intro P hP
      have hP' : P ∈ F := Finset.mem_coe.mp hP
      simp only [hP', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hf P hP').1
    · intro P hP Q hQ heq
      have hP' : P ∈ F := Finset.mem_coe.mp hP
      have hQ' : Q ∈ F := Finset.mem_coe.mp hQ
      simp only [hP', hQ', ↓reduceDIte] at heq
      exact hinj P hP' Q hQ' heq
  omega

/-- Greedily assemble a balanced `(ℓ - 1)`-subdivision of `K_t` given `t` distinct branch vertices
and `≥ t + t.choose 2 * (ℓ - 1) + 1` pairwise internally vertex-disjoint paths of length `ℓ`
between every pair of branch vertices. -/
private lemma build_subdivision_from_disjoint_families {n t ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (branch : Fin t → Fin n) (hinj : Function.Injective branch)
    (hF : ∀ (a b : Fin t), a < b →
      ∃ F : Finset (List (Fin n)),
        t + t.choose 2 * (ℓ - 1) + 1 ≤ F.card ∧
        (∀ P ∈ F, IsPathBetween G ℓ (branch a) (branch b) P) ∧
        (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q))) :
    HasBalancedSubdivision G t ℓ := by
  -- Enumerate all ordered pairs `a < b` as a list `L_pairs` without duplicates, and assign paths by recursion on `L_pairs`.
  let pairsSet : Finset (Fin t × Fin t) := Finset.univ.filter (fun p => p.1 < p.2)
  let Bset : Finset (Fin n) := Finset.univ.image branch
  have hBcard : Bset.card = t := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpairs_card : pairsSet.card = t.choose 2 := by
    have hbij : pairsSet.card = ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      · intro p₁ hp1 p₂ hp2 heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp1).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp2).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
        · exact Prod.ext h11 h22
        · exfalso; exact not_lt.mpr (le_of_lt (h12 ▸ h21 ▸ h1)) h2
        · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbuild : ∀ S : Finset (Fin t × Fin t), S ⊆ pairsSet →
      ∃ f : Fin t × Fin t → List (Fin n),
        (∀ p ∈ S, IsPathBetween G ℓ (branch p.1) (branch p.2) (f p)) ∧
        (∀ p ∈ S, Disjoint (internalVerts (f p)) Bset) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (internalVerts (f p)) (internalVerts (f q))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => [], by simp, by simp, by simp⟩
    | @insert p S' hpNot ih =>
      intro hsub
      obtain ⟨f, hfPath, hfB, hfDisj⟩ := ih (Finset.Subset.trans (Finset.subset_insert p S') hsub)
      have hpMem : p ∈ pairsSet := hsub (Finset.mem_insert_self p S')
      have hpLt : p.1 < p.2 := (Finset.mem_filter.mp hpMem).2
      obtain ⟨F, hFcard, hFpath, hFdisj⟩ := hF p.1 p.2 hpLt
      let Forb : Finset (Fin n) := Bset ∪ S'.biUnion (fun q => internalVerts (f q))
      have hForb_card : Forb.card ≤ t + t.choose 2 * (ℓ - 1) := by
        calc
          Forb.card ≤ Bset.card + (S'.biUnion (fun q => internalVerts (f q))).card :=
            Finset.card_union_le _ _
          _ ≤ t + ∑ q ∈ S', (internalVerts (f q)).card := by
            rw [hBcard]; exact Nat.add_le_add_left Finset.card_biUnion_le t
          _ ≤ t + ∑ _q ∈ S', (ℓ - 1) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun q hq => ?_)) t
            have hlen := (hfPath q hq).2.1
            have := card_internalVerts_le (f q)
            omega
          _ = t + S'.card * (ℓ - 1) := by simp
          _ ≤ t + pairsSet.card * (ℓ - 1) := by
            have hS'sub : S' ⊆ pairsSet := Finset.Subset.trans (Finset.subset_insert p S') hsub
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card hS'sub)) t
          _ = t + t.choose 2 * (ℓ - 1) := by rw [hpairs_card]
      obtain ⟨P, hPF, hPdisj⟩ := exists_avoiding_path (by omega : Forb.card < F.card) hFdisj
      refine ⟨fun q => if q = p then P else f q, ?_, ?_, ?_⟩
      · intro q hq
        simp only [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · simp only [↓reduceIte]; exact hFpath P hPF
        · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
          simp only [hne, ↓reduceIte]; exact hfPath q hq
      · intro q hq
        simp only [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · simp only [↓reduceIte]; exact hPdisj.mono_right Finset.subset_union_left
        · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
          simp only [hne, ↓reduceIte]; exact hfB q hq
      · intro q₁ hq1 q₂ hq2 hqne
        simp only [Finset.mem_insert] at hq1 hq2
        rcases hq1 with rfl | hq1 <;> rcases hq2 with rfl | hq2
        · exact absurd rfl hqne
        · have hne2 : q₂ ≠ q₁ := hqne.symm
          simp only [↓reduceIte, hne2]
          exact hPdisj.mono_right ((Finset.subset_biUnion_of_mem (fun q => internalVerts (f q)) hq2).trans
            Finset.subset_union_right)
        · have hne1 : q₁ ≠ q₂ := hqne
          simp only [↓reduceIte, hne1]
          exact (hPdisj.mono_right ((Finset.subset_biUnion_of_mem (fun q => internalVerts (f q)) hq1).trans
            Finset.subset_union_right)).symm
        · have hne1 : q₁ ≠ p := fun h => hpNot (h ▸ hq1)
          have hne2 : q₂ ≠ p := fun h => hpNot (h ▸ hq2)
          simp only [hne1, hne2, ↓reduceIte]
          exact hfDisj q₁ hq1 q₂ hq2 hqne
  obtain ⟨f, hfPath, hfB, hfDisj⟩ := hbuild pairsSet subset_rfl
  refine ⟨branch, fun a b _ => f (a, b), hinj,
    fun a b hab => hfPath (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩),
    fun a b hab c hc => Finset.disjoint_left.mp
      (hfB (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)) hc
      (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩),
    fun i₁ j₁ i₂ j₂ h₁ h₂ hne => hfDisj (i₁, j₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
      (i₂, j₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩) hne⟩

/-! ### Part 5: Section 3 — Short Paths (Janzer Lemmas 3.3, 3.4, 3.1) -/

/-- **Janzer Lemma 3.3 (`lemma_3_3`):**
Given `2 ≤ ℓ`, `1 ≤ i ≤ ℓ`, `G` with max degree `≤ Δ`, `Z, X, Y ⊆ Fin n`, `(X \ Z).Nonempty`,
`|Y| ≤ Δ ^ (ℓ - 1)`, `100 * ℓ ^ 2 * (Z.card + 1) ≤ f(ℓ - 1, L)`, and every `x ∈ X` having
`≥ Δ ^ (ℓ - 1) / f(ℓ - 1, L) ^ 2` `(ℓ, L)`-bad partners in `Y`, there exist a simple path `P`
of edge-length `2 * i` disjoint from `Z` with distinct endpoints `r₁, r₂ ∈ Y` and `X' ⊆ X \ Z`
with `(X \ Z).card ≤ 16 * f(ℓ - 1, L) ^ 4 * X'.card` such that every `x' ∈ X'` is `(ℓ, L)`-bad
with both `r₁` and `r₂`. -/
private lemma lemma_3_3 {n Δ L ℓ i : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    (hΔpos : 1 ≤ Δ) (hℓ2 : 2 ≤ ℓ) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ)
    {X Y Z : Finset (Fin n)} (hXne : (X \ Z).Nonempty)
    (hY : Y.card ≤ Δ ^ (ℓ - 1))
    (hL_big : 100 * ℓ ^ 2 * (Z.card + 1) ≤ fThresh (ℓ - 1) L)
    (hXbad : ∀ x ∈ X, Δ ^ (ℓ - 1) ≤ fThresh (ℓ - 1) L ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card) :
    ∃ (P : List (Fin n)) (r₁ r₂ : Fin n) (X' : Finset (Fin n)),
      IsPathBetween G (2 * i) r₁ r₂ P ∧
      (∀ w ∈ P, w ∉ Z) ∧ r₁ ∈ Y ∧ r₂ ∈ Y ∧ r₁ ≠ r₂ ∧
      X' ⊆ X \ Z ∧
      (X \ Z).card ≤ 16 * fThresh (ℓ - 1) L ^ 4 * X'.card ∧
      ∀ x' ∈ X', IsBadPair G L ℓ x' r₁ ∧ IsBadPair G L ℓ x' r₂ := by
  set F1 := fThresh (ℓ - 1) L
  set F2 := fThresh ℓ L
  set X₀ := X \ Z
  have hX0_pos : 0 < X₀.card := Finset.card_pos.mpr hXne
  have hF1_ge_100 : 100 ≤ F1 := by
    have h1 : 100 * 1 * 1 ≤ 100 * ℓ ^ 2 * (Z.card + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by nlinarith)) (by omega)
    omega
  have hF2_eq : F2 = F1 ^ 5 := by
    unfold F2 F1 fThresh
    rw [← pow_mul]
    congr 1
    have : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  -- Step 1: Restrict `Y` to `Y' = {y ∈ Y : |{x ∈ X₀ : bad(x, y)}| ≥ |X₀| / (2 * F1^2)}`.
  let Y' := Y.filter (fun y => X₀.card ≤ 2 * F1 ^ 2 * (X₀.filter (fun x => IsBadPair G L ℓ x y)).card)
  let badPairs := (X₀ ×ˢ Y).filter (fun p => IsBadPair G L ℓ p.1 p.2)
  let badPairsY' := (X₀ ×ˢ Y').filter (fun p => IsBadPair G L ℓ p.1 p.2)
  let badPairsRem := (X₀ ×ˢ (Y \ Y')).filter (fun p => IsBadPair G L ℓ p.1 p.2)
  have hbad_tot : X₀.card * Δ ^ (ℓ - 1) ≤ F1 ^ 2 * badPairs.card := by
    have hsum : badPairs.card = ∑ x ∈ X₀, (Y.filter (fun y => IsBadPair G L ℓ x y)).card := by
      simp only [badPairs, Finset.card_filter, Finset.sum_product]
    rw [hsum, Finset.mul_sum]
    calc
      X₀.card * Δ ^ (ℓ - 1) = ∑ _x ∈ X₀, Δ ^ (ℓ - 1) := by simp
      _ ≤ ∑ x ∈ X₀, F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card :=
        Finset.sum_le_sum (fun x hx => hXbad x (Finset.mem_sdiff.mp hx).1)
  have hbad_rem : 2 * F1 ^ 2 * badPairsRem.card ≤ X₀.card * Δ ^ (ℓ - 1) := by
    have hsum : badPairsRem.card = ∑ y ∈ Y \ Y', (X₀.filter (fun x => IsBadPair G L ℓ x y)).card := by
      simp only [badPairsRem, Finset.card_filter, Finset.sum_product_right]
    rw [hsum, Finset.mul_sum]
    calc
      ∑ y ∈ Y \ Y', 2 * F1 ^ 2 * (X₀.filter (fun x => IsBadPair G L ℓ x y)).card
          ≤ ∑ _y ∈ Y \ Y', X₀.card := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
        have hyNot : y ∉ Y' := (Finset.mem_sdiff.mp hy).2
        have hlt : 2 * F1 ^ 2 * (X₀.filter (fun x => IsBadPair G L ℓ x y)).card < X₀.card := by
          by_contra hge; push Not at hge
          exact hyNot (Finset.mem_filter.mpr ⟨hyY, hge⟩)
        omega
      _ = (Y \ Y').card * X₀.card := by simp
      _ ≤ Y.card * X₀.card := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      _ ≤ Δ ^ (ℓ - 1) * X₀.card := Nat.mul_le_mul_right _ hY
      _ = X₀.card * Δ ^ (ℓ - 1) := mul_comm _ _
  have hbad_split : badPairs.card ≤ badPairsY'.card + badPairsRem.card := by
    have hsub : badPairs ⊆ badPairsY' ∪ badPairsRem := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      by_cases hy : p.2 ∈ Y'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.1, hy⟩, hp.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp.1.1, Finset.mem_sdiff.mpr ⟨hp.1.2, hy⟩⟩, hp.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbad_Y' : X₀.card * Δ ^ (ℓ - 1) ≤ 2 * F1 ^ 2 * badPairsY'.card := by
    have h2 : 2 * (X₀.card * Δ ^ (ℓ - 1)) ≤ 2 * F1 ^ 2 * badPairsY'.card + 2 * F1 ^ 2 * badPairsRem.card := by
      calc
        2 * (X₀.card * Δ ^ (ℓ - 1)) ≤ 2 * (F1 ^ 2 * badPairs.card) := Nat.mul_le_mul_left 2 hbad_tot
        _ = 2 * F1 ^ 2 * badPairs.card := by ring
        _ ≤ 2 * F1 ^ 2 * (badPairsY'.card + badPairsRem.card) := Nat.mul_le_mul_left _ hbad_split
        _ = 2 * F1 ^ 2 * badPairsY'.card + 2 * F1 ^ 2 * badPairsRem.card := by ring
    omega
  -- Step 2: Pick `x* ∈ X₀` maximizing `|(Y'.filter (bad x*))|`.
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    Finset.exists_max_image X₀ (fun x => (Y'.filter (fun y => IsBadPair G L ℓ x y)).card) hXne
  have hx_star_deg : Δ ^ (ℓ - 1) ≤ 2 * F1 ^ 2 * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card := by
    have hsum : badPairsY'.card = ∑ x ∈ X₀, (Y'.filter (fun y => IsBadPair G L ℓ x y)).card := by
      simp only [badPairsY', Finset.card_filter, Finset.sum_product]
    have hle : badPairsY'.card ≤ X₀.card * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card := by
      rw [hsum]
      calc
        ∑ x ∈ X₀, (Y'.filter (fun y => IsBadPair G L ℓ x y)).card
            ≤ ∑ _x ∈ X₀, (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card :=
          Finset.sum_le_sum hx_star_max
        _ = X₀.card * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card := by simp
    have hmul : X₀.card * Δ ^ (ℓ - 1) ≤ X₀.card * (2 * F1 ^ 2 * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card) := by
      calc
        X₀.card * Δ ^ (ℓ - 1) ≤ 2 * F1 ^ 2 * badPairsY'.card := hbad_Y'
        _ ≤ 2 * F1 ^ 2 * (X₀.card * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card) :=
          Nat.mul_le_mul_left _ hle
        _ = X₀.card * (2 * F1 ^ 2 * (Y'.filter (fun y => IsBadPair G L ℓ x_star y)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hX0_pos
  -- Step 3: Count paths of length `ℓ` from `x*` ending in `Y'` and avoiding `Z`.
  let PathsAll := (pathsFrom G ℓ x_star).filter (fun P => ∃ hne : P ≠ [], P.getLast hne ∈ Y')
  have hPathsAll_lb : F1 ^ 3 * Δ ^ (ℓ - 1) ≤ 2 * PathsAll.card := by
    let Ybad := Y'.filter (fun y => IsBadPair G L ℓ x_star y)
    have hdisj_union :
        (Ybad.biUnion (fun y => admPathsBetween G L ℓ x_star y)).card =
        ∑ y ∈ Ybad, (admPathsBetween G L ℓ x_star y).card := by
      refine Finset.card_biUnion (fun y₁ _ y₂ _ hyne => ?_)
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
      rw [hℓeq, admPathsBetween, Finset.mem_filter] at hP1 hP2
      rcases hP1.2.1 with ⟨hne1, hlast1⟩
      rcases hP2.2.1 with ⟨hne2, hlast2⟩
      exact hyne (hlast1.symm.trans hlast2)
    have hsub : Ybad.biUnion (fun y => admPathsBetween G L ℓ x_star y) ⊆ PathsAll := by
      intro P hP
      rw [Finset.mem_biUnion] at hP
      rcases hP with ⟨y, hy, hPadm⟩
      have hPfrom := admPathsBetween_subset_pathsFrom G L ℓ x_star y hPadm
      obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
      rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
      rcases hPadm.2.1 with ⟨hne, hlast⟩
      exact Finset.mem_filter.mpr ⟨hPfrom, hne, hlast ▸ (Finset.mem_filter.mp hy).1⟩
    have hcard_ge : Ybad.card * F2 ≤ PathsAll.card := by
      calc
        Ybad.card * F2 = ∑ _y ∈ Ybad, F2 := by simp
        _ ≤ ∑ y ∈ Ybad, (admPathsBetween G L ℓ x_star y).card :=
          Finset.sum_le_sum (fun y hy => le_of_lt (Finset.mem_filter.mp hy).2.2)
        _ = (Ybad.biUnion (fun y => admPathsBetween G L ℓ x_star y)).card := hdisj_union.symm
        _ ≤ PathsAll.card := Finset.card_le_card hsub
    have hF1_pos : 0 < F1 ^ 2 := by positivity
    have hmul : F1 ^ 2 * (F1 ^ 3 * Δ ^ (ℓ - 1)) ≤ F1 ^ 2 * (2 * PathsAll.card) := by
      calc
        F1 ^ 2 * (F1 ^ 3 * Δ ^ (ℓ - 1)) = F1 ^ 5 * Δ ^ (ℓ - 1) := by ring
        _ = F2 * Δ ^ (ℓ - 1) := by rw [hF2_eq]
        _ ≤ F2 * (2 * F1 ^ 2 * Ybad.card) := Nat.mul_le_mul_left F2 hx_star_deg
        _ = F1 ^ 2 * (2 * (Ybad.card * F2)) := by ring
        _ ≤ F1 ^ 2 * (2 * PathsAll.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcard_ge)
    exact Nat.le_of_mul_le_mul_left hmul hF1_pos
  let PathsGood := PathsAll.filter (fun P => ∀ w ∈ P, w ∉ Z)
  have hx_star_notZ : x_star ∉ Z := (Finset.mem_sdiff.mp hx_star_mem).2
  have hPathsHit_ub : (PathsAll \ PathsGood).card ≤ ℓ * Z.card * Δ ^ (ℓ - 1) := by
    have hsub : PathsAll \ PathsGood ⊆
        (pathsFrom G ℓ x_star).filter (fun P => ∃ m ∈ Finset.Icc 1 ℓ, ∃ hm : m < P.length, P[m]'hm ∈ Z) := by
      intro P hP
      rw [Finset.mem_sdiff] at hP
      rcases hP with ⟨hPall, hnot⟩
      rw [Finset.mem_filter] at hnot
      have hPfrom : P ∈ pathsFrom G ℓ x_star := (Finset.mem_filter.mp hPall).1
      rcases (mem_pathsFrom_iff G ℓ x_star P).mp hPfrom with ⟨_, hPlen, _, hP0⟩
      have hhit : ∃ w ∈ P, w ∈ Z := by
        by_contra hno; push Not at hno
        exact hnot ⟨hPall, hno⟩
      rcases hhit with ⟨w, hwP, hwZ⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwP
      have hm_ne0 : m ≠ 0 := by
        rintro rfl
        exact hx_star_notZ (hP0 ▸ hwZ)
      simpa only [Finset.mem_filter] using
        And.intro hPfrom ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm, hwZ⟩
    refine (Finset.card_le_card hsub).trans ?_
    convert card_pathsFrom_hitting_le hΔ (by omega : 1 ≤ ℓ) x_star Z
  have hPathsGood_lb : F1 ^ 3 * Δ ^ (ℓ - 1) ≤ 4 * PathsGood.card := by
    have hsplit : PathsAll.card = PathsGood.card + (PathsAll \ PathsGood).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h4hit : 4 * (ℓ * Z.card) ≤ F1 ^ 3 := by
      have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
      have h1 : 4 * (ℓ * Z.card) ≤ 100 * ℓ ^ 2 * (Z.card + 1) := by
        calc 4 * (ℓ * Z.card) ≤ 4 * (ℓ ^ 2 * (Z.card + 1)) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul hℓsq (Nat.le_succ _))
          _ ≤ 100 * ℓ ^ 2 * (Z.card + 1) := by nlinarith
      have h2 : F1 ≤ F1 ^ 3 := le_self_pow₀ (by omega) (by norm_num)
      omega
    have h4hit' : 4 * (PathsAll \ PathsGood).card ≤ F1 ^ 3 * Δ ^ (ℓ - 1) := by
      calc
        4 * (PathsAll \ PathsGood).card ≤ 4 * (ℓ * Z.card * Δ ^ (ℓ - 1)) := Nat.mul_le_mul_left 4 hPathsHit_ub
        _ = (4 * (ℓ * Z.card)) * Δ ^ (ℓ - 1) := by ring
        _ ≤ F1 ^ 3 * Δ ^ (ℓ - 1) := Nat.mul_le_mul_right _ h4hit
    omega
  -- Step 4: Fiber `PathsGood` over prefix `Q = subpath P 0 (ℓ - i) ∈ pathsFrom G (ℓ - i) x*`!
  let Prefs := pathsFrom G (ℓ - i) x_star
  have hPrefs_ne : Prefs.Nonempty := by
    have hPG_pos : 0 < PathsGood.card := by
      have : 0 < F1 ^ 3 * Δ ^ (ℓ - 1) := by positivity
      omega
    obtain ⟨P, hP⟩ := Finset.card_pos.mp hPG_pos
    have hPfrom : P ∈ pathsFrom G ℓ x_star := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
    rcases (mem_pathsFrom_iff G ℓ x_star P).mp hPfrom with ⟨hPpath, hPlen, _, hP0⟩
    refine ⟨subpath P 0 (ℓ - i), (mem_pathsFrom_iff G (ℓ - i) x_star _).mpr ?_⟩
    have hlenQ : (subpath P 0 (ℓ - i)).length = ℓ - i + 1 := subpath_length (Nat.zero_le _) (by omega)
    have hneQ : subpath P 0 (ℓ - i) ≠ [] := fun h => by rw [h] at hlenQ; simp at hlenQ
    refine ⟨isPath_subpath hPpath (Nat.zero_le _) (by omega), hlenQ, hneQ, ?_⟩
    rw [subpath_getElem]; convert hP0 using 2
  obtain ⟨Q_star, hQ_mem, hQ_max⟩ := Finset.exists_max_image Prefs
    (fun Q => (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q)).card) hPrefs_ne
  have hQ_fiber : F1 ^ 3 * Δ ^ (i - 1) ≤ 4 * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card := by
    have hcover : PathsGood ⊆ Prefs.biUnion (fun Q => PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q)) := by
      intro P hP
      have hPfrom : P ∈ pathsFrom G ℓ x_star := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
      rcases (mem_pathsFrom_iff G ℓ x_star P).mp hPfrom with ⟨hPpath, hPlen, _, hP0⟩
      have hlenQ : (subpath P 0 (ℓ - i)).length = ℓ - i + 1 := subpath_length (Nat.zero_le _) (by omega)
      have hneQ : subpath P 0 (ℓ - i) ≠ [] := fun h => by rw [h] at hlenQ; simp at hlenQ
      refine Finset.mem_biUnion.mpr ⟨subpath P 0 (ℓ - i), (mem_pathsFrom_iff G (ℓ - i) x_star _).mpr
        ⟨isPath_subpath hPpath (Nat.zero_le _) (by omega), hlenQ, hneQ,
          by rw [subpath_getElem]; convert hP0 using 2⟩,
        Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
    have hle : PathsGood.card ≤ Prefs.card * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card := by
      calc
        PathsGood.card ≤ ∑ Q ∈ Prefs, (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q)).card :=
          (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        _ ≤ ∑ _Q ∈ Prefs, (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card :=
          Finset.sum_le_sum hQ_max
        _ = Prefs.card * _ := by simp
    have hmul : Δ ^ (ℓ - i) * (F1 ^ 3 * Δ ^ (i - 1)) ≤
        Δ ^ (ℓ - i) * (4 * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card) := by
      have hexp : ℓ - i + (i - 1) = ℓ - 1 := by omega
      calc
        Δ ^ (ℓ - i) * (F1 ^ 3 * Δ ^ (i - 1)) = F1 ^ 3 * (Δ ^ (ℓ - i) * Δ ^ (i - 1)) := by ring
        _ = F1 ^ 3 * Δ ^ (ℓ - 1) := by rw [← pow_add, hexp]
        _ ≤ 4 * PathsGood.card := hPathsGood_lb
        _ ≤ 4 * (Prefs.card * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card) :=
          Nat.mul_le_mul_left 4 hle
        _ ≤ 4 * (Δ ^ (ℓ - i) * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (card_pathsFrom_le hΔ (ℓ - i) x_star))
        _ = Δ ^ (ℓ - i) * (4 * (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  -- Project fiber to suffixes `R = subpath P (ℓ - i) ℓ ∈ pathsFrom G i u` avoiding `Z` and ending in `Y'`!
  have hQne : Q_star ≠ [] := ((mem_pathsFrom_iff G (ℓ - i) x_star Q_star).mp hQ_mem).1.2.1
  let u := Q_star.getLast hQne
  let Su := (pathsFrom G i u).filter (fun R =>
    (∀ w ∈ R, w ∉ Z) ∧ ∃ hne : R ≠ [], R.getLast hne ∈ Y')
  have hSu_lb : F1 ^ 3 * Δ ^ (i - 1) ≤ 4 * Su.card := by
    have hinj : (PathsGood.filter (fun P => subpath P 0 (ℓ - i) = Q_star)).card ≤ Su.card := by
      refine Finset.card_le_card_of_injOn (fun P => subpath P (ℓ - i) ℓ) ?_ ?_
      · intro P hP
        rw [Finset.mem_coe, Finset.mem_filter] at hP
        rcases hP with ⟨hPG, hQeq⟩
        rw [Finset.mem_filter] at hPG
        rcases hPG with ⟨hPall, hPnoZ⟩
        rw [Finset.mem_filter] at hPall
        rcases hPall with ⟨hPfrom, hPne, hPlast⟩
        rcases (mem_pathsFrom_iff G ℓ x_star P).mp hPfrom with ⟨hPpath, hPlen, _, _⟩
        have hRlen : (subpath P (ℓ - i) ℓ).length = i + 1 := by
          rw [subpath_length (by omega) (by omega)]; omega
        have hRne : subpath P (ℓ - i) ℓ ≠ [] := fun h => by rw [h] at hRlen; simp at hRlen
        rw [Finset.mem_coe, Finset.mem_filter, mem_pathsFrom_iff]
        refine ⟨⟨isPath_subpath hPpath (by omega) (by omega), hRlen, hRne, ?_⟩, ?_, hRne, ?_⟩
        · rw [subpath_getElem]
          have hQlen := ((mem_pathsFrom_iff G (ℓ - i) x_star Q_star).mp hQ_mem).2.1
          have hlast_Q : u = Q_star[ℓ - i]'(by omega) := by
            dsimp only [u]; rw [List.getLast_eq_getElem hQne]; congr 1; omega
          have h0_sub : (subpath P 0 (ℓ - i))[ℓ - i]'(by rw [subpath_length (Nat.zero_le _) (by omega)]; omega) =
              P[ℓ - i]'(by omega) := by rw [subpath_getElem]; simp
          simp only [add_zero]
          rw [hlast_Q, ← h0_sub]
          congr 1
        · intro w hw
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
          rw [subpath_getElem]
          exact hPnoZ _ (List.getElem_mem _)
        · rw [List.getLast_eq_getElem hRne, subpath_getElem]
          have : P[ℓ - i + ((subpath P (ℓ - i) ℓ).length - 1)]'(by omega) = P.getLast hPne := by
            rw [List.getLast_eq_getElem hPne]; congr 1; omega
          rw [this]; exact hPlast
      · intro P₁ h1 P₂ h2 heq
        dsimp only at heq
        rw [Finset.mem_coe] at h1 h2
        have hQ1 : subpath P₁ 0 (ℓ - i) = Q_star := (Finset.mem_filter.mp h1).2
        have hQ2 : subpath P₂ 0 (ℓ - i) = Q_star := (Finset.mem_filter.mp h2).2
        have hlen1 := ((mem_pathsFrom_iff G ℓ x_star P₁).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2.1
        have hlen2 := ((mem_pathsFrom_iff G ℓ x_star P₂).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).2.1
        refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
        by_cases htl : t ≤ ℓ - i
        · have htA : t < (subpath P₁ 0 (ℓ - i)).length := by rw [subpath_length (Nat.zero_le _) (by omega)]; omega
          have htA2 : t < (subpath P₂ 0 (ℓ - i)).length := by rw [hQ1, ← hQ2] at htA; exact htA
          have h1' := subpath_getElem (P := P₁) (a := 0) (b := ℓ - i) htA
          have h2' := subpath_getElem (P := P₂) (a := 0) (b := ℓ - i) htA2
          simp only [zero_add] at h1' h2'
          rw [← h1', ← h2']; congr 1; exact hQ1.trans hQ2.symm
        · have htB : t - (ℓ - i) < (subpath P₁ (ℓ - i) ℓ).length := by
            rw [subpath_length (by omega) (by omega)]; omega
          have htB2 : t - (ℓ - i) < (subpath P₂ (ℓ - i) ℓ).length := by rw [← heq]; exact htB
          have h1' := subpath_getElem (P := P₁) (a := ℓ - i) (b := ℓ) htB
          have h2' := subpath_getElem (P := P₂) (a := ℓ - i) (b := ℓ) htB2
          have : (subpath P₁ (ℓ - i) ℓ)[t - (ℓ - i)]'htB = (subpath P₂ (ℓ - i) ℓ)[t - (ℓ - i)]'htB2 := by congr 1
          rw [h1', h2'] at this
          convert this using 2 <;> omega
    exact hQ_fiber.trans (Nat.mul_le_mul_left 4 hinj)
  -- Step 5: Maximal family `M ⊆ Su` of paths pairwise vertex-disjoint outside `u` (i.e., disjoint `.tail.toFinset`).
  let validM := Su.powerset.filter (fun M =>
    ∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P.tail.toFinset Q.tail.toFinset)
  have hemptyM : ∅ ∈ validM := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image validM Finset.card ⟨∅, hemptyM⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hMmem
  rcases hMmem with ⟨hMsub, hMdisj⟩
  let B := M.biUnion (fun P => P.tail.toFinset)
  have hBcard : B.card ≤ i * M.card := by
    calc
      B.card ≤ ∑ P ∈ M, P.tail.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ M, i := by
        refine Finset.sum_le_sum (fun P hP => (List.toFinset_card_le _).trans ?_)
        have hlen := ((mem_pathsFrom_iff G i u P).mp (Finset.mem_filter.mp (hMsub hP)).1).2.1
        rw [List.length_tail, hlen]; omega
      _ = M.card * i := by simp
      _ = i * M.card := mul_comm _ _
  -- Every `R ∈ Su` hits `B` at some `m ∈ Icc 1 i`!
  have hSu_hitB : Su ⊆ (pathsFrom G i u).filter (fun R =>
      ∃ m ∈ Finset.Icc 1 i, ∃ hm : m < R.length, R[m]'hm ∈ B) := by
    intro R hR
    have hRfrom : R ∈ pathsFrom G i u := (Finset.mem_filter.mp hR).1
    rcases (mem_pathsFrom_iff G i u R).mp hRfrom with ⟨_, hRlen, _, _⟩
    by_contra hnot
    simp only [Finset.mem_filter] at hnot
    push Not at hnot
    have hnoHit := hnot hRfrom
    have hdisjR : ∀ Q ∈ M, Disjoint R.tail.toFinset Q.tail.toFinset := by
      intro Q hQ
      rw [Finset.disjoint_left]
      intro w hwR hwQ
      rw [List.mem_toFinset] at hwR
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwR
      rw [List.length_tail] at hj
      rw [List.getElem_tail] at hwQ
      exact hnoHit (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        (Finset.mem_biUnion.mpr ⟨Q, hQ, hwQ⟩)
    have hRnotM : R ∉ M := by
      intro hRM
      have hd := hdisjR R hRM
      have ht_pos : 0 < R.tail.length := by rw [List.length_tail, hRlen]; omega
      have hm : R.tail[0]'ht_pos ∈ R.tail.toFinset := List.mem_toFinset.mpr (List.getElem_mem ht_pos)
      exact Finset.disjoint_left.mp hd hm hm
    have hins : insert R M ∈ validM := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hR hMsub, fun A hA C hC hAC => ?_⟩
      simp only [Finset.mem_insert] at hA hC
      rcases hA with rfl | hA <;> rcases hC with rfl | hC
      · exact absurd rfl hAC
      · exact hdisjR C hC
      · exact (hdisjR A hA).symm
      · exact hMdisj A hA C hC hAC
    have hle := hMmax (insert R M) hins
    rw [Finset.card_insert_of_notMem hRnotM] at hle
    omega
  have hSu_ub : Su.card ≤ i ^ 2 * M.card * Δ ^ (i - 1) := by
    calc
      Su.card ≤ i * B.card * Δ ^ (i - 1) := by
        refine (Finset.card_le_card hSu_hitB).trans ?_
        convert card_pathsFrom_hitting_le hΔ hi1 u B
      _ ≤ i * (i * M.card) * Δ ^ (i - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left i hBcard)
      _ = i ^ 2 * M.card * Δ ^ (i - 1) := by ring
  -- Hence `M.card ≥ 4 * F1 ^ 2` (in fact `≥ 25 * F1 ^ 2`)!
  have hM_lb : 4 * F1 ^ 2 ≤ M.card := by
    have hmul : Δ ^ (i - 1) * F1 ^ 3 ≤ Δ ^ (i - 1) * (4 * i ^ 2 * M.card) := by
      calc
        Δ ^ (i - 1) * F1 ^ 3 = F1 ^ 3 * Δ ^ (i - 1) := mul_comm _ _
        _ ≤ 4 * Su.card := hSu_lb
        _ ≤ 4 * (i ^ 2 * M.card * Δ ^ (i - 1)) := Nat.mul_le_mul_left 4 hSu_ub
        _ = Δ ^ (i - 1) * (4 * i ^ 2 * M.card) := by ring
    have h1 : F1 ^ 3 ≤ 4 * i ^ 2 * M.card := Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hi2_le : 16 * i ^ 2 ≤ F1 := by
      have : i ^ 2 ≤ ℓ ^ 2 := Nat.pow_le_pow_left hiℓ 2
      have : 16 * ℓ ^ 2 ≤ 100 * ℓ ^ 2 * (Z.card + 1) := by nlinarith
      omega
    have h2 : (4 * i ^ 2) * (4 * F1 ^ 2) ≤ (4 * i ^ 2) * M.card := by
      calc
        (4 * i ^ 2) * (4 * F1 ^ 2) = (16 * i ^ 2) * F1 ^ 2 := by ring
        _ ≤ F1 * F1 ^ 2 := Nat.mul_le_mul_right _ hi2_le
        _ = F1 ^ 3 := by ring
        _ ≤ 4 * i ^ 2 * M.card := h1
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  -- Step 6: Endpoints `lastVert P` for `P ∈ M` are distinct and in `Y'`; apply Cauchy–Schwarz!
  let lastV : List (Fin n) → Fin n := fun P => if h : P ≠ [] then P.getLast h else u
  have hlastV_in_tail : ∀ P ∈ M, lastV P ∈ P.tail.toFinset := by
    intro P hP
    have hlen := ((mem_pathsFrom_iff G i u P).mp (Finset.mem_filter.mp (hMsub hP)).1).2.1
    have hne : P ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    dsimp only [lastV]
    rw [List.mem_toFinset, dite_eq_left hne]
    rw [List.getLast_eq_getElem hne]
    have ht : i - 1 < P.tail.length := by rw [List.length_tail, hlen]; omega
    have hget : P.tail[i - 1]'ht = P[P.length - 1]'(by omega) := by
      rw [List.getElem_tail]; congr 1; omega
    rw [← hget]; exact List.getElem_mem ht
  have hlastV_inj : Set.InjOn lastV (M : Set (List (Fin n))) := by
    intro P hP Q hQ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hMdisj P hP Q hQ hne) (hlastV_in_tail P hP) (heq ▸ hlastV_in_tail Q hQ)
  let EM := M.image lastV
  have hEM_card : EM.card = M.card := Finset.card_image_of_injOn hlastV_inj
  have hEM_sub : EM ⊆ Y' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨P, hPM, rfl⟩
    rcases (Finset.mem_filter.mp (hMsub hPM)).2.2 with ⟨hne, hlast⟩
    dsimp only [lastV]
    rw [dite_eq_left hne]
    exact hlast
  set r := EM.card
  have hr_ge : 4 * F1 ^ 2 ≤ r := by rw [hEM_card]; exact hM_lb
  have hr_ge_2 : 2 ≤ r := by
    have h1 : 1 ≤ F1 ^ 2 := Nat.one_le_pow 2 F1 (by omega)
    omega
  -- Double-count `S := ∑ x ∈ X₀, d(x)` where `d(x) = |{y ∈ EM : bad(x, y)}|`.
  let d : Fin n → ℕ := fun x => (EM.filter (fun y => IsBadPair G L ℓ x y)).card
  have hS_lb : r * X₀.card ≤ 2 * F1 ^ 2 * ∑ x ∈ X₀, d x := by
    have hswap : ∑ x ∈ X₀, d x = ∑ y ∈ EM, (X₀.filter (fun x => IsBadPair G L ℓ x y)).card := by
      simp only [d, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      r * X₀.card = ∑ _y ∈ EM, X₀.card := by simp [r]
      _ ≤ ∑ y ∈ EM, 2 * F1 ^ 2 * (X₀.filter (fun x => IsBadPair G L ℓ x y)).card :=
        Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp (hEM_sub hy)).2)
  set Ssum := ∑ x ∈ X₀, d x
  have hS_ge_2X : 2 * X₀.card ≤ Ssum := by
    have h1 : (2 * F1 ^ 2) * (2 * X₀.card) ≤ (2 * F1 ^ 2) * Ssum := by
      calc
        (2 * F1 ^ 2) * (2 * X₀.card) = (4 * F1 ^ 2) * X₀.card := by ring
        _ ≤ r * X₀.card := Nat.mul_le_mul_right _ hr_ge
        _ ≤ 2 * F1 ^ 2 * Ssum := hS_lb
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hpair_sum_lb : r ^ 2 * X₀.card ≤ 8 * F1 ^ 4 * ∑ x ∈ X₀, d x * (d x - 1) := by
    have hcs := nat_cauchy_schwarz X₀ d
    have hsq_split : ∑ x ∈ X₀, d x * (d x - 1) + Ssum = ∑ x ∈ X₀, (d x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      cases hdx : d x with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hstep1 : Ssum ^ 2 ≤ 2 * X₀.card * ∑ x ∈ X₀, d x * (d x - 1) := by
      have hsub : Ssum ^ 2 ≤ X₀.card * ∑ x ∈ X₀, d x * (d x - 1) + X₀.card * Ssum := by
        rw [← mul_add, hsq_split]; exact hcs
      have hhalf : 2 * (X₀.card * Ssum) ≤ Ssum ^ 2 := by
        calc
          2 * (X₀.card * Ssum) = (2 * X₀.card) * Ssum := by ring
          _ ≤ Ssum * Ssum := Nat.mul_le_mul_right Ssum hS_ge_2X
          _ = Ssum ^ 2 := (sq Ssum).symm
      have h2x : 2 * (X₀.card * ∑ x ∈ X₀, d x * (d x - 1)) = 2 * X₀.card * ∑ x ∈ X₀, d x * (d x - 1) := by ring
      omega
    have hmul : X₀.card * (r ^ 2 * X₀.card) ≤ X₀.card * (8 * F1 ^ 4 * ∑ x ∈ X₀, d x * (d x - 1)) := by
      calc
        X₀.card * (r ^ 2 * X₀.card) = (r * X₀.card) ^ 2 := by ring
        _ ≤ (2 * F1 ^ 2 * Ssum) ^ 2 := Nat.pow_le_pow_left hS_lb 2
        _ = 4 * F1 ^ 4 * Ssum ^ 2 := by ring
        _ ≤ 4 * F1 ^ 4 * (2 * X₀.card * ∑ x ∈ X₀, d x * (d x - 1)) := Nat.mul_le_mul_left _ hstep1
        _ = X₀.card * (8 * F1 ^ 4 * ∑ x ∈ X₀, d x * (d x - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hX0_pos
  -- Double-count ordered pairs `(y₁, y₂) ∈ EM.offDiag`!
  have hdouble :
      ∑ x ∈ X₀, d x * (d x - 1) =
      ∑ p ∈ EM.offDiag, (X₀.filter (fun x => IsBadPair G L ℓ x p.1 ∧ IsBadPair G L ℓ x p.2)).card := by
    have h1 : ∀ x ∈ X₀, d x * (d x - 1) =
        (EM.offDiag.filter (fun p => IsBadPair G L ℓ x p.1 ∧ IsBadPair G L ℓ x p.2)).card := by
      intro x _
      have heq : EM.offDiag.filter (fun p => IsBadPair G L ℓ x p.1 ∧ IsBadPair G L ℓ x p.2) =
          (EM.filter (fun y => IsBadPair G L ℓ x y)).offDiag := by
        ext p; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
      rw [heq, Finset.offDiag_card]
      dsimp only [d]
      cases h : (EM.filter (fun y => IsBadPair G L ℓ x y)).card with
      | zero => simp
      | succ k =>
        have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
          rw [show (k + 1) * (k + 1) = (k + 1) * k + (k + 1) by ring, Nat.add_sub_cancel]
        rw [Nat.add_sub_cancel, this]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hoff_ne : EM.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < EM.card)
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨p_star, hp_mem, hp_max⟩ := Finset.exists_max_image EM.offDiag
    (fun p => (X₀.filter (fun x => IsBadPair G L ℓ x p.1 ∧ IsBadPair G L ℓ x p.2)).card) hoff_ne
  rcases Finset.mem_offDiag.mp hp_mem with ⟨hr1_EM, hr2_EM, hr12_ne⟩
  let X' := X₀.filter (fun x => IsBadPair G L ℓ x p_star.1 ∧ IsBadPair G L ℓ x p_star.2)
  have hX'_lb : X₀.card ≤ 16 * F1 ^ 4 * X'.card := by
    have hle : ∑ x ∈ X₀, d x * (d x - 1) ≤ EM.offDiag.card * X'.card := by
      rw [hdouble]
      calc
        ∑ p ∈ EM.offDiag, (X₀.filter (fun x => IsBadPair G L ℓ x p.1 ∧ IsBadPair G L ℓ x p.2)).card
            ≤ ∑ _p ∈ EM.offDiag, X'.card := Finset.sum_le_sum hp_max
        _ = EM.offDiag.card * X'.card := by simp
    have hoff_le : EM.offDiag.card ≤ r ^ 2 := by
      rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
    have hmul : r ^ 2 * X₀.card ≤ r ^ 2 * (16 * F1 ^ 4 * X'.card) := by
      calc
        r ^ 2 * X₀.card ≤ 8 * F1 ^ 4 * ∑ x ∈ X₀, d x * (d x - 1) := hpair_sum_lb
        _ ≤ 8 * F1 ^ 4 * (EM.offDiag.card * X'.card) := Nat.mul_le_mul_left _ hle
        _ ≤ 8 * F1 ^ 4 * (r ^ 2 * X'.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hoff_le)
        _ = r ^ 2 * (8 * F1 ^ 4 * X'.card) := by ring
        _ ≤ r ^ 2 * (16 * F1 ^ 4 * X'.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < r))
  -- Step 7: Concatenate `P₁.reverse ++ P₂.tail` where `P₁, P₂ ∈ M` have endpoints `p_star.1, p_star.2`!
  rcases Finset.mem_image.mp hr1_EM with ⟨P₁, hP1M, hP1last⟩
  rcases Finset.mem_image.mp hr2_EM with ⟨P₂, hP2M, hP2last⟩
  have hP12_ne : P₁ ≠ P₂ := fun h => hr12_ne (hP1last.symm.trans (h ▸ hP2last))
  have hP1info := Finset.mem_filter.mp (hMsub hP1M)
  have hP2info := Finset.mem_filter.mp (hMsub hP2M)
  rcases (mem_pathsFrom_iff G i u P₁).mp hP1info.1 with ⟨hP1path, hP1len, hP1ne, hP1_0⟩
  rcases (mem_pathsFrom_iff G i u P₂).mp hP2info.1 with ⟨hP2path, hP2len, hP2ne, hP2_0⟩
  have hP1last' : P₁.getLast hP1ne = p_star.1 := by simpa [lastV, hP1ne] using hP1last
  have hP2last' : P₂.getLast hP2ne = p_star.2 := by simpa [lastV, hP2ne] using hP2last
  have hP1btw : IsPathBetween G i p_star.1 u P₁.reverse :=
    isPathBetween_reverse ⟨hP1path, hP1len, hP1ne, hP1_0, hP1last'⟩
  have hP2btw : IsPathBetween G i u p_star.2 P₂ := ⟨hP2path, hP2len, hP2ne, hP2_0, hP2last'⟩
  have hdisj_cat : ∀ w ∈ P₁.reverse, w ∉ P₂.tail := by
    intro w hw1 hw2
    rw [List.mem_reverse] at hw1
    -- Either `w = u = P₁[0]`, or `w ∈ P₁.tail`.
    cases hP1_eq : P₁ with
    | nil => exact absurd hP1_eq hP1ne
    | cons a tl1 =>
      have ha_u : a = u := by simpa [hP1_eq] using hP1_0
      rw [hP1_eq, List.mem_cons] at hw1
      rcases hw1 with rfl | hwtl1
      · -- `u ∉ P₂.tail` because `P₂` is nodup and `P₂[0] = u`!
        cases hP2_eq : P₂ with
        | nil => exact absurd hP2_eq hP2ne
        | cons b tl2 =>
          have hb_u : b = u := by simpa [hP2_eq] using hP2_0
          rw [hP2_eq, List.tail_cons] at hw2
          have hnodup2 := hP2path.1
          rw [hP2_eq, List.nodup_cons] at hnodup2
          exact hnodup2.1 (hb_u.trans ha_u.symm ▸ hw2)
      · have hd := hMdisj P₁ hP1M P₂ hP2M hP12_ne
        exact Finset.disjoint_left.mp hd (by rw [hP1_eq, List.tail_cons, List.mem_toFinset]; exact hwtl1)
          (List.mem_toFinset.mpr hw2)
  have hPcat := isPathBetween_append_tail hP1btw hP2btw hdisj_cat
  have h2i : i + i = 2 * i := by omega
  rw [h2i] at hPcat
  refine ⟨P₁.reverse ++ P₂.tail, p_star.1, p_star.2, X', hPcat, ?_,
    (Finset.mem_filter.mp (hEM_sub hr1_EM)).1, (Finset.mem_filter.mp (hEM_sub hr2_EM)).1, hr12_ne,
    Finset.filter_subset _ _, hX'_lb, fun x hx => (Finset.mem_filter.mp hx).2⟩
  intro w hw
  rw [List.mem_append] at hw
  rcases hw with hw1 | hw2
  · exact hP1info.2.1 w (List.mem_reverse.mp hw1)
  · exact hP2info.2.1 w (List.mem_of_mem_tail hw2)

/-- Single-vertex averaging step: given nonempty `X`, and `Y, Z` with `|Y| ≤ Δ ^ (ℓ - 1)`,
`2 * F1 ^ 2 * |Z| ≤ Δ ^ (ℓ - 1)`, and every `x ∈ X` having `≥ Δ ^ (ℓ - 1) / F1 ^ 2` bad
partners in `Y`, there exists `u ∈ Y \ Z` and `X' ⊆ X` with `X.card ≤ 2 * F1 ^ 2 * X'.card`
such that every `x' ∈ X'` is `(ℓ, L)`-bad with `u`. -/
private lemma lemma_3_3_single {n Δ L ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔpos : 1 ≤ Δ) {X Y Z : Finset (Fin n)} (hXne : X.Nonempty)
    (hY : Y.card ≤ Δ ^ (ℓ - 1))
    (hZ : 2 * fThresh (ℓ - 1) L ^ 2 * Z.card ≤ Δ ^ (ℓ - 1))
    (hXbad : ∀ x ∈ X, Δ ^ (ℓ - 1) ≤ fThresh (ℓ - 1) L ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card) :
    ∃ (u : Fin n) (X' : Finset (Fin n)),
      u ∈ Y \ Z ∧ X' ⊆ X ∧ X.card ≤ 2 * fThresh (ℓ - 1) L ^ 2 * X'.card ∧
      ∀ x' ∈ X', IsBadPair G L ℓ x' u := by
  set F1 := fThresh (ℓ - 1) L
  have hYdiff_bad : ∀ x ∈ X, Δ ^ (ℓ - 1) ≤ 2 * F1 ^ 2 * ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card := by
    intro x hx
    have hsplit : (Y.filter (fun y => IsBadPair G L ℓ x y)).card ≤
        ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card + Z.card := by
      have hsub : Y.filter (fun y => IsBadPair G L ℓ x y) ⊆
          (Y \ Z).filter (fun y => IsBadPair G L ℓ x y) ∪ Z := by
        intro y hy
        rw [Finset.mem_filter] at hy
        by_cases hyZ : y ∈ Z
        · exact Finset.mem_union_right _ hyZ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy.1, hyZ⟩, hy.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hXbad x hx
    have h2 : 2 * Δ ^ (ℓ - 1) ≤ 2 * F1 ^ 2 * ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card +
        2 * F1 ^ 2 * Z.card := by
      calc
        2 * Δ ^ (ℓ - 1) ≤ 2 * (F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card) :=
          Nat.mul_le_mul_left 2 h1
        _ = 2 * F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card := by ring
        _ ≤ 2 * F1 ^ 2 * (((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card + Z.card) :=
          Nat.mul_le_mul_left _ hsplit
        _ = _ := by ring
    omega
  have hYZ_ne : (Y \ Z).Nonempty := by
    obtain ⟨x0, hx0⟩ := hXne
    have hpos : 0 < Δ ^ (ℓ - 1) := by positivity
    have hgt := hYdiff_bad x0 hx0
    have hcard_pos : 0 < ((Y \ Z).filter (fun y => IsBadPair G L ℓ x0 y)).card := by
      by_contra h0
      have : ((Y \ Z).filter (fun y => IsBadPair G L ℓ x0 y)).card = 0 := by omega
      rw [this, mul_zero] at hgt; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨y, (Finset.mem_filter.mp hy).1⟩
  obtain ⟨u, huYZ, humax⟩ := Finset.exists_max_image (Y \ Z)
    (fun y => (X.filter (fun x => IsBadPair G L ℓ x y)).card) hYZ_ne
  let X' := X.filter (fun x => IsBadPair G L ℓ x u)
  have hsum : ∑ x ∈ X, ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card =
      ∑ y ∈ Y \ Z, (X.filter (fun x => IsBadPair G L ℓ x y)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hmul : Δ ^ (ℓ - 1) * X.card ≤ Δ ^ (ℓ - 1) * (2 * F1 ^ 2 * X'.card) := by
    calc
      Δ ^ (ℓ - 1) * X.card = ∑ _x ∈ X, Δ ^ (ℓ - 1) := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, 2 * F1 ^ 2 * ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card :=
        Finset.sum_le_sum hYdiff_bad
      _ = 2 * F1 ^ 2 * ∑ x ∈ X, ((Y \ Z).filter (fun y => IsBadPair G L ℓ x y)).card :=
        (Finset.mul_sum _ _ _).symm
      _ = 2 * F1 ^ 2 * ∑ y ∈ Y \ Z, (X.filter (fun x => IsBadPair G L ℓ x y)).card := by rw [hsum]
      _ ≤ 2 * F1 ^ 2 * ∑ _y ∈ Y \ Z, X'.card := Nat.mul_le_mul_left _ (Finset.sum_le_sum humax)
      _ = 2 * F1 ^ 2 * ((Y \ Z).card * X'.card) := by simp
      _ ≤ 2 * F1 ^ 2 * (Y.card * X'.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
      _ ≤ 2 * F1 ^ 2 * (Δ ^ (ℓ - 1) * X'.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hY)
      _ = Δ ^ (ℓ - 1) * (2 * F1 ^ 2 * X'.card) := by ring
  exact ⟨u, X', huYZ, Finset.filter_subset _ _, Nat.le_of_mul_le_mul_left hmul (by positivity),
    fun x hx => (Finset.mem_filter.mp hx).2⟩

/-- Helper: concatenate a chain of `j` paths `seg 0, ..., seg (j - 1)` of length `ℓ` between
consecutive waypoints `w 0, w 1, ..., w j`, where all waypoints are distinct and every segment's
internal vertices are pairwise disjoint and avoid all waypoints. -/
private lemma chain_paths {n ℓ : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (j : ℕ) (w : ℕ → Fin n) (seg : ℕ → List (Fin n)),
      (∀ a ≤ j, ∀ b ≤ j, a ≠ b → w a ≠ w b) →
      (∀ s < j, IsPathBetween G ℓ (w s) (w (s + 1)) (seg s)) →
      (∀ s < j, ∀ a ≤ j, w a ∉ internalVerts (seg s)) →
      (∀ s₁ < j, ∀ s₂ < j, s₁ ≠ s₂ → Disjoint (internalVerts (seg s₁)) (internalVerts (seg s₂))) →
      ∃ P : List (Fin n),
        IsPathBetween G (j * ℓ) (w 0) (w j) P ∧
        (∀ x ∈ P, (∃ a ≤ j, x = w a) ∨ ∃ s < j, x ∈ internalVerts (seg s)) := by
  intro j
  induction j with
  | zero =>
    intro w _ _ _ _ _
    refine ⟨[w 0], ⟨⟨by simp, by simp, fun i hi => by simp at hi⟩, by simp, by simp, rfl, rfl⟩, ?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl ⟨0, le_rfl, hx⟩
  | succ m ih =>
    intro w seg hwinj hseg hway hdisj
    obtain ⟨P, hPbtw, hPmem⟩ := ih w seg
      (fun a ha b hb => hwinj a (by omega) b (by omega))
      (fun s hs => hseg s (by omega))
      (fun s hs a ha => hway s (by omega) a (by omega))
      (fun s₁ h1 s₂ h2 => hdisj s₁ (by omega) s₂ (by omega))
    have hQm := hseg m (by omega)
    have hdisjPQ : ∀ x ∈ P, x ∉ (seg m).tail := by
      intro x hxP hxQ
      rcases hQm with ⟨hQpath, hQlen, hQne, hQ0, hQlast⟩
      -- Any `x ∈ (seg m).tail` is either `w (m + 1)` or in `internalVerts (seg m)`.
      have hx_cases : x = w (m + 1) ∨ x ∈ internalVerts (seg m) := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxQ
        rw [List.length_tail] at hidx
        rw [List.getElem_tail]
        by_cases hlast_idx : idx + 1 + 1 < (seg m).length
        · right; exact mem_internalVerts_iff.mpr ⟨idx + 1, by omega, by omega, hlast_idx, rfl⟩
        · left
          have : (seg m)[idx + 1]'(by omega) = (seg m).getLast hQne := by
            rw [List.getLast_eq_getElem hQne]; congr 1; omega
          exact this.trans hQlast
      rcases hPmem x hxP with ⟨a, ha, rfl⟩ | ⟨s, hs, hxs⟩
      · rcases hx_cases with heq | hmem
        · exact hwinj a (by omega) (m + 1) le_rfl (by omega) heq
        · exact hway m (by omega) a (by omega) hmem
      · rcases hx_cases with rfl | hmem
        · exact hway s (by omega) (m + 1) le_rfl hxs
        · exact Finset.disjoint_left.mp (hdisj s (by omega) m (by omega) (by omega)) hxs hmem
    have hcat := isPathBetween_append_tail hPbtw hQm hdisjPQ
    have hmul : m * ℓ + ℓ = (m + 1) * ℓ := by ring
    rw [hmul] at hcat
    refine ⟨P ++ (seg m).tail, hcat, fun x hx => ?_⟩
    rw [List.mem_append] at hx
    rcases hx with hxP | hxQ
    · rcases hPmem x hxP with ⟨a, ha, rfl⟩ | ⟨s, hs, hxs⟩
      · exact Or.inl ⟨a, by omega, rfl⟩
      · exact Or.inr ⟨s, by omega, hxs⟩
    · rcases hQm with ⟨_, _, hQne, _, hQlast⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxQ
      rw [List.length_tail] at hidx
      rw [List.getElem_tail]
      by_cases hlast_idx : idx + 1 + 1 < (seg m).length
      · exact Or.inr ⟨m, by omega, mem_internalVerts_iff.mpr ⟨idx + 1, by omega, by omega, hlast_idx, rfl⟩⟩
      · left; refine ⟨m + 1, le_rfl, ?_⟩
        rw [← hQlast, List.getLast_eq_getElem hQne]; congr 1; omega

/-- Unified skeleton-to-subdivision builder for Lemma 3.4: works for BOTH `ℓ = k` (`i = 0, j = 1`)
and `2 ≤ ℓ < k` (`1 ≤ i ≤ ℓ, j ≥ 1`). -/
private lemma build_subdivision_from_bad_skeleton {n t k ℓ i j L : ℕ} {G : SimpleGraph (Fin n)}
    (hℓ2 : 2 ≤ ℓ) (hj1 : 1 ≤ j) (hk_eq : j * ℓ + i = k)
    (hL_gt : t + t.choose 2 * (2 * k + 1) + 2 < L) (hℓL : ℓ < L)
    (midP : Fin t × Fin t → List (Fin n)) (r1 r2 : Fin t × Fin t → Fin n)
    (hmidPath : ∀ a b : Fin t, a < b → IsPathBetween G (2 * i) (r1 (a, b)) (r2 (a, b)) (midP (a, b)))
    (hmidDisj : ∀ p₁ p₂ : Fin t × Fin t, p₁.1 < p₁.2 → p₂.1 < p₂.2 → p₁ ≠ p₂ →
      Disjoint (midP p₁).toFinset (midP p₂).toFinset)
    {X_fin U : Finset (Fin n)}
    (hXcard : t + t.choose 2 * (2 * k + 1) + 2 ≤ X_fin.card)
    (hUcard : t + t.choose 2 * (2 * k + 1) + 2 ≤ U.card)
    (hdisjXU : Disjoint X_fin U)
    (hdisjXmid : ∀ p : Fin t × Fin t, p.1 < p.2 → Disjoint X_fin (midP p).toFinset)
    (hdisjUmid : ∀ p : Fin t × Fin t, p.1 < p.2 → Disjoint U (midP p).toFinset)
    (hbadXU : ∀ x ∈ X_fin, ∀ u ∈ U, IsBadPair G L ℓ x u)
    (hbadXr : ∀ x ∈ X_fin, ∀ p : Fin t × Fin t, p.1 < p.2 →
      IsBadPair G L ℓ x (r1 p) ∧ IsBadPair G L ℓ x (r2 p)) :
    HasBalancedSubdivision G t (2 * k) := by
  let E : Finset (Fin t × Fin t) := Finset.univ.filter (fun p => p.1 < p.2)
  have hEcard : E.card = t.choose 2 := by
    have hbij : E.card = ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      · intro p₁ hp1 p₂ hp2 heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp1).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp2).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
        · exact Prod.ext h11 h22
        · exfalso; exact not_lt.mpr (le_of_lt (h12 ▸ h21 ▸ h1)) h2
        · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Allocate distinct slots for branch vertices and intermediate waypoints from `X_fin` and `U`.
  have hSlot_card : Fintype.card (Fin t ⊕ ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1))) ≤
      t + t.choose 2 * (2 * k + 1) + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, hEcard]
    have hj_le : j ≤ k := by nlinarith
    have h1 : 2 * (j - 1) ≤ 2 * k + 1 := by omega
    have h2 : t.choose 2 * (2 * (j - 1)) ≤ t.choose 2 * (2 * k + 1) := Nat.mul_le_mul_left _ h1
    omega
  set Nslot := Fintype.card (Fin t ⊕ ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1)))
  let slotEquiv := Fintype.equivFin (Fin t ⊕ ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1)))
  obtain ⟨Xsub, hXsub_sub, hXsub_card⟩ := Finset.exists_subset_card_eq (hSlot_card.trans hXcard)
  obtain ⟨Usub, hUsub_sub, hUsub_card⟩ := Finset.exists_subset_card_eq (hSlot_card.trans hUcard)
  let eX : Fin Nslot ≃ Xsub := (Xsub.equivFinOfCardEq hXsub_card).symm
  let eU : Fin Nslot ≃ Usub := (Usub.equivFinOfCardEq hUsub_card).symm
  let allocX : (Fin t ⊕ ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1))) → Fin n :=
    fun s => (eX (slotEquiv s)).1
  let allocU : (Fin t ⊕ ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1))) → Fin n :=
    fun s => (eU (slotEquiv s)).1
  have hallocX_mem : ∀ s, allocX s ∈ X_fin := fun s => hXsub_sub (eX (slotEquiv s)).2
  have hallocU_mem : ∀ s, allocU s ∈ U := fun s => hUsub_sub (eU (slotEquiv s)).2
  have hallocX_inj : Function.Injective allocX := fun s₁ s₂ h =>
    slotEquiv.injective (eX.injective (Subtype.ext h))
  have hallocU_inj : Function.Injective allocU := fun s₁ s₂ h =>
    slotEquiv.injective (eU.injective (Subtype.ext h))
  let branch : Fin t → Fin n := fun a => if j % 2 = 1 then allocX (Sum.inl a) else allocU (Sum.inl a)
  have hbranch_inj : Function.Injective branch := by
    intro a b h
    dsimp only [branch] at h
    split_ifs at h
    · exact Sum.inl.inj (hallocX_inj h)
    · exact Sum.inl.inj (hallocU_inj h)
  let waypt : {p : Fin t × Fin t // p ∈ E} → Bool → ℕ → Fin n := fun e side s =>
    if h0 : s = 0 then (if side then r2 e.1 else r1 e.1)
    else if h : s < j then
      if s % 2 = 1 then allocX (Sum.inr (e, side, ⟨s - 1, by omega⟩))
      else allocU (Sum.inr (e, side, ⟨s - 1, by omega⟩))
    else if side then branch e.1.2 else branch e.1.1
  -- Membership of waypoints in `X_fin` vs `U ∪ {r1, r2}`:
  have hwaypt_odd : ∀ (e : {p : Fin t × Fin t // p ∈ E}) (side : Bool) (s : ℕ),
      s ≤ j → s % 2 = 1 → waypt e side s ∈ X_fin := by
    intro e side s hs hodd
    dsimp only [waypt]
    have hs0 : s ≠ 0 := by omega
    simp only [hs0, ↓reduceDIte]
    by_cases hlt : s < j
    · simp only [hlt, ↓reduceDIte, hodd, ↓reduceIte]; exact hallocX_mem _
    · simp only [hlt, ↓reduceDIte]
      have hsj : s = j := by omega
      have hjodd : j % 2 = 1 := hsj ▸ hodd
      cases side <;> simp [branch, hjodd, hallocX_mem]
  have hwaypt_even : ∀ (e : {p : Fin t × Fin t // p ∈ E}) (side : Bool) (s : ℕ),
      s ≤ j → s % 2 = 0 →
      (s = 0 ∧ (waypt e side s = r1 e.1 ∨ waypt e side s = r2 e.1)) ∨ waypt e side s ∈ U := by
    intro e side s hs hev
    dsimp only [waypt]
    by_cases hs0 : s = 0
    · left; refine ⟨hs0, ?_⟩; cases side <;> simp [hs0]
    · right
      simp only [hs0, ↓reduceDIte]
      by_cases hlt : s < j
      · have hne1 : s % 2 ≠ 1 := by omega
        simp only [hlt, ↓reduceDIte, hne1, ↓reduceIte]; exact hallocU_mem _
      · simp only [hlt, ↓reduceDIte]
        have hsj : s = j := by omega
        have hjev : j % 2 ≠ 1 := by omega
        cases side <;> simp [branch, hjev, hallocU_mem]
  -- Every consecutive waypoint pair `(waypt e side s, waypt e side (s + 1))` has `L` internally vertex-disjoint paths of length `ℓ`!
  have hseg_fam : ∀ (e : {p : Fin t × Fin t // p ∈ E}) (side : Bool) (s : Fin j),
      ∃ F : Finset (List (Fin n)), L ≤ F.card ∧
        (∀ P ∈ F, IsPathBetween G ℓ (waypt e side s.1) (waypt e side (s.1 + 1)) P) ∧
        (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q)) := by
    intro e side s
    have heLt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    by_cases hs_odd : s.1 % 2 = 1
    · have hx : waypt e side s.1 ∈ X_fin := hwaypt_odd e side s.1 (by omega) hs_odd
      have hy_or := hwaypt_even e side (s.1 + 1) (by omega) (by omega)
      have hbad : IsBadPair G L ℓ (waypt e side s.1) (waypt e side (s.1 + 1)) := by
        rcases hy_or with ⟨h0, _⟩ | hyU
        · omega
        · exact hbadXU _ hx _ hyU
      obtain ⟨F, hFsub, hFcard, hFdisj⟩ := exists_disjoint_paths_of_bad G hℓL hbad
      refine ⟨F, hFcard, fun P hP => ?_, hFdisj⟩
      have hPadm := hFsub hP
      rcases (mem_pathsFrom_iff G ℓ _ P).mp (admPathsBetween_subset_pathsFrom G L ℓ _ _ hPadm) with
        ⟨hPpath, hPlen, hPne, hP0⟩
      obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
      rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
      rcases hPadm.2.1 with ⟨_, hPlast⟩
      exact ⟨hPpath, hPlen, hPne, hP0, hPlast⟩
    · have hs_ev : s.1 % 2 = 0 := by omega
      have hx : waypt e side (s.1 + 1) ∈ X_fin := hwaypt_odd e side (s.1 + 1) (by omega) (by omega)
      have hy_or := hwaypt_even e side s.1 (by omega) hs_ev
      have hbad : IsBadPair G L ℓ (waypt e side (s.1 + 1)) (waypt e side s.1) := by
        rcases hy_or with ⟨_, h1 | h2⟩ | hyU
        · rw [h1]; exact (hbadXr _ hx e.1 heLt).1
        · rw [h2]; exact (hbadXr _ hx e.1 heLt).2
        · exact hbadXU _ hx _ hyU
      obtain ⟨F, hFsub, hFcard, hFdisj⟩ := exists_disjoint_paths_of_bad G hℓL hbad
      refine ⟨F.image List.reverse, by rw [Finset.card_image_of_injective _ List.reverse_injective]; exact hFcard,
        fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
      · rcases Finset.mem_image.mp hP with ⟨P₀, hP0F, rfl⟩
        have hPadm := hFsub hP0F
        rcases (mem_pathsFrom_iff G ℓ _ P₀).mp (admPathsBetween_subset_pathsFrom G L ℓ _ _ hPadm) with
          ⟨hPpath, hPlen, hPne, hP0⟩
        obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
        rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
        rcases hPadm.2.1 with ⟨_, hPlast⟩
        exact isPathBetween_reverse ⟨hPpath, hPlen, hPne, hP0, hPlast⟩
      · rcases Finset.mem_image.mp hP with ⟨P₀, hP0F, rfl⟩
        rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ0F, rfl⟩
        rw [internalVerts_reverse, internalVerts_reverse]
        exact hFdisj P₀ hP0F Q₀ hQ0F (fun h => hPQ (congrArg List.reverse h))
  -- Skeleton vertex set `Skel`: branch vertices + midP vertices + all internal waypoints (`1 ≤ s < j`).
  let Bset : Finset (Fin n) := Finset.univ.image branch
  let MidSet : Finset (Fin n) := E.biUnion (fun p => (midP p).toFinset)
  let IntWaySet : Finset (Fin n) :=
    (Finset.univ : Finset ({p : Fin t × Fin t // p ∈ E} × Bool × Fin (j - 1))).image
      (fun q => waypt q.1 q.2.1 (q.2.2.1 + 1))
  let Skel : Finset (Fin n) := Bset ∪ MidSet ∪ IntWaySet
  have hSkel_card : Skel.card ≤ t + t.choose 2 * (2 * i + 1) + t.choose 2 * 2 * (j - 1) := by
    have hB : Bset.card ≤ t := by
      rw [Finset.card_image_of_injective _ hbranch_inj, Finset.card_univ, Fintype.card_fin]
    have hM : MidSet.card ≤ t.choose 2 * (2 * i + 1) := by
      calc
        MidSet.card ≤ ∑ p ∈ E, (midP p).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ E, (2 * i + 1) := by
          refine Finset.sum_le_sum (fun p hp => (List.toFinset_card_le _).trans ?_)
          rcases p with ⟨a, b⟩
          have hlen := (hmidPath a b (Finset.mem_filter.mp hp).2).2.1
          omega
        _ = t.choose 2 * (2 * i + 1) := by rw [Finset.sum_const, smul_eq_mul, hEcard]
    have hI : IntWaySet.card ≤ t.choose 2 * 2 * (j - 1) := by
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, hEcard]
      linarith
    have h1 := Finset.card_union_le (Bset ∪ MidSet) IntWaySet
    have h2 := Finset.card_union_le Bset MidSet
    dsimp only [Skel]
    omega
  -- Greedily choose segment paths avoiding `Skel` and all previous segment internals!
  let SegIdx := {p : Fin t × Fin t // p ∈ E} × Bool × Fin j
  have hbuild_segs : ∀ S : Finset SegIdx,
      ∃ seg : SegIdx → List (Fin n),
        (∀ q ∈ S, IsPathBetween G ℓ (waypt q.1 q.2.1 q.2.2.1) (waypt q.1 q.2.1 (q.2.2.1 + 1)) (seg q)) ∧
        (∀ q ∈ S, Disjoint (internalVerts (seg q)) Skel) ∧
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → Disjoint (internalVerts (seg q₁)) (internalVerts (seg q₂))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => [], by simp, by simp, by simp⟩
    | @insert q S' hqNot ih =>
      obtain ⟨seg, hPath, hSk, hDisj⟩ := ih
      obtain ⟨F, hFcard, hFpath, hFdisj⟩ := hseg_fam q.1 q.2.1 q.2.2
      let Forb := Skel ∪ S'.biUnion (fun q' => internalVerts (seg q'))
      have hForb_card : Forb.card < L := by
        have hS'_card : S'.card ≤ t.choose 2 * 2 * j := by
          have := Finset.card_le_univ S'
          dsimp only [SegIdx] at this
          simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, hEcard] at this
          linarith
        have hbi : (S'.biUnion (fun q' => internalVerts (seg q'))).card ≤ t.choose 2 * 2 * j * (ℓ - 1) := by
          calc
            (S'.biUnion (fun q' => internalVerts (seg q'))).card
                ≤ ∑ q' ∈ S', (internalVerts (seg q')).card := Finset.card_biUnion_le
            _ ≤ ∑ _q' ∈ S', (ℓ - 1) := by
              refine Finset.sum_le_sum (fun q' hq' => ?_)
              have := (hPath q' hq').2.1
              have := card_internalVerts_le (seg q')
              omega
            _ = S'.card * (ℓ - 1) := by simp
            _ ≤ t.choose 2 * 2 * j * (ℓ - 1) := Nat.mul_le_mul_right _ hS'_card
        have hu := Finset.card_union_le Skel (S'.biUnion (fun q' => internalVerts (seg q')))
        have hsum_eq : (2 * i + 1) + 2 * (j - 1) + 2 * j * (ℓ - 1) ≤ 2 * k + 1 := by
          have h1 : 2 * j * (ℓ - 1) + 2 * j = 2 * (j * ℓ) := by
            calc 2 * j * (ℓ - 1) + 2 * j = 2 * j * (ℓ - 1 + 1) := by rw [mul_add, mul_one]
              _ = 2 * j * ℓ := by rw [Nat.sub_add_cancel (by omega)]
              _ = 2 * (j * ℓ) := by ring
          omega
        have hcomb : t.choose 2 * (2 * i + 1) + t.choose 2 * 2 * (j - 1) + t.choose 2 * 2 * j * (ℓ - 1) ≤
            t.choose 2 * (2 * k + 1) := by
          calc
            t.choose 2 * (2 * i + 1) + t.choose 2 * 2 * (j - 1) + t.choose 2 * 2 * j * (ℓ - 1)
                = t.choose 2 * ((2 * i + 1) + 2 * (j - 1) + 2 * j * (ℓ - 1)) := by ring
            _ ≤ t.choose 2 * (2 * k + 1) := Nat.mul_le_mul_left _ hsum_eq
        dsimp only [Forb]
        omega
      obtain ⟨P, hPF, hPdisj⟩ := exists_avoiding_path (lt_of_lt_of_le hForb_card hFcard) hFdisj
      refine ⟨fun q' => if q' = q then P else seg q', ?_, ?_, ?_⟩
      · intro q' hq'
        simp only [Finset.mem_insert] at hq'
        rcases hq' with rfl | hq'
        · simp only [↓reduceIte]; exact hFpath P hPF
        · have hne : q' ≠ q := fun h => hqNot (h ▸ hq')
          simp only [hne, ↓reduceIte]; exact hPath q' hq'
      · intro q' hq'
        simp only [Finset.mem_insert] at hq'
        rcases hq' with rfl | hq'
        · simp only [↓reduceIte]; exact hPdisj.mono_right Finset.subset_union_left
        · have hne : q' ≠ q := fun h => hqNot (h ▸ hq')
          simp only [hne, ↓reduceIte]; exact hSk q' hq'
      · intro q₁ hq1 q₂ hq2 hne
        simp only [Finset.mem_insert] at hq1 hq2
        rcases hq1 with rfl | hq1 <;> rcases hq2 with rfl | hq2
        · exact absurd rfl hne
        · have h2 : q₂ ≠ q₁ := hne.symm
          simp only [↓reduceIte, h2]
          exact hPdisj.mono_right ((Finset.subset_biUnion_of_mem (fun q' => internalVerts (seg q')) hq2).trans Finset.subset_union_right)
        · have h1 : q₁ ≠ q₂ := hne
          simp only [↓reduceIte, h1]
          exact (hPdisj.mono_right ((Finset.subset_biUnion_of_mem (fun q' => internalVerts (seg q')) hq1).trans Finset.subset_union_right)).symm
        · have h1 : q₁ ≠ q := fun h => hqNot (h ▸ hq1)
          have h2 : q₂ ≠ q := fun h => hqNot (h ▸ hq2)
          simp only [h1, h2, ↓reduceIte]; exact hDisj q₁ hq1 q₂ hq2 hne
  obtain ⟨seg, hsegPath, hsegSkel, hsegDisj⟩ := hbuild_segs Finset.univ
  -- Helper: waypoint membership in `Skel` and distinctness of waypoints!
  have hwaypt_in_Skel : ∀ (e : {p : Fin t × Fin t // p ∈ E}) (side : Bool) (s : ℕ), s ≤ j →
      waypt e side s ∈ Skel := by
    intro e side s hs
    have heLt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    dsimp only [waypt]
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceDIte]
      apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨e.1, e.2, List.mem_toFinset.mpr ?_⟩
      rcases hmidPath e.1.1 e.1.2 heLt with ⟨_, _, hne, h0, hlast⟩
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← h0]; exact List.getElem_mem _
      · simp only [↓reduceIte]; rw [← hlast]; exact List.getLast_mem hne
    · simp only [hs0, ↓reduceDIte]
      by_cases hlt : s < j
      · simp only [hlt, ↓reduceDIte]
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(e, side, ⟨s - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [waypt]
        have hs1 : s - 1 + 1 = s := by omega
        simp only [hs1, hs0, hlt, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
        apply Finset.mem_union_left; apply Finset.mem_union_left
        cases side <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  -- Distinctness of waypoints along a single `(e, side)` chain:
  have hwaypt_inj_side : ∀ (e : {p : Fin t × Fin t // p ∈ E}) (side : Bool) (a b : ℕ),
      a ≤ j → b ≤ j → a ≠ b → waypt e side a ≠ waypt e side b := by
    intro e side a b ha hb hab heq
    have heLt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have hmid_disj_XU : ∀ x ∈ (midP e.1).toFinset, x ∉ X_fin ∧ x ∉ U := fun x hx =>
      ⟨Finset.disjoint_right.mp (hdisjXmid e.1 heLt) hx, Finset.disjoint_right.mp (hdisjUmid e.1 heLt) hx⟩
    have hr_in_mid : ∀ sd : Bool, (if sd then r2 e.1 else r1 e.1) ∈ (midP e.1).toFinset := by
      intro sd
      rcases hmidPath e.1.1 e.1.2 heLt with ⟨_, _, hne, h0, hlast⟩
      cases sd
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_toFinset]; rw [← h0]; exact List.getElem_mem _
      · simp only [↓reduceIte, List.mem_toFinset]; rw [← hlast]; exact List.getLast_mem hne
    -- Split by whether `a = 0` or `b = 0`, then compare `X_fin` vs `U` vs `allocX`/`allocU` injectivity!
    have hpos_in_XU : ∀ s, 1 ≤ s → s ≤ j → waypt e side s ∈ X_fin ∨ waypt e side s ∈ U := by
      intro s hs1 hsj
      by_cases hodd : s % 2 = 1
      · exact Or.inl (hwaypt_odd e side s hsj hodd)
      · rcases hwaypt_even e side s hsj (by omega) with ⟨h0, _⟩ | hU
        · omega
        · exact Or.inr hU
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : 1 ≤ b := by omega
      have hmid_a : waypt e side 0 ∈ (midP e.1).toFinset := by simp only [waypt, ↓reduceDIte]; exact hr_in_mid side
      rcases hpos_in_XU b hb1 hb with hX | hU
      · exact (hmid_disj_XU _ (heq ▸ hmid_a)).1 hX
      · exact (hmid_disj_XU _ (heq ▸ hmid_a)).2 hU
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : 1 ≤ a := by omega
        have hmid_b : waypt e side 0 ∈ (midP e.1).toFinset := by simp only [waypt, ↓reduceDIte]; exact hr_in_mid side
        rcases hpos_in_XU a ha1 ha with hX | hU
        · exact (hmid_disj_XU _ (heq.symm ▸ hmid_b)).1 hX
        · exact (hmid_disj_XU _ (heq.symm ▸ hmid_b)).2 hU
      · -- Both `1 ≤ a, b ≤ j`!
        by_cases hpar : a % 2 = b % 2
        · -- Same parity: both in `allocX` or both in `allocU`, check `Sum.inl` vs `Sum.inr`!
          dsimp only [waypt] at heq
          simp only [ha0, hb0, ↓reduceDIte] at heq
          by_cases ha_lt : a < j <;> by_cases hb_lt : b < j
          · simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
            by_cases ha_odd : a % 2 = 1
            · have hb_odd : b % 2 = 1 := hpar.symm.trans ha_odd
              simp only [ha_odd, hb_odd, ↓reduceIte] at heq
              have hpair := Sum.inr.inj (hallocX_inj heq)
              have hval : (⟨a - 1, by omega⟩ : Fin (j - 1)).1 = (⟨b - 1, by omega⟩ : Fin (j - 1)).1 :=
                congrArg (fun x => x.2.2.1) hpair
              dsimp only at hval
              omega
            · have hb_not : b % 2 ≠ 1 := by omega
              simp only [ha_odd, hb_not, ↓reduceIte] at heq
              have hpair := Sum.inr.inj (hallocU_inj heq)
              have hval : (⟨a - 1, by omega⟩ : Fin (j - 1)).1 = (⟨b - 1, by omega⟩ : Fin (j - 1)).1 :=
                congrArg (fun x => x.2.2.1) hpair
              dsimp only at hval
              omega
          · have hbj : b = j := by omega
            simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
            by_cases ha_odd : a % 2 = 1
            · have hj_odd : j % 2 = 1 := by omega
              simp only [ha_odd, ↓reduceIte] at heq
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, branch, hj_odd] at heq
              · exact absurd (hallocX_inj heq) (by simp)
              · exact absurd (hallocX_inj heq) (by simp)
            · have hj_not : j % 2 ≠ 1 := by omega
              simp only [ha_odd, ↓reduceIte] at heq
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, branch, hj_not] at heq
              · exact absurd (hallocU_inj heq) (by simp)
              · exact absurd (hallocU_inj heq) (by simp)
          · have haj : a = j := by omega
            simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
            by_cases hb_odd : b % 2 = 1
            · have hj_odd : j % 2 = 1 := by omega
              simp only [hb_odd, ↓reduceIte] at heq
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, branch, hj_odd] at heq
              · exact absurd (hallocX_inj heq) (by simp)
              · exact absurd (hallocX_inj heq) (by simp)
            · have hj_not : j % 2 ≠ 1 := by omega
              simp only [hb_odd, ↓reduceIte] at heq
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, branch, hj_not] at heq
              · exact absurd (hallocU_inj heq) (by simp)
              · exact absurd (hallocU_inj heq) (by simp)
          · omega
        · -- Opposite parity: one in `X_fin`, one in `U`, contradicting `Disjoint X_fin U`!
          by_cases ha_odd : a % 2 = 1
          · have hb_ev : b % 2 = 0 := by omega
            have hX := hwaypt_odd e side a ha ha_odd
            rcases hwaypt_even e side b hb hb_ev with ⟨h0, _⟩ | hU
            · exact absurd h0 hb0
            · exact Finset.disjoint_left.mp hdisjXU hX (heq ▸ hU)
          · have ha_ev : a % 2 = 0 := by omega
            have hb_odd : b % 2 = 1 := by omega
            have hX := hwaypt_odd e side b hb hb_odd
            rcases hwaypt_even e side a ha ha_ev with ⟨h0, _⟩ | hU
            · exact absurd h0 ha0
            · exact Finset.disjoint_left.mp hdisjXU hX (heq.symm ▸ hU)
  -- For each `e : E`, build the left chain `L_e` (`r1 e → branch e.1.1`) and right chain `R_e` (`r2 e → branch e.1.2`),
  -- then stitch `L_e.reverse ++ (midP e).tail ++ R_e.tail`!
  have hedge_path : ∀ (e : {p : Fin t × Fin t // p ∈ E}),
      ∃ P : List (Fin n),
        IsPathBetween G (2 * k) (branch e.1.1) (branch e.1.2) P ∧
        (∀ x ∈ internalVerts P,
          x ∈ (midP e.1).toFinset ∨
          (∃ (side : Bool) (s : Fin (j - 1)), x = waypt e side (s.1 + 1)) ∨
          (∃ (side : Bool) (s : Fin j), x ∈ internalVerts (seg (e, side, s)))) := by
    intro e
    have heLt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have hchain_mk : ∀ side : Bool,
        ∃ C : List (Fin n),
          IsPathBetween G (j * ℓ) (waypt e side 0) (waypt e side j) C ∧
          (∀ x ∈ C, (∃ a ≤ j, x = waypt e side a) ∨ ∃ s : Fin j, x ∈ internalVerts (seg (e, side, s))) := by
      intro side
      obtain ⟨C, hCbtw, hCmem⟩ := chain_paths j (waypt e side)
        (fun s => if hs : s < j then seg (e, side, ⟨s, hs⟩) else [])
        (fun a ha b hb => hwaypt_inj_side e side a b ha hb)
        (fun s hs => by simp only [hs, ↓reduceDIte]; exact hsegPath (e, side, ⟨s, hs⟩) (Finset.mem_univ _))
        (fun s hs a ha => by
          simp only [hs, ↓reduceDIte]
          exact Finset.disjoint_right.mp (hsegSkel (e, side, ⟨s, hs⟩) (Finset.mem_univ _))
            (hwaypt_in_Skel e side a ha))
        (fun s₁ h1 s₂ h2 hne => by
          simp only [h1, h2, ↓reduceDIte]
          exact hsegDisj (e, side, ⟨s₁, h1⟩) (Finset.mem_univ _) (e, side, ⟨s₂, h2⟩) (Finset.mem_univ _)
            (fun h => hne (by simpa using congrArg (fun x => x.2.2.1) h)))
      refine ⟨C, hCbtw, fun x hx => ?_⟩
      rcases hCmem x hx with h1 | ⟨s, hs, h2⟩
      · exact Or.inl h1
      · simp only [hs, ↓reduceDIte] at h2; exact Or.inr ⟨⟨s, hs⟩, h2⟩
    obtain ⟨L_e, hLbtw, hLmem⟩ := hchain_mk false
    obtain ⟨R_e, hRbtw, hRmem⟩ := hchain_mk true
    have hL0 : waypt e false 0 = r1 e.1 := by simp [waypt]
    have hLj : waypt e false j = branch e.1.1 := by
      have : j ≠ 0 := by omega
      simp [waypt, this]
    have hR0 : waypt e true 0 = r2 e.1 := by simp [waypt]
    have hRj : waypt e true j = branch e.1.2 := by
      have : j ≠ 0 := by omega
      simp [waypt, this]
    rw [hL0, hLj] at hLbtw
    rw [hR0, hRj] at hRbtw
    have hLrev : IsPathBetween G (j * ℓ) (branch e.1.1) (r1 e.1) L_e.reverse := isPathBetween_reverse hLbtw
    have hMbtw : IsPathBetween G (2 * i) (r1 e.1) (r2 e.1) (midP e.1) := hmidPath e.1.1 e.1.2 heLt
    -- Disjointness of `L_e.reverse` and `(midP e.1).tail`:
    have hdisj_LM : ∀ x ∈ L_e.reverse, x ∉ (midP e.1).tail := by
      intro x hxL hxM
      rw [List.mem_reverse] at hxL
      have hx_mid : x ∈ (midP e.1).toFinset := List.mem_toFinset.mpr (List.mem_of_mem_tail hxM)
      have hx_ne_r1 : x ≠ r1 e.1 := by
        rcases hMbtw with ⟨⟨hnodup, hne, _⟩, _, _, h0, _⟩
        cases hM : midP e.1 with
        | nil => exact absurd hM hne
        | cons a tl =>
          have ha : a = r1 e.1 := by simpa [hM] using h0
          rw [hM, List.tail_cons] at hxM
          rw [hM, List.nodup_cons] at hnodup
          intro h
          rw [h, ← ha] at hxM
          exact hnodup.1 hxM
      rcases hLmem x hxL with ⟨a, ha, rfl⟩ | ⟨s, hxs⟩
      · by_cases ha0 : a = 0
        · subst ha0; exact hx_ne_r1 hL0
        · by_cases ha_odd : a % 2 = 1
          · exact Finset.disjoint_left.mp (hdisjXmid e.1 heLt) (hwaypt_odd e false a ha ha_odd) hx_mid
          · rcases hwaypt_even e false a ha (by omega) with ⟨h0, _⟩ | hU
            · exact absurd h0 ha0
            · exact Finset.disjoint_left.mp (hdisjUmid e.1 heLt) hU hx_mid
      · exact Finset.disjoint_left.mp (hsegSkel (e, false, s) (Finset.mem_univ _)) hxs
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.1, e.2, hx_mid⟩)))
    have hLM := isPathBetween_append_tail hLrev hMbtw hdisj_LM
    -- Disjointness of `L_e.reverse ++ (midP e.1).tail` and `R_e.tail`:
    have hdisj_LMR : ∀ x ∈ L_e.reverse ++ (midP e.1).tail, x ∉ R_e.tail := by
      intro x hxLM hxR
      have hxR_ne0 : x ≠ r2 e.1 := by
        rcases hRbtw with ⟨⟨hnodup, hne, _⟩, _, _, h0, _⟩
        cases hR : R_e with
        | nil => exact absurd hR hne
        | cons a tl =>
          have ha : a = r2 e.1 := by simpa [hR] using h0
          rw [hR, List.tail_cons] at hxR
          rw [hR, List.nodup_cons] at hnodup
          intro h
          rw [h, ← ha] at hxR
          exact hnodup.1 hxR
      have hxR_cases : (∃ b, 1 ≤ b ∧ b ≤ j ∧ x = waypt e true b) ∨
          (∃ s : Fin j, x ∈ internalVerts (seg (e, true, s))) := by
        rcases hRmem x (List.mem_of_mem_tail hxR) with ⟨b, hb, rfl⟩ | ⟨s, hxs⟩
        · by_cases hb0 : b = 0
          · subst hb0; exact absurd hR0 hxR_ne0
          · exact Or.inl ⟨b, by omega, hb, rfl⟩
        · exact Or.inr ⟨s, hxs⟩
      rw [List.mem_append] at hxLM
      rcases hxLM with hxL | hxM
      · rw [List.mem_reverse] at hxL
        rcases hLmem x hxL with ⟨a, ha, rfl⟩ | ⟨s1, hxs1⟩
        · rcases hxR_cases with ⟨b, hb1, hbj, heq⟩ | ⟨s2, hxs2⟩
          · -- Compare `waypt e false a` with `waypt e true b` (`b ≥ 1`):
            by_cases ha0 : a = 0
            · subst ha0
              have hm : waypt e false 0 ∈ (midP e.1).toFinset := by
                rcases hMbtw with ⟨_, _, _, h0, _⟩
                rw [hL0, ← h0]; exact List.mem_toFinset.mpr (List.getElem_mem _)
              by_cases hb_odd : b % 2 = 1
              · exact Finset.disjoint_left.mp (hdisjXmid e.1 heLt) (hwaypt_odd e true b hbj hb_odd) (heq ▸ hm)
              · rcases hwaypt_even e true b hbj (by omega) with ⟨h0, _⟩ | hU
                · omega
                · exact Finset.disjoint_left.mp (hdisjUmid e.1 heLt) hU (heq ▸ hm)
            · -- Both `a ≥ 1, b ≥ 1`, different sides (`false ≠ true`) or different branch endpoints (`e.1.1 ≠ e.1.2`)!
              by_cases hpar : a % 2 = b % 2
              · dsimp only [waypt] at heq
                have hb0 : b ≠ 0 := by omega
                simp only [ha0, hb0, ↓reduceDIte] at heq
                by_cases ha_lt : a < j <;> by_cases hb_lt : b < j
                · simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
                  by_cases ha_odd : a % 2 = 1
                  · have hb_odd : b % 2 = 1 := hpar.symm.trans ha_odd
                    simp only [ha_odd, hb_odd, ↓reduceIte] at heq
                    have := congrArg (fun q => q.2.1) (Sum.inr.inj (hallocX_inj heq))
                    simp at this
                  · have hb_not : b % 2 ≠ 1 := by omega
                    simp only [ha_odd, hb_not, ↓reduceIte] at heq
                    have := congrArg (fun q => q.2.1) (Sum.inr.inj (hallocU_inj heq))
                    simp at this
                · have hbj' : b = j := by omega
                  simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
                  by_cases ha_odd : a % 2 = 1
                  · have hj_odd : j % 2 = 1 := by omega
                    simp only [ha_odd, ↓reduceIte, branch, hj_odd] at heq
                    exact absurd (hallocX_inj heq) (by simp)
                  · have hj_not : j % 2 ≠ 1 := by omega
                    simp only [ha_odd, ↓reduceIte, branch, hj_not] at heq
                    exact absurd (hallocU_inj heq) (by simp)
                · have haj' : a = j := by omega
                  simp only [ha_lt, hb_lt, ↓reduceDIte] at heq
                  by_cases hb_odd : b % 2 = 1
                  · have hj_odd : j % 2 = 1 := by omega
                    simp only [hb_odd, ↓reduceIte, branch, hj_odd] at heq
                    exact absurd (hallocX_inj heq) (by simp)
                  · have hj_not : j % 2 ≠ 1 := by omega
                    simp only [hb_odd, ↓reduceIte, branch, hj_not] at heq
                    exact absurd (hallocU_inj heq) (by simp)
                · simp only [ha_lt, hb_lt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at heq
                  exact ne_of_lt heLt (hbranch_inj heq)
              · by_cases ha_odd : a % 2 = 1
                · rcases hwaypt_even e true b hbj (by omega) with ⟨h0, _⟩ | hU
                  · omega
                  · exact Finset.disjoint_left.mp hdisjXU (hwaypt_odd e false a ha ha_odd) (heq ▸ hU)
                · rcases hwaypt_even e false a ha (by omega) with ⟨h0, _⟩ | hU
                  · exact absurd h0 ha0
                  · exact Finset.disjoint_left.mp hdisjXU (hwaypt_odd e true b hbj (by omega)) (heq.symm ▸ hU)
          · exact Finset.disjoint_left.mp (hsegSkel (e, true, s2) (Finset.mem_univ _)) hxs2
              (hwaypt_in_Skel e false a ha)
        · rcases hxR_cases with ⟨b, _, hbj, rfl⟩ | ⟨s2, hxs2⟩
          · exact Finset.disjoint_left.mp (hsegSkel (e, false, s1) (Finset.mem_univ _)) hxs1
              (hwaypt_in_Skel e true b hbj)
          · exact Finset.disjoint_left.mp
              (hsegDisj (e, false, s1) (Finset.mem_univ _) (e, true, s2) (Finset.mem_univ _)
                (fun h => by have := congrArg (fun q => q.2.1) h; simp at this))
              hxs1 hxs2
      · have hx_mid : x ∈ (midP e.1).toFinset := List.mem_toFinset.mpr (List.mem_of_mem_tail hxM)
        rcases hxR_cases with ⟨b, hb1, hbj, rfl⟩ | ⟨s2, hxs2⟩
        · by_cases hb_odd : b % 2 = 1
          · exact Finset.disjoint_left.mp (hdisjXmid e.1 heLt) (hwaypt_odd e true b hbj hb_odd) hx_mid
          · rcases hwaypt_even e true b hbj (by omega) with ⟨h0, _⟩ | hU
            · omega
            · exact Finset.disjoint_left.mp (hdisjUmid e.1 heLt) hU hx_mid
        · exact Finset.disjoint_left.mp (hsegSkel (e, true, s2) (Finset.mem_univ _)) hxs2
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.1, e.2, hx_mid⟩)))
    have hFull := isPathBetween_append_tail hLM hRbtw hdisj_LMR
    have h2k : j * ℓ + 2 * i + j * ℓ = 2 * k := by omega
    rw [h2k] at hFull
    refine ⟨(L_e.reverse ++ (midP e.1).tail) ++ R_e.tail, hFull, fun x hx => ?_⟩
    -- Any internal vertex of `P` is in `P` and NOT equal to `branch e.1.1` or `branch e.1.2`!
    have hx_ne1 : x ≠ branch e.1.1 := by
      rcases hFull with ⟨⟨hnodup, hne, _⟩, _, _, h0, _⟩
      rw [mem_internalVerts_iff] at hx
      rcases hx with ⟨idx, hidx, hidx0, _, rfl⟩
      rw [← h0]
      exact fun h => by
        have := (List.Nodup.getElem_inj_iff hnodup).mp h
        omega
    have hx_ne2 : x ≠ branch e.1.2 := by
      rcases hFull with ⟨⟨hnodup, hne, _⟩, _, _, _, hlast⟩
      rw [mem_internalVerts_iff] at hx
      rcases hx with ⟨idx, hidx, _, hidxLast, rfl⟩
      rw [← hlast, List.getLast_eq_getElem hne]
      exact fun h => by
        have := (List.Nodup.getElem_inj_iff hnodup).mp h
        omega
    have hx_in : x ∈ (L_e.reverse ++ (midP e.1).tail) ++ R_e.tail := by
      rw [mem_internalVerts_iff] at hx
      rcases hx with ⟨idx, hidx, _, _, rfl⟩
      exact List.getElem_mem hidx
    rw [List.mem_append, List.mem_append] at hx_in
    rcases hx_in with (hxL | hxM) | hxR
    · rw [List.mem_reverse] at hxL
      rcases hLmem x hxL with ⟨a, ha, rfl⟩ | ⟨s, hxs⟩
      · by_cases ha0 : a = 0
        · subst ha0; left
          rcases hMbtw with ⟨_, _, _, h0, _⟩
          rw [hL0, ← h0]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · by_cases ha_lt : a < j
          · right; left; refine ⟨false, ⟨a - 1, by omega⟩, ?_⟩; congr 1; dsimp only; omega
          · have : a = j := by omega
            subst this; exact absurd hLj hx_ne1
      · exact Or.inr (Or.inr ⟨false, s, hxs⟩)
    · exact Or.inl (List.mem_toFinset.mpr (List.mem_of_mem_tail hxM))
    · rcases hRmem x (List.mem_of_mem_tail hxR) with ⟨b, hb, rfl⟩ | ⟨s, hxs⟩
      · by_cases hb0 : b = 0
        · subst hb0; left
          rcases hMbtw with ⟨_, _, hne, _, hlast⟩
          rw [hR0, ← hlast]; exact List.mem_toFinset.mpr (List.getLast_mem hne)
        · by_cases hb_lt : b < j
          · right; left; refine ⟨true, ⟨b - 1, by omega⟩, ?_⟩; congr 1; dsimp only; omega
          · have : b = j := by omega
            subst this; exact absurd hRj hx_ne2
      · exact Or.inr (Or.inr ⟨true, s, hxs⟩)
  choose edgeP hedgeP_btw hedgeP_int using hedge_path
  refine ⟨branch, fun a b hab => edgeP ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
    hbranch_inj, fun a b hab => hedgeP_btw ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, ?_, ?_⟩
  · -- Branch vertices avoid internal vertices of every edge path:
    intro a b hab c hc
    let e : {p : Fin t × Fin t // p ∈ E} := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    rcases hedgeP_int e (branch c) hc with hmid | ⟨side, s, heq⟩ | ⟨side, s, hseg⟩
    · dsimp only [branch] at hmid
      split_ifs at hmid
      · exact Finset.disjoint_left.mp (hdisjXmid e.1 hab) (hallocX_mem _) hmid
      · exact Finset.disjoint_left.mp (hdisjUmid e.1 hab) (hallocU_mem _) hmid
    · dsimp only [waypt] at heq
      have h1 : s.1 + 1 ≠ 0 := by omega
      have h2 : s.1 + 1 < j := by omega
      simp only [h1, h2, ↓reduceDIte] at heq
      dsimp only [branch] at heq
      split_ifs at heq with hj_odd hs_odd
      · exact absurd (hallocX_inj heq) (by simp)
      · exact Finset.disjoint_left.mp hdisjXU (hallocX_mem _) (heq ▸ hallocU_mem _)
      · exact Finset.disjoint_left.mp hdisjXU (heq ▸ hallocX_mem _) (hallocU_mem _)
      · exact absurd (hallocU_inj heq) (by simp)
    · exact Finset.disjoint_left.mp (hsegSkel (e, side, s) (Finset.mem_univ _)) hseg
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)))
  · -- Distinct edge paths have disjoint internal vertices:
    intro i₁ j₁ i₂ j₂ h₁ h₂ hne
    let e₁ : {p : Fin t × Fin t // p ∈ E} := ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
    let e₂ : {p : Fin t × Fin t // p ∈ E} := ⟨(i₂, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩
    have he12 : e₁ ≠ e₂ := fun h => hne (congrArg Subtype.val h)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hedgeP_int e₁ x hx1 with hm1 | ⟨sd1, s1, rfl⟩ | ⟨sd1, s1, hsg1⟩
    · rcases hedgeP_int e₂ x hx2 with hm2 | ⟨sd2, s2, heq⟩ | ⟨sd2, s2, hsg2⟩
      · exact Finset.disjoint_left.mp (hmidDisj e₁.1 e₂.1 h₁ h₂ hne) hm1 hm2
      · by_cases hodd : (s2.1 + 1) % 2 = 1
        · exact Finset.disjoint_left.mp (hdisjXmid e₁.1 h₁) (hwaypt_odd e₂ sd2 (s2.1 + 1) (by omega) hodd) (heq ▸ hm1)
        · rcases hwaypt_even e₂ sd2 (s2.1 + 1) (by omega) (by omega) with ⟨h0, _⟩ | hU
          · omega
          · exact Finset.disjoint_left.mp (hdisjUmid e₁.1 h₁) hU (heq ▸ hm1)
      · exact Finset.disjoint_left.mp (hsegSkel (e₂, sd2, s2) (Finset.mem_univ _)) hsg2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₁.1, e₁.2, hm1⟩)))
    · rcases hedgeP_int e₂ (waypt e₁ sd1 (s1.1 + 1)) hx2 with hm2 | ⟨sd2, s2, heq⟩ | ⟨sd2, s2, hsg2⟩
      · by_cases hodd : (s1.1 + 1) % 2 = 1
        · exact Finset.disjoint_left.mp (hdisjXmid e₂.1 h₂) (hwaypt_odd e₁ sd1 (s1.1 + 1) (by omega) hodd) hm2
        · rcases hwaypt_even e₁ sd1 (s1.1 + 1) (by omega) (by omega) with ⟨h0, _⟩ | hU
          · omega
          · exact Finset.disjoint_left.mp (hdisjUmid e₂.1 h₂) hU hm2
      · dsimp only [waypt] at heq
        have h1a : s1.1 + 1 ≠ 0 := by omega
        have h1b : s1.1 + 1 < j := by omega
        have h2a : s2.1 + 1 ≠ 0 := by omega
        have h2b : s2.1 + 1 < j := by omega
        simp only [h1a, h1b, h2a, h2b, ↓reduceDIte] at heq
        split_ifs at heq with ho1 ho2
        · exact he12 (congrArg (fun q => q.1) (Sum.inr.inj (hallocX_inj heq)))
        · exact Finset.disjoint_left.mp hdisjXU (hallocX_mem _) (heq ▸ hallocU_mem _)
        · exact Finset.disjoint_left.mp hdisjXU (heq ▸ hallocX_mem _) (hallocU_mem _)
        · exact he12 (congrArg (fun q => q.1) (Sum.inr.inj (hallocU_inj heq)))
      · exact Finset.disjoint_left.mp (hsegSkel (e₂, sd2, s2) (Finset.mem_univ _)) hsg2
          (hwaypt_in_Skel e₁ sd1 (s1.1 + 1) (by omega))
    · rcases hedgeP_int e₂ x hx2 with hm2 | ⟨sd2, s2, rfl⟩ | ⟨sd2, s2, hsg2⟩
      · exact Finset.disjoint_left.mp (hsegSkel (e₁, sd1, s1) (Finset.mem_univ _)) hsg1
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₂.1, e₂.2, hm2⟩)))
      · exact Finset.disjoint_left.mp (hsegSkel (e₁, sd1, s1) (Finset.mem_univ _)) hsg1
          (hwaypt_in_Skel e₂ sd2 (s2.1 + 1) (by omega))
      · exact Finset.disjoint_left.mp
          (hsegDisj (e₁, sd1, s1) (Finset.mem_univ _) (e₂, sd2, s2) (Finset.mem_univ _)
            (fun h => he12 (congrArg (fun q => q.1) h))) hsg1 hsg2

/-- All simple paths of `ℓ` edges in `G`. -/
noncomputable def allPaths {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) : Finset (List (Fin n)) :=
  Finset.univ.biUnion (fun x => pathsFrom G ℓ x)

lemma mem_allPaths_iff {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (P : List (Fin n)) :
    P ∈ allPaths G ℓ ↔ IsPath G P ∧ P.length = ℓ + 1 := by
  unfold allPaths
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_pathsFrom_iff]
  constructor
  · rintro ⟨_, h1, h2, _, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨P[0]'(List.length_pos_iff.mpr h1.2.1), h1, h2, h1.2.1, rfl⟩

/-- `P` is an `L`-good path of length `ℓ`. -/
def IsGoodPath {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (P : List (Fin n)) : Prop :=
  ∃ hne : P ≠ [], P ∈ goodPathsBetween G L ℓ (P[0]'(List.length_pos_iff.mpr hne)) (P.getLast hne)

/-- `P` is an `L`-admissible path of length `ℓ`. -/
def IsAdmPath {n : ℕ} (G : SimpleGraph (Fin n)) (L ℓ : ℕ) (P : List (Fin n)) : Prop :=
  ∃ hne : P ≠ [], P ∈ admPathsBetween G L ℓ (P[0]'(List.length_pos_iff.mpr hne)) (P.getLast hne)

lemma isGoodPath_one_of_mem_allPaths {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) {P : List (Fin n)}
    (hP : P ∈ allPaths G 1) : IsGoodPath G L 1 P := by
  rcases (mem_allPaths_iff G 1 P).mp hP with ⟨hpath, hlen⟩
  refine ⟨hpath.2.1, ?_⟩
  rw [goodPathsBetween, Finset.mem_filter, mem_pathsFrom_iff]
  exact ⟨⟨hpath, hlen, hpath.2.1, rfl⟩, hpath.2.1, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Janzer Lemma 3.4 (`lemma_3_4`):**
In a `K_t^(2k - 1)`-free `K`-almost-regular graph `G` with min degree `δ ≥ L ^ (20 * M * 5 ^ k)`
(where `M = t + t.choose 2 * (2 * k + 1) + 2` and `100 * k ^ 2 * (2 * M + 2) ≤ L`), for any
`2 ≤ ℓ ≤ k` and `v : Fin n`, the number of `L`-admissible, not `L`-good paths `P` of length `ℓ`
with `P[1] = v` is at most `2 * (K * δ) ^ ℓ / f(ℓ - 1, L)`. -/
private lemma lemma_3_4 {n t k ℓ K δ L : ℕ} {G : SimpleGraph (Fin n)}
    (ht2 : 2 ≤ t) (hk1 : 1 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) (hK1 : 1 ≤ K)
    (hreg : IsAlmostRegular G K δ)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (hL_big : 100 * k ^ 2 * (2 * (t + t.choose 2 * (2 * k + 1) + 2) + 2) ≤ L)
    (hδ_big : L ^ (20 * (t + t.choose 2 * (2 * k + 1) + 2) * 5 ^ k) ≤ δ)
    (v : Fin n) :
    fThresh (ℓ - 1) L *
      ((allPaths G ℓ).filter (fun P =>
        IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ ∃ h1 : 1 < P.length, P[1]'h1 = v)).card ≤
      2 * (K * δ) ^ ℓ := by
  set M := t + t.choose 2 * (2 * k + 1) + 2
  set F1 := fThresh (ℓ - 1) L
  set Δ := K * δ
  have hL_ge : 100 ≤ L := by
    have : 100 * 1 * 1 ≤ 100 * k ^ 2 * (2 * M + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by nlinarith)) (by omega)
    omega
  have hF1_ge_L : L ≤ F1 := by
    unfold F1 fThresh
    exact le_self_pow₀ (by omega) (by positivity)
  have hδ_pos : 1 ≤ δ := by
    have : 1 ≤ L ^ (20 * M * 5 ^ k) := Nat.one_le_pow _ _ (by omega)
    omega
  have hΔ_pos : 1 ≤ Δ := Nat.mul_pos hK1 hδ_pos
  have hΔ_max : ∀ u : Fin n, (Finset.univ.filter (fun w => G.Adj u w)).card ≤ Δ := fun u => (hreg u).2
  by_contra hgt
  push Not at hgt
  -- Step 1: Extract `X ⊆ N(v)` and `Y = reachSet G (ℓ - 1) v` with `|Y| ≤ Δ ^ (ℓ - 1)`, `δ ≤ F1 ^ 2 * |X|`,
  -- and every `x ∈ X` having `Δ ^ (ℓ - 1) ≤ F1 ^ 2 * |{y ∈ Y : bad(x, y)}|`.
  let BadV := (allPaths G ℓ).filter (fun P =>
    IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ ∃ h1 : 1 < P.length, P[1]'h1 = v)
  let Nv := Finset.univ.filter (fun x => G.Adj v x)
  let Y := reachSet G (ℓ - 1) v
  have hY_card : Y.card ≤ Δ ^ (ℓ - 1) := card_reachSet_le hΔ_max (ℓ - 1) v
  have hNv_ge : δ ≤ Nv.card := (hreg v).1
  have hNv_le : Nv.card ≤ Δ := (hreg v).2
  let badPairs := (Nv ×ˢ Y).filter (fun p => IsBadPair G L ℓ p.1 p.2)
  -- Each `(x, y) ∈ badPairs` accounts for at most `F1` paths in `BadV` (via `subpath P 1 ℓ ∈ good(ℓ - 1, v, y)`).
  have hBadV_le : BadV.card ≤ F1 * badPairs.card := by
    have hcover : BadV ⊆ badPairs.biUnion (fun p =>
        BadV.filter (fun P => ∃ hne : P ≠ [], P[0]'(List.length_pos_iff.mpr hne) = p.1 ∧ P.getLast hne = p.2)) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rcases hP with ⟨hPall, hAdm, hNotGood, h1, hP1⟩
      rcases (mem_allPaths_iff G ℓ P).mp hPall with ⟨hPpath, hPlen⟩
      have hPne := hPpath.2.1
      let x := P[0]'(List.length_pos_iff.mpr hPne)
      let y := P.getLast hPne
      have hxNv : x ∈ Nv := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hadj := hPpath.2.2 0 (by omega)
        rw [hP1] at hadj
        exact G.symm.symm _ _ hadj
      have hyY : y ∈ Y := by
        unfold Y reachSet
        refine Finset.mem_image.mpr ⟨subpath P 1 ℓ, ?_, ?_⟩
        · rw [mem_pathsFrom_iff]
          have hslen : (subpath P 1 ℓ).length = ℓ := by rw [subpath_length (by omega) (by omega)]; omega
          have hsne : subpath P 1 ℓ ≠ [] := fun h => by rw [h] at hslen; simp at hslen; omega
          refine ⟨isPath_subpath hPpath (by omega) (by omega), by omega, hsne, ?_⟩
          rw [subpath_getElem]; convert hP1 using 2
        · have hslen : (subpath P 1 ℓ).length = ℓ := by rw [subpath_length (by omega) (by omega)]; omega
          have hsne : subpath P 1 ℓ ≠ [] := fun h => by rw [h] at hslen; simp at hslen; omega
          rw [dite_eq_left hsne]
          rw [List.getLast_eq_getElem hsne, subpath_getElem]
          dsimp only [y]; rw [List.getLast_eq_getElem hPne]; congr 1; omega
      have hbadxy : IsBadPair G L ℓ x y := by
        refine ⟨hℓ2, ?_⟩
        rcases hAdm with ⟨_, hPadm⟩
        by_contra hle; push Not at hle
        apply hNotGood
        refine ⟨hPne, ?_⟩
        rw [goodPathsBetween_eq_ite G L ℓ hℓ2 x y]
        simp only [hle, ↓reduceIte]
        exact hPadm
      exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxNv, hyY⟩, hbadxy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hPall, hAdm, hNotGood, h1, hP1⟩, hPne, rfl, rfl⟩⟩
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ p ∈ badPairs, (BadV.filter (fun P =>
          ∃ hne : P ≠ [], P[0]'(List.length_pos_iff.mpr hne) = p.1 ∧ P.getLast hne = p.2)).card
          ≤ ∑ _p ∈ badPairs, F1 := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have hinj :
            (BadV.filter (fun P =>
              ∃ hne : P ≠ [], P[0]'(List.length_pos_iff.mpr hne) = p.1 ∧ P.getLast hne = p.2)).card ≤
            (goodPathsBetween G L (ℓ - 1) v p.2).card := by
          refine Finset.card_le_card_of_injOn (fun P => subpath P 1 ℓ) ?_ ?_
          · intro P hP
            rw [Finset.mem_coe, Finset.mem_filter] at hP
            rw [Finset.mem_coe]
            rcases hP with ⟨hPBad, hPne, hP0, hPlast⟩
            rw [Finset.mem_filter] at hPBad
            rcases hPBad with ⟨hPall, ⟨_, hPadm⟩, _, h1, hP1⟩
            have hPlen := ((mem_allPaths_iff G ℓ P).mp hPall).2
            obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
            rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
            have hsub := hPadm.2.2 1 (m + 2) (by omega) le_rfl (by omega)
            rcases hsub with ⟨ha, hb, hmem⟩
            have hPa : P[1]'ha = v := hP1
            have hPb : P[m + 2]'hb = p.2 := by
              rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
            rw [hPa, hPb] at hmem
            rw [← hℓeq] at hmem
            exact hmem
          · intro P₁ h1 P₂ h2 heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            have hlen1 := ((mem_allPaths_iff G ℓ P₁).mp (Finset.mem_filter.mp h1.1).1).2
            have hlen2 := ((mem_allPaths_iff G ℓ P₂).mp (Finset.mem_filter.mp h2.1).1).2
            rcases h1.2 with ⟨_, h01, _⟩
            rcases h2.2 with ⟨_, h02, _⟩
            refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
            by_cases ht0 : t = 0
            · subst ht0; exact h01.trans h02.symm
            · have htA : t - 1 < (subpath P₁ 1 ℓ).length := by rw [subpath_length (by omega) (by omega)]; omega
              have htA2 : t - 1 < (subpath P₂ 1 ℓ).length := by rw [← heq]; exact htA
              have h1' := subpath_getElem (P := P₁) (a := 1) (b := ℓ) htA
              have h2' := subpath_getElem (P := P₂) (a := 1) (b := ℓ) htA2
              have : (subpath P₁ 1 ℓ)[t - 1]'htA = (subpath P₂ 1 ℓ)[t - 1]'htA2 := by congr 1
              rw [h1', h2'] at this
              convert this using 2 <;> omega
        exact hinj.trans (card_goodPathsBetween_le G L (by omega) (ℓ - 1) (by omega) v p.2)
      _ = badPairs.card * F1 := by simp
      _ = F1 * badPairs.card := mul_comm _ _
  have hbadPairs_gt : 2 * Nv.card * Δ ^ (ℓ - 1) < F1 ^ 2 * badPairs.card := by
    have h1 : 2 * Nv.card * Δ ^ (ℓ - 1) ≤ 2 * Δ ^ ℓ := by
      have hΔpow : Δ ^ ℓ = Δ * Δ ^ (ℓ - 1) := by
        have : ℓ = (ℓ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hΔpow]
      calc
        2 * Nv.card * Δ ^ (ℓ - 1) ≤ 2 * Δ * Δ ^ (ℓ - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hNv_le)
        _ = 2 * (Δ * Δ ^ (ℓ - 1)) := by ring
    have h2 : F1 * BadV.card ≤ F1 ^ 2 * badPairs.card := by
      calc
        F1 * BadV.card ≤ F1 * (F1 * badPairs.card) := Nat.mul_le_mul_left F1 hBadV_le
        _ = F1 ^ 2 * badPairs.card := by ring
    dsimp only [BadV] at h2
    omega
  let X := Nv.filter (fun x => Δ ^ (ℓ - 1) ≤ F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card)
  have hX_lb : δ ≤ F1 ^ 2 * X.card := by
    have hsum : badPairs.card = ∑ x ∈ Nv, (Y.filter (fun y => IsBadPair G L ℓ x y)).card := by
      simp only [badPairs, Finset.card_filter, Finset.sum_product]
    have hsplit : ∑ x ∈ Nv, (Y.filter (fun y => IsBadPair G L ℓ x y)).card =
        ∑ x ∈ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card +
        ∑ x ∈ Nv \ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hrem : F1 ^ 2 * ∑ x ∈ Nv \ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card ≤ Nv.card * Δ ^ (ℓ - 1) := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ Nv \ X, F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card
            ≤ ∑ _x ∈ Nv \ X, Δ ^ (ℓ - 1) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hxNv : x ∈ Nv := (Finset.mem_sdiff.mp hx).1
          have hxNot : x ∉ X := (Finset.mem_sdiff.mp hx).2
          have hlt : F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card < Δ ^ (ℓ - 1) := by
            by_contra hge; push Not at hge
            exact hxNot (Finset.mem_filter.mpr ⟨hxNv, hge⟩)
          omega
        _ = (Nv \ X).card * Δ ^ (ℓ - 1) := by simp
        _ ≤ Nv.card * Δ ^ (ℓ - 1) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    have hXpart : Nv.card * Δ ^ (ℓ - 1) < F1 ^ 2 * ∑ x ∈ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card := by
      rw [hsum, hsplit, mul_add] at hbadPairs_gt
      have h2x : 2 * Nv.card * Δ ^ (ℓ - 1) = Nv.card * Δ ^ (ℓ - 1) + Nv.card * Δ ^ (ℓ - 1) := by ring
      omega
    have hXub : ∑ x ∈ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card ≤ X.card * Δ ^ (ℓ - 1) := by
      calc
        ∑ x ∈ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card
            ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))
        _ = X.card * Y.card := by simp
        _ ≤ X.card * Δ ^ (ℓ - 1) := Nat.mul_le_mul_left _ hY_card
    have hmul : Δ ^ (ℓ - 1) * Nv.card ≤ Δ ^ (ℓ - 1) * (F1 ^ 2 * X.card) := by
      calc
        Δ ^ (ℓ - 1) * Nv.card = Nv.card * Δ ^ (ℓ - 1) := mul_comm _ _
        _ ≤ F1 ^ 2 * ∑ x ∈ X, (Y.filter (fun y => IsBadPair G L ℓ x y)).card := le_of_lt hXpart
        _ ≤ F1 ^ 2 * (X.card * Δ ^ (ℓ - 1)) := Nat.mul_le_mul_left _ hXub
        _ = Δ ^ (ℓ - 1) * (F1 ^ 2 * X.card) := by ring
    exact hNv_ge.trans (Nat.le_of_mul_le_mul_left hmul (by positivity))
  have hXbad : ∀ x ∈ X, Δ ^ (ℓ - 1) ≤ F1 ^ 2 * (Y.filter (fun y => IsBadPair G L ℓ x y)).card :=
    fun x hx => (Finset.mem_filter.mp hx).2
  -- Step 2: Arithmetic bounds from `hδ_big` and `hL_big`!
  set Bstep := 32 * F1 ^ 4
  have hF1_pos : 0 < F1 := by omega
  have hBstep_pos : 0 < Bstep := by dsimp only [Bstep]; positivity
  have hBstep_le : Bstep ≤ F1 ^ 5 := by
    have h32 : 32 ≤ F1 := by omega
    calc
      32 * F1 ^ 4 ≤ F1 * F1 ^ 4 := Nat.mul_le_mul_right _ h32
      _ = F1 ^ 5 := by ring
  have hF1_le_Lk : F1 ≤ L ^ (5 ^ k) := by
    unfold F1 fThresh
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM_le_L : 2 * M + 2 ≤ L := by
    have : 1 * (2 * M + 2) ≤ 100 * k ^ 2 * (2 * M + 2) := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hM_ge_2 : 2 ≤ M := by omega
  have hE_le_M : t.choose 2 ≤ M := by
    have : t.choose 2 * 1 ≤ t.choose 2 * (2 * k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hX_huge : (4 * M) * Bstep ^ (t.choose 2 + M) ≤ X.card := by
    have h1 : F1 ^ 2 * ((4 * M) * Bstep ^ (t.choose 2 + M)) ≤ L ^ (20 * M * 5 ^ k) := by
      have h4M : 4 * M ≤ L ^ 2 := by
        have : 4 * M ≤ (2 * M + 2) * (2 * M + 2) := by nlinarith
        exact this.trans (by rw [sq]; exact Nat.mul_le_mul hM_le_L hM_le_L)
      have hBpow : Bstep ^ (t.choose 2 + M) ≤ L ^ (5 * (2 * M) * 5 ^ k) := by
        calc
          Bstep ^ (t.choose 2 + M) ≤ (F1 ^ 5) ^ (t.choose 2 + M) := Nat.pow_le_pow_left hBstep_le _
          _ ≤ (F1 ^ 5) ^ (2 * M) := Nat.pow_le_pow_right (Nat.one_le_pow 5 F1 (by omega)) (by omega)
          _ = F1 ^ (5 * (2 * M)) := (pow_mul F1 5 (2 * M)).symm
          _ ≤ (L ^ (5 ^ k)) ^ (5 * (2 * M)) := Nat.pow_le_pow_left hF1_le_Lk _
          _ = L ^ (5 ^ k * (5 * (2 * M))) := (pow_mul L _ _).symm
          _ = L ^ (5 * (2 * M) * 5 ^ k) := by congr 1; ring
      have hF1sq : F1 ^ 2 ≤ L ^ (2 * 5 ^ k) := by
        calc
          F1 ^ 2 ≤ (L ^ (5 ^ k)) ^ 2 := Nat.pow_le_pow_left hF1_le_Lk 2
          _ = L ^ (2 * 5 ^ k) := by rw [← pow_mul]; congr 1; ring
      calc
        F1 ^ 2 * ((4 * M) * Bstep ^ (t.choose 2 + M))
            ≤ L ^ (2 * 5 ^ k) * (L ^ 2 * L ^ (5 * (2 * M) * 5 ^ k)) :=
          Nat.mul_le_mul hF1sq (Nat.mul_le_mul h4M hBpow)
        _ = L ^ (2 * 5 ^ k + (2 + 5 * (2 * M) * 5 ^ k)) := by rw [← pow_add, ← pow_add]
        _ ≤ L ^ (20 * M * 5 ^ k) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have h5k : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
          have h2 : 2 ≤ 2 * 5 ^ k := Nat.mul_le_mul_left 2 h5k
          have h10 : 10 * M * 5 ^ k = 5 * (2 * M) * 5 ^ k := by ring
          have h20 : 20 * M * 5 ^ k = 10 * M * 5 ^ k + 10 * M * 5 ^ k := by ring
          have h4 : 4 * 5 ^ k ≤ 10 * M * 5 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
    have hmul : F1 ^ 2 * ((4 * M) * Bstep ^ (t.choose 2 + M)) ≤ F1 ^ 2 * X.card :=
      h1.trans (hδ_big.trans hX_lb)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < F1))
  have hZ_single_ok : ∀ Z : Finset (Fin n), Z.card ≤ 2 * M → 2 * F1 ^ 2 * Z.card ≤ Δ ^ (ℓ - 1) := by
    intro Z hZ
    have hZ_le_L : Z.card ≤ L := hZ.trans (by omega)
    have h1 : 2 * F1 ^ 2 * Z.card ≤ L ^ (20 * M * 5 ^ k) := by
      have hF1sq : F1 ^ 2 ≤ L ^ (2 * 5 ^ k) := by
        calc F1 ^ 2 ≤ (L ^ (5 ^ k)) ^ 2 := Nat.pow_le_pow_left hF1_le_Lk 2
          _ = L ^ (2 * 5 ^ k) := by rw [← pow_mul]; congr 1; ring
      calc
        2 * F1 ^ 2 * Z.card ≤ L * L ^ (2 * 5 ^ k) * L :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hF1sq) hZ_le_L
        _ = L ^ (1 + 2 * 5 ^ k + 1) := by rw [pow_add, pow_add, pow_one]
        _ ≤ L ^ (20 * M * 5 ^ k) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have h5k : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
          have h4 : 4 * 5 ^ k ≤ 20 * M * 5 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
    have h2 : δ ≤ Δ ^ (ℓ - 1) := by
      have hδΔ : δ ≤ Δ := by
        calc δ = 1 * δ := (one_mul δ).symm
          _ ≤ K * δ := Nat.mul_le_mul_right δ hK1
      exact hδΔ.trans (le_self_pow₀ hΔ_pos (by omega))
    exact h1.trans (hδ_big.trans h2)
  -- Step 3: Set `i, j` with `j ≥ 1` and `j * ℓ + i = k`, and extract `E` disjoint middle paths `midP e` of length `2 * i`!
  let i : ℕ := if ℓ = k then 0 else if k % ℓ = 0 then ℓ else k % ℓ
  let j : ℕ := (k - i) / ℓ
  have hi_le : i ≤ ℓ := by
    have hmod_lt : k % ℓ < ℓ := Nat.mod_lt k (by omega)
    dsimp only [i]; split_ifs <;> omega
  have hj1 : 1 ≤ j := by
    dsimp only [i, j]
    split_ifs with h1 h2
    · subst h1; simp [Nat.div_self (by omega : 0 < ℓ)]
    · have hdiv : ℓ ∣ k := Nat.dvd_of_mod_eq_zero h2
      rcases hdiv with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl <;> simp at hq <;> omega
      have : (ℓ * q - ℓ) / ℓ = q - 1 := by
        have hsub : ℓ * q - ℓ = ℓ * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      rw [hq, this]; omega
    · have hmod : k % ℓ < ℓ := Nat.mod_lt k (by omega)
      have hq : k = ℓ * (k / ℓ) + k % ℓ := (Nat.div_add_mod k ℓ).symm
      have hq1 : 1 ≤ k / ℓ := Nat.div_pos hℓk (by omega)
      have : (k - k % ℓ) / ℓ = k / ℓ := by
        have hsub : k - k % ℓ = ℓ * (k / ℓ) := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      rw [this]; exact hq1
  have hk_eq : j * ℓ + i = k := by
    dsimp only [i, j]
    split_ifs with h1 h2
    · subst h1; simp [Nat.div_self (by omega : 0 < ℓ)]
    · have hdiv : ℓ ∣ k := Nat.dvd_of_mod_eq_zero h2
      rcases hdiv with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl <;> simp at hq <;> omega
      have hsub : ℓ * q - ℓ = ℓ * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hq, hsub, Nat.mul_div_cancel_left _ (by omega)]
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left ℓ (by omega)), mul_comm]
    · have hq : k = ℓ * (k / ℓ) + k % ℓ := (Nat.div_add_mod k ℓ).symm
      have hsub : k - k % ℓ = ℓ * (k / ℓ) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ (by omega), mul_comm, ← hq]
  let E : Finset (Fin t × Fin t) := Finset.univ.filter (fun p => p.1 < p.2)
  have hEcard : E.card = t.choose 2 := by
    have hbij : E.card = ((Finset.univ : Finset (Fin t)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      · intro p₁ hp1 p₂ hp2 heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp1).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp2).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
        · exact Prod.ext h11 h22
        · exfalso; exact not_lt.mpr (le_of_lt (h12 ▸ h21 ▸ h1)) h2
        · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Iteratively build middle paths `midP` for every `S ⊆ E`:
  have hbuild_mid : ∀ S : Finset (Fin t × Fin t), S ⊆ E →
      ∃ (midP : Fin t × Fin t → List (Fin n)) (r1 r2 : Fin t × Fin t → Fin n) (X₁ : Finset (Fin n)),
        X₁ ⊆ X ∧
        (4 * M) * Bstep ^ (E.card - S.card + M) ≤ X₁.card ∧
        (∀ p ∈ S, IsPathBetween G (2 * i) (r1 p) (r2 p) (midP p)) ∧
        (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → Disjoint (midP p₁).toFinset (midP p₂).toFinset) ∧
        (∀ p ∈ S, Disjoint X₁ (midP p).toFinset) ∧
        (∀ x ∈ X₁, ∀ p ∈ S, IsBadPair G L ℓ x (r1 p) ∧ IsBadPair G L ℓ x (r2 p)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => [], fun _ => v, fun _ => v, X, subset_rfl, ?_, by simp, by simp, by simp, by simp⟩
      simp only [Finset.card_empty, Nat.sub_zero, hEcard]
      exact hX_huge
    | @insert p S' hpNot ih =>
      intro hsub
      have hS'sub : S' ⊆ E := Finset.Subset.trans (Finset.subset_insert p S') hsub
      obtain ⟨midP, r1, r2, X₁, hX1sub, hX1card, hPath, hDisjM, hDisjX, hBad⟩ := ih hS'sub
      have hS'lt : S'.card < E.card := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hpNot] at hle
        omega
      let Z := S'.biUnion (fun q => (midP q).toFinset)
      have hZ_card : Z.card ≤ M := by
        calc
          Z.card ≤ ∑ q ∈ S', (midP q).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ S', (2 * i + 1) := by
            refine Finset.sum_le_sum (fun q hq => (List.toFinset_card_le _).trans ?_)
            have := (hPath q hq).2.1; omega
          _ = S'.card * (2 * i + 1) := by simp
          _ ≤ t.choose 2 * (2 * k + 1) := by
            have h1 : S'.card ≤ t.choose 2 := by rw [← hEcard]; exact Finset.card_le_card hS'sub
            have h2 : 2 * i + 1 ≤ 2 * k + 1 := by omega
            exact Nat.mul_le_mul h1 h2
          _ ≤ M := by omega
      have hX1_ge_2M : 2 * M ≤ X₁.card := by
        have h1 : 1 ≤ Bstep ^ (E.card - S'.card + M) := Nat.one_le_pow _ _ hBstep_pos
        have h2 : 4 * M * 1 ≤ 4 * M * Bstep ^ (E.card - S'.card + M) := Nat.mul_le_mul_left _ h1
        omega
      have hexp_eq : E.card - S'.card + M = (E.card - (insert p S').card + M) + 1 := by
        rw [Finset.card_insert_of_notMem hpNot]; omega
      by_cases hi0 : i = 0
      · -- `i = 0` (`ℓ = k`): pick a single vertex `u ∈ Y \ Z` via `lemma_3_3_single`, set `midP p = [u]`!
        have hX1ne : X₁.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, X₂, huYZ, hX2sub, hX2lb, hX2bad⟩ := lemma_3_3_single hΔ_pos hX1ne hY_card
          (hZ_single_ok Z (by omega)) (fun x hx => hXbad x (hX1sub hx))
        let X₃ := X₂.erase u
        have hX3card : (4 * M) * Bstep ^ (E.card - (insert p S').card + M) ≤ X₃.card := by
          have h2F1_le : 2 * F1 ^ 2 ≤ Bstep / 2 := by
            dsimp only [Bstep]
            have : F1 ^ 2 ≤ F1 ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
            omega
          have hX2_ge : (4 * M) * Bstep ^ (E.card - (insert p S').card + M) * 2 ≤ X₂.card := by
            have hmul : (2 * F1 ^ 2) * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M) * 2) ≤
                (2 * F1 ^ 2) * X₂.card := by
              calc
                (2 * F1 ^ 2) * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M) * 2)
                    = (4 * M) * (Bstep ^ (E.card - (insert p S').card + M) * (4 * F1 ^ 2)) := by ring
                _ ≤ (4 * M) * (Bstep ^ (E.card - (insert p S').card + M) * Bstep) := by
                  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
                  dsimp only [Bstep]
                  have : F1 ^ 2 ≤ F1 ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
                  omega
                _ = (4 * M) * Bstep ^ ((E.card - (insert p S').card + M) + 1) := by rw [pow_succ]
                _ = (4 * M) * Bstep ^ (E.card - S'.card + M) := by rw [hexp_eq]
                _ ≤ X₁.card := hX1card
                _ ≤ 2 * F1 ^ 2 * X₂.card := hX2lb
            exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by norm_num) (pow_pos hF1_pos 2))
          have herase : X₂.card - 1 ≤ X₃.card := Finset.pred_card_le_card_erase
          have hpos : 1 ≤ (4 * M) * Bstep ^ (E.card - (insert p S').card + M) :=
            Nat.mul_le_mul (by omega : 1 ≤ 4 * M) (Nat.one_le_pow _ _ hBstep_pos)
          omega
        refine ⟨fun q => if q = p then [u] else midP q,
          fun q => if q = p then u else r1 q, fun q => if q = p then u else r2 q,
          X₃, (Finset.erase_subset u X₂).trans (hX2sub.trans hX1sub), hX3card, ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte, hi0, mul_zero]
            exact ⟨⟨by simp, by simp, fun a ha => by simp at ha⟩, by simp, by simp, rfl, rfl⟩
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]; exact hPath q hq
        · intro q₁ hq1 q₂ hq2 hne
          simp only [Finset.mem_insert] at hq1 hq2
          rcases hq1 with rfl | hq1 <;> rcases hq2 with rfl | hq2
          · exact absurd rfl hne
          · have h2 : q₂ ≠ q₁ := hne.symm
            simp only [↓reduceIte, h2, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.disjoint_singleton_left]
            intro hum
            exact (Finset.mem_sdiff.mp huYZ).2 (Finset.mem_biUnion.mpr ⟨q₂, hq2, hum⟩)
          · have h1 : q₁ ≠ q₂ := hne
            simp only [↓reduceIte, h1, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.disjoint_singleton_right]
            intro hum
            exact (Finset.mem_sdiff.mp huYZ).2 (Finset.mem_biUnion.mpr ⟨q₁, hq1, hum⟩)
          · have h1 : q₁ ≠ p := fun h => hpNot (h ▸ hq1)
            have h2 : q₂ ≠ p := fun h => hpNot (h ▸ hq2)
            simp only [h1, h2, ↓reduceIte]; exact hDisjM q₁ hq1 q₂ hq2 hne
        · intro q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.disjoint_singleton_right]
            exact Finset.notMem_erase u X₂
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]
            exact (hDisjX q hq).mono_left ((Finset.erase_subset u X₂).trans hX2sub)
        · intro x hx q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte]
            have hbx := hX2bad x (Finset.erase_subset u X₂ hx)
            exact ⟨hbx, hbx⟩
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]
            exact hBad x (hX2sub (Finset.erase_subset u X₂ hx)) q hq
      · -- `i ≥ 1`: apply `lemma_3_3` avoiding `Z`!
        have hi1 : 1 ≤ i := by omega
        have hX1Z_ge : X₁.card ≤ 2 * (X₁ \ Z).card := by
          have : X₁.card ≤ (X₁ \ Z).card + Z.card := by
            calc X₁.card ≤ ((X₁ \ Z) ∪ Z).card := Finset.card_le_card (fun x hx => by
                  by_cases h : x ∈ Z <;> simp [hx, h])
              _ ≤ (X₁ \ Z).card + Z.card := Finset.card_union_le _ _
          omega
        have hX1Z_ne : (X₁ \ Z).Nonempty := Finset.card_pos.mp (by omega)
        have hL_33 : 100 * ℓ ^ 2 * (Z.card + 1) ≤ F1 := by
          have h1 : ℓ ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hℓk 2
          have h2 : Z.card + 1 ≤ 2 * M + 2 := by omega
          have h3 : 100 * ℓ ^ 2 * (Z.card + 1) ≤ 100 * k ^ 2 * (2 * M + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2
          exact h3.trans (hL_big.trans hF1_ge_L)
        obtain ⟨Pnew, rn1, rn2, X₂, hPnew, hPnoZ, _, _, _, hX2sub, hX2lb, hX2bad⟩ :=
          lemma_3_3 hΔ_max hΔ_pos hℓ2 hi1 hi_le hX1Z_ne hY_card hL_33
            (fun x hx => hXbad x (hX1sub hx))
        -- Also remove `Pnew.toFinset` from `X₂` so `X₃` is disjoint from `Pnew`!
        let X₃ := X₂ \ Pnew.toFinset
        have hX3card : (4 * M) * Bstep ^ (E.card - (insert p S').card + M) ≤ X₃.card := by
          have hX2_ge : (4 * M) * Bstep ^ (E.card - (insert p S').card + M) ≤ X₂.card := by
            have hmul : Bstep * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M)) ≤ Bstep * X₂.card := by
              calc
                Bstep * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M))
                    = (4 * M) * Bstep ^ ((E.card - (insert p S').card + M) + 1) := by rw [pow_succ]; ring
                _ = (4 * M) * Bstep ^ (E.card - S'.card + M) := by rw [hexp_eq]
                _ ≤ X₁.card := hX1card
                _ ≤ 2 * (X₁ \ Z).card := hX1Z_ge
                _ ≤ 2 * (16 * F1 ^ 4 * X₂.card) := Nat.mul_le_mul_left 2 hX2lb
                _ = Bstep * X₂.card := by dsimp only [Bstep]; ring
            exact Nat.le_of_mul_le_mul_left hmul hBstep_pos
          -- `X₁` is already disjoint from `Z` (by `hDisjX`), so `X₁ \ Z = X₁`.
          have hX1Z_eq : X₁ \ Z = X₁ := by
            rw [Finset.sdiff_eq_self_iff_disjoint]
            rw [Finset.disjoint_right]
            intro w hwZ hwX1
            rcases Finset.mem_biUnion.mp hwZ with ⟨q, hqS', hwq⟩
            exact Finset.disjoint_left.mp (hDisjX q hqS') hwX1 hwq
          rw [hX1Z_eq] at hX2lb
          have hX2_double : 2 * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M)) ≤ X₂.card := by
            have hmul : (16 * F1 ^ 4) * (2 * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M))) ≤
                (16 * F1 ^ 4) * X₂.card := by
              calc
                (16 * F1 ^ 4) * (2 * ((4 * M) * Bstep ^ (E.card - (insert p S').card + M)))
                    = (4 * M) * (Bstep ^ (E.card - (insert p S').card + M) * Bstep) := by dsimp only [Bstep]; ring
                _ = (4 * M) * Bstep ^ (E.card - S'.card + M) := by rw [← pow_succ, hexp_eq]
                _ ≤ X₁.card := hX1card
                _ ≤ 16 * F1 ^ 4 * X₂.card := hX2lb
            exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by norm_num) (pow_pos hF1_pos 4))
          have hPcard : Pnew.toFinset.card ≤ M := by
            refine (List.toFinset_card_le _).trans ?_
            have hlen := hPnew.2.1
            have hc1 : 1 ≤ t.choose 2 := by
              have : Nat.choose 2 2 ≤ t.choose 2 := Nat.choose_le_choose 2 ht2
              omega
            have hmul : 1 * (2 * k + 1) ≤ t.choose 2 * (2 * k + 1) := Nat.mul_le_mul_right _ hc1
            omega
          have hsdiff : X₂.card ≤ X₃.card + Pnew.toFinset.card := by
            calc X₂.card ≤ (X₃ ∪ Pnew.toFinset).card := Finset.card_le_card (fun x hx => by
                  by_cases h : x ∈ Pnew.toFinset <;> simp [X₃, hx, h])
              _ ≤ X₃.card + Pnew.toFinset.card := Finset.card_union_le _ _
          have hpow1 : 1 ≤ Bstep ^ (E.card - (insert p S').card + M) := Nat.one_le_pow _ _ hBstep_pos
          have h4M_le : 4 * M ≤ (4 * M) * Bstep ^ (E.card - (insert p S').card + M) := by
            calc 4 * M = (4 * M) * 1 := (mul_one _).symm
              _ ≤ _ := Nat.mul_le_mul_left _ hpow1
          omega
        refine ⟨fun q => if q = p then Pnew else midP q,
          fun q => if q = p then rn1 else r1 q, fun q => if q = p then rn2 else r2 q,
          X₃, Finset.sdiff_subset.trans (hX2sub.trans (Finset.sdiff_subset.trans hX1sub)), hX3card,
          ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte]; exact hPnew
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]; exact hPath q hq
        · intro q₁ hq1 q₂ hq2 hne
          simp only [Finset.mem_insert] at hq1 hq2
          rcases hq1 with rfl | hq1 <;> rcases hq2 with rfl | hq2
          · exact absurd rfl hne
          · have h2 : q₂ ≠ q₁ := hne.symm
            simp only [↓reduceIte, h2, Finset.disjoint_left]
            intro w hw1 hw2
            exact hPnoZ w (List.mem_toFinset.mp hw1) (Finset.mem_biUnion.mpr ⟨q₂, hq2, hw2⟩)
          · have h1 : q₁ ≠ q₂ := hne
            simp only [↓reduceIte, h1, Finset.disjoint_right]
            intro w hw2 hw1
            exact hPnoZ w (List.mem_toFinset.mp hw2) (Finset.mem_biUnion.mpr ⟨q₁, hq1, hw1⟩)
          · have h1 : q₁ ≠ p := fun h => hpNot (h ▸ hq1)
            have h2 : q₂ ≠ p := fun h => hpNot (h ▸ hq2)
            simp only [h1, h2, ↓reduceIte]; exact hDisjM q₁ hq1 q₂ hq2 hne
        · intro q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte]; exact disjoint_sdiff_self_left
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]
            exact (hDisjX q hq).mono_left (Finset.sdiff_subset.trans (hX2sub.trans Finset.sdiff_subset))
        · intro x hx q hq
          simp only [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · simp only [↓reduceIte]; exact hX2bad x (Finset.mem_sdiff.mp hx).1
          · have hne : q ≠ p := fun h => hpNot (h ▸ hq)
            simp only [hne, ↓reduceIte]
            exact hBad x (Finset.sdiff_subset (hX2sub (Finset.mem_sdiff.mp hx).1)) q hq
  obtain ⟨midP, r1, r2, X₁, hX1sub, hX1card, hmidPath, hmidDisj, hDisjX1, hBad1⟩ := hbuild_mid E subset_rfl
  simp only [Nat.sub_self, zero_add] at hX1card
  -- Step 4: Iteratively extract `M` vertices `U ⊆ Y \ midVerts` via `lemma_3_3_single`!
  let midVerts := E.biUnion (fun q => (midP q).toFinset)
  have hmidVerts_card : midVerts.card ≤ M := by
    calc
      midVerts.card ≤ ∑ q ∈ E, (midP q).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ E, (2 * i + 1) := by
        refine Finset.sum_le_sum (fun q hq => (List.toFinset_card_le _).trans ?_)
        have := (hmidPath q hq).2.1; omega
      _ = t.choose 2 * (2 * i + 1) := by rw [Finset.sum_const, smul_eq_mul, hEcard]
      _ ≤ t.choose 2 * (2 * k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ M := by omega
  have hbuild_U : ∀ m ≤ M,
      ∃ (U X₂ : Finset (Fin n)),
        U.card = m ∧ Disjoint U midVerts ∧ X₂ ⊆ X₁ ∧
        (4 * M) * Bstep ^ (M - m) ≤ X₂.card ∧
        (∀ x ∈ X₂, ∀ u ∈ U, IsBadPair G L ℓ x u) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, X₁, rfl, Finset.disjoint_empty_left _, subset_rfl, by simpa using hX1card, by simp⟩
    | succ m' ih =>
      intro hm
      obtain ⟨U, X₂, hUcard, hUmid, hX2sub, hX2card, hUbad⟩ := ih (by omega)
      have hX2ne : X₂.Nonempty := by
        have h1 : 1 ≤ Bstep ^ (M - m') := Nat.one_le_pow _ _ hBstep_pos
        have h2 : 4 * M * 1 ≤ 4 * M * Bstep ^ (M - m') := Nat.mul_le_mul_left _ h1
        exact Finset.card_pos.mp (by omega)
      let Z := midVerts ∪ U
      have hZcard : Z.card ≤ 2 * M := by
        exact (Finset.card_union_le _ _).trans (by omega)
      obtain ⟨u, X₃, huYZ, hX3sub, hX3lb, hX3bad⟩ := lemma_3_3_single hΔ_pos hX2ne hY_card
        (hZ_single_ok Z hZcard) (fun x hx => hXbad x (hX1sub (hX2sub hx)))
      have huNotU : u ∉ U := fun h => (Finset.mem_sdiff.mp huYZ).2 (Finset.mem_union_right _ h)
      have huNotMid : u ∉ midVerts := fun h => (Finset.mem_sdiff.mp huYZ).2 (Finset.mem_union_left _ h)
      have hX3card : (4 * M) * Bstep ^ (M - (m' + 1)) ≤ X₃.card := by
        have hexp : M - m' = (M - (m' + 1)) + 1 := by omega
        have hmul : (2 * F1 ^ 2) * ((4 * M) * Bstep ^ (M - (m' + 1))) ≤ (2 * F1 ^ 2) * X₃.card := by
          calc
            (2 * F1 ^ 2) * ((4 * M) * Bstep ^ (M - (m' + 1)))
                = (4 * M) * (Bstep ^ (M - (m' + 1)) * (2 * F1 ^ 2)) := by ring
            _ ≤ (4 * M) * (Bstep ^ (M - (m' + 1)) * Bstep) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
              dsimp only [Bstep]
              have : F1 ^ 2 ≤ F1 ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
              omega
            _ = (4 * M) * Bstep ^ (M - m') := by rw [← pow_succ, hexp]
            _ ≤ X₂.card := hX2card
            _ ≤ 2 * F1 ^ 2 * X₃.card := hX3lb
        exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by norm_num) (pow_pos hF1_pos 2))
      refine ⟨insert u U, X₃, by rw [Finset.card_insert_of_notMem huNotU, hUcard],
        Finset.disjoint_insert_left.mpr ⟨huNotMid, hUmid⟩, hX3sub.trans hX2sub, hX3card, ?_⟩
      intro x hx w hw
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hX3bad x hx
      · exact hUbad x (hX3sub hx) w hw
  obtain ⟨U, X₂, hUcard, hUmid, hX2sub, hX2card, hUbad⟩ := hbuild_U M le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hX2card
  let X_fin := X₂ \ U
  have hXfin_card : M ≤ X_fin.card := by
    have hs : X₂.card ≤ X_fin.card + U.card := by
      calc X₂.card ≤ (X_fin ∪ U).card := Finset.card_le_card (fun x hx => by by_cases h : x ∈ U <;> simp [X_fin, hx, h])
        _ ≤ X_fin.card + U.card := Finset.card_union_le _ _
    omega
  -- Step 5: Assemble `HasBalancedSubdivision G t (2 * k)` and contradict `hfree`!
  have hk_lt_L : k < L := by
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h2 : 2 * k ^ 2 * 1 ≤ 100 * k ^ 2 * (2 * M + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (by omega)
    omega
  apply hfree
  exact build_subdivision_from_bad_skeleton hℓ2 hj1 hk_eq (by omega) (by omega)
    midP r1 r2
    (fun a b hab => hmidPath (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩))
    (fun p₁ p₂ h₁ h₂ hne => hmidDisj p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
      p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩) hne)
    hXfin_card (by omega) disjoint_sdiff_self_left
    (fun p hp => (hDisjX1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).mono_left
      (Finset.sdiff_subset.trans hX2sub))
    (fun p hp => hUmid.mono_right
      (Finset.subset_biUnion_of_mem (fun q => (midP q).toFinset)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
    (fun x hx u hu => hUbad x (Finset.mem_sdiff.mp hx).1 u hu)
    (fun x hx p hp => hBad1 x (hX2sub (Finset.mem_sdiff.mp hx).1) p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

/-- **Janzer Corollary 3.5 (`cor_3_5`):**
Sum `lemma_3_4` over all `v : Fin n` to bound the total number of `L`-admissible, not `L`-good
paths of length `ℓ` (`2 ≤ ℓ ≤ k`) by `2 * n * (K * δ) ^ ℓ / f(ℓ - 1, L)`. -/
private lemma cor_3_5 {n t k ℓ K δ L : ℕ} {G : SimpleGraph (Fin n)}
    (ht2 : 2 ≤ t) (hk1 : 1 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) (hK1 : 1 ≤ K)
    (hreg : IsAlmostRegular G K δ)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (hL_big : 100 * k ^ 2 * (2 * (t + t.choose 2 * (2 * k + 1) + 2) + 2) ≤ L)
    (hδ_big : L ^ (20 * (t + t.choose 2 * (2 * k + 1) + 2) * 5 ^ k) ≤ δ) :
    fThresh (ℓ - 1) L *
      ((allPaths G ℓ).filter (fun P => IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P)).card ≤
      2 * n * (K * δ) ^ ℓ := by
  have hcover :
      (allPaths G ℓ).filter (fun P => IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P) ⊆
      Finset.univ.biUnion (fun v : Fin n =>
        (allPaths G ℓ).filter (fun P =>
          IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ ∃ h1 : 1 < P.length, P[1]'h1 = v)) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    have hPlen := ((mem_allPaths_iff G ℓ P).mp hP.1).2
    have h1 : 1 < P.length := by omega
    exact Finset.mem_biUnion.mpr ⟨P[1]'h1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hP.1, hP.2.1, hP.2.2, h1, rfl⟩⟩
  calc
    fThresh (ℓ - 1) L *
        ((allPaths G ℓ).filter (fun P => IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P)).card
        ≤ fThresh (ℓ - 1) L * ∑ v : Fin n,
            ((allPaths G ℓ).filter (fun P =>
              IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ ∃ h1 : 1 < P.length, P[1]'h1 = v)).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ v : Fin n, fThresh (ℓ - 1) L *
          ((allPaths G ℓ).filter (fun P =>
            IsAdmPath G L ℓ P ∧ ¬ IsGoodPath G L ℓ P ∧ ∃ h1 : 1 < P.length, P[1]'h1 = v)).card :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _v : Fin n, 2 * (K * δ) ^ ℓ :=
      Finset.sum_le_sum (fun v _ => lemma_3_4 ht2 hk1 hℓ2 hℓk hK1 hreg hfree hL_big hδ_big v)
    _ = n * (2 * (K * δ) ^ ℓ) := by simp
    _ = 2 * n * (K * δ) ^ ℓ := by ring

/-- **Janzer Lemma 3.1 (`lemma_3_1`):**
Under the hypotheses of `lemma_3_4`, the number of paths of length `k` in `G` that are not
`L`-good is at most `2 * (k + 1) ^ 2 * n * (K * δ) ^ k / L`. -/
private lemma lemma_3_1 {n t k K δ L : ℕ} {G : SimpleGraph (Fin n)}
    (ht2 : 2 ≤ t) (hk1 : 1 ≤ k) (hK1 : 1 ≤ K)
    (hreg : IsAlmostRegular G K δ)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (hL_big : 100 * k ^ 2 * (2 * (t + t.choose 2 * (2 * k + 1) + 2) + 2) ≤ L)
    (hδ_big : L ^ (20 * (t + t.choose 2 * (2 * k + 1) + 2) * 5 ^ k) ≤ δ) :
    L * ((allPaths G k).filter (fun P => ¬ IsGoodPath G L k P)).card ≤
      2 * (k + 1) ^ 2 * n * (K * δ) ^ k := by
  set Δ := K * δ
  have hΔ_max : ∀ u : Fin n, (Finset.univ.filter (fun w => G.Adj u w)).card ≤ Δ := fun u => (hreg u).2
  have hL_ge : 1 ≤ L := by
    have h1 : 1 ≤ 100 * k ^ 2 := by nlinarith
    have h2 : 1 ≤ 2 * (t + t.choose 2 * (2 * k + 1) + 2) + 2 := by omega
    have := Nat.mul_le_mul h1 h2
    omega
  -- Every non-`L`-good path `P` of length `k` has a minimal-length non-`L`-good subpath `subpath P a b`
  -- (`0 ≤ a < b ≤ k`, `2 ≤ b - a`), which is automatically `L`-admissible and not `L`-good!
  let idxPairs := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + 2 ≤ p.2)
  have hcover :
      (allPaths G k).filter (fun P => ¬ IsGoodPath G L k P) ⊆
      idxPairs.biUnion (fun ab =>
        (allPaths G k).filter (fun P =>
          IsAdmPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2) ∧
          ¬ IsGoodPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2))) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPall, hNotGood⟩
    rcases (mem_allPaths_iff G k P).mp hPall with ⟨hPpath, hPlen⟩
    -- Find minimal `d ≥ 1` such that `∃ a, a + d ≤ k ∧ ¬ IsGoodPath G L d (subpath P a (a + d))`!
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ ∃ a : ℕ, a + d ≤ k ∧ ¬ IsGoodPath G L d (subpath P a (a + d)) := by
      refine ⟨k, hk1, le_rfl, 0, by omega, ?_⟩
      have hsub_eq : subpath P 0 k = P := by
        unfold subpath; rw [List.drop_zero, Nat.sub_zero, ← hPlen, List.take_length]
      rw [Nat.zero_add, hsub_eq]; exact hNotGood
    let d := Nat.find hex_d
    obtain ⟨hd1, hdk, a, hadk, hnot_sub⟩ := Nat.find_spec hex_d
    have hd_min : ∀ d' < d, ¬ (1 ≤ d' ∧ d' ≤ k ∧ ∃ a', a' + d' ≤ k ∧ ¬ IsGoodPath G L d' (subpath P a' (a' + d'))) :=
      fun d' hd' => Nat.find_min hex_d hd'
    have hsub_len : (subpath P a (a + d)).length = d + 1 := by
      rw [subpath_length (by omega) (by omega)]; omega
    have hsub_path : IsPath G (subpath P a (a + d)) := isPath_subpath hPpath (by omega) (by omega)
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd_eq1 : d = 1 := by omega
      change ¬ IsGoodPath G L d (subpath P a (a + d)) at hnot_sub
      rw [hd_eq1] at hnot_sub hsub_len hsub_path
      exact hnot_sub (isGoodPath_one_of_mem_allPaths G L ((mem_allPaths_iff G 1 _).mpr ⟨hsub_path, hsub_len⟩))
    have hadm_sub : IsAdmPath G L d (subpath P a (a + d)) := by
      refine ⟨hsub_path.2.1, ?_⟩
      obtain ⟨m, hdeq⟩ := Nat.exists_eq_add_of_le' hd2
      change 1 ≤ d at hd1
      change d ≤ k at hdk
      change a + d ≤ k at hadk
      change ¬ IsGoodPath G L d (subpath P a (a + d)) at hnot_sub
      clear_value d
      subst hdeq
      rw [admPathsBetween, Finset.mem_filter, mem_pathsFrom_iff]
      refine ⟨⟨hsub_path, by omega, hsub_path.2.1, rfl⟩, ⟨hsub_path.2.1, rfl⟩, ?_⟩
      intro x y hxy hy hlt
      have hx_len : x < (subpath P a (a + (m + 2))).length := by omega
      have hy_len : y < (subpath P a (a + (m + 2))).length := by omega
      refine ⟨hx_len, hy_len, ?_⟩
      have hsub_sub : subpath (subpath P a (a + (m + 2))) x y = subpath P (a + x) (a + y) := by
        refine List.ext_getElem ?_ (fun t ht1 ht2 => ?_)
        · rw [subpath_length (by omega) hy_len, subpath_length (by omega) (by omega)]; omega
        · rw [subpath_getElem, subpath_getElem, subpath_getElem]; congr 1; omega
      have hgood_xy : IsGoodPath G L (y - x) (subpath P (a + x) (a + y)) := by
        by_contra hbad_xy
        apply hd_min (y - x) (by omega)
        refine ⟨by omega, by omega, a + x, by omega, ?_⟩
        have : a + x + (y - x) = a + y := by omega
        rw [this]; exact hbad_xy
      rcases hgood_xy with ⟨hne_xy, hmem_xy⟩
      have h0_eq : (subpath P (a + x) (a + y))[0]'(List.length_pos_iff.mpr hne_xy) =
          (subpath P a (a + (m + 2)))[x]'hx_len := by
        rw [subpath_getElem, subpath_getElem]; congr 1
      have hl_eq : (subpath P (a + x) (a + y)).getLast hne_xy =
          (subpath P a (a + (m + 2)))[y]'hy_len := by
        rw [List.getLast_eq_getElem hne_xy, subpath_getElem, subpath_getElem]
        congr 1; rw [subpath_length (by omega) (by omega)]; omega
      rw [hsub_sub, ← h0_eq, ← hl_eq]
      exact hmem_xy
    refine Finset.mem_biUnion.mpr ⟨(a, a + d), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
      Finset.mem_filter.mpr ⟨hPall, ?_, ?_⟩⟩
    · simpa [Nat.add_sub_cancel_left] using hadm_sub
    · simpa [Nat.add_sub_cancel_left] using hnot_sub
  -- Bound each `(a, b) ∈ idxPairs` via `cor_3_5` + extending left (`a` steps) and right (`k - b` steps)!
  have hfiber : ∀ ab ∈ idxPairs,
      L * ((allPaths G k).filter (fun P =>
        IsAdmPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2) ∧
        ¬ IsGoodPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2))).card ≤ 2 * n * Δ ^ k := by
    intro ab hab
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    rcases hab with ⟨⟨ha, hb⟩, hab2⟩
    set ℓ := ab.2 - ab.1
    have hℓ2 : 2 ≤ ℓ := by omega
    have hℓk : ℓ ≤ k := by omega
    let BadL := (allPaths G ℓ).filter (fun Q => IsAdmPath G L ℓ Q ∧ ¬ IsGoodPath G L ℓ Q)
    have hcard_le :
        ((allPaths G k).filter (fun P =>
          IsAdmPath G L ℓ (subpath P ab.1 ab.2) ∧ ¬ IsGoodPath G L ℓ (subpath P ab.1 ab.2))).card ≤
        BadL.card * Δ ^ (ab.1 + (k - ab.2)) := by
      have hcovQ :
          (allPaths G k).filter (fun P =>
            IsAdmPath G L ℓ (subpath P ab.1 ab.2) ∧ ¬ IsGoodPath G L ℓ (subpath P ab.1 ab.2)) ⊆
          BadL.biUnion (fun Q => (allPaths G k).filter (fun P => subpath P ab.1 ab.2 = Q)) := by
        intro P hP
        rw [Finset.mem_filter] at hP
        rcases (mem_allPaths_iff G k P).mp hP.1 with ⟨hPpath, hPlen⟩
        refine Finset.mem_biUnion.mpr ⟨subpath P ab.1 ab.2,
          Finset.mem_filter.mpr ⟨(mem_allPaths_iff G ℓ _).mpr
            ⟨isPath_subpath hPpath (by omega) (by omega), subpath_length (by omega) (by omega)⟩, hP.2⟩,
          Finset.mem_filter.mpr ⟨hP.1, rfl⟩⟩
      refine (Finset.card_le_card hcovQ).trans (Finset.card_biUnion_le.trans ?_)
      calc
        ∑ Q ∈ BadL, ((allPaths G k).filter (fun P => subpath P ab.1 ab.2 = Q)).card
            ≤ ∑ _Q ∈ BadL, Δ ^ (ab.1 + (k - ab.2)) := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          rcases (mem_allPaths_iff G ℓ Q).mp (Finset.mem_filter.mp hQ).1 with ⟨hQpath, hQlen⟩
          have hQne := hQpath.2.1
          let u := Q[0]'(List.length_pos_iff.mpr hQne)
          let w := Q.getLast hQne
          have hinj :
              ((allPaths G k).filter (fun P => subpath P ab.1 ab.2 = Q)).card ≤
              (pathsFrom G ab.1 u ×ˢ pathsFrom G (k - ab.2) w).card := by
            refine Finset.card_le_card_of_injOn (fun P => ((subpath P 0 ab.1).reverse, subpath P ab.2 k)) ?_ ?_
            · intro P hP
              rw [Finset.mem_coe, Finset.mem_filter] at hP
              rcases (mem_allPaths_iff G k P).mp hP.1 with ⟨hPpath, hPlen⟩
              have hLlen : (subpath P 0 ab.1).length = ab.1 + 1 := subpath_length (Nat.zero_le _) (by omega)
              have hRlen : (subpath P ab.2 k).length = k - ab.2 + 1 := subpath_length (by omega) (by omega)
              have hLne : (subpath P 0 ab.1).reverse ≠ [] := fun h => by
                have := congrArg List.length h; rw [List.length_reverse, hLlen, List.length_nil] at this; omega
              have hRne : subpath P ab.2 k ≠ [] := fun h => by rw [h] at hRlen; simp at hRlen
              rw [Finset.mem_coe, Finset.mem_product, mem_pathsFrom_iff, mem_pathsFrom_iff]
              refine ⟨⟨isPath_reverse (isPath_subpath hPpath (Nat.zero_le _) (by omega)),
                by rw [List.length_reverse, hLlen], hLne, ?_⟩,
                ⟨isPath_subpath hPpath (by omega) (by omega), hRlen, hRne, ?_⟩⟩
              · rw [List.getElem_reverse, subpath_getElem]
                have hQ0 : (subpath P ab.1 ab.2)[0]'(by rw [hP.2]; omega) = u := by
                  dsimp only [u]; congr 1; exact hP.2
                rw [subpath_getElem] at hQ0
                convert hQ0 using 2; omega
              · rw [subpath_getElem]
                have hQl : (subpath P ab.1 ab.2)[ℓ]'(by rw [hP.2]; omega) = w := by
                  dsimp only [w]; rw [List.getLast_eq_getElem hQne]
                  simp only [← hP.2]; congr 1; rw [hP.2]; omega
                rw [subpath_getElem] at hQl
                convert hQl using 2; omega
            · intro P₁ h1 P₂ h2 heq
              rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
              have hlen1 := ((mem_allPaths_iff G k P₁).mp h1.1).2
              have hlen2 := ((mem_allPaths_iff G k P₂).mp h2.1).2
              have hA : subpath P₁ 0 ab.1 = subpath P₂ 0 ab.1 := List.reverse_injective (Prod.mk.inj heq).1
              have hB : subpath P₁ ab.1 ab.2 = subpath P₂ ab.1 ab.2 := h1.2.trans h2.2.symm
              have hC : subpath P₁ ab.2 k = subpath P₂ ab.2 k := (Prod.mk.inj heq).2
              refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
              by_cases h1t : t ≤ ab.1
              · have htA : t < (subpath P₁ 0 ab.1).length := by rw [subpath_length (Nat.zero_le _) (by omega)]; omega
                have htA2 : t < (subpath P₂ 0 ab.1).length := by rw [← hA]; exact htA
                have g1 := subpath_getElem (P := P₁) (a := 0) (b := ab.1) htA
                have g2 := subpath_getElem (P := P₂) (a := 0) (b := ab.1) htA2
                have : (subpath P₁ 0 ab.1)[t]'htA = (subpath P₂ 0 ab.1)[t]'htA2 := by congr 1
                rw [g1, g2] at this; convert this using 2 <;> omega
              · by_cases h2t : t ≤ ab.2
                · have htB : t - ab.1 < (subpath P₁ ab.1 ab.2).length := by rw [subpath_length (by omega) (by omega)]; omega
                  have htB2 : t - ab.1 < (subpath P₂ ab.1 ab.2).length := by rw [← hB]; exact htB
                  have g1 := subpath_getElem (P := P₁) (a := ab.1) (b := ab.2) htB
                  have g2 := subpath_getElem (P := P₂) (a := ab.1) (b := ab.2) htB2
                  have : (subpath P₁ ab.1 ab.2)[t - ab.1]'htB = (subpath P₂ ab.1 ab.2)[t - ab.1]'htB2 := by congr 1
                  rw [g1, g2] at this; convert this using 2 <;> omega
                · have htC : t - ab.2 < (subpath P₁ ab.2 k).length := by rw [subpath_length (by omega) (by omega)]; omega
                  have htC2 : t - ab.2 < (subpath P₂ ab.2 k).length := by rw [← hC]; exact htC
                  have g1 := subpath_getElem (P := P₁) (a := ab.2) (b := k) htC
                  have g2 := subpath_getElem (P := P₂) (a := ab.2) (b := k) htC2
                  have : (subpath P₁ ab.2 k)[t - ab.2]'htC = (subpath P₂ ab.2 k)[t - ab.2]'htC2 := by congr 1
                  rw [g1, g2] at this; convert this using 2 <;> omega
          refine hinj.trans ?_
          rw [Finset.card_product, pow_add]
          exact Nat.mul_le_mul (card_pathsFrom_le hΔ_max ab.1 u) (card_pathsFrom_le hΔ_max (k - ab.2) w)
        _ = BadL.card * Δ ^ (ab.1 + (k - ab.2)) := by simp
    have hL_le_F1 : L ≤ fThresh (ℓ - 1) L := by
      unfold fThresh; exact le_self_pow₀ hL_ge (by positivity)
    calc
      L * ((allPaths G k).filter (fun P =>
          IsAdmPath G L ℓ (subpath P ab.1 ab.2) ∧ ¬ IsGoodPath G L ℓ (subpath P ab.1 ab.2))).card
          ≤ fThresh (ℓ - 1) L * (BadL.card * Δ ^ (ab.1 + (k - ab.2))) :=
        Nat.mul_le_mul hL_le_F1 hcard_le
      _ = (fThresh (ℓ - 1) L * BadL.card) * Δ ^ (ab.1 + (k - ab.2)) := by ring
      _ ≤ (2 * n * Δ ^ ℓ) * Δ ^ (ab.1 + (k - ab.2)) :=
        Nat.mul_le_mul_right _ (cor_3_5 ht2 hk1 hℓ2 hℓk hK1 hreg hfree hL_big hδ_big)
      _ = 2 * n * (Δ ^ ℓ * Δ ^ (ab.1 + (k - ab.2))) := by ring
      _ = 2 * n * Δ ^ (ℓ + (ab.1 + (k - ab.2))) := by rw [← pow_add]
      _ = 2 * n * Δ ^ k := by congr 2; omega
  calc
    L * ((allPaths G k).filter (fun P => ¬ IsGoodPath G L k P)).card
        ≤ L * ∑ ab ∈ idxPairs, ((allPaths G k).filter (fun P =>
            IsAdmPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2) ∧
            ¬ IsGoodPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2))).card :=
      Nat.mul_le_mul_left L ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ ab ∈ idxPairs, L * ((allPaths G k).filter (fun P =>
          IsAdmPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2) ∧
          ¬ IsGoodPath G L (ab.2 - ab.1) (subpath P ab.1 ab.2))).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ab ∈ idxPairs, 2 * n * Δ ^ k := Finset.sum_le_sum hfiber
    _ = idxPairs.card * (2 * n * Δ ^ k) := by simp
    _ ≤ (k + 1) ^ 2 * (2 * n * Δ ^ k) := by
      refine Nat.mul_le_mul_right _ ?_
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Finset.card_product, Finset.card_range, sq]
    _ = 2 * (k + 1) ^ 2 * n * Δ ^ k := by ring

/-! ### Part 6: Section 4 — Long Paths & Theorem 2.2 (Janzer Lemmas 4.2–4.9) -/

/-- Existence of at least `M` pairwise internally vertex-disjoint paths of length `ℓ` from `u` to `v`. -/
def HasDisjointPaths {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ M : ℕ) (u v : Fin n) : Prop :=
  ∃ F : Finset (List (Fin n)), M ≤ F.card ∧
    (∀ P ∈ F, IsPathBetween G ℓ u v P) ∧
    (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q))

lemma hasDisjointPaths_symm {n ℓ M : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : HasDisjointPaths G ℓ M u v) : HasDisjointPaths G ℓ M v u := by
  rcases h with ⟨F, hFcard, hFpath, hFdisj⟩
  refine ⟨F.image List.reverse, by rw [Finset.card_image_of_injective _ List.reverse_injective]; exact hFcard,
    fun P hP => ?_, fun P hP Q hQ hne => ?_⟩
  · rcases Finset.mem_image.mp hP with ⟨P₀, hP0, rfl⟩
    exact isPathBetween_reverse (hFpath P₀ hP0)
  · rcases Finset.mem_image.mp hP with ⟨P₀, hP0, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ0, rfl⟩
    rw [internalVerts_reverse, internalVerts_reverse]
    exact hFdisj P₀ hP0 Q₀ hQ0 (fun h => hne (congrArg List.reverse h))

/-- Explicit threshold for `(i, j)`-richness (exact in `ℕ` for all `i, j ≥ 0`, including `i = 0` or `j = 0`). -/
def richThreshold (M k Δ i j : ℕ) : ℕ :=
  ((i + j) * M * (2 * k + 1) + i + (i + 1) * j) * Δ ^ (i + j - 1)

/-- **Janzer Definition 4.1 (`IsRichPair`):**
A pair of distinct vertices `(x, y)` is `(i, j)`-rich if strictly more than `richThreshold M k Δ i j`
pairs `(P, Q) ∈ pathsFrom G i x × pathsFrom G j y` have at least `(M + 2) * (2 * k + 1) + 1`
pairwise internally vertex-disjoint paths of length `2 * k - i - j` between their endpoints. -/
def IsRichPair {n : ℕ} (G : SimpleGraph (Fin n)) (M k Δ i j : ℕ) (x y : Fin n) : Prop :=
  x ≠ y ∧
  richThreshold M k Δ i j <
    ((pathsFrom G i x ×ˢ pathsFrom G j y).filter (fun pq =>
      HasDisjointPaths G (2 * k - i - j) ((M + 2) * (2 * k + 1) + 1)
        (if h : pq.1 ≠ [] then pq.1.getLast h else x)
        (if h : pq.2 ≠ [] then pq.2.getLast h else y))).card

/-- **Janzer Lemma 4.2 (`lemma_4_2`):**
If `G` has max degree `≤ Δ`, `1 ≤ k`, `i + j < 2 * k`, and `(x, y)` is `(i, j)`-rich, then there
exist `M` pairwise internally vertex-disjoint paths of length `2 * k` between `x` and `y`. -/
private lemma lemma_4_2 {n M k Δ i j : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    (hk1 : 1 ≤ k) (hij : i + j < 2 * k) {x y : Fin n}
    (hrich : IsRichPair G M k Δ i j x y) :
    HasDisjointPaths G (2 * k) M x y := by
  have hxy : x ≠ y := hrich.1
  let all2k := (pathsFrom G (2 * k) x).filter (fun P => ∃ hne : P ≠ [], P.getLast hne = y)
  let validR := all2k.powerset.filter (fun R =>
    ∀ P ∈ R, ∀ Q ∈ R, P ≠ Q → Disjoint (internalVerts P) (internalVerts Q))
  have hempty : ∅ ∈ validR := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  obtain ⟨R, hRmem, hRmax⟩ := Finset.exists_max_image validR Finset.card ⟨∅, hempty⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hRmem
  rcases hRmem with ⟨hRsub, hRdisj⟩
  refine ⟨R, ?_, fun P hP => ?_, hRdisj⟩
  · by_contra hlt
    push Not at hlt
    let T := R.biUnion (fun P => P.toFinset)
    have hTcard : T.card ≤ M * (2 * k + 1) := by
      calc
        T.card ≤ ∑ P ∈ R, P.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ R, (2 * k + 1) := by
          refine Finset.sum_le_sum (fun P hP => (List.toFinset_card_le _).trans ?_)
          have := ((mem_pathsFrom_iff G (2 * k) x P).mp (Finset.mem_filter.mp (hRsub hP)).1).2.1
          omega
        _ = R.card * (2 * k + 1) := by simp
        _ ≤ M * (2 * k + 1) := Nat.mul_le_mul_right _ (le_of_lt hlt)
    -- Count pairs `(P, Q) ∈ pathsFrom G i x ×ˢ pathsFrom G j y` failing (i), (ii), or (iii).
    let U := pathsFrom G i x ×ˢ pathsFrom G j y
    let Bad1 := U.filter (fun pq => ∃ w ∈ pq.1, w ∈ T \ {x})
    let Bad2 := U.filter (fun pq => ∃ w ∈ pq.2, w ∈ T \ {y})
    let Bad3a := U.filter (fun pq => y ∈ pq.1)
    let Bad3b := U.filter (fun pq => y ∉ pq.1 ∧ ∃ w ∈ pq.2, w ∈ pq.1)
    have hBad1 : Bad1.card ≤ i * T.card * Δ ^ (i + j - 1) := by
      cases i with
      | zero =>
        have hem : Bad1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨hP, _⟩, w, hwP, hwT⟩
          simp only [pathsFrom, Finset.mem_singleton] at hP
          rw [hP, List.mem_singleton] at hwP
          exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_singleton.mpr hwP)
        rw [hem]; simp
      | succ i' =>
        let Pbad := (pathsFrom G (i' + 1) x).filter (fun P =>
          ∃ m ∈ Finset.Icc 1 (i' + 1), ∃ hm : m < P.length, P[m]'hm ∈ T)
        have hsub : Bad1 ⊆ Pbad ×ˢ pathsFrom G j y := by
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨hP, hQ⟩, w, hwP, hwT⟩
          rcases (mem_pathsFrom_iff G (i' + 1) x pq.1).mp hP with ⟨_, hPlen, _, hP0⟩
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwP
          have hm0 : m ≠ 0 := by
            rintro rfl
            exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_singleton.mpr hP0)
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨hP, m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm, (Finset.mem_sdiff.mp hwT).1⟩, hQ⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product]
        calc
          Pbad.card * (pathsFrom G j y).card
              ≤ ((i' + 1) * T.card * Δ ^ i') * Δ ^ j :=
            Nat.mul_le_mul (card_pathsFrom_hitting_le hΔ (by omega) x T) (card_pathsFrom_le hΔ j y)
          _ = (i' + 1) * T.card * (Δ ^ i' * Δ ^ j) := by ring
          _ = (i' + 1) * T.card * Δ ^ (i' + 1 + j - 1) := by rw [← pow_add]; congr 2; omega
    have hBad2 : Bad2.card ≤ j * T.card * Δ ^ (i + j - 1) := by
      cases j with
      | zero =>
        have hem : Bad2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨_, hQ⟩, w, hwQ, hwT⟩
          simp only [pathsFrom, Finset.mem_singleton] at hQ
          rw [hQ, List.mem_singleton] at hwQ
          exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_singleton.mpr hwQ)
        rw [hem]; simp
      | succ j' =>
        let Qbad := (pathsFrom G (j' + 1) y).filter (fun Q =>
          ∃ m ∈ Finset.Icc 1 (j' + 1), ∃ hm : m < Q.length, Q[m]'hm ∈ T)
        have hsub : Bad2 ⊆ pathsFrom G i x ×ˢ Qbad := by
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨hP, hQ⟩, w, hwQ, hwT⟩
          rcases (mem_pathsFrom_iff G (j' + 1) y pq.2).mp hQ with ⟨_, hQlen, _, hQ0⟩
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwQ
          have hm0 : m ≠ 0 := by
            rintro rfl
            exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_singleton.mpr hQ0)
          exact Finset.mem_product.mpr ⟨hP, Finset.mem_filter.mpr
            ⟨hQ, m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm, (Finset.mem_sdiff.mp hwT).1⟩⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product]
        calc
          (pathsFrom G i x).card * Qbad.card
              ≤ Δ ^ i * ((j' + 1) * T.card * Δ ^ j') :=
            Nat.mul_le_mul (card_pathsFrom_le hΔ i x) (card_pathsFrom_hitting_le hΔ (by omega) y T)
          _ = (j' + 1) * T.card * (Δ ^ i * Δ ^ j') := by ring
          _ = (j' + 1) * T.card * Δ ^ (i + (j' + 1) - 1) := by
            rw [← pow_add, show i + (j' + 1) - 1 = i + j' by omega]
    have hBad3a : Bad3a.card ≤ i * Δ ^ (i + j - 1) := by
      cases i with
      | zero =>
        have hem : Bad3a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨hP, _⟩, hyP⟩
          simp only [pathsFrom, Finset.mem_singleton] at hP
          rw [hP, List.mem_singleton] at hyP
          exact hxy hyP.symm
        rw [hem]; simp
      | succ i' =>
        let Pbad := (pathsFrom G (i' + 1) x).filter (fun P =>
          ∃ m ∈ Finset.Icc 1 (i' + 1), ∃ hm : m < P.length, P[m]'hm ∈ ({y} : Finset (Fin n)))
        have hsub : Bad3a ⊆ Pbad ×ˢ pathsFrom G j y := by
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨hP, hQ⟩, hyP⟩
          rcases (mem_pathsFrom_iff G (i' + 1) x pq.1).mp hP with ⟨_, hPlen, _, hP0⟩
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hyP
          have hm0 : m ≠ 0 := by rintro rfl; exact hxy (hP0.symm.trans hget)
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨hP, m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm, Finset.mem_singleton.mpr hget⟩, hQ⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product]
        have h1 := card_pathsFrom_hitting_le hΔ (by omega : 1 ≤ i' + 1) x ({y} : Finset (Fin n))
        simp only [Finset.card_singleton, mul_one, Nat.add_sub_cancel] at h1
        calc
          Pbad.card * (pathsFrom G j y).card ≤ ((i' + 1) * Δ ^ i') * Δ ^ j :=
            Nat.mul_le_mul h1 (card_pathsFrom_le hΔ j y)
          _ = (i' + 1) * (Δ ^ i' * Δ ^ j) := by ring
          _ = (i' + 1) * Δ ^ (i' + 1 + j - 1) := by rw [← pow_add]; congr 2; omega
    have hBad3b : Bad3b.card ≤ (i + 1) * j * Δ ^ (i + j - 1) := by
      cases j with
      | zero =>
        have hem : Bad3b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pq hpq
          rw [Finset.mem_filter, Finset.mem_product] at hpq
          rcases hpq with ⟨⟨_, hQ⟩, hyNot, w, hwQ, hwP⟩
          simp only [pathsFrom, Finset.mem_singleton] at hQ
          rw [hQ, List.mem_singleton] at hwQ
          exact hyNot (hwQ ▸ hwP)
        rw [hem]; simp
      | succ j' =>
        have hsum : Bad3b.card ≤ ∑ P ∈ pathsFrom G i x,
            ((pathsFrom G (j' + 1) y).filter (fun Q =>
              ∃ m ∈ Finset.Icc 1 (j' + 1), ∃ hm : m < Q.length, Q[m]'hm ∈ P.toFinset)).card := by
          have hsub : Bad3b ⊆ (pathsFrom G i x).biUnion (fun P =>
              ((pathsFrom G (j' + 1) y).filter (fun Q =>
                ∃ m ∈ Finset.Icc 1 (j' + 1), ∃ hm : m < Q.length, Q[m]'hm ∈ P.toFinset)).image (fun Q => (P, Q))) := by
            intro pq hpq
            rw [Finset.mem_filter, Finset.mem_product] at hpq
            rcases hpq with ⟨⟨hP, hQ⟩, hyNot, w, hwQ, hwP⟩
            rcases (mem_pathsFrom_iff G (j' + 1) y pq.2).mp hQ with ⟨_, hQlen, _, hQ0⟩
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwQ
            have hm0 : m ≠ 0 := by rintro rfl; exact hyNot (hQ0 ▸ hwP)
            exact Finset.mem_biUnion.mpr ⟨pq.1, hP, Finset.mem_image.mpr ⟨pq.2, Finset.mem_filter.mpr
              ⟨hQ, m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm, List.mem_toFinset.mpr hwP⟩, rfl⟩⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
        refine hsum.trans ?_
        calc
          ∑ P ∈ pathsFrom G i x, _ ≤ ∑ _P ∈ pathsFrom G i x, (j' + 1) * (i + 1) * Δ ^ j' := by
            refine Finset.sum_le_sum (fun P hP => (card_pathsFrom_hitting_le hΔ (by omega) y P.toFinset).trans ?_)
            have hPlen := ((mem_pathsFrom_iff G i x P).mp hP).2.1
            have hPcard : P.toFinset.card ≤ i + 1 := (List.toFinset_card_le P).trans (by omega)
            have hsub1 : j' + 1 - 1 = j' := by omega
            rw [hsub1]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPcard)
          _ = (pathsFrom G i x).card * ((j' + 1) * (i + 1) * Δ ^ j') := by simp
          _ ≤ Δ ^ i * ((j' + 1) * (i + 1) * Δ ^ j') := Nat.mul_le_mul_right _ (card_pathsFrom_le hΔ i x)
          _ = (i + 1) * (j' + 1) * (Δ ^ i * Δ ^ j') := by ring
          _ = (i + 1) * (j' + 1) * Δ ^ (i + (j' + 1) - 1) := by
            rw [← pow_add, show i + (j' + 1) - 1 = i + j' by omega]
    -- Therefore, some rich pair `(P, Q)` avoids `Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b`!
    let RichSet := U.filter (fun pq =>
      HasDisjointPaths G (2 * k - i - j) ((M + 2) * (2 * k + 1) + 1)
        (if h : pq.1 ≠ [] then pq.1.getLast h else x)
        (if h : pq.2 ≠ [] then pq.2.getLast h else y))
    have hBad_tot : (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b).card ≤ richThreshold M k Δ i j := by
      have hu1 := Finset.card_union_le (Bad1 ∪ Bad2 ∪ Bad3a) Bad3b
      have hu2 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3a
      have hu3 := Finset.card_union_le Bad1 Bad2
      unfold richThreshold
      have hTmul : (i + j) * T.card ≤ (i + j) * (M * (2 * k + 1)) := Nat.mul_le_mul_left _ hTcard
      calc
        (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b).card
            ≤ Bad1.card + Bad2.card + Bad3a.card + Bad3b.card := by omega
        _ ≤ i * T.card * Δ ^ (i + j - 1) + j * T.card * Δ ^ (i + j - 1) +
            i * Δ ^ (i + j - 1) + (i + 1) * j * Δ ^ (i + j - 1) := by omega
        _ = ((i + j) * T.card + i + (i + 1) * j) * Δ ^ (i + j - 1) := by ring
        _ ≤ ((i + j) * M * (2 * k + 1) + i + (i + 1) * j) * Δ ^ (i + j - 1) := by
          refine Nat.mul_le_mul_right _ ?_; linarith
    have hdiff_ne : (RichSet \ (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b)).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : RichSet.card ≤ (RichSet \ (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b)).card +
          (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b).card := by
        calc RichSet.card ≤ ((RichSet \ (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b)) ∪ (Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b)).card :=
              Finset.card_le_card (fun a ha => by by_cases h : a ∈ Bad1 ∪ Bad2 ∪ Bad3a ∪ Bad3b <;> simp [ha])
          _ ≤ _ := Finset.card_union_le _ _
      have hrich2 := hrich.2
      dsimp only [RichSet, U] at h1 ⊢
      omega
    obtain ⟨⟨P, Q⟩, hPQ⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hPQ
    rcases hPQ with ⟨hPQrich, hPQgood⟩
    rw [Finset.mem_filter, Finset.mem_product] at hPQrich
    rcases hPQrich with ⟨⟨hPfrom, hQfrom⟩, hdisjMid⟩
    rcases (mem_pathsFrom_iff G i x P).mp hPfrom with ⟨hPpath, hPlen, hPne, hP0⟩
    rcases (mem_pathsFrom_iff G j y Q).mp hQfrom with ⟨hQpath, hQlen, hQne, hQ0⟩
    dsimp only at hdisjMid
    rw [dite_eq_left hPne, dite_eq_left hQne] at hdisjMid
    have hnot1 : ∀ w ∈ P, w ∉ T \ {x} := fun w hwP hwT =>
      hPQgood (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPfrom, hQfrom⟩, w, hwP, hwT⟩))))
    have hnot2 : ∀ w ∈ Q, w ∉ T \ {y} := fun w hwQ hwT =>
      hPQgood (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPfrom, hQfrom⟩, w, hwQ, hwT⟩))))
    have hnot3 : ∀ w ∈ P, w ∉ Q := by
      intro w hwP hwQ
      by_cases hyP : y ∈ P
      · exact hPQgood (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPfrom, hQfrom⟩, hyP⟩)))
      · exact hPQgood (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPfrom, hQfrom⟩, hyP, w, hwQ, hwP⟩))
    -- Pick a middle path `S` of length `2 * k - i - j` avoiding `Forb := T ∪ P.toFinset ∪ Q.toFinset`!
    rcases hdisjMid with ⟨F, hFcard, hFpath, hFdisj⟩
    let Forb := T ∪ P.toFinset ∪ Q.toFinset
    have hForb_card : Forb.card < F.card := by
      have hPcard : P.toFinset.card ≤ 2 * k + 1 := (List.toFinset_card_le P).trans (by omega)
      have hQcard : Q.toFinset.card ≤ 2 * k + 1 := (List.toFinset_card_le Q).trans (by omega)
      have hu1 := Finset.card_union_le (T ∪ P.toFinset) Q.toFinset
      have hu2 := Finset.card_union_le T P.toFinset
      have : M * (2 * k + 1) + (2 * k + 1) + (2 * k + 1) = (M + 2) * (2 * k + 1) := by ring
      dsimp only [Forb]
      omega
    obtain ⟨S, hSF, hSdisj⟩ := exists_avoiding_path hForb_card hFdisj
    have hSbtw := hFpath S hSF
    -- Stitch `NewP := (P ++ S.tail) ++ Q.reverse.tail`!
    have hPbtw : IsPathBetween G i x (P.getLast hPne) P := ⟨hPpath, hPlen, hPne, hP0, rfl⟩
    have hQrev : IsPathBetween G j (Q.getLast hQne) y Q.reverse :=
      isPathBetween_reverse ⟨hQpath, hQlen, hQne, hQ0, rfl⟩
    have hS_tail_cases : ∀ w ∈ S.tail, w = Q.getLast hQne ∨ w ∈ internalVerts S := by
      intro w hw
      rcases hSbtw with ⟨_, _, hSne, _, hSlast⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      rw [List.length_tail] at hidx; rw [List.getElem_tail]
      by_cases hlast : idx + 1 + 1 < S.length
      · exact Or.inr (mem_internalVerts_iff.mpr ⟨idx + 1, by omega, by omega, hlast, rfl⟩)
      · left; rw [← hSlast, List.getLast_eq_getElem hSne]; congr 1; omega
    have hdisjPS : ∀ w ∈ P, w ∉ S.tail := by
      intro w hwP hwS
      rcases hS_tail_cases w hwS with rfl | hwin
      · exact hnot3 _ hwP (List.getLast_mem hQne)
      · exact Finset.disjoint_left.mp hSdisj hwin
          (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwP)))
    have hPS := isPathBetween_append_tail hPbtw hSbtw hdisjPS
    have hdisjPSQ : ∀ w ∈ P ++ S.tail, w ∉ Q.reverse.tail := by
      intro w hwPS hwQ
      have hw_in_Q : w ∈ Q := List.mem_reverse.mp (List.mem_of_mem_tail hwQ)
      have hw_ne_vQ : w ≠ Q.getLast hQne := by
        rcases hQrev with ⟨⟨hnodup, hne, _⟩, _, _, h0, _⟩
        cases hQr : Q.reverse with
        | nil => exact absurd hQr hne
        | cons a tl =>
          have ha : a = Q.getLast hQne := by simpa [hQr] using h0
          rw [hQr, List.tail_cons] at hwQ
          rw [hQr, List.nodup_cons] at hnodup
          intro h
          rw [h, ← ha] at hwQ
          exact hnodup.1 hwQ
      rw [List.mem_append] at hwPS
      rcases hwPS with hwP | hwS
      · exact hnot3 w hwP hw_in_Q
      · rcases hS_tail_cases w hwS with heq | hwin
        · exact hw_ne_vQ heq
        · exact Finset.disjoint_left.mp hSdisj hwin (Finset.mem_union_right _ (List.mem_toFinset.mpr hw_in_Q))
    have hFull := isPathBetween_append_tail hPS hQrev hdisjPSQ
    have hlen_eq : i + (2 * k - i - j) + j = 2 * k := by omega
    rw [hlen_eq] at hFull
    let NewP := (P ++ S.tail) ++ Q.reverse.tail
    have hNewP_mem : NewP ∈ all2k := by
      rcases hFull with ⟨hp, hl, hne, h0, hlast⟩
      exact Finset.mem_filter.mpr ⟨(mem_pathsFrom_iff G (2 * k) x NewP).mpr ⟨hp, hl, hne, h0⟩, hne, hlast⟩
    have hNewP_disjT : Disjoint (internalVerts NewP) T := by
      rw [Finset.disjoint_left]
      intro w hwInt hwT
      rcases hFull with ⟨⟨hnodup, hne, _⟩, _, _, h0, hlast⟩
      have hw_ne_x : w ≠ x := by
        rw [mem_internalVerts_iff] at hwInt
        rcases hwInt with ⟨idx, hidx, h0i, _, rfl⟩
        rw [← h0]; exact fun h => by have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
      have hw_ne_y : w ≠ y := by
        rw [mem_internalVerts_iff] at hwInt
        rcases hwInt with ⟨idx, hidx, _, hli, rfl⟩
        rw [← hlast, List.getLast_eq_getElem hne]
        dsimp only [NewP] at hli ⊢
        exact fun h => by have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
      have hw_in : w ∈ NewP := by
        rw [mem_internalVerts_iff] at hwInt
        rcases hwInt with ⟨idx, hidx, _, _, rfl⟩; exact List.getElem_mem hidx
      rw [List.mem_append, List.mem_append] at hw_in
      rcases hw_in with (hwP | hwS) | hwQ
      · exact hnot1 w hwP (Finset.mem_sdiff.mpr ⟨hwT, Finset.notMem_singleton.mpr hw_ne_x⟩)
      · rcases hS_tail_cases w hwS with rfl | hwin
        · exact hnot2 _ (List.getLast_mem hQne) (Finset.mem_sdiff.mpr ⟨hwT, Finset.notMem_singleton.mpr hw_ne_y⟩)
        · exact Finset.disjoint_left.mp hSdisj hwin (Finset.mem_union_left _ (Finset.mem_union_left _ hwT))
      · exact hnot2 w (List.mem_reverse.mp (List.mem_of_mem_tail hwQ))
          (Finset.mem_sdiff.mpr ⟨hwT, Finset.notMem_singleton.mpr hw_ne_y⟩)
    have hNewP_disjR : ∀ A ∈ R, Disjoint (internalVerts NewP) (internalVerts A) := by
      intro A hAR
      refine hNewP_disjT.mono_right (fun w hw => Finset.mem_biUnion.mpr ⟨A, hAR, ?_⟩)
      rw [mem_internalVerts_iff] at hw
      rcases hw with ⟨idx, hidx, _, _, rfl⟩
      exact List.mem_toFinset.mpr (List.getElem_mem hidx)
    have hNewP_notR : NewP ∉ R := by
      intro hNR
      have hd := hNewP_disjR NewP hNR
      have hlen : NewP.length = 2 * k + 1 := hFull.2.1
      have h1 : 1 < NewP.length := by omega
      have hm : NewP[1]'h1 ∈ internalVerts NewP :=
        mem_internalVerts_iff.mpr ⟨1, h1, by omega, by omega, rfl⟩
      exact Finset.disjoint_left.mp hd hm hm
    have hins : insert NewP R ∈ validR := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hNewP_mem hRsub, fun A hA B hB hAB => ?_⟩
      simp only [Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact absurd rfl hAB
      · exact hNewP_disjR B hB
      · exact (hNewP_disjR A hA).symm
      · exact hRdisj A hA B hB hAB
    have hmax := hRmax (insert NewP R) hins
    rw [Finset.card_insert_of_notMem hNewP_notR] at hmax
    omega
  · have hPmem := Finset.mem_filter.mp (hRsub hP)
    rcases (mem_pathsFrom_iff G (2 * k) x P).mp hPmem.1 with ⟨hp, hl, hne, h0⟩
    rcases hPmem.2 with ⟨_, hlast⟩
    exact ⟨hp, hl, hne, h0, hlast⟩

/-- Walks of length `k` starting at `v` (encoded as functions `Fin (k + 1) → Fin n`). -/
abbrev WalkK {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) : Type :=
  {w : Fin (k + 1) → Fin n // w 0 = v ∧ ∀ s : Fin k, G.Adj (w s.castSucc) (w s.succ)}

/-- **Janzer Definition 4.3 (`auxGraphL`):**
Auxiliary graph `G_ℓ(v)` on `WalkK G k v` for `ℓ : Fin k` (representing index `ℓ.1 + 1 ∈ {1, ..., k}`). -/
def auxGraphL {n : ℕ} (G : SimpleGraph (Fin n)) (M k Δ : ℕ) (v : Fin n) (ℓ : Fin k) :
    SimpleGraph (WalkK G k v) where
  Adj w₁ w₂ :=
    (∀ a b : Fin k, w₁.1 a.succ ≠ w₂.1 b.succ) ∧
    Function.Injective w₁.1 ∧ Function.Injective w₂.1 ∧
    ∃ i j : Fin k,
      IsRichPair G M k Δ i.1 j.1 (w₁.1 ℓ.succ) (w₂.1 ℓ.succ) ∨
      IsRichPair G M k Δ i.1 j.1 (w₂.1 ℓ.succ) (w₁.1 ℓ.succ)
  symm := ⟨fun _ _ ⟨hd, hi1, hi2, i, j, h⟩ =>
    ⟨fun a b heq => hd b a heq.symm, hi2, hi1, i, j, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hd, _⟩ => hd ℓ ℓ rfl⟩

/-- Union auxiliary graph `G(v) = ⋃_{ℓ : Fin k} G_ℓ(v)`. -/
def auxGraph {n : ℕ} (G : SimpleGraph (Fin n)) (M k Δ : ℕ) (v : Fin n) :
    SimpleGraph (WalkK G k v) where
  Adj w₁ w₂ := ∃ ℓ : Fin k, (auxGraphL G M k Δ v ℓ).Adj w₁ w₂
  symm := ⟨fun _ _ ⟨ℓ, h⟩ => ⟨ℓ, (auxGraphL G M k Δ v ℓ).symm.symm _ _ h⟩⟩
  loopless := ⟨fun w ⟨ℓ, h⟩ => (auxGraphL G M k Δ v ℓ).loopless.irrefl w h⟩

/-- **Janzer Lemma 4.4 (`lemma_4_4`):**
If `G` has max degree `≤ Δ` and no `K_t^(2k - 1)`, then every `auxGraphL` is `K_t`-free, and
hence `auxGraph` is `K_r`-free where `r` is the `k`-color Ramsey number `R_k(t)`. -/
private lemma lemma_4_4 {n t k Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    (hk1 : 1 ≤ k)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (v : Fin n) (ℓ : Fin k) :
    ∀ A : Finset (WalkK G k v), A.card = t →
      ¬ ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₁ ≠ w₂ →
        (auxGraphL G (t + t.choose 2 * (2 * k - 1) + 1) k Δ v ℓ).Adj w₁ w₂ := by
  set M := t + t.choose 2 * (2 * k - 1) + 1
  intro A hAcard hAclique
  apply hfree
  let eA : Fin t ≃ A := (A.equivFinOfCardEq hAcard).symm
  let branch : Fin t → Fin n := fun a => (eA a).1.1 ℓ.succ
  have hinj : Function.Injective branch := by
    intro a b hab
    by_contra hne
    have hwa : (eA a).1 ≠ (eA b).1 := fun h => hne (eA.injective (Subtype.ext h))
    have hadj := hAclique (eA a).1 (eA a).2 (eA b).1 (eA b).2 hwa
    exact hadj.1 ℓ ℓ hab
  refine build_subdivision_from_disjoint_families branch hinj (fun a b hab => ?_)
  have hwa : (eA a).1 ≠ (eA b).1 := fun h => ne_of_lt hab (eA.injective (Subtype.ext h))
  have hadj := hAclique (eA a).1 (eA a).2 (eA b).1 (eA b).2 hwa
  rcases hadj.2.2.2 with ⟨i, j, h1 | h2⟩
  · exact lemma_4_2 hΔ hk1 (by omega) h1
  · exact hasDisjointPaths_symm (lemma_4_2 hΔ hk1 (by omega) h2)

/-- Counting walks of length `m` starting at `x`: lower bound `δ ^ m` and upper bound `Δ ^ m`. -/
private lemma card_walks_bounds {n δ Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hδ : ∀ v : Fin n, δ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card)
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ) :
    ∀ (m : ℕ) (v : Fin n), δ ^ m ≤ Fintype.card (WalkK G m v) ∧ Fintype.card (WalkK G m v) ≤ Δ ^ m := by
  intro m
  induction m with
  | zero =>
    intro v
    have h1 : Fintype.card (WalkK G 0 v) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => v, rfl, fun s => Fin.elim0 s⟩, fun w => ?_⟩
      apply Subtype.ext; funext s; fin_cases s; exact w.2.1
    rw [h1, pow_zero, pow_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ r ih =>
    intro v
    -- Bijection `WalkK G (r + 1) v ≃ Σ u : {u : Fin n // G.Adj v u}, WalkK G r u.1`!
    let e : WalkK G (r + 1) v ≃ Σ u : {u : Fin n // G.Adj v u}, WalkK G r u.1 :=
      { toFun := fun w =>
          ⟨⟨w.1 ⟨1, by omega⟩, by
            have := w.2.2 ⟨0, by omega⟩
            simpa [w.2.1] using this⟩,
           ⟨fun s => w.1 s.succ, rfl, fun s => w.2.2 s.succ⟩⟩
        invFun := fun ⟨u, w⟩ =>
          ⟨Fin.cases v w.1, rfl, fun s => by
            refine Fin.cases ?_ (fun s' => ?_) s
            · simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, w.2.1]
              exact u.2
            · simp only [Fin.castSucc_succ, Fin.cases_succ]
              exact w.2.2 s'⟩
        left_inv := fun w => by
          apply Subtype.ext; funext s
          refine Fin.cases ?_ (fun s' => ?_) s
          · simp [w.2.1]
          · simp
        right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw0, hwadj⟩⟩ => by
          dsimp only at hw0 ⊢
          have hsig : ∀ {u₁ u₂ : {u : Fin n // G.Adj v u}} (w₁ : WalkK G r u₁.1) (w₂ : WalkK G r u₂.1),
              u₁.1 = u₂.1 → w₁.1 = w₂.1 →
              (⟨u₁, w₁⟩ : Σ u : {u : Fin n // G.Adj v u}, WalkK G r u.1) = ⟨u₂, w₂⟩ := by
            intro u₁ u₂ w₁ w₂ hu' hw'
            have hu'' : u₁ = u₂ := Subtype.ext hu'
            subst hu''
            congr 1
            exact Subtype.ext hw'
          refine hsig _ _ ?_ (by funext s; simp)
          change Fin.cases v w (0 : Fin (r + 1)).succ = u
          rw [Fin.cases_succ]
          exact hw0 }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hdeg_eq : Fintype.card {u : Fin n // G.Adj v u} = (Finset.univ.filter (fun u => G.Adj v u)).card := by
      rw [Fintype.card_subtype]
    constructor
    · calc
        δ ^ (r + 1) = δ * δ ^ r := by rw [pow_succ, mul_comm]
        _ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card * δ ^ r := Nat.mul_le_mul_right _ (hδ v)
        _ = ∑ _u : {u : Fin n // G.Adj v u}, δ ^ r := by rw [Finset.sum_const, Finset.card_univ, hdeg_eq, smul_eq_mul]
        _ ≤ ∑ u : {u : Fin n // G.Adj v u}, Fintype.card (WalkK G r u.1) :=
          Finset.sum_le_sum (fun u _ => (ih u.1).1)
    · calc
        ∑ u : {u : Fin n // G.Adj v u}, Fintype.card (WalkK G r u.1)
            ≤ ∑ _u : {u : Fin n // G.Adj v u}, Δ ^ r := Finset.sum_le_sum (fun u _ => (ih u.1).2)
        _ = (Finset.univ.filter (fun u => G.Adj v u)).card * Δ ^ r := by
          rw [Finset.sum_const, Finset.card_univ, hdeg_eq, smul_eq_mul]
        _ ≤ Δ * Δ ^ r := Nat.mul_le_mul_right _ (hΔ v)
        _ = Δ ^ (r + 1) := by rw [pow_succ, mul_comm]

/-- Walks of length `2 * k` encoded as functions `Fin (2 * k + 1) → Fin n`. -/
abbrev WalkAll {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Type :=
  {W : Fin (m + 1) → Fin n // ∀ s : Fin m, G.Adj (W s.castSucc) (W s.succ)}

/-- **Janzer Lemma 4.5 (for `S = Finset.univ`) (`lemma_4_5`):**
In a `K_t^(2k - 1)`-free `K`-almost-regular graph with `r ≤ δ ^ k` (where `r ≥ 2` is the
`k`-color Ramsey number `R_k(t)`), at least `n * δ ^ (2 * k) / r ^ 2` walks `W` of length `2 * k`
either repeat a vertex (`¬ W.Injective`) OR are simple paths with `(W (k - ℓ), W (k + ℓ))`
`(i, j)`-poor for all `1 ≤ ℓ ≤ k` and `0 ≤ i, j < k`. -/
private lemma lemma_4_5 {n t k K δ r : ℕ} {G : SimpleGraph (Fin n)}
    (hk1 : 1 ≤ k) (hreg : IsAlmostRegular G K δ)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (hr2 : 2 ≤ r) (hr_ramsey : ∀ {V : Type} [DecidableEq V] (Gs : Fin k → SimpleGraph V) (S : Finset V),
      r ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c : Fin k, (Gs c).Adj x y) →
      ∃ c : Fin k, ∃ A ⊆ S, A.card = t ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (Gs c).Adj x y)
    (hrδ : r ≤ δ ^ k) :
    let M := t + t.choose 2 * (2 * k - 1) + 1
    let Δ := K * δ
    n * δ ^ (2 * k) ≤
      r ^ 2 * (Finset.univ.filter (fun W : WalkAll G (2 * k) => ¬ Function.Injective W.1)).card +
      r ^ 2 * ((allPaths G (2 * k)).filter (fun P =>
        ∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
          ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2))).card := by
  set M := t + t.choose 2 * (2 * k - 1) + 1
  set Δ := K * δ
  let RepWalks := Finset.univ.filter (fun W : WalkAll G (2 * k) => ¬ Function.Injective W.1)
  let PoorPaths := (allPaths G (2 * k)).filter (fun P =>
    ∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
      ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2))
  -- For each `v : Fin n`, `auxGraph G M k Δ v` is `K_r`-free, so it has `≥ δ^(2k) / r^2` ordered non-edges!
  let nonEdges : (v : Fin n) → Finset (WalkK G k v × WalkK G k v) := fun v =>
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2 ∧ ¬ (auxGraph G M k Δ v).Adj p.1 p.2)
  have hnonEdges_lb : ∀ v : Fin n, δ ^ (2 * k) ≤ r ^ 2 * (nonEdges v).card := by
    intro v
    have hcard_ge : δ ^ k ≤ (Finset.univ : Finset (WalkK G k v)).card := by
      rw [Finset.card_univ]
      exact (card_walks_bounds (fun u => (hreg u).1) (fun u => (hreg u).2) k v).1
    have hKr_free : ∀ A ⊆ (Finset.univ : Finset (WalkK G k v)), A.card = r →
        ¬ ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₁ ≠ w₂ → (auxGraph G M k Δ v).Adj w₁ w₂ := by
      intro A _ hAcard hAclique
      obtain ⟨ℓ, B, _, hBcard, hBclique⟩ := hr_ramsey (fun ℓ => auxGraphL G M k Δ v ℓ) A (le_of_eq hAcard.symm) hAclique
      exact lemma_4_4 (fun u => (hreg u).2) hk1 hfree v ℓ B hBcard hBclique
    have htur := turan_ordered_nonedges (auxGraph G M k Δ v) hr2 (hrδ.trans hcard_ge) hKr_free
    calc
      δ ^ (2 * k) = (δ ^ k) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (Finset.univ : Finset (WalkK G k v)).card ^ 2 := Nat.pow_le_pow_left hcard_ge 2
      _ ≤ r ^ 2 * (nonEdges v).card := htur
  -- Inject `Σ v, nonEdges v` into `RepWalks ⊕ PoorPaths`!
  let stitch : ∀ v : Fin n, WalkK G k v → WalkK G k v → WalkAll G (2 * k) := fun v w₁ w₂ =>
    ⟨fun s => if h : s.1 ≤ k then w₁.1 ⟨k - s.1, by omega⟩ else w₂.1 ⟨s.1 - k, by omega⟩, fun s => by
      by_cases h1 : s.1 + 1 ≤ k
      · have h0 : s.1 ≤ k := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        have hstep := w₁.2.2 ⟨k - (s.1 + 1), by omega⟩
        have heq1 : (⟨k - (s.1 + 1), by omega⟩ : Fin k).succ = ⟨k - s.1, by omega⟩ := by ext; simp; omega
        rw [heq1] at hstep
        exact G.symm.symm _ _ hstep
      · by_cases h0 : s.1 ≤ k
        · have hsk : s.1 = k := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hsub0 : (⟨k - s.1, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp; omega
          have hsub1 : (⟨s.1 + 1 - k, by omega⟩ : Fin (k + 1)) = (⟨0, hk1⟩ : Fin k).succ := by ext; simp; omega
          have h2 : G.Adj (w₂.1 0) (w₂.1 (⟨0, hk1⟩ : Fin k).succ) := w₂.2.2 ⟨0, hk1⟩
          rw [w₂.2.1] at h2
          rw [hsub0, hsub1, w₁.2.1]
          exact h2
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hstep := w₂.2.2 ⟨s.1 - k, by omega⟩
          have heq1 : (⟨s.1 - k, by omega⟩ : Fin k).castSucc = ⟨s.1 - k, by omega⟩ := rfl
          have heq2 : (⟨s.1 - k, by omega⟩ : Fin k).succ = ⟨s.1 + 1 - k, by omega⟩ := by ext; simp; omega
          rw [heq1, heq2] at hstep
          exact hstep⟩
  have hstitch_inj : ∀ (p₁ p₂ : Σ v : Fin n, WalkK G k v × WalkK G k v),
      stitch p₁.1 p₁.2.1 p₁.2.2 = stitch p₂.1 p₂.2.1 p₂.2.2 → p₁ = p₂ := by
    intro ⟨v₁, w1a, w1b⟩ ⟨v₂, w2a, w2b⟩ heq
    have hfun : ∀ s : Fin (2 * k + 1), (stitch v₁ w1a w1b).1 s = (stitch v₂ w2a w2b).1 s :=
      fun s => congrArg (fun W => W.1 s) heq
    have hv : v₁ = v₂ := by
      have hk := hfun ⟨k, by omega⟩
      simp only [stitch, le_refl, ↓reduceDIte, Nat.sub_self] at hk
      exact w1a.2.1.symm.trans (hk.trans w2a.2.1)
    subst hv
    have hw1 : w1a = w2a := by
      apply Subtype.ext; funext t
      have ht := hfun ⟨k - t.1, by omega⟩
      simp only [stitch, show k - t.1 ≤ k by omega, ↓reduceDIte] at ht
      have hsub : k - (k - t.1) = t.1 := by omega
      convert ht using 2 <;> ext <;> simp [hsub]
    have hw2 : w1b = w2b := by
      apply Subtype.ext; funext t
      by_cases ht0 : t.1 = 0
      · have : t = 0 := Fin.ext ht0
        rw [this, w1b.2.1, w2b.2.1]
      · have ht := hfun ⟨k + t.1, by omega⟩
        simp only [stitch, show ¬ (k + t.1 ≤ k) by omega, ↓reduceDIte] at ht
        have hsub : k + t.1 - k = t.1 := by omega
        convert ht using 2 <;> ext <;> simp [hsub]
    rw [hw1, hw2]
  let AllPairs := (Finset.univ : Finset (Fin n)).sigma nonEdges
  let Split1 := AllPairs.filter (fun p => ¬ Function.Injective (stitch p.1 p.2.1 p.2.2).1)
  let Split2 := AllPairs.filter (fun p => Function.Injective (stitch p.1 p.2.1 p.2.2).1)
  have hSplit1_le : Split1.card ≤ RepWalks.card := by
    refine Finset.card_le_card_of_injOn (fun p => stitch p.1 p.2.1 p.2.2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ heq; exact hstitch_inj p₁ p₂ heq
  have hSplit2_le : Split2.card ≤ PoorPaths.card := by
    refine Finset.card_le_card_of_injOn (fun p => List.ofFn (stitch p.1 p.2.1 p.2.2).1) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe]
      rcases hp with ⟨hpAll, hinjW⟩
      rcases Finset.mem_sigma.mp hpAll with ⟨_, hpNE⟩
      rcases Finset.mem_filter.mp hpNE with ⟨_, _, hnotAdj⟩
      let W := stitch p.1 p.2.1 p.2.2
      have hWpath : IsPath G (List.ofFn W.1) := by
        refine ⟨List.nodup_ofFn.mpr hinjW, by simp, fun s hs => ?_⟩
        rw [List.length_ofFn] at hs
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact W.2 ⟨s, by omega⟩
      refine Finset.mem_filter.mpr ⟨(mem_allPaths_iff G (2 * k) _).mpr ⟨hWpath, List.length_ofFn⟩, ?_⟩
      intro ℓ i j h1 h2 hrich
      apply hnotAdj
      refine ⟨ℓ, ?_, ?_, ?_, i, j, Or.inl ?_⟩
      · intro a b heq
        have hidx1 : (⟨k - (a.1 + 1), by omega⟩ : Fin (2 * k + 1)) ≠ ⟨k + (b.1 + 1), by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        apply hidx1 (hinjW ?_)
        simp only [stitch, show k - (a.1 + 1) ≤ k by omega, show ¬ (k + (b.1 + 1) ≤ k) by omega, ↓reduceDIte]
        have heq1 : (⟨k - (k - (a.1 + 1)), by omega⟩ : Fin (k + 1)) = a.succ := by ext; simp; omega
        have heq2 : (⟨k + (b.1 + 1) - k, by omega⟩ : Fin (k + 1)) = b.succ := by ext; simp
        rw [heq1, heq2]; exact heq
      · intro a b hab
        have hidx := @hinjW ⟨k - a.1, by omega⟩ ⟨k - b.1, by omega⟩ (by
          simp only [stitch, show k - a.1 ≤ k by omega, show k - b.1 ≤ k by omega, ↓reduceDIte]
          have e1 : (⟨k - (k - a.1), by omega⟩ : Fin (k + 1)) = a := by ext; simp; omega
          have e2 : (⟨k - (k - b.1), by omega⟩ : Fin (k + 1)) = b := by ext; simp; omega
          rw [e1, e2]; exact hab)
        have := congrArg Fin.val hidx; simp at this; ext; omega
      · intro a b hab
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · ext; omega
        · have hidx := @hinjW ⟨k, by omega⟩ ⟨k + b.1, by omega⟩ (by
            simp only [stitch, le_refl, show ¬ (k + b.1 ≤ k) by omega, ↓reduceDIte, Nat.sub_self]
            have ha' : a = 0 := Fin.ext ha0
            have h0fin : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
            have e2 : (⟨k + b.1 - k, by omega⟩ : Fin (k + 1)) = b := by ext; simp
            rw [h0fin, p.2.1.2.1, e2]
            exact p.2.2.2.1.symm.trans (ha' ▸ hab))
          have := congrArg Fin.val hidx; dsimp only at this; omega
        · have hidx := @hinjW ⟨k + a.1, by omega⟩ ⟨k, by omega⟩ (by
            simp only [stitch, le_refl, show ¬ (k + a.1 ≤ k) by omega, ↓reduceDIte, Nat.sub_self]
            have hb' : b = 0 := Fin.ext hb0
            have h0fin : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
            have e1 : (⟨k + a.1 - k, by omega⟩ : Fin (k + 1)) = a := by ext; simp
            rw [h0fin, p.2.1.2.1, e1]
            exact (hb' ▸ hab).trans p.2.2.2.1)
          have := congrArg Fin.val hidx; dsimp only at this; omega
        · have hidx := @hinjW ⟨k + a.1, by omega⟩ ⟨k + b.1, by omega⟩ (by
            simp only [stitch, show ¬ (k + a.1 ≤ k) by omega, show ¬ (k + b.1 ≤ k) by omega, ↓reduceDIte]
            have e1 : (⟨k + a.1 - k, by omega⟩ : Fin (k + 1)) = a := by ext; simp
            have e2 : (⟨k + b.1 - k, by omega⟩ : Fin (k + 1)) = b := by ext; simp
            rw [e1, e2]; exact hab)
          have := congrArg Fin.val hidx; dsimp only at this; ext; omega
      · rw [List.getElem_ofFn, List.getElem_ofFn] at hrich
        simp only [stitch, show k - (ℓ.1 + 1) ≤ k by omega, show ¬ (k + (ℓ.1 + 1) ≤ k) by omega, ↓reduceDIte] at hrich
        have e1 : (⟨k - (k - (ℓ.1 + 1)), by omega⟩ : Fin (k + 1)) = ℓ.succ := by ext; simp; omega
        have e2 : (⟨k + (ℓ.1 + 1) - k, by omega⟩ : Fin (k + 1)) = ℓ.succ := by ext; simp
        rw [e1, e2] at hrich
        exact hrich
    · intro p₁ _ p₂ _ heq
      have hW : stitch p₁.1 p₁.2.1 p₁.2.2 = stitch p₂.1 p₂.2.1 p₂.2.2 := by
        apply Subtype.ext; funext s
        have h := congrArg (fun L => L[s.1]?) heq
        simp only [List.getElem?_ofFn, s.2, ↓reduceDIte, Option.some.injEq] at h
        exact h
      exact hstitch_inj p₁ p₂ hW
  have hAll_eq : AllPairs.card = Split1.card + Split2.card := by
    dsimp only [Split1, Split2]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  calc
    n * δ ^ (2 * k) = ∑ _v : Fin n, δ ^ (2 * k) := by simp
    _ ≤ ∑ v : Fin n, r ^ 2 * (nonEdges v).card := Finset.sum_le_sum (fun v _ => hnonEdges_lb v)
    _ = r ^ 2 * ∑ v : Fin n, (nonEdges v).card := (Finset.mul_sum _ _ _).symm
    _ = r ^ 2 * AllPairs.card := by rw [Finset.card_sigma]
    _ = r ^ 2 * Split1.card + r ^ 2 * Split2.card := by rw [hAll_eq, mul_add]
    _ ≤ r ^ 2 * RepWalks.card + r ^ 2 * PoorPaths.card :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hSplit1_le) (Nat.mul_le_mul_left _ hSplit2_le)

/-- **Janzer Lemma 4.6 (`lemma_4_6`):**
In a graph of max degree `≤ Δ`, the number of non-injective walks of length `m` (`1 ≤ m`) is at
most `(m + 1) ^ 2 * n * Δ ^ (m - 1)`. -/
private lemma lemma_4_6 {n m Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    (hm1 : 1 ≤ m) :
    (Finset.univ.filter (fun W : WalkAll G m => ¬ Function.Injective W.1)).card ≤
      (m + 1) ^ 2 * n * Δ ^ (m - 1) := by
  let idxPairs := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
  have hcover :
      Finset.univ.filter (fun W : WalkAll G m => ¬ Function.Injective W.1) ⊆
      idxPairs.biUnion (fun ab =>
        Finset.univ.filter (fun W : WalkAll G m => W.1 ab.1 = W.1 ab.2)) := by
    intro W hW
    have hnot := (Finset.mem_filter.mp hW).2
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨a, b, hab, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  have hfiber : ∀ ab ∈ idxPairs,
      (Finset.univ.filter (fun W : WalkAll G m => W.1 ab.1 = W.1 ab.2)).card ≤ n * Δ ^ (m - 1) := by
    intro ⟨a, b⟩ hab
    have hlt : a.1 < b.1 := (Finset.mem_filter.mp hab).2
    -- Inject `{W : WalkAll G m // W.1 a = W.1 b}` into `Σ z : Fin n, WalkK G a.1 z × WalkK G (b.1 - a.1 - 1) z × WalkK G (m - b.1) z`!
    let Target := Σ z : Fin n, WalkK G a.1 z × WalkK G (b.1 - a.1 - 1) z × WalkK G (m - b.1) z
    let fInj : {W : WalkAll G m // W.1 a = W.1 b} → Target := fun W =>
      ⟨W.1.1 a,
        ⟨fun s => W.1.1 ⟨a.1 - s.1, by omega⟩, by simp, fun s => by
          have hstep := W.1.2 ⟨a.1 - (s.1 + 1), by omega⟩
          have e1 : (⟨a.1 - (s.1 + 1), by omega⟩ : Fin m).succ = ⟨a.1 - s.1, by omega⟩ := by ext; simp; omega
          rw [e1] at hstep; exact G.symm.symm _ _ hstep⟩,
        ⟨fun s => W.1.1 ⟨a.1 + s.1, by omega⟩, by simp, fun s => by
          have hstep := W.1.2 ⟨a.1 + s.1, by omega⟩
          have e1 : (⟨a.1 + s.1, by omega⟩ : Fin m).castSucc = ⟨a.1 + s.1, by omega⟩ := rfl
          have e2 : (⟨a.1 + s.1, by omega⟩ : Fin m).succ = ⟨a.1 + (s.1 + 1), by omega⟩ := by ext; simp; omega
          rw [e1, e2] at hstep; exact hstep⟩,
        ⟨fun s => W.1.1 ⟨b.1 + s.1, by omega⟩, by
          dsimp only
          have hEq : (⟨b.1 + (0 : Fin (m - b.1 + 1)).1, by omega⟩ : Fin (m + 1)) = b := by ext; simp
          rw [hEq]; exact W.2.symm,
         fun s => by
          have hstep := W.1.2 ⟨b.1 + s.1, by omega⟩
          have e1 : (⟨b.1 + s.1, by omega⟩ : Fin m).castSucc = ⟨b.1 + s.1, by omega⟩ := rfl
          have e2 : (⟨b.1 + s.1, by omega⟩ : Fin m).succ = ⟨b.1 + (s.1 + 1), by omega⟩ := by ext; simp; omega
          rw [e1, e2] at hstep; exact hstep⟩⟩
    have hfInj : Function.Injective fInj := by
      intro W₁ W₂ heq
      have hleft : (fun t : Fin (a.1 + 1) => (fInj W₁).2.1.1 t) = (fun t => (fInj W₂).2.1.1 t) :=
        congrArg (fun x : Target => x.2.1.1) heq
      have hmid : (fun t : Fin (b.1 - a.1 - 1 + 1) => (fInj W₁).2.2.1.1 t) = (fun t => (fInj W₂).2.2.1.1 t) :=
        congrArg (fun x : Target => x.2.2.1.1) heq
      have hright : (fun t : Fin (m - b.1 + 1) => (fInj W₁).2.2.2.1 t) = (fun t => (fInj W₂).2.2.2.1 t) :=
        congrArg (fun x : Target => x.2.2.2.1) heq
      apply Subtype.ext; apply Subtype.ext; funext s
      by_cases hs1 : s.1 ≤ a.1
      · have h := congrFun hleft ⟨a.1 - s.1, by omega⟩
        dsimp only [fInj] at h
        have e : (⟨a.1 - (a.1 - s.1), by omega⟩ : Fin (m + 1)) = s := by ext; simp; omega
        simpa [e] using h
      · by_cases hs2 : s.1 < b.1
        · have h := congrFun hmid ⟨s.1 - a.1, by omega⟩
          dsimp only [fInj] at h
          have e : (⟨a.1 + (s.1 - a.1), by omega⟩ : Fin (m + 1)) = s := by ext; simp; omega
          simpa [e] using h
        · have h := congrFun hright ⟨s.1 - b.1, by omega⟩
          dsimp only [fInj] at h
          have e : (⟨b.1 + (s.1 - b.1), by omega⟩ : Fin (m + 1)) = s := by ext; simp; omega
          simpa [e] using h
    have hinj :
        (Finset.univ.filter (fun W : WalkAll G m => W.1 a = W.1 b)).card ≤
        Fintype.card Target := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_le_of_injective fInj hfInj
    refine hinj.trans ?_
    rw [Fintype.card_sigma]
    have h0 : ∀ v : Fin n, 0 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := fun _ => Nat.zero_le _
    calc
      ∑ z : Fin n, Fintype.card (WalkK G a.1 z × WalkK G (b.1 - a.1 - 1) z × WalkK G (m - b.1) z)
          = ∑ z : Fin n, Fintype.card (WalkK G a.1 z) *
              (Fintype.card (WalkK G (b.1 - a.1 - 1) z) * Fintype.card (WalkK G (m - b.1) z)) := by
        refine Finset.sum_congr rfl (fun _ _ => by rw [Fintype.card_prod, Fintype.card_prod])
      _ ≤ ∑ _z : Fin n, Δ ^ a.1 * (Δ ^ (b.1 - a.1 - 1) * Δ ^ (m - b.1)) := by
        refine Finset.sum_le_sum (fun z _ => Nat.mul_le_mul
          (card_walks_bounds h0 hΔ a.1 z).2
          (Nat.mul_le_mul (card_walks_bounds h0 hΔ (b.1 - a.1 - 1) z).2 (card_walks_bounds h0 hΔ (m - b.1) z).2))
      _ = n * (Δ ^ a.1 * (Δ ^ (b.1 - a.1 - 1) * Δ ^ (m - b.1))) := by simp
      _ = n * Δ ^ (a.1 + ((b.1 - a.1 - 1) + (m - b.1))) := by rw [← pow_add, ← pow_add]
      _ = n * Δ ^ (m - 1) := by congr 2; omega
  calc
    ∑ ab ∈ idxPairs, (Finset.univ.filter (fun W : WalkAll G m => W.1 ab.1 = W.1 ab.2)).card
        ≤ ∑ _ab ∈ idxPairs, n * Δ ^ (m - 1) := Finset.sum_le_sum hfiber
    _ = idxPairs.card * (n * Δ ^ (m - 1)) := by simp
    _ ≤ (m + 1) ^ 2 * (n * Δ ^ (m - 1)) := by
      refine Nat.mul_le_mul_right _ ?_
      refine (Finset.card_le_univ idxPairs).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, sq]
    _ = (m + 1) ^ 2 * n * Δ ^ (m - 1) := by ring

/-- **Janzer Lemma 4.7 (`lemma_4_7`):**
Under the hypotheses of `lemma_3_1`, the number of paths of length `2 * k` that contain a
subpath of length `k` which is not `L`-good is at most `2 * (k + 1) ^ 3 * n * (K * δ) ^ (2 * k) / L`. -/
private lemma lemma_4_7 {n t k K δ L : ℕ} {G : SimpleGraph (Fin n)}
    (ht2 : 2 ≤ t) (hk1 : 1 ≤ k) (hK1 : 1 ≤ K)
    (hreg : IsAlmostRegular G K δ)
    (hfree : ¬ HasBalancedSubdivision G t (2 * k))
    (hL_big : 100 * k ^ 2 * (2 * (t + t.choose 2 * (2 * k + 1) + 2) + 2) ≤ L)
    (hδ_big : L ^ (20 * (t + t.choose 2 * (2 * k + 1) + 2) * 5 ^ k) ≤ δ) :
    L * ((allPaths G (2 * k)).filter (fun P =>
      ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k)))).card ≤
      2 * (k + 1) ^ 3 * n * (K * δ) ^ (2 * k) := by
  set Δ := K * δ
  have hΔ_max : ∀ u : Fin n, (Finset.univ.filter (fun w => G.Adj u w)).card ≤ Δ := fun u => (hreg u).2
  let BadK := (allPaths G k).filter (fun Q => ¬ IsGoodPath G L k Q)
  have hcover :
      (allPaths G (2 * k)).filter (fun P =>
        ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k))) ⊆
      (Finset.range (k + 1)).biUnion (fun j =>
        BadK.biUnion (fun Q => (allPaths G (2 * k)).filter (fun P => subpath P j (j + k) = Q))) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPall, j, hj, hnot⟩
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases (mem_allPaths_iff G (2 * k) P).mp hPall with ⟨hPpath, hPlen⟩
    refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨subpath P j (j + k),
      Finset.mem_filter.mpr ⟨(mem_allPaths_iff G k _).mpr
        ⟨isPath_subpath hPpath (by omega) (by omega), by rw [subpath_length (by omega) (by omega)]; omega⟩, hnot⟩,
      Finset.mem_filter.mpr ⟨hPall, rfl⟩⟩⟩
  have hfiber : ∀ j ∈ Finset.range (k + 1), ∀ Q ∈ BadK,
      ((allPaths G (2 * k)).filter (fun P => subpath P j (j + k) = Q)).card ≤ Δ ^ k := by
    intro j hj Q hQ
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases (mem_allPaths_iff G k Q).mp (Finset.mem_filter.mp hQ).1 with ⟨hQpath, hQlen⟩
    have hQne := hQpath.2.1
    let u := Q[0]'(List.length_pos_iff.mpr hQne)
    let w := Q.getLast hQne
    have hinj :
        ((allPaths G (2 * k)).filter (fun P => subpath P j (j + k) = Q)).card ≤
        (pathsFrom G j u ×ˢ pathsFrom G (k - j) w).card := by
      refine Finset.card_le_card_of_injOn (fun P => ((subpath P 0 j).reverse, subpath P (j + k) (2 * k))) ?_ ?_
      · intro P hP
        rw [Finset.mem_coe, Finset.mem_filter] at hP
        rcases (mem_allPaths_iff G (2 * k) P).mp hP.1 with ⟨hPpath, hPlen⟩
        have hLlen : (subpath P 0 j).length = j + 1 := subpath_length (Nat.zero_le _) (by omega)
        have hRlen : (subpath P (j + k) (2 * k)).length = k - j + 1 := by
          rw [subpath_length (by omega) (by omega)]; omega
        have hLne : (subpath P 0 j).reverse ≠ [] := fun h => by
          have := congrArg List.length h; rw [List.length_reverse, hLlen, List.length_nil] at this; omega
        have hRne : subpath P (j + k) (2 * k) ≠ [] := fun h => by rw [h] at hRlen; simp at hRlen
        rw [Finset.mem_coe, Finset.mem_product, mem_pathsFrom_iff, mem_pathsFrom_iff]
        refine ⟨⟨isPath_reverse (isPath_subpath hPpath (Nat.zero_le _) (by omega)),
          by rw [List.length_reverse, hLlen], hLne, ?_⟩,
          ⟨isPath_subpath hPpath (by omega) (by omega), hRlen, hRne, ?_⟩⟩
        · rw [List.getElem_reverse, subpath_getElem]
          have hQ0 : (subpath P j (j + k))[0]'(by rw [hP.2]; omega) = u := by
            dsimp only [u]; congr 1; exact hP.2
          rw [subpath_getElem] at hQ0
          convert hQ0 using 2; omega
        · rw [subpath_getElem]
          have hQl : (subpath P j (j + k))[k]'(by rw [hP.2]; omega) = w := by
            dsimp only [w]; rw [List.getLast_eq_getElem hQne]
            simp only [← hP.2]; congr 1; rw [hP.2]; omega
          rw [subpath_getElem] at hQl
          convert hQl using 2
      · intro P₁ h1 P₂ h2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have hlen1 := ((mem_allPaths_iff G (2 * k) P₁).mp h1.1).2
        have hlen2 := ((mem_allPaths_iff G (2 * k) P₂).mp h2.1).2
        have hA : subpath P₁ 0 j = subpath P₂ 0 j := List.reverse_injective (Prod.mk.inj heq).1
        have hB : subpath P₁ j (j + k) = subpath P₂ j (j + k) := h1.2.trans h2.2.symm
        have hC : subpath P₁ (j + k) (2 * k) = subpath P₂ (j + k) (2 * k) := (Prod.mk.inj heq).2
        refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
        by_cases h1t : t ≤ j
        · have htA : t < (subpath P₁ 0 j).length := by rw [subpath_length (Nat.zero_le _) (by omega)]; omega
          have htA2 : t < (subpath P₂ 0 j).length := by rw [← hA]; exact htA
          have g1 := subpath_getElem (P := P₁) (a := 0) (b := j) htA
          have g2 := subpath_getElem (P := P₂) (a := 0) (b := j) htA2
          have : (subpath P₁ 0 j)[t]'htA = (subpath P₂ 0 j)[t]'htA2 := by congr 1
          rw [g1, g2] at this; convert this using 2 <;> omega
        · by_cases h2t : t ≤ j + k
          · have htB : t - j < (subpath P₁ j (j + k)).length := by rw [subpath_length (by omega) (by omega)]; omega
            have htB2 : t - j < (subpath P₂ j (j + k)).length := by rw [← hB]; exact htB
            have g1 := subpath_getElem (P := P₁) (a := j) (b := j + k) htB
            have g2 := subpath_getElem (P := P₂) (a := j) (b := j + k) htB2
            have : (subpath P₁ j (j + k))[t - j]'htB = (subpath P₂ j (j + k))[t - j]'htB2 := by congr 1
            rw [g1, g2] at this; convert this using 2 <;> omega
          · have htC : t - (j + k) < (subpath P₁ (j + k) (2 * k)).length := by rw [subpath_length (by omega) (by omega)]; omega
            have htC2 : t - (j + k) < (subpath P₂ (j + k) (2 * k)).length := by rw [← hC]; exact htC
            have g1 := subpath_getElem (P := P₁) (a := j + k) (b := 2 * k) htC
            have g2 := subpath_getElem (P := P₂) (a := j + k) (b := 2 * k) htC2
            have : (subpath P₁ (j + k) (2 * k))[t - (j + k)]'htC = (subpath P₂ (j + k) (2 * k))[t - (j + k)]'htC2 := by congr 1
            rw [g1, g2] at this; convert this using 2 <;> omega
    refine hinj.trans ?_
    rw [Finset.card_product]
    calc
      (pathsFrom G j u).card * (pathsFrom G (k - j) w).card ≤ Δ ^ j * Δ ^ (k - j) :=
        Nat.mul_le_mul (card_pathsFrom_le hΔ_max j u) (card_pathsFrom_le hΔ_max (k - j) w)
      _ = Δ ^ (j + (k - j)) := (pow_add Δ _ _).symm
      _ = Δ ^ k := by congr 1; omega
  have hcard_le :
      ((allPaths G (2 * k)).filter (fun P =>
        ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k)))).card ≤
      (k + 1) * (BadK.card * Δ ^ k) := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ j ∈ Finset.range (k + 1),
          (BadK.biUnion (fun Q => (allPaths G (2 * k)).filter (fun P => subpath P j (j + k) = Q))).card
          ≤ ∑ j ∈ Finset.range (k + 1), ∑ Q ∈ BadK,
              ((allPaths G (2 * k)).filter (fun P => subpath P j (j + k) = Q)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ∑ _Q ∈ BadK, Δ ^ k :=
        Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun Q hQ => hfiber j hj Q hQ))
      _ = (k + 1) * (BadK.card * Δ ^ k) := by simp
  calc
    L * ((allPaths G (2 * k)).filter (fun P =>
        ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k)))).card
        ≤ L * ((k + 1) * (BadK.card * Δ ^ k)) := Nat.mul_le_mul_left L hcard_le
    _ = (k + 1) * (L * BadK.card) * Δ ^ k := by ring
    _ ≤ (k + 1) * (2 * (k + 1) ^ 2 * n * Δ ^ k) * Δ ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lemma_3_1 ht2 hk1 hK1 hreg hfree hL_big hδ_big))
    _ = 2 * (k + 1) ^ 3 * n * (Δ ^ k * Δ ^ k) := by ring
    _ = 2 * (k + 1) ^ 3 * n * Δ ^ (2 * k) := by rw [← pow_add]; congr 2; omega

/-- Helper: every nonempty subpath of an `L`-good path is `L`-good. -/
private lemma isGoodPath_subpath_of_isGoodPath {n L ℓ : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : P ∈ allPaths G ℓ) (hgood : IsGoodPath G L ℓ P)
    {a b : ℕ} (hab : a < b) (hb : b ≤ ℓ) :
    IsGoodPath G L (b - a) (subpath P a b) := by
  rcases (mem_allPaths_iff G ℓ P).mp hP with ⟨hPpath, hPlen⟩
  by_cases hfull : b - a = ℓ
  · have ha0 : a = 0 := by omega
    have hbℓ : b = ℓ := by omega
    subst ha0; subst hbℓ
    have hsub : subpath P 0 b = P := by
      unfold subpath; rw [List.drop_zero, Nat.sub_zero, ← hPlen, List.take_length]
    rw [Nat.sub_zero, hsub]; exact hgood
  · have hℓ2 : 2 ≤ ℓ := by omega
    rcases hgood with ⟨hPne, hPmem⟩
    have hPadm := goodPathsBetween_subset_adm G L ℓ _ _ hPmem
    obtain ⟨m, hℓeq⟩ := Nat.exists_eq_add_of_le' hℓ2
    rw [hℓeq, admPathsBetween, Finset.mem_filter] at hPadm
    have hsub := hPadm.2.2 a b hab (by omega) (by omega)
    rcases hsub with ⟨ha, hb', hmem⟩
    have hslen : (subpath P a b).length = b - a + 1 := subpath_length (by omega) (by omega)
    have hsne : subpath P a b ≠ [] := fun h => by rw [h] at hslen; simp at hslen
    refine ⟨hsne, ?_⟩
    convert hmem using 2
    · rw [subpath_getElem]; congr 1
    · rw [List.getLast_eq_getElem hsne, subpath_getElem]; congr 1; omega

/-- **Janzer Lemma 4.8 (`lemma_4_8`):**
If `P` is a path of length `2 * k` that is NOT `L`-good, yet every length-`k` subpath of `P`
IS `L`-good, and `L > max (2 * k) D`, then there exist `1 ≤ α, β ≤ k` with `α + β > k` such that
`HasDisjointPaths G (α + β) D (P[k - α]) (P[k + β])`. -/
private lemma lemma_4_8 {n k L D : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hk1 : 1 ≤ k) (hL_2k : 2 * k < L) (hL_D : D ≤ L)
    (hPall : P ∈ allPaths G (2 * k))
    (hNotGood : ¬ IsGoodPath G L (2 * k) P)
    (hGoodK : ∀ j ∈ Finset.range (k + 1), IsGoodPath G L k (subpath P j (j + k))) :
    ∃ α ∈ Finset.Icc 1 k, ∃ β ∈ Finset.Icc 1 k, k < α + β ∧
      ∃ (h1 : k - α < P.length) (h2 : k + β < P.length),
        HasDisjointPaths G (α + β) D (P[k - α]'h1) (P[k + β]'h2) := by
  rcases (mem_allPaths_iff G (2 * k) P).mp hPall with ⟨hPpath, hPlen⟩
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * k ∧ ∃ a : ℕ, a + d ≤ 2 * k ∧ ¬ IsGoodPath G L d (subpath P a (a + d)) := by
    refine ⟨2 * k, by omega, le_rfl, 0, by omega, ?_⟩
    have hsub : subpath P 0 (2 * k) = P := by
      unfold subpath; rw [List.drop_zero, Nat.sub_zero, ← hPlen, List.take_length]
    rw [Nat.zero_add, hsub]; exact hNotGood
  let d := Nat.find hex_d
  obtain ⟨hd1, hd2k, a, had2k, hnot_sub⟩ := Nat.find_spec hex_d
  have hd_min : ∀ d' < d, ¬ (1 ≤ d' ∧ d' ≤ 2 * k ∧ ∃ a', a' + d' ≤ 2 * k ∧ ¬ IsGoodPath G L d' (subpath P a' (a' + d'))) :=
    fun d' hd' => Nat.find_min hex_d hd'
  -- Must have `k < d`, otherwise `subpath P a (a + d)` sits inside some length-`k` subpath!
  have hdk : k < d := by
    by_contra hle
    push Not at hle
    let j := min a k
    have hj_le : j ≤ k := min_le_right a k
    have hja : j ≤ a := min_le_left a k
    have had_le : a + d ≤ j + k := by dsimp only [j]; omega
    have hgk := hGoodK j (Finset.mem_range.mpr (by omega))
    have hQall : subpath P j (j + k) ∈ allPaths G k :=
      (mem_allPaths_iff G k _).mpr ⟨isPath_subpath hPpath (by omega) (by omega),
        by rw [subpath_length (by omega) (by omega)]; omega⟩
    have hg_sub := isGoodPath_subpath_of_isGoodPath hQall hgk (a := a - j) (b := a + d - j) (by omega) (by omega)
    have hsub_eq : subpath (subpath P j (j + k)) (a - j) (a + d - j) = subpath P a (a + d) := by
      refine List.ext_getElem ?_ (fun t ht1 ht2 => ?_)
      · rw [subpath_length (by omega) (by rw [subpath_length (by omega) (by omega)]; omega),
            subpath_length (by omega) (by omega)]; omega
      · rw [subpath_getElem, subpath_getElem, subpath_getElem]; congr 1; omega
    have hlen_eq : a + d - j - (a - j) = d := by omega
    rw [hlen_eq, hsub_eq] at hg_sub
    exact hnot_sub hg_sub
  -- Set `α := k - a`, `β := a + d - k`!
  let α := k - a
  let β := a + d - k
  have hα1 : 1 ≤ α := by omega
  have hαk : α ≤ k := by omega
  have hβ1 : 1 ≤ β := by omega
  have hβk : β ≤ k := by omega
  have hαβ_eq : α + β = d := by omega
  have hsub_len : (subpath P a (a + d)).length = d + 1 := by rw [subpath_length (by omega) (by omega)]; omega
  have hsub_path : IsPath G (subpath P a (a + d)) := isPath_subpath hPpath (by omega) (by omega)
  have hd2 : 2 ≤ d := by omega
  -- By minimality of `d`, `subpath P a (a + d)` is `L`-admissible and not `L`-good, so its endpoints are `(d, L)`-bad!
  have hadm : IsAdmPath G L d (subpath P a (a + d)) := by
    refine ⟨hsub_path.2.1, ?_⟩
    obtain ⟨m, hdeq⟩ := Nat.exists_eq_add_of_le' hd2
    clear α β hα1 hαk hβ1 hβk hαβ_eq
    change 1 ≤ d at hd1
    change d ≤ 2 * k at hd2k
    change a + d ≤ 2 * k at had2k
    change ¬ IsGoodPath G L d (subpath P a (a + d)) at hnot_sub
    clear_value d
    subst hdeq
    rw [admPathsBetween, Finset.mem_filter, mem_pathsFrom_iff]
    refine ⟨⟨hsub_path, by omega, hsub_path.2.1, rfl⟩, ⟨hsub_path.2.1, rfl⟩, ?_⟩
    intro x y hxy hy hlt
    have hx_len : x < (subpath P a (a + (m + 2))).length := by omega
    have hy_len : y < (subpath P a (a + (m + 2))).length := by omega
    refine ⟨hx_len, hy_len, ?_⟩
    have hsub_sub : subpath (subpath P a (a + (m + 2))) x y = subpath P (a + x) (a + y) := by
      refine List.ext_getElem ?_ (fun t ht1 ht2 => ?_)
      · rw [subpath_length (by omega) hy_len, subpath_length (by omega) (by omega)]; omega
      · rw [subpath_getElem, subpath_getElem, subpath_getElem]; congr 1; omega
    have hgood_xy : IsGoodPath G L (y - x) (subpath P (a + x) (a + y)) := by
      by_contra hbad_xy
      apply hd_min (y - x) (by omega)
      refine ⟨by omega, by omega, a + x, by omega, ?_⟩
      have : a + x + (y - x) = a + y := by omega
      rw [this]; exact hbad_xy
    rcases hgood_xy with ⟨hne_xy, hmem_xy⟩
    have h0_eq : (subpath P (a + x) (a + y))[0]'(List.length_pos_iff.mpr hne_xy) =
        (subpath P a (a + (m + 2)))[x]'hx_len := by
      rw [subpath_getElem, subpath_getElem]; congr 1
    have hl_eq : (subpath P (a + x) (a + y)).getLast hne_xy =
        (subpath P a (a + (m + 2)))[y]'hy_len := by
      rw [List.getLast_eq_getElem hne_xy, subpath_getElem, subpath_getElem]
      congr 1; rw [subpath_length (by omega) (by omega)]; omega
    rw [hsub_sub, ← h0_eq, ← hl_eq]
    exact hmem_xy
  have h1_lt : k - α < P.length := by omega
  have h2_lt : k + β < P.length := by omega
  have hbad : IsBadPair G L d (P[k - α]'h1_lt) (P[k + β]'h2_lt) := by
    refine ⟨hd2, ?_⟩
    rcases hadm with ⟨hne, hmem⟩
    have h0eq : (subpath P a (a + d))[0]'(List.length_pos_iff.mpr hne) = P[k - α]'h1_lt := by
      rw [subpath_getElem]; congr 1; omega
    have hleq : (subpath P a (a + d)).getLast hne = P[k + β]'h2_lt := by
      rw [List.getLast_eq_getElem hne, subpath_getElem]; congr 1; omega
    rw [h0eq, hleq] at hmem
    by_contra hle; push Not at hle
    apply hnot_sub
    refine ⟨hne, ?_⟩
    rw [h0eq, hleq, goodPathsBetween_eq_ite G L d hd2]
    simp only [hle, ↓reduceIte]
    exact hmem
  obtain ⟨F, hFsub, hFcard, hFdisj⟩ := exists_disjoint_paths_of_bad G (by omega : d < L) hbad
  refine ⟨α, Finset.mem_Icc.mpr ⟨hα1, hαk⟩, β, Finset.mem_Icc.mpr ⟨hβ1, hβk⟩, by omega, h1_lt, h2_lt, ?_⟩
  rw [hαβ_eq]
  refine ⟨F, hL_D.trans hFcard, fun Q hQ => ?_, hFdisj⟩
  have hQadm := hFsub hQ
  rcases (mem_pathsFrom_iff G d _ Q).mp (admPathsBetween_subset_pathsFrom G L d _ _ hQadm) with
    ⟨hQp, hQl, hQne, hQ0⟩
  obtain ⟨m, hdeq⟩ := Nat.exists_eq_add_of_le' hd2
  rw [hdeq, admPathsBetween, Finset.mem_filter] at hQadm
  exact ⟨hQp, hQl, hQne, hQ0, hQadm.2.1.2⟩

/-- **Janzer Lemma 4.9 (`lemma_4_9`):**
In a graph of max degree `≤ Δ`, the number of paths `P ∈ allPaths G (2 * k)` such that
(i) `(P[k - ℓ], P[k + ℓ])` is `(i, j)`-poor for all `1 ≤ ℓ ≤ k` and `0 ≤ i, j < k`, and
(ii) there exist `1 ≤ α, β ≤ k` with `α + β > k` and `HasDisjointPaths G (α + β) ((M + 2)*(2*k + 1) + 1) P[k - α] P[k + β]`
is at most `k ^ 2 * (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1)`. -/
private lemma lemma_4_9 {n k M Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ Δ)
    (hk1 : 1 ≤ k) :
    ((allPaths G (2 * k)).filter (fun P =>
      (∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
        ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2)) ∧
      (∃ α ∈ Finset.Icc 1 k, ∃ β ∈ Finset.Icc 1 k, k < α + β ∧
        ∃ (h1 : k - α < P.length) (h2 : k + β < P.length),
          HasDisjointPaths G (α + β) ((M + 2) * (2 * k + 1) + 1) (P[k - α]'h1) (P[k + β]'h2)))).card ≤
      k ^ 2 * (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1) := by
  let abSet := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2)
  let TargetSet := (allPaths G (2 * k)).filter (fun P =>
    (∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
      ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2)) ∧
    (∃ α ∈ Finset.Icc 1 k, ∃ β ∈ Finset.Icc 1 k, k < α + β ∧
      ∃ (h1 : k - α < P.length) (h2 : k + β < P.length),
        HasDisjointPaths G (α + β) ((M + 2) * (2 * k + 1) + 1) (P[k - α]'h1) (P[k + β]'h2)))
  have hcover : TargetSet ⊆ abSet.biUnion (fun ab =>
      (allPaths G (2 * k)).filter (fun P =>
        (∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
          ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2)) ∧
        ∃ (h1 : k - ab.1 < P.length) (h2 : k + ab.2 < P.length),
          HasDisjointPaths G (ab.1 + ab.2) ((M + 2) * (2 * k + 1) + 1) (P[k - ab.1]'h1) (P[k + ab.2]'h2))) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPall, hpoor, α, hα, β, hβ, hgt, h1, h2, hdisj⟩
    exact Finset.mem_biUnion.mpr ⟨(α, β),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hβ⟩, hgt⟩,
      Finset.mem_filter.mpr ⟨hPall, hpoor, h1, h2, hdisj⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  have hfiber : ∀ ab ∈ abSet,
      ((allPaths G (2 * k)).filter (fun P =>
        (∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
          ¬ IsRichPair G M k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2)) ∧
        ∃ (h1 : k - ab.1 < P.length) (h2 : k + ab.2 < P.length),
          HasDisjointPaths G (ab.1 + ab.2) ((M + 2) * (2 * k + 1) + 1) (P[k - ab.1]'h1) (P[k + ab.2]'h2))).card ≤
      (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1) := by
    intro ⟨α, β⟩ hab
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨hα1, hαk⟩, ⟨hβ1, hβk⟩⟩, hαβ⟩
    set ℓ := α + β - k
    set i := k - β
    set j := k - α
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓk : ℓ ≤ k := by omega
    have hik : i < k := by omega
    have hjk : j < k := by omega
    have hmid_eq : 2 * k - i - j = α + β := by omega
    let Sαβ := (allPaths G (2 * k)).filter (fun P =>
      (∀ (ℓ' : Fin k) (i' j' : Fin k) (h1 : k - (ℓ'.1 + 1) < P.length) (h2 : k + (ℓ'.1 + 1) < P.length),
        ¬ IsRichPair G M k Δ i'.1 j'.1 (P[k - (ℓ'.1 + 1)]'h1) (P[k + (ℓ'.1 + 1)]'h2)) ∧
      ∃ (h1 : k - α < P.length) (h2 : k + β < P.length),
        HasDisjointPaths G (α + β) ((M + 2) * (2 * k + 1) + 1) (P[k - α]'h1) (P[k + β]'h2))
    -- Fiber `Sαβ` over the middle subpath `R := subpath P (k - ℓ) (k + ℓ) ∈ allPaths G (2 * ℓ)`!
    let MidAll := (allPaths G (2 * ℓ)).filter (fun R =>
      ∃ hne : R ≠ [], ¬ IsRichPair G M k Δ i j (R[0]'(List.length_pos_iff.mpr hne)) (R.getLast hne))
    have hcovR : Sαβ ⊆ MidAll.biUnion (fun R => Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rcases hP with ⟨hPall, hpoor, h1, h2, hdisj⟩
      rcases (mem_allPaths_iff G (2 * k) P).mp hPall with ⟨hPpath, hPlen⟩
      have hRlen : (subpath P (k - ℓ) (k + ℓ)).length = 2 * ℓ + 1 := by
        rw [subpath_length (by omega) (by omega)]; omega
      have hRne : subpath P (k - ℓ) (k + ℓ) ≠ [] := fun h => by rw [h] at hRlen; simp at hRlen
      have hRall : subpath P (k - ℓ) (k + ℓ) ∈ allPaths G (2 * ℓ) :=
        (mem_allPaths_iff G (2 * ℓ) _).mpr ⟨isPath_subpath hPpath (by omega) (by omega), hRlen⟩
      have hRpoor : ¬ IsRichPair G M k Δ i j
          ((subpath P (k - ℓ) (k + ℓ))[0]'(List.length_pos_iff.mpr hRne))
          ((subpath P (k - ℓ) (k + ℓ)).getLast hRne) := by
        have h0eq : (subpath P (k - ℓ) (k + ℓ))[0]'(List.length_pos_iff.mpr hRne) = P[k - ℓ]'(by omega) := by
          rw [subpath_getElem]; congr 1
        have hleq : (subpath P (k - ℓ) (k + ℓ)).getLast hRne = P[k + ℓ]'(by omega) := by
          rw [List.getLast_eq_getElem hRne, subpath_getElem]; congr 1; omega
        rw [h0eq, hleq]
        have hℓsub : ℓ - 1 + 1 = ℓ := by omega
        have h := hpoor ⟨ℓ - 1, by omega⟩ ⟨i, hik⟩ ⟨j, hjk⟩
          (by simp only [hℓsub]; omega) (by simp only [hℓsub]; omega)
        simpa only [hℓsub] using h
      exact Finset.mem_biUnion.mpr ⟨subpath P (k - ℓ) (k + ℓ),
        Finset.mem_filter.mpr ⟨hRall, hRne, hRpoor⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hPall, hpoor, h1, h2, hdisj⟩, rfl⟩⟩
    have hR_bound : ∀ R ∈ MidAll,
        (Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)).card ≤
        richThreshold M k Δ i j * Δ ^ (i + j) := by
      intro R hR
      rw [Finset.mem_filter] at hR
      rcases hR with ⟨hRall, hRne, hRpoor⟩
      rcases (mem_allPaths_iff G (2 * ℓ) R).mp hRall with ⟨hRpath, hRlen⟩
      let u := R[0]'(List.length_pos_iff.mpr hRne)
      let v := R.getLast hRne
      have huv_ne : u ≠ v := by
        dsimp only [u, v]
        rw [List.getLast_eq_getElem hRne]
        intro heq
        have := (List.Nodup.getElem_inj_iff hRpath.1).mp heq
        omega
      let RichPairs := (pathsFrom G i u ×ˢ pathsFrom G j v).filter (fun pq =>
        HasDisjointPaths G (2 * k - i - j) ((M + 2) * (2 * k + 1) + 1)
          (if h : pq.1 ≠ [] then pq.1.getLast h else u)
          (if h : pq.2 ≠ [] then pq.2.getLast h else v))
      have hRich_le : RichPairs.card ≤ richThreshold M k Δ i j := by
        by_contra hgt; push Not at hgt
        exact hRpoor ⟨huv_ne, hgt⟩
      -- Cover `Sαβ.filter (subpath = R)` by `(Q₁, Q₂) ∈ RichPairs`, then extend left `j` steps and right `i` steps!
      have hcovPQ : Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R) ⊆
          RichPairs.biUnion (fun pq =>
            (Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)).filter (fun P =>
              (subpath P (k - α) (k - ℓ)).reverse = pq.1 ∧ subpath P (k + ℓ) (k + β) = pq.2)) := by
        intro P hP
        rw [Finset.mem_filter] at hP
        rcases hP with ⟨hPS, hReq⟩
        rw [Finset.mem_filter] at hPS
        rcases hPS with ⟨hPall, hpoor, h1, h2, hdisj⟩
        rcases (mem_allPaths_iff G (2 * k) P).mp hPall with ⟨hPpath, hPlen⟩
        have hQ1len : (subpath P (k - α) (k - ℓ)).length = i + 1 := by rw [subpath_length (by omega) (by omega)]; omega
        have hQ2len : (subpath P (k + ℓ) (k + β)).length = j + 1 := by rw [subpath_length (by omega) (by omega)]; omega
        have hQ1ne : (subpath P (k - α) (k - ℓ)).reverse ≠ [] := fun h => by
          have := congrArg List.length h; rw [List.length_reverse, hQ1len, List.length_nil] at this; omega
        have hQ2ne : subpath P (k + ℓ) (k + β) ≠ [] := fun h => by rw [h] at hQ2len; simp at hQ2len
        have hQ1mem : (subpath P (k - α) (k - ℓ)).reverse ∈ pathsFrom G i u := by
          rw [mem_pathsFrom_iff]
          refine ⟨isPath_reverse (isPath_subpath hPpath (by omega) (by omega)),
            by rw [List.length_reverse, hQ1len], hQ1ne, ?_⟩
          rw [List.getElem_reverse, subpath_getElem]
          have hR0 : (subpath P (k - ℓ) (k + ℓ))[0]'(by rw [hReq]; omega) = u := by dsimp only [u]; congr 1
          rw [subpath_getElem] at hR0
          convert hR0 using 2; omega
        have hQ2mem : subpath P (k + ℓ) (k + β) ∈ pathsFrom G j v := by
          rw [mem_pathsFrom_iff]
          refine ⟨isPath_subpath hPpath (by omega) (by omega), hQ2len, hQ2ne, ?_⟩
          rw [subpath_getElem]
          have hRl : (subpath P (k - ℓ) (k + ℓ))[2 * ℓ]'(by rw [hReq]; omega) = v := by
            dsimp only [v]; rw [List.getLast_eq_getElem hRne]
            simp only [← hReq]; congr 1; rw [hReq]; omega
          rw [subpath_getElem] at hRl
          convert hRl using 2; omega
        have hlast1 : (subpath P (k - α) (k - ℓ)).reverse.getLast hQ1ne = P[k - α]'h1 := by
          rw [List.getLast_eq_getElem hQ1ne, List.getElem_reverse, subpath_getElem]; congr 1
          rw [List.length_reverse]; omega
        have hlast2 : (subpath P (k + ℓ) (k + β)).getLast hQ2ne = P[k + β]'h2 := by
          rw [List.getLast_eq_getElem hQ2ne, subpath_getElem]; congr 1; omega
        refine Finset.mem_biUnion.mpr ⟨((subpath P (k - α) (k - ℓ)).reverse, subpath P (k + ℓ) (k + β)),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ1mem, hQ2mem⟩, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hPall, hpoor, h1, h2, hdisj⟩, hReq⟩, rfl, rfl⟩⟩
        dsimp only
        rw [dite_eq_left hQ1ne, dite_eq_left hQ2ne, hlast1, hlast2, hmid_eq]
        exact hdisj
      refine (Finset.card_le_card hcovPQ).trans (Finset.card_biUnion_le.trans ?_)
      calc
        ∑ pq ∈ RichPairs, ((Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)).filter (fun P =>
            (subpath P (k - α) (k - ℓ)).reverse = pq.1 ∧ subpath P (k + ℓ) (k + β) = pq.2)).card
            ≤ ∑ _pq ∈ RichPairs, Δ ^ (i + j) := by
          refine Finset.sum_le_sum (fun pq hpq => ?_)
          have hpq_mem := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
          have h1ne : pq.1 ≠ [] := ((mem_pathsFrom_iff G i u pq.1).mp hpq_mem.1).1.2.1
          have h2ne : pq.2 ≠ [] := ((mem_pathsFrom_iff G j v pq.2).mp hpq_mem.2).1.2.1
          let w1 := pq.1.getLast h1ne
          let w2 := pq.2.getLast h2ne
          have hinj :
              ((Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)).filter (fun P =>
                (subpath P (k - α) (k - ℓ)).reverse = pq.1 ∧ subpath P (k + ℓ) (k + β) = pq.2)).card ≤
              (pathsFrom G j w1 ×ˢ pathsFrom G i w2).card := by
            refine Finset.card_le_card_of_injOn (fun P => ((subpath P 0 (k - α)).reverse, subpath P (k + β) (2 * k))) ?_ ?_
            · intro P hP
              rw [Finset.mem_coe, Finset.mem_filter] at hP
              rcases hP with ⟨hPR, hQ1eq, hQ2eq⟩
              have hPall := (Finset.mem_filter.mp (Finset.mem_filter.mp hPR).1).1
              rcases (mem_allPaths_iff G (2 * k) P).mp hPall with ⟨hPpath, hPlen⟩
              have hLlen : (subpath P 0 (k - α)).length = j + 1 := by rw [subpath_length (Nat.zero_le _) (by omega)]; omega
              have hRlen' : (subpath P (k + β) (2 * k)).length = i + 1 := by rw [subpath_length (by omega) (by omega)]; omega
              have hLne : (subpath P 0 (k - α)).reverse ≠ [] := fun h => by
                have := congrArg List.length h; rw [List.length_reverse, hLlen, List.length_nil] at this; omega
              have hRne' : subpath P (k + β) (2 * k) ≠ [] := fun h => by rw [h] at hRlen'; simp at hRlen'
              rw [Finset.mem_coe, Finset.mem_product, mem_pathsFrom_iff, mem_pathsFrom_iff]
              refine ⟨⟨isPath_reverse (isPath_subpath hPpath (Nat.zero_le _) (by omega)),
                by rw [List.length_reverse, hLlen], hLne, ?_⟩,
                ⟨isPath_subpath hPpath (by omega) (by omega), hRlen', hRne', ?_⟩⟩
              · rw [List.getElem_reverse, subpath_getElem]
                have hQ1l : (subpath P (k - α) (k - ℓ)).reverse.getLast (by rw [hQ1eq]; exact h1ne) = w1 := by
                  dsimp only [w1]; congr 1
                rw [List.getLast_eq_getElem, List.getElem_reverse, subpath_getElem] at hQ1l
                convert hQ1l using 2; rw [List.length_reverse, subpath_length (by omega) (by omega)]; omega
              · rw [subpath_getElem]
                have hQ2l : (subpath P (k + ℓ) (k + β)).getLast (by rw [hQ2eq]; exact h2ne) = w2 := by
                  dsimp only [w2]; congr 1
                rw [List.getLast_eq_getElem, subpath_getElem] at hQ2l
                convert hQ2l using 2; rw [subpath_length (by omega) (by omega)]; omega
            · intro P₁ h1 P₂ h2 heq
              rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
              have hReq1 := (Finset.mem_filter.mp h1.1).2
              have hReq2 := (Finset.mem_filter.mp h2.1).2
              have hlen1 := ((mem_allPaths_iff G (2 * k) P₁).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1).2
              have hlen2 := ((mem_allPaths_iff G (2 * k) P₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).1).2
              have hS1 : subpath P₁ 0 (k - α) = subpath P₂ 0 (k - α) := List.reverse_injective (Prod.mk.inj heq).1
              have hS2 : subpath P₁ (k - α) (k - ℓ) = subpath P₂ (k - α) (k - ℓ) :=
                List.reverse_injective (h1.2.1.trans h2.2.1.symm)
              have hS3 : subpath P₁ (k - ℓ) (k + ℓ) = subpath P₂ (k - ℓ) (k + ℓ) := hReq1.trans hReq2.symm
              have hS4 : subpath P₁ (k + ℓ) (k + β) = subpath P₂ (k + ℓ) (k + β) := h1.2.2.trans h2.2.2.symm
              have hS5 : subpath P₁ (k + β) (2 * k) = subpath P₂ (k + β) (2 * k) := (Prod.mk.inj heq).2
              refine List.ext_getElem (by omega) (fun t ht1 ht2 => ?_)
              by_cases c1 : t ≤ k - α
              · have htA : t < (subpath P₁ 0 (k - α)).length := by rw [subpath_length (Nat.zero_le _) (by omega)]; omega
                have htA2 : t < (subpath P₂ 0 (k - α)).length := by rw [← hS1]; exact htA
                have g1 := subpath_getElem (P := P₁) (a := 0) (b := k - α) htA
                have g2 := subpath_getElem (P := P₂) (a := 0) (b := k - α) htA2
                have : (subpath P₁ 0 (k - α))[t]'htA = (subpath P₂ 0 (k - α))[t]'htA2 := by congr 1
                rw [g1, g2] at this; convert this using 2 <;> omega
              · by_cases c2 : t ≤ k - ℓ
                · have htA : t - (k - α) < (subpath P₁ (k - α) (k - ℓ)).length := by rw [subpath_length (by omega) (by omega)]; omega
                  have htA2 : t - (k - α) < (subpath P₂ (k - α) (k - ℓ)).length := by rw [← hS2]; exact htA
                  have g1 := subpath_getElem (P := P₁) (a := k - α) (b := k - ℓ) htA
                  have g2 := subpath_getElem (P := P₂) (a := k - α) (b := k - ℓ) htA2
                  have : (subpath P₁ (k - α) (k - ℓ))[t - (k - α)]'htA = (subpath P₂ (k - α) (k - ℓ))[t - (k - α)]'htA2 := by congr 1
                  rw [g1, g2] at this; convert this using 2 <;> omega
                · by_cases c3 : t ≤ k + ℓ
                  · have htA : t - (k - ℓ) < (subpath P₁ (k - ℓ) (k + ℓ)).length := by rw [subpath_length (by omega) (by omega)]; omega
                    have htA2 : t - (k - ℓ) < (subpath P₂ (k - ℓ) (k + ℓ)).length := by rw [← hS3]; exact htA
                    have g1 := subpath_getElem (P := P₁) (a := k - ℓ) (b := k + ℓ) htA
                    have g2 := subpath_getElem (P := P₂) (a := k - ℓ) (b := k + ℓ) htA2
                    have : (subpath P₁ (k - ℓ) (k + ℓ))[t - (k - ℓ)]'htA = (subpath P₂ (k - ℓ) (k + ℓ))[t - (k - ℓ)]'htA2 := by congr 1
                    rw [g1, g2] at this; convert this using 2 <;> omega
                  · by_cases c4 : t ≤ k + β
                    · have htA : t - (k + ℓ) < (subpath P₁ (k + ℓ) (k + β)).length := by rw [subpath_length (by omega) (by omega)]; omega
                      have htA2 : t - (k + ℓ) < (subpath P₂ (k + ℓ) (k + β)).length := by rw [← hS4]; exact htA
                      have g1 := subpath_getElem (P := P₁) (a := k + ℓ) (b := k + β) htA
                      have g2 := subpath_getElem (P := P₂) (a := k + ℓ) (b := k + β) htA2
                      have : (subpath P₁ (k + ℓ) (k + β))[t - (k + ℓ)]'htA = (subpath P₂ (k + ℓ) (k + β))[t - (k + ℓ)]'htA2 := by congr 1
                      rw [g1, g2] at this; convert this using 2 <;> omega
                    · have htA : t - (k + β) < (subpath P₁ (k + β) (2 * k)).length := by rw [subpath_length (by omega) (by omega)]; omega
                      have htA2 : t - (k + β) < (subpath P₂ (k + β) (2 * k)).length := by rw [← hS5]; exact htA
                      have g1 := subpath_getElem (P := P₁) (a := k + β) (b := 2 * k) htA
                      have g2 := subpath_getElem (P := P₂) (a := k + β) (b := 2 * k) htA2
                      have : (subpath P₁ (k + β) (2 * k))[t - (k + β)]'htA = (subpath P₂ (k + β) (2 * k))[t - (k + β)]'htA2 := by congr 1
                      rw [g1, g2] at this; convert this using 2 <;> omega
          refine hinj.trans ?_
          rw [Finset.card_product]
          calc
            (pathsFrom G j w1).card * (pathsFrom G i w2).card ≤ Δ ^ j * Δ ^ i :=
              Nat.mul_le_mul (card_pathsFrom_le hΔ j w1) (card_pathsFrom_le hΔ i w2)
            _ = Δ ^ (i + j) := by rw [← pow_add, add_comm]
        _ = RichPairs.card * Δ ^ (i + j) := by simp
        _ ≤ richThreshold M k Δ i j * Δ ^ (i + j) := Nat.mul_le_mul_right _ hRich_le
    have hMid_le : MidAll.card ≤ n * Δ ^ (2 * ℓ) := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      unfold allPaths
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ x : Fin n, (pathsFrom G (2 * ℓ) x).card ≤ ∑ _x : Fin n, Δ ^ (2 * ℓ) :=
          Finset.sum_le_sum (fun x _ => card_pathsFrom_le hΔ (2 * ℓ) x)
        _ = n * Δ ^ (2 * ℓ) := by simp
    have hSαβ_le : Sαβ.card ≤ MidAll.card * (richThreshold M k Δ i j * Δ ^ (i + j)) := by
      refine (Finset.card_le_card hcovR).trans (Finset.card_biUnion_le.trans ?_)
      calc
        ∑ R ∈ MidAll, (Sαβ.filter (fun P => subpath P (k - ℓ) (k + ℓ) = R)).card
            ≤ ∑ _R ∈ MidAll, richThreshold M k Δ i j * Δ ^ (i + j) := Finset.sum_le_sum hR_bound
        _ = MidAll.card * (richThreshold M k Δ i j * Δ ^ (i + j)) := by simp
    by_cases hij0 : i + j = 0
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      have hrt0 : richThreshold M k Δ i j = 0 := by unfold richThreshold; simp [hi0, hj0]
      rw [hrt0, zero_mul, mul_zero] at hSαβ_le
      exact hSαβ_le.trans (Nat.zero_le _)
    · have hcoef_le : (i + j) * M * (2 * k + 1) + i + (i + 1) * j ≤ 2 * k * M * (2 * k + 1) + 2 * k ^ 2 := by
        have h1 : (i + j) * M * (2 * k + 1) ≤ 2 * k * M * (2 * k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M (by omega))
        have h2 : i + (i + 1) * j ≤ 2 * k ^ 2 := by nlinarith
        omega
      have hexp : 2 * ℓ + (i + j - 1) + (i + j) = 2 * k - 1 := by omega
      calc
        Sαβ.card ≤ (n * Δ ^ (2 * ℓ)) * (richThreshold M k Δ i j * Δ ^ (i + j)) :=
          hSαβ_le.trans (Nat.mul_le_mul_right _ hMid_le)
        _ = ((i + j) * M * (2 * k + 1) + i + (i + 1) * j) * n *
              (Δ ^ (2 * ℓ) * Δ ^ (i + j - 1) * Δ ^ (i + j)) := by unfold richThreshold; ring
        _ = ((i + j) * M * (2 * k + 1) + i + (i + 1) * j) * n * Δ ^ (2 * k - 1) := by
          rw [← pow_add, ← pow_add, hexp]
        _ ≤ (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hcoef_le)
  calc
    ∑ ab ∈ abSet, _ ≤ ∑ _ab ∈ abSet, (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1) :=
      Finset.sum_le_sum hfiber
    _ = abSet.card * ((2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1)) := by simp
    _ ≤ k ^ 2 * ((2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1)) := by
      refine Nat.mul_le_mul_right _ ?_
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Finset.card_product, Nat.card_Icc, sq]; simp
    _ = k ^ 2 * (2 * k * M * (2 * k + 1) + 2 * k ^ 2) * n * Δ ^ (2 * k - 1) := by ring

/-- **Janzer Theorem 2.2 (Fixed-`L` Quantitative Version, `janzer_almost_regular_subdivision`):**
For any `t ≥ 2`, `k ≥ 1`, `K ≥ 1`, there exists an explicit constant `D` (depending only on
`t, k, K`) such that any `K`-almost-regular graph `G` on `Fin n` (`n ≥ 1`) with minimum degree
`δ ≥ D` and `D * n < δ ^ (2 * k)` contains `HasBalancedSubdivision G t (2 * k)`. -/
private theorem janzer_almost_regular_subdivision (t k K : ℕ) (ht2 : 2 ≤ t) (hk1 : 1 ≤ k) (hK1 : 1 ≤ K) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {n δ : ℕ} (G : SimpleGraph (Fin n)),
      1 ≤ n → IsAlmostRegular G K δ → D ≤ δ → D * n < δ ^ (2 * k) →
      HasBalancedSubdivision G t (2 * k) := by
  obtain ⟨r₀, _, hr₀⟩ := ramsey_union_cliques k t
  let r := max 2 r₀
  have hr2 : 2 ≤ r := le_max_left 2 r₀
  have hr_ramsey : ∀ {V : Type} [DecidableEq V] (Gs : Fin k → SimpleGraph V) (S : Finset V),
      r ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c : Fin k, (Gs c).Adj x y) →
      ∃ c : Fin k, ∃ A ⊆ S, A.card = t ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (Gs c).Adj x y :=
    fun Gs S hS => hr₀ Gs S ((le_max_right 2 r₀).trans hS)
  let M_len := t + t.choose 2 * (2 * k + 1) + 2
  let M_disj := t + t.choose 2 * (2 * k - 1) + 1
  let C_47 := 2 * (k + 1) ^ 3 * K ^ (2 * k)
  let C_46 := (2 * k + 1) ^ 2 * K ^ (2 * k - 1)
  let C_49 := k ^ 2 * (2 * k * M_disj * (2 * k + 1) + 2 * k ^ 2) * K ^ (2 * k - 1)
  -- Fixed constant `L` depending ONLY on `(t, k, K)`!
  let L := max (4 * r ^ 2 * C_47 + 1)
    (max (100 * k ^ 2 * (2 * M_len + 2)) ((M_disj + 2) * (2 * k + 1) + 2 * k + 2))
  let D := max (max r (L ^ (20 * M_len * 5 ^ k)))
    (max (4 * r ^ 2 * (C_46 + C_49) + 1) (2 * r ^ 2 * fThresh (2 * k) L + 1))
  have hD1 : 1 ≤ D := by
    have : 2 ≤ r := hr2
    have : r ≤ D := (le_max_left r _).trans (le_max_left _ _)
    omega
  refine ⟨D, hD1, fun {n δ} G hn1 hreg hδD hδ2k => ?_⟩
  by_contra hfree
  set Δ := K * δ
  have hΔ_max : ∀ u : Fin n, (Finset.univ.filter (fun w => G.Adj u w)).card ≤ Δ := fun u => (hreg u).2
  have hL_31 : 100 * k ^ 2 * (2 * M_len + 2) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL_47 : 4 * r ^ 2 * C_47 + 1 ≤ L := le_max_left _ _
  have hL_48 : (M_disj + 2) * (2 * k + 1) + 2 * k + 2 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hδ_r : r ≤ δ := ((le_max_left _ _).trans (le_max_left _ _)).trans hδD
  have hδ_31 : L ^ (20 * M_len * 5 ^ k) ≤ δ := ((le_max_right _ _).trans (le_max_left _ _)).trans hδD
  have hδ_4649 : 4 * r ^ 2 * (C_46 + C_49) + 1 ≤ δ := ((le_max_left _ _).trans (le_max_right _ _)).trans hδD
  have hD_f : 2 * r ^ 2 * fThresh (2 * k) L + 1 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hδ_pos : 1 ≤ δ := by omega
  have hrδk : r ≤ δ ^ k := hδ_r.trans (le_self_pow₀ hδ_pos (by omega))
  -- Apply Lemmas 4.5, 4.6, 4.7, 4.8, 4.9!
  let RepWalks := Finset.univ.filter (fun W : WalkAll G (2 * k) => ¬ Function.Injective W.1)
  let PoorPaths := (allPaths G (2 * k)).filter (fun P =>
    ∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
      ¬ IsRichPair G M_disj k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2))
  let BadSubK := (allPaths G (2 * k)).filter (fun P =>
    ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k)))
  let BadRich := (allPaths G (2 * k)).filter (fun P =>
    (∀ (ℓ : Fin k) (i j : Fin k) (h1 : k - (ℓ.1 + 1) < P.length) (h2 : k + (ℓ.1 + 1) < P.length),
      ¬ IsRichPair G M_disj k Δ i.1 j.1 (P[k - (ℓ.1 + 1)]'h1) (P[k + (ℓ.1 + 1)]'h2)) ∧
    (∃ α ∈ Finset.Icc 1 k, ∃ β ∈ Finset.Icc 1 k, k < α + β ∧
      ∃ (h1 : k - α < P.length) (h2 : k + β < P.length),
        HasDisjointPaths G (α + β) ((M_disj + 2) * (2 * k + 1) + 1) (P[k - α]'h1) (P[k + β]'h2)))
  let Good2k := (allPaths G (2 * k)).filter (fun P => IsGoodPath G L (2 * k) P)
  have h45 : n * δ ^ (2 * k) ≤ r ^ 2 * RepWalks.card + r ^ 2 * PoorPaths.card :=
    lemma_4_5 hk1 hreg hfree hr2 hr_ramsey hrδk
  have h46 : RepWalks.card ≤ C_46 * n * δ ^ (2 * k - 1) := by
    have h := lemma_4_6 hΔ_max (m := 2 * k) (by omega)
    have hmul_pow : Δ ^ (2 * k - 1) = K ^ (2 * k - 1) * δ ^ (2 * k - 1) := mul_pow K δ (2 * k - 1)
    rw [hmul_pow] at h
    exact h.trans_eq (by dsimp only [C_46]; ring)
  have h47 : L * BadSubK.card ≤ C_47 * n * δ ^ (2 * k) := by
    have h := lemma_4_7 ht2 hk1 hK1 hreg hfree hL_31 hδ_31
    have hmul_pow : Δ ^ (2 * k) = K ^ (2 * k) * δ ^ (2 * k) := mul_pow K δ (2 * k)
    rw [hmul_pow] at h
    exact h.trans_eq (by dsimp only [C_47]; ring)
  have h49 : BadRich.card ≤ C_49 * n * δ ^ (2 * k - 1) := by
    have h := lemma_4_9 (M := M_disj) hΔ_max hk1
    have hmul_pow : Δ ^ (2 * k - 1) = K ^ (2 * k - 1) * δ ^ (2 * k - 1) := mul_pow K δ (2 * k - 1)
    rw [hmul_pow] at h
    exact h.trans_eq (by dsimp only [C_49]; ring)
  -- By Lemma 4.8, `PoorPaths ⊆ Good2k ∪ BadSubK ∪ BadRich`!
  have hPoor_sub : PoorPaths ⊆ Good2k ∪ BadSubK ∪ BadRich := by
    intro P hP
    rw [Finset.mem_filter] at hP
    by_cases hgood : IsGoodPath G L (2 * k) P
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP.1, hgood⟩))
    · by_cases hsub : ∃ j ∈ Finset.range (k + 1), ¬ IsGoodPath G L k (subpath P j (j + k))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP.1, hsub⟩))
      · push Not at hsub
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hP.1, hP.2, ?_⟩
        exact lemma_4_8 hk1 (by omega) (by omega) hP.1 hgood hsub
  have hPoor_le : PoorPaths.card ≤ Good2k.card + BadSubK.card + BadRich.card := by
    have h1 := Finset.card_le_card hPoor_sub
    have h2 := Finset.card_union_le (Good2k ∪ BadSubK) BadRich
    have h3 := Finset.card_union_le Good2k BadSubK
    omega
  -- Upper bound `Good2k.card ≤ n ^ 2 * fThresh (2 * k) L`!
  have hGood_ub : Good2k.card ≤ n ^ 2 * fThresh (2 * k) L := by
    have hcov : Good2k ⊆ (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun uv =>
        goodPathsBetween G L (2 * k) uv.1 uv.2) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rcases hP.2 with ⟨hne, hmem⟩
      exact Finset.mem_biUnion.mpr ⟨(P[0]'(List.length_pos_iff.mpr hne), P.getLast hne), Finset.mem_univ _, hmem⟩
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ uv : Fin n × Fin n, (goodPathsBetween G L (2 * k) uv.1 uv.2).card
          ≤ ∑ _uv : Fin n × Fin n, fThresh (2 * k) L :=
        Finset.sum_le_sum (fun uv _ => card_goodPathsBetween_le G L (by omega) (2 * k) (by omega) uv.1 uv.2)
      _ = (n * n) * fThresh (2 * k) L := by simp
      _ = n ^ 2 * fThresh (2 * k) L := by rw [sq]
  -- Combine all bounds: `4 * r^2 * BadSubK ≤ n * δ^(2k)`, `4 * r^2 * (RepWalks + BadRich) ≤ n * δ^(2k)`,
  -- hence `2 * r^2 * Good2k ≥ n * δ^(2k)`, contradicting `Good2k ≤ n^2 * f(2k, L)` and `D * n < δ^(2k)`!
  have hterm_47 : 4 * (r ^ 2 * BadSubK.card) ≤ n * δ ^ (2 * k) := by
    have hmul : L * (4 * (r ^ 2 * BadSubK.card)) ≤ L * (n * δ ^ (2 * k)) := by
      calc
        L * (4 * (r ^ 2 * BadSubK.card)) = (4 * r ^ 2) * (L * BadSubK.card) := by ring
        _ ≤ (4 * r ^ 2) * (C_47 * n * δ ^ (2 * k)) := Nat.mul_le_mul_left _ h47
        _ = (4 * r ^ 2 * C_47) * (n * δ ^ (2 * k)) := by ring
        _ ≤ L * (n * δ ^ (2 * k)) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hterm_4649 : 4 * (r ^ 2 * (RepWalks.card + BadRich.card)) ≤ n * δ ^ (2 * k) := by
    have hpow : δ ^ (2 * k) = δ * δ ^ (2 * k - 1) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hpow]
    calc
      4 * (r ^ 2 * (RepWalks.card + BadRich.card))
          ≤ 4 * (r ^ 2 * (C_46 * n * δ ^ (2 * k - 1) + C_49 * n * δ ^ (2 * k - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add h46 h49))
      _ = (4 * r ^ 2 * (C_46 + C_49)) * (n * δ ^ (2 * k - 1)) := by ring
      _ ≤ δ * (n * δ ^ (2 * k - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = n * (δ * δ ^ (2 * k - 1)) := by ring
  have hGood_lb : n * δ ^ (2 * k) ≤ 2 * r ^ 2 * Good2k.card := by
    have h1 : 4 * (n * δ ^ (2 * k)) ≤
        4 * (r ^ 2 * (RepWalks.card + BadRich.card)) + 4 * (r ^ 2 * BadSubK.card) +
        4 * (r ^ 2 * Good2k.card) := by
      have : r ^ 2 * RepWalks.card + r ^ 2 * PoorPaths.card ≤
          r ^ 2 * (RepWalks.card + BadRich.card) + r ^ 2 * BadSubK.card + r ^ 2 * Good2k.card := by
        have := Nat.mul_le_mul_left (r ^ 2) hPoor_le
        linarith
      omega
    have h2x : 4 * (r ^ 2 * Good2k.card) = 2 * (2 * r ^ 2 * Good2k.card) := by ring
    omega
  have hcontr : n * δ ^ (2 * k) ≤ n * (D * n) := by
    calc
      n * δ ^ (2 * k) ≤ 2 * r ^ 2 * Good2k.card := hGood_lb
      _ ≤ 2 * r ^ 2 * (n ^ 2 * fThresh (2 * k) L) := Nat.mul_le_mul_left _ hGood_ub
      _ = n * ((2 * r ^ 2 * fThresh (2 * k) L) * n) := by rw [sq]; ring
      _ ≤ n * (D * n) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right n (by omega))
  have hlt_mul : n * (D * n) < n * δ ^ (2 * k) := Nat.mul_lt_mul_of_pos_left hδ2k (by omega)
  omega

/-! ### Part 7: Main Theorems (`kostochka_pyber_subdivision` and `erdos_1018`) -/

/-- **Kostochka–Pyber [KoPy88] / Janzer [Ja19] Small Subdivision Theorem (`kostochka_pyber_subdivision`):**
For every `t ≥ 2` and `ε > 0`, there exist constants `C` and `N₀` such that every graph on
`n ≥ N₀` vertices with at least `n ^ (1 + ε)` edges contains a subdivision of `K_t` on at most
`C` vertices. -/
theorem kostochka_pyber_subdivision (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C N₀ : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ (edgeCount G : ℝ) →
      HasSubdivisionBounded G t C := by
  let α : ℝ := min (ε / 2) (1 / 4)
  have hα_pos : 0 < α := lt_min (by linarith) (by norm_num)
  have hα_le : α ≤ 1 / 4 := min_le_right _ _
  have h2α_le_ε : 2 * α ≤ ε := by
    have := min_le_left (ε / 2) (1 / 4)
    linarith
  let k : ℕ := Nat.ceil (1 / α) + 1
  have hk1 : 1 ≤ k := by omega
  have h1_lt_kα : 1 < (k : ℝ) * α := by
    have hceil : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have hk_gt : 1 / α < (k : ℝ) := by dsimp only [k]; push_cast; linarith
    have := mul_lt_mul_of_pos_right hk_gt hα_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hα_pos)] at this
    exact this
  -- Get almost-regularization constant `K` from `exists_almost_regular_subgraph`, then `D` from `janzer_almost_regular_subdivision`!
  obtain ⟨K, hK1, hreg_sub⟩ := exists_almost_regular_subgraph hα_pos hα_le
  obtain ⟨D, hD1, hjanzer⟩ := janzer_almost_regular_subdivision t k K ht hk1 hK1
  let B : ℝ := max 16 (max (4 * (D : ℝ)) ((4 : ℝ) ^ (2 * k + 1) * (D : ℝ) + 1))
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _)
  let N₀ : ℕ := max 2 (Nat.ceil (B ^ (1 / α)) + 1)
  refine ⟨t + t.choose 2 * (2 * k - 1), N₀, fun n G hn hedge => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hedge_2α : (n : ℝ) ^ (1 + 2 * α) ≤ (edgeCount G : ℝ) := by
    calc
      (n : ℝ) ^ (1 + 2 * α) ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ (edgeCount G : ℝ) := hedge
  -- Show `B < (n : ℝ) ^ α`:
  have hB_lt_nα : B < (n : ℝ) ^ α := by
    have hceil_lt : B ^ (1 / α) < (n : ℝ) := by
      have h1 : B ^ (1 / α) ≤ (Nat.ceil (B ^ (1 / α)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (B ^ (1 / α)) + 1 ≤ n := (le_max_right _ _).trans hn
      have h3 : (Nat.ceil (B ^ (1 / α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hceil_lt hα_pos
    rw [← Real.rpow_mul (le_of_lt hB_pos), one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one] at hpow
    exact hpow
  have hnα_16 : 16 ≤ (n : ℝ) ^ α := (le_max_left _ _).trans (le_of_lt hB_lt_nα)
  obtain ⟨m, δ, H, emb, hemb_inj, hemb_adj, hm1, hHreg, hδ_nα, hδ_mα⟩ := hreg_sub G hedge_2α hnα_16
  -- Condition 1: `D ≤ δ`:
  have hD_le_δ : D ≤ δ := by
    have h1 : (D : ℝ) ≤ (δ : ℝ) := by
      have hB1 : 4 * (D : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    exact_mod_cast h1
  -- Condition 2: `D * m < δ ^ (2 * k)`:
  have hδ_le_m : δ ≤ m := by
    have h0 := (hHreg ⟨0, hm1⟩).1
    have hle : (Finset.univ.filter (fun u : Fin m => H.Adj ⟨0, hm1⟩ u)).card ≤ m :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  have hDm_lt : D * m < δ ^ (2 * k) := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hδ_ge_mα_pow : ((1 / 4 : ℝ) * (m : ℝ) ^ α) ^ (2 * k) ≤ (δ : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hδ_mα (2 * k)
    have hsplit : ((1 / 4 : ℝ) * (m : ℝ) ^ α) ^ (2 * k) =
        (1 / 4 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * (k : ℝ) * α) := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ α) (2 * k), ← Real.rpow_mul (le_of_lt hm_posR)]
      congr 2; push_cast; ring
    have hm_sq : (m : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ (2 * (k : ℝ) * α) := by
      have h2_le : (2 : ℝ) ≤ 2 * (k : ℝ) * α := by linarith
      calc
        (m : ℝ) * (m : ℝ) = (m : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
        _ ≤ (m : ℝ) ^ (2 * (k : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hm_ge1 h2_le
    have hB2_le : (4 : ℝ) ^ (2 * k + 1) * (D : ℝ) + 1 ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hB2 : (4 : ℝ) ^ (2 * k + 1) * (D : ℝ) < (n : ℝ) ^ α := by linarith
    have hm_ge_nα : (1 / 4 : ℝ) * (n : ℝ) ^ α ≤ (m : ℝ) := by
      have : (δ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hδ_le_m
      linarith
    have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ (2 * k) := by positivity
    have hD_lt_R : (D : ℝ) * (m : ℝ) < (δ : ℝ) ^ (2 * k) := by
      have h1 : (4 : ℝ) ^ (2 * k) * (D : ℝ) < (1 / 4 : ℝ) * (n : ℝ) ^ α := by
        have hpow_eq : (4 : ℝ) ^ (2 * k + 1) = 4 * (4 : ℝ) ^ (2 * k) := by rw [pow_succ]; ring
        rw [hpow_eq] at hB2
        linarith
      have h2 : (D : ℝ) < (1 / 4 : ℝ) ^ (2 * k) * (m : ℝ) := by
        have hinv : (1 / 4 : ℝ) ^ (2 * k) = 1 / (4 : ℝ) ^ (2 * k) := by rw [one_div_pow]
        rw [hinv, one_div_mul_eq_div, lt_div_iff₀ h4pow_pos]
        linarith
      have h3 : (D : ℝ) * (m : ℝ) < ((1 / 4 : ℝ) ^ (2 * k) * (m : ℝ)) * (m : ℝ) :=
        mul_lt_mul_of_pos_right h2 hm_posR
      have h4 : ((1 / 4 : ℝ) ^ (2 * k) * (m : ℝ)) * (m : ℝ) ≤ (1 / 4 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * (k : ℝ) * α) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hm_sq (by positivity)
      linarith [hsplit ▸ hδ_ge_mα_pow]
    exact_mod_cast hD_lt_R
  -- Obtain `K_t^(2k - 1)` in `H`, map to `G`, and conclude `HasSubdivisionBounded G t (t + t.choose 2 * (2*k - 1))`!
  have hsubH : HasBalancedSubdivision H t (2 * k) := hjanzer H hm1 hHreg hD_le_δ hDm_lt
  have hsubG : HasBalancedSubdivision G t (2 * k) := hasBalancedSubdivision_map hemb_inj hemb_adj hsubH
  exact hasSubdivisionBounded_of_balanced (by omega) hsubG

/-- **Erdős Problem #1018 (JSP-000848, Kostochka–Pyber [KoPy88]):**
For every `ε > 0`, there exist constants `C` and `N₀` such that for all `n ≥ N₀`, every graph
on `n` vertices with at least `n ^ (1 + ε)` edges contains a subdivision of `K_5` (which is
non-planar by Kuratowski's theorem) on at most `C` vertices. -/
theorem erdos_1018 (ε : ℝ) (hε : 0 < ε) :
    ∃ (C N₀ : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ (edgeCount G : ℝ) →
      HasSubdivisionBounded G 5 C :=
  kostochka_pyber_subdivision 5 (by norm_num) ε hε

end JSP000848
