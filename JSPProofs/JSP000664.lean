import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #807 (JSP-000664) — Bipartite Decomposition of Random Graphs

Complete, clean-room Lean 4 formalization of the theorem of **Noga Alon (2015)**
(*Bipartite decomposition of random graphs*, J. Combinatorial Theory Ser. B **113** (2015),
220–235), disproving **Erdős Problem #807** (posed by Erdős, Kratzke, Reznick, and West `[KRW88]`):

> For a finite graph `G` on `n` vertices, let `τ(G)` (`bipartitionNumber G`) be the minimum number
> of pairwise edge-disjoint complete bipartite subgraphs partitioning the edge set of `G`, and let
> `α(G)` (`independenceNumber G`) be the independence number of `G`. It is always true that
> `τ(G) ≤ n - α(G)`, and `[KRW88]` asked whether `τ(G) = n - α(G)` almost surely for `G ~ G(n, 1/2)`.
> Alon proved the answer is **NO**: in fact `Pr_{G ~ G(n, 1/2)}[τ(G) ≤ n - α(G) - 1] → 1` as `n → ∞`,
> and hence `Pr_{G ~ G(n, 1/2)}[τ(G) = n - α(G)] → 0`.

## Proof Architecture
1. **Deterministic Structural Lemma (`hasBipartition_sub_one_of_nonadj_twin`):**
   If `I` is an independent set of `G` and there exist two distinct non-adjacent vertices
   `u, v ∉ I` sharing the exact same neighborhood in `I`, then `τ(G) ≤ n - |I| - 1`
   (by covering the edges incident to `V \ (I ∪ {u, v})` with `n - |I| - 2` ordered stars and
   covering all edges between `{u, v}` and `I` with a single complete bipartite graph).
2. **Exact Finite-Graph Fiber Counting (`graphEquiv`, `prob_restr_eq`, `prob_pair_le`):**
   Using the canonical bijection `SimpleGraph (Fin n) ≃ (EdgeSet n → Bool)` over all `2^{C(n, 2)}`
   graphs on `Fin n`, events depending on pairwise disjoint edge subsets factor exactly.
3. **Alon's Two-Stage Conditioning (`prob_bad_fixed_I`):**
   For a fixed `k`-subset `I` and disjoint halves `U₁, U₂ ⊆ V \ I` of size `m = ⌊(n - k)/2⌋`,
   conditioning on the edges between `U₁` and `I` splits into:
   - **Small neighborhood image (`|S₁| ≤ m / 2`):** `U₁` contains at least `m - |S₁| ≥ m / 2`
     distinct twin pairs; forcing all of them to be edges in `E(U₁)` occurs with probability
     `≤ 2^{-(m / 2)}`.
   - **Large neighborhood image (`|S₁| > m / 2`):** each `v ∈ U₂` independently fails to form a
     non-adjacent twin with a fixed representative in `U₁` with probability
     `≤ 1 - |S₁| / 2^{k + 1} ≤ 1 - m / 2^{k + 2}`, giving total probability `≤ exp(- m^2 / 2^{k + 2})`.
4. **Three-Regime Union Bound (`alon_2015_bipartition_random`, `erdos_807_disproof`):**
   Combining the upper tail `α(G) ≥ k₀ = 2 L - 2 ℓ + 8`, the small/medium regime `k ≤ 2 L - 4 ℓ`,
   and the near-critical regime `2 L - 4 ℓ < k < k₀` yields `Pr[τ(G) ≤ n - α(G) - 1] ≥ 1 - ε`
   for all sufficiently large `n`.
-/

namespace JSP000664

open Classical

/-! ### Section 1: Public Definitions -/

/-- A pair `(A, B)` of disjoint vertex subsets whose cross-pairs are all edges of `G`. -/
def CompleteBipartite {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- `G` admits an edge-partition into `m` pairwise edge-disjoint complete bipartite subgraphs. -/
def HasBipartition {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (A B : Fin m → Finset V),
    (∀ i : Fin m, CompleteBipartite G (A i) (B i)) ∧
    (∀ i j : Fin m, i ≠ j → ∀ u v : V,
      (u ∈ A i ∧ v ∈ B i) → ¬ ((u ∈ A j ∧ v ∈ B j) ∨ (u ∈ B j ∧ v ∈ A j))) ∧
    (∀ u v : V, G.Adj u v → ∃ i : Fin m, (u ∈ A i ∧ v ∈ B i) ∨ (u ∈ B i ∧ v ∈ A i))

/-- The bipartition number `τ(G)`: minimum number of complete bipartite subgraphs partitioning `E(G)`. -/
noncomputable def bipartitionNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | HasBipartition G m}

/-- The independence number `α(G)`: maximum cardinality of an independent set in `G`. -/
noncomputable def independenceNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, I.card = k ∧ G.IsIndepSet (I : Set V)}

/-- Exact uniform probability `Pr_{G ~ G(n, 1/2)}[P G]` over all `2^{C(n, 2)}` graphs on `Fin n`. -/
noncomputable def uniformGraphProb (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card : ℝ) /
    (Fintype.card (SimpleGraph (Fin n)) : ℝ)

/-! ### Section 2: Basic Properties & Deterministic Structural Lemma -/

section Deterministic

private lemma exists_max_indepSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ I : Finset (Fin n), I.card = independenceNumber G ∧ G.IsIndepSet (I : Set (Fin n)) := by
  let S : Set ℕ := {k : ℕ | ∃ I : Finset (Fin n), I.card = k ∧ G.IsIndepSet (I : Set (Fin n))}
  have hne : S.Nonempty := ⟨0, ∅, rfl, by intro u hu; simp at hu⟩
  have hbdd : BddAbove S := ⟨n, by
    rintro k ⟨I, rfl, _⟩
    exact (Finset.card_le_univ I).trans (by simp)⟩
  exact Nat.sSup_mem hne hbdd

private lemma hasBipartition_sub_one_of_nonadj_twin {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    {u v : Fin n} (hu : u ∉ I) (hv : v ∉ I) (huv : u ≠ v) (hno : ¬ G.Adj u v)
    (htwin : I.filter (fun w => G.Adj u w) = I.filter (fun w => G.Adj v w)) :
    HasBipartition G (n - I.card - 1) := by
  let W : Finset (Fin n) := (Finset.univ \ I) \ {u, v}
  have huv_sub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ \ I := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have hcard_diff : (Finset.univ \ I).card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin]
  have hcard_uv : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
  have hcard_W : W.card = n - I.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr huv_sub, hcard_diff, hcard_uv]
  have hge2 : 2 ≤ n - I.card := by
    have := Finset.card_le_card huv_sub; omega
  have hm_eq : W.card + 1 = n - I.card - 1 := by omega
  let eW : Fin W.card ≃ W := W.equivFin.symm
  let A_raw : Fin (W.card + 1) → Finset (Fin n) := fun i =>
    if hi : i.val < W.card then {(eW ⟨i.val, hi⟩).1} else {u, v}
  let B_raw : Fin (W.card + 1) → Finset (Fin n) := fun i =>
    if hi : i.val < W.card then
      let w := (eW ⟨i.val, hi⟩).1
      Finset.univ.filter (fun x =>
        G.Adj w x ∧ (x ∉ W ∨ ∃ (j : Fin W.card), (eW j).1 = x ∧ i.val < j.val))
    else
      I.filter (fun x => G.Adj u x)
  let A : Fin (n - I.card - 1) → Finset (Fin n) := fun i => A_raw (Fin.cast hm_eq.symm i)
  let B : Fin (n - I.card - 1) → Finset (Fin n) := fun i => B_raw (Fin.cast hm_eq.symm i)
  have htwin_iff : ∀ x ∈ I, G.Adj u x ↔ G.Adj v x := by
    intro x hx
    have := Finset.ext_iff.mp htwin x
    simpa [Finset.mem_filter, hx] using this
  have huW : u ∉ W := by simp [W]
  have hvW : v ∉ W := by simp [W]
  have hIW : ∀ x ∈ I, x ∉ W := by intro x hx; simp [W, hx]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · -- Each `(A i, B i)` is `CompleteBipartite`
    intro i'
    let i : Fin (W.card + 1) := Fin.cast hm_eq.symm i'
    change CompleteBipartite G (A_raw i) (B_raw i)
    by_cases hi : i.val < W.card
    · simp only [A_raw, B_raw, dite_eq_left hi]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        rw [Finset.mem_singleton.mp hxA] at hxB
        exact G.loopless.irrefl _ (Finset.mem_filter.mp hxB).2.1
      · intro a ha b hb
        rw [Finset.mem_singleton.mp ha]
        exact (Finset.mem_filter.mp hb).2.1
    · simp only [A_raw, B_raw, dite_eq_right hi]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        have hxI : x ∈ I := (Finset.mem_filter.mp hxB).1
        rcases Finset.mem_insert.mp hxA with rfl | hx'
        · exact hu hxI
        · rw [Finset.mem_singleton.mp hx'] at hxI; exact hv hxI
      · intro a ha b hb
        obtain ⟨hbI, hub⟩ := Finset.mem_filter.mp hb
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hub
        · rw [Finset.mem_singleton.mp ha']; exact (htwin_iff b hbI).mp hub
  · -- Pairwise edge-disjointness
    intro i' j' hij' x y hxyi hxyj
    let i : Fin (W.card + 1) := Fin.cast hm_eq.symm i'
    let j : Fin (W.card + 1) := Fin.cast hm_eq.symm j'
    have hij : i ≠ j := fun h => hij' (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
    change x ∈ A_raw i ∧ y ∈ B_raw i at hxyi
    change (x ∈ A_raw j ∧ y ∈ B_raw j) ∨ (x ∈ B_raw j ∧ y ∈ A_raw j) at hxyj
    by_cases hi : i.val < W.card <;> by_cases hj : j.val < W.card
    · simp only [A_raw, B_raw, dite_eq_left hi] at hxyi
      simp only [A_raw, B_raw, dite_eq_left hj] at hxyj
      have hx : x = (eW ⟨i.val, hi⟩).1 := Finset.mem_singleton.mp hxyi.1
      have hwi_ne_wj : (eW ⟨i.val, hi⟩).1 ≠ (eW ⟨j.val, hj⟩).1 := by
        intro h
        have h1 : (⟨i.val, hi⟩ : Fin W.card) = ⟨j.val, hj⟩ := eW.injective (Subtype.ext h)
        exact hij (Fin.ext (by simpa using congrArg Fin.val h1))
      rcases hxyj with ⟨hxj, _⟩ | ⟨hxBj, hyj⟩
      · exact hwi_ne_wj (hx.symm.trans (Finset.mem_singleton.mp hxj))
      · have hy : y = (eW ⟨j.val, hj⟩).1 := Finset.mem_singleton.mp hyj
        have h1 := (Finset.mem_filter.mp hxyi.2).2.2
        have h2 := (Finset.mem_filter.mp hxBj).2.2
        rw [hy] at h1
        rw [hx] at h2
        rcases h1 with hnotW | ⟨k1, hk1, hlt1⟩
        · exact hnotW (eW ⟨j.val, hj⟩).2
        · rcases h2 with hnotW | ⟨k2, hk2, hlt2⟩
          · exact hnotW (eW ⟨i.val, hi⟩).2
          · have heq1 : k1 = ⟨j.val, hj⟩ := eW.injective (Subtype.ext hk1)
            have heq2 : k2 = ⟨i.val, hi⟩ := eW.injective (Subtype.ext hk2)
            rw [heq1] at hlt1; rw [heq2] at hlt2
            dsimp at hlt1 hlt2; omega
    · simp only [A_raw, B_raw, dite_eq_left hi] at hxyi
      simp only [A_raw, B_raw, dite_eq_right hj] at hxyj
      have hxW : x ∈ W := by rw [Finset.mem_singleton.mp hxyi.1]; exact (eW ⟨i.val, hi⟩).2
      rcases hxyj with ⟨hxuv, _⟩ | ⟨hxI, _⟩
      · rcases Finset.mem_insert.mp hxuv with rfl | hx'
        · exact huW hxW
        · rw [Finset.mem_singleton.mp hx'] at hxW; exact hvW hxW
      · exact hIW x (Finset.mem_filter.mp hxI).1 hxW
    · simp only [A_raw, B_raw, dite_eq_right hi] at hxyi
      simp only [A_raw, B_raw, dite_eq_left hj] at hxyj
      rcases hxyj with ⟨hxj, _⟩ | ⟨_, hyj⟩
      · have hxW : x ∈ W := by rw [Finset.mem_singleton.mp hxj]; exact (eW ⟨j.val, hj⟩).2
        rcases Finset.mem_insert.mp hxyi.1 with rfl | hx'
        · exact huW hxW
        · rw [Finset.mem_singleton.mp hx'] at hxW; exact hvW hxW
      · have hyW : y ∈ W := by rw [Finset.mem_singleton.mp hyj]; exact (eW ⟨j.val, hj⟩).2
        exact hIW y (Finset.mem_filter.mp hxyi.2).1 hyW
    · exact hij (Fin.ext (by omega))
  · -- Edge coverage
    intro x y hxy
    by_cases hxW : x ∈ W
    · by_cases hyW : y ∈ W
      · let j1 : Fin W.card := eW.symm ⟨x, hxW⟩
        let j2 : Fin W.card := eW.symm ⟨y, hyW⟩
        have hne : j1 ≠ j2 := by
          intro h
          have : (⟨x, hxW⟩ : W) = ⟨y, hyW⟩ := eW.symm.injective h
          exact G.ne_of_adj hxy (congrArg Subtype.val this)
        rcases lt_or_gt_of_ne (fun h : j1.val = j2.val => hne (Fin.ext h)) with hlt | hgt
        · refine ⟨Fin.cast hm_eq ⟨j1.val, by omega⟩, Or.inl ?_⟩
          change x ∈ A_raw ⟨j1.val, by omega⟩ ∧ y ∈ B_raw ⟨j1.val, by omega⟩
          simp only [A_raw, B_raw, dite_eq_left j1.isLt]
          have he1 : (eW j1).1 = x := congrArg Subtype.val (eW.apply_symm_apply ⟨x, hxW⟩)
          have he2 : (eW j2).1 = y := congrArg Subtype.val (eW.apply_symm_apply ⟨y, hyW⟩)
          refine ⟨Finset.mem_singleton.mpr he1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ⟨j2, he2, hlt⟩⟩⟩
          rwa [he1]
        · refine ⟨Fin.cast hm_eq ⟨j2.val, by omega⟩, Or.inr ?_⟩
          change x ∈ B_raw ⟨j2.val, by omega⟩ ∧ y ∈ A_raw ⟨j2.val, by omega⟩
          simp only [A_raw, B_raw, dite_eq_left j2.isLt]
          have he1 : (eW j1).1 = x := congrArg Subtype.val (eW.apply_symm_apply ⟨x, hxW⟩)
          have he2 : (eW j2).1 = y := congrArg Subtype.val (eW.apply_symm_apply ⟨y, hyW⟩)
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ⟨j1, he1, hgt⟩⟩, Finset.mem_singleton.mpr he2.symm⟩
          rw [he2]; exact G.symm.symm _ _ hxy
      · let j1 : Fin W.card := eW.symm ⟨x, hxW⟩
        refine ⟨Fin.cast hm_eq ⟨j1.val, by omega⟩, Or.inl ?_⟩
        change x ∈ A_raw ⟨j1.val, by omega⟩ ∧ y ∈ B_raw ⟨j1.val, by omega⟩
        simp only [A_raw, B_raw, dite_eq_left j1.isLt]
        have he1 : (eW j1).1 = x := congrArg Subtype.val (eW.apply_symm_apply ⟨x, hxW⟩)
        refine ⟨Finset.mem_singleton.mpr he1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl hyW⟩⟩
        rwa [he1]
    · by_cases hyW : y ∈ W
      · let j2 : Fin W.card := eW.symm ⟨y, hyW⟩
        refine ⟨Fin.cast hm_eq ⟨j2.val, by omega⟩, Or.inr ?_⟩
        change x ∈ B_raw ⟨j2.val, by omega⟩ ∧ y ∈ A_raw ⟨j2.val, by omega⟩
        simp only [A_raw, B_raw, dite_eq_left j2.isLt]
        have he2 : (eW j2).1 = y := congrArg Subtype.val (eW.apply_symm_apply ⟨y, hyW⟩)
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl hxW⟩, Finset.mem_singleton.mpr he2.symm⟩
        rw [he2]; exact G.symm.symm _ _ hxy
      · -- Both `x, y ∉ W`, so `x, y ∈ I ∪ {u, v}`
        have hmem_rest : ∀ z : Fin n, z ∉ W → z ∈ I ∨ z = u ∨ z = v := by
          intro z hz
          by_cases hzI : z ∈ I
          · exact Or.inl hzI
          · right
            by_contra hnot
            push Not at hnot
            apply hz
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzI⟩,
              by simp [hnot.1, hnot.2]⟩
        refine ⟨Fin.cast hm_eq ⟨W.card, Nat.lt_succ_self _⟩, ?_⟩
        change (x ∈ A_raw ⟨W.card, _⟩ ∧ y ∈ B_raw ⟨W.card, _⟩) ∨
               (x ∈ B_raw ⟨W.card, _⟩ ∧ y ∈ A_raw ⟨W.card, _⟩)
        have hnotlt : ¬ W.card < W.card := Nat.lt_irrefl _
        simp only [A_raw, B_raw, dite_eq_right hnotlt]
        rcases hmem_rest x hxW with hxI | rfl | rfl <;> rcases hmem_rest y hyW with hyI | rfl | rfl
        · exact (hI hxI hyI (G.ne_of_adj hxy) hxy).elim
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hxI, G.symm.symm _ _ hxy⟩, by simp⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hxI, (htwin_iff x hxI).mpr (G.symm.symm _ _ hxy)⟩, by simp⟩
        · exact Or.inl ⟨by simp, Finset.mem_filter.mpr ⟨hyI, hxy⟩⟩
        · exact (G.loopless.irrefl _ hxy).elim
        · exact (hno hxy).elim
        · exact Or.inl ⟨by simp, Finset.mem_filter.mpr ⟨hyI, (htwin_iff y hyI).mpr hxy⟩⟩
        · exact (hno (G.symm.symm _ _ hxy)).elim
        · exact (G.loopless.irrefl _ hxy).elim

private lemma bipartition_le_sub_one_of_nonadj_twin {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    {u v : Fin n} (hu : u ∉ I) (hv : v ∉ I) (huv : u ≠ v) (hno : ¬ G.Adj u v)
    (htwin : I.filter (fun w => G.Adj u w) = I.filter (fun w => G.Adj v w)) :
    bipartitionNumber G + I.card + 1 ≤ n := by
  have h1 : HasBipartition G (n - I.card - 1) :=
    hasBipartition_sub_one_of_nonadj_twin G hI hu hv huv hno htwin
  have hle : bipartitionNumber G ≤ n - I.card - 1 := Nat.sInf_le h1
  have huv_sub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ \ I := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have h2 : 2 ≤ n - I.card := by
    have := Finset.card_le_card huv_sub
    rw [Finset.card_pair huv, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

end Deterministic

/-! ### Section 3: Exact Finite-Graph Fiber Counting -/

section FiberCounting

/-- The finite set of unordered non-diagonal pairs (potential edges) on `Fin n`. -/
private abbrev EdgeSet (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private lemma mk_not_isDiag {n : ℕ} {u v : Fin n} :
    ¬ (s(u, v) : Sym2 (Fin n)).IsDiag ↔ u ≠ v := Sym2.mk_isDiag_iff.not

private def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgeSet n :=
  ⟨s(u, v), mk_not_isDiag.mpr h⟩

private lemma mkEdge_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    mkEdge h = mkEdge h.symm := Subtype.ext Sym2.eq_swap

/-- Canonical bijection between simple graphs on `Fin n` and Boolean functions on `EdgeSet n`. -/
private noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeSet n → Bool) where
  toFun G e := Sym2.lift ⟨fun u v => decide (G.Adj u v), fun u v => by
    simp [G.adj_comm]⟩ e.1
  invFun f :=
    { Adj := fun u v => if h : u = v then False else f (mkEdge h) = true
      symm := ⟨fun u v => by
        by_cases h : u = v
        · subst h; simp
        · have h' : v ≠ u := Ne.symm h
          simp only [dite_eq_right h, dite_eq_right h', mkEdge_symm h]
          exact id⟩
      loopless := ⟨fun u => by simp⟩ }
  left_inv G := by
    ext u v
    by_cases h : u = v
    · subst h; simp
    · simp [dite_eq_right h, mkEdge]
  right_inv f := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := mk_not_isDiag.mp he
      dsimp only
      rw [Sym2.lift_mk]
      simp only [dite_eq_right huv]
      have hmk : mkEdge huv = ⟨s(u, v), he⟩ := rfl
      rw [hmk]
      cases f ⟨s(u, v), he⟩ <;> rfl

private lemma graphEquiv_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : u ≠ v) :
    graphEquiv n G (mkEdge h) = true ↔ G.Adj u v := by
  simp [graphEquiv, mkEdge]

private lemma uniformGraphProb_pos_denom (n : ℕ) :
    (0 : ℝ) < (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
  have h : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

private lemma uniformGraphProb_mono {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, P G → Q G) : uniformGraphProb n P ≤ uniformGraphProb n Q := by
  unfold uniformGraphProb
  apply div_le_div_of_nonneg_right _ (le_of_lt (uniformGraphProb_pos_denom n))
  exact Nat.cast_le.mpr (Finset.card_le_card (fun G hG =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h G (Finset.mem_filter.mp hG).2⟩))

private lemma uniformGraphProb_compl (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    uniformGraphProb n P + uniformGraphProb n (fun G => ¬ P G) = 1 := by
  unfold uniformGraphProb
  dsimp only
  rw [← add_div]
  have hsum : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card +
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ P G)).card =
      Fintype.card (SimpleGraph (Fin n)) := by
    convert Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SimpleGraph (Fin n)))) P
    rw [Finset.card_univ]
  have hcast : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card : ℝ) +
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ P G)).card : ℝ) =
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by exact_mod_cast hsum
  rw [div_eq_one_iff_eq (ne_of_gt (uniformGraphProb_pos_denom n))]
  convert hcast

private lemma uniformGraphProb_or_le {n : ℕ} (P Q : SimpleGraph (Fin n) → Prop) :
    uniformGraphProb n (fun G => P G ∨ Q G) ≤ uniformGraphProb n P + uniformGraphProb n Q := by
  unfold uniformGraphProb
  dsimp only
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (uniformGraphProb_pos_denom n))
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G ∨ Q G) ⊆
      Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G) ∪
      Finset.univ.filter (fun G : SimpleGraph (Fin n) => Q G) := by
    intro G hG
    rcases (Finset.mem_filter.mp hG).2 with hP | hQ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)
  have hle : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G ∨ Q G)).card ≤
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card +
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => Q G)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hleR : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G ∨ Q G)).card : ℝ) ≤
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P G)).card : ℝ) +
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => Q G)).card : ℝ) := by exact_mod_cast hle
  convert hleR

private lemma uniformGraphProb_exists_le {n : ℕ} {ι : Type*} (T : Finset ι)
    (P : ι → SimpleGraph (Fin n) → Prop) :
    uniformGraphProb n (fun G => ∃ x ∈ T, P x G) ≤ ∑ x ∈ T, uniformGraphProb n (P x) := by
  unfold uniformGraphProb
  dsimp only
  have hsum_div : ∑ x ∈ T, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P x G)).card : ℝ) /
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) =
      (∑ x ∈ T, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => P x G)).card : ℝ)) /
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  rw [hsum_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (uniformGraphProb_pos_denom n))
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∃ x ∈ T, P x G) ⊆
      T.biUnion (fun x => Finset.univ.filter (fun G : SimpleGraph (Fin n) => P x G)) := by
    intro G hG
    obtain ⟨x, hxT, hPx⟩ := (Finset.mem_filter.mp hG).2
    exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩⟩
  have hle : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∃ x ∈ T, P x G)).card ≤
      ∑ x ∈ T, (Finset.univ.filter (fun G : SimpleGraph (Fin n) => P x G)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [← Nat.cast_sum]
  convert Nat.cast_le (α := ℝ).mpr hle

/-- Restricting a Boolean function `f : α → Bool` to a finite subset `S ⊆ α`. -/
private def restr {α : Type*} (S : Finset α) (f : α → Bool) : S → Bool := fun x => f x.1

/-- Splitting `α → Bool` along a subset `S : Finset α` into `(S → Bool) × ({x // x ∉ S} → Bool)`. -/
private def splitFunEquiv {α : Type*} [DecidableEq α] (S : Finset α) :
    (α → Bool) ≃ (S → Bool) × ({x : α // x ∉ S} → Bool) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p x := if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  left_inv f := by
    funext x; by_cases hx : x ∈ S <;> simp [hx]
  right_inv p := by
    ext ⟨x, hx⟩
    · simp [hx]
    · simp [hx]

/-- Exact probability of an event depending only on edges in `S : Finset (EdgeSet n)`. -/
private lemma prob_restr_eq {n : ℕ} (S : Finset (EdgeSet n)) (Q : (S → Bool) → Prop) :
    uniformGraphProb n (fun G => Q (restr S (graphEquiv n G))) =
      ((Finset.univ.filter Q).card : ℝ) / (2 : ℝ) ^ S.card := by
  unfold uniformGraphProb
  let e : SimpleGraph (Fin n) ≃ (S → Bool) × ({x : EdgeSet n // x ∉ S} → Bool) :=
    (graphEquiv n).trans (splitFunEquiv S)
  have htot : Fintype.card (SimpleGraph (Fin n)) =
      2 ^ S.card * Fintype.card ({x : EdgeSet n // x ∉ S} → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hnum : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => Q (restr S (graphEquiv n G)))).card =
      (Finset.univ.filter Q).card * Fintype.card ({x : EdgeSet n // x ∉ S} → Bool) := by
    let F := (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset ({x : EdgeSet n // x ∉ S} → Bool))
    have hbij : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => Q (restr S (graphEquiv n G)))).card =
        F.card := by
      refine Finset.card_bij (fun G _ => e G) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro G hG
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩,
          Finset.mem_univ _⟩
      · intro p hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hreq : restr S (graphEquiv n (e.symm p)) = p.1 :=
          congrArg Prod.fst (e.apply_symm_apply p)
        rwa [hreq]
    rw [hbij, Finset.card_product, Finset.card_univ]
  rw [hnum, htot]
  have hpos : (0 : ℝ) < (Fintype.card ({x : EdgeSet n // x ∉ S} → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  push_cast
  field_simp

/-- Splitting `S₁ ∪ S₂ → Bool` for disjoint `S₁, S₂`. -/
private def splitDisjEquiv {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hdisj : Disjoint S₁ S₂) :
    (↥(S₁ ∪ S₂) → Bool) ≃ (S₁ → Bool) × (S₂ → Bool) where
  toFun f := (fun x => f ⟨x.1, Finset.mem_union_left S₂ x.2⟩,
              fun x => f ⟨x.1, Finset.mem_union_right S₁ x.2⟩)
  invFun p x := if hx : x.1 ∈ S₁ then p.1 ⟨x.1, hx⟩
    else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  left_inv f := by
    funext ⟨x, hx⟩
    by_cases hx1 : x ∈ S₁ <;> simp [hx1]
  right_inv p := by
    ext ⟨x, hx⟩
    · simp [hx]
    · have hnot : x ∉ S₁ := Finset.disjoint_right.mp hdisj hx
      simp [hnot]

/-- Two-stage conditional fiber bound over disjoint edge sets `S₁` and `S₂`. -/
private lemma prob_pair_le {n : ℕ} {S₁ S₂ : Finset (EdgeSet n)} (hdisj : Disjoint S₁ S₂)
    (Q₁ : (S₁ → Bool) → Prop) (Q₂ : (S₁ → Bool) → (S₂ → Bool) → Prop)
    {p₂ : ℝ} (hp₂ : ∀ g₁ : S₁ → Bool, Q₁ g₁ →
      ((Finset.univ.filter (fun g₂ : S₂ → Bool => Q₂ g₁ g₂)).card : ℝ) ≤ p₂ * (2 : ℝ) ^ S₂.card) :
    uniformGraphProb n (fun G =>
        Q₁ (restr S₁ (graphEquiv n G)) ∧ Q₂ (restr S₁ (graphEquiv n G)) (restr S₂ (graphEquiv n G))) ≤
      (((Finset.univ.filter Q₁).card : ℝ) / (2 : ℝ) ^ S₁.card) * p₂ := by
  let Q : (↥(S₁ ∪ S₂) → Bool) → Prop := fun f =>
    Q₁ (splitDisjEquiv hdisj f).1 ∧ Q₂ (splitDisjEquiv hdisj f).1 (splitDisjEquiv hdisj f).2
  have heq : (fun G : SimpleGraph (Fin n) =>
      Q₁ (restr S₁ (graphEquiv n G)) ∧ Q₂ (restr S₁ (graphEquiv n G)) (restr S₂ (graphEquiv n G))) =
      (fun G => Q (restr (S₁ ∪ S₂) (graphEquiv n G))) := by
    funext G; rfl
  rw [heq, prob_restr_eq (S₁ ∪ S₂) Q]
  have hcard_Q : (Finset.univ.filter Q).card =
      ∑ g₁ ∈ Finset.univ.filter Q₁, (Finset.univ.filter (fun g₂ : S₂ → Bool => Q₂ g₁ g₂)).card := by
    let e := splitDisjEquiv hdisj
    let T := (Finset.univ.filter Q₁).sigma (fun g₁ => Finset.univ.filter (fun g₂ : S₂ → Bool => Q₂ g₁ g₂))
    have hbij : (Finset.univ.filter Q).card = T.card := by
      refine Finset.card_bij (fun f _ => ⟨(e f).1, (e f).2⟩) ?_ ?_ ?_
      · intro f hf
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · intro f₁ _ f₂ _ h
        apply e.injective
        exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
      · intro ⟨g₁, g₂⟩ hp
        obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
        refine ⟨e.symm (g₁, g₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change Q₁ (e (e.symm (g₁, g₂))).1 ∧ Q₂ (e (e.symm (g₁, g₂))).1 (e (e.symm (g₁, g₂))).2
          rw [e.apply_symm_apply]
          exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · simp [e.apply_symm_apply]
    rw [hbij, Finset.card_sigma]
  have hsum_le : ((Finset.univ.filter Q).card : ℝ) ≤
      ((Finset.univ.filter Q₁).card : ℝ) * (p₂ * (2 : ℝ) ^ S₂.card) := by
    rw [hcard_Q, Nat.cast_sum]
    calc ∑ g₁ ∈ Finset.univ.filter Q₁, ((Finset.univ.filter (fun g₂ : S₂ → Bool => Q₂ g₁ g₂)).card : ℝ)
        ≤ ∑ _g₁ ∈ Finset.univ.filter Q₁, (p₂ * (2 : ℝ) ^ S₂.card) :=
          Finset.sum_le_sum (fun g₁ hg₁ => hp₂ g₁ (Finset.mem_filter.mp hg₁).2)
      _ = ((Finset.univ.filter Q₁).card : ℝ) * (p₂ * (2 : ℝ) ^ S₂.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_union_of_disjoint hdisj, pow_add]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ S₁.card := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S₂.card := by positivity
  have hstep : ((Finset.univ.filter Q).card : ℝ) / ((2 : ℝ) ^ S₁.card * (2 : ℝ) ^ S₂.card) ≤
      ((Finset.univ.filter Q₁).card : ℝ) / (2 : ℝ) ^ S₁.card * p₂ := by
    refine (div_le_div_of_nonneg_right hsum_le (mul_nonneg (le_of_lt hpos1) (le_of_lt hpos2))).trans ?_
    have : ((Finset.univ.filter Q₁).card : ℝ) * (p₂ * (2 : ℝ) ^ S₂.card) /
        ((2 : ℝ) ^ S₁.card * (2 : ℝ) ^ S₂.card) =
        ((Finset.univ.filter Q₁).card : ℝ) / (2 : ℝ) ^ S₁.card * p₂ := by field_simp
    exact le_of_eq this
  convert hstep

/-- Number of Boolean functions on `S` that take a fixed value `val` on a subset `T ⊆ S`. -/
private lemma card_filter_eq_on_subset {α : Type*} [DecidableEq α] {S T : Finset α}
    (hTS : T ⊆ S) (val : Bool) :
    (Finset.univ.filter (fun f : S → Bool => ∀ e : S, e.1 ∈ T → f e = val)).card =
      2 ^ (S.card - T.card) := by
  let S' : Finset α := S \ T
  have hcardS' : S'.card = S.card - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
  let emb : (S' → Bool) → (S → Bool) := fun g e =>
    if he : e.1 ∈ T then val else g ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, he⟩⟩
  have hbij : (Finset.univ.filter (fun f : S → Bool => ∀ e : S, e.1 ∈ T → f e = val)).card =
      (Finset.univ : Finset (S' → Bool)).card := by
    refine Finset.card_bij (fun f _ x => f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ h
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext ⟨x, hxS⟩
      by_cases hxT : x ∈ T
      · rw [h1 ⟨x, hxS⟩ hxT, h2 ⟨x, hxS⟩ hxT]
      · exact congrFun h ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxT⟩⟩
    · intro g _
      refine ⟨emb g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [emb, he]⟩, ?_⟩
      funext ⟨x, hxS'⟩
      have hxnot : x ∉ T := (Finset.mem_sdiff.mp hxS').2
      simp [emb, hxnot]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardS']

/-- Product counting over a family of pairwise disjoint edge subsets `F v` (`v ∈ U`). -/
private lemma card_filter_forall_disj {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset ι) (F : ι → Finset α) (hdisj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (F u) (F v))
    (P : ∀ v : ι, (F v → Bool) → Prop) :
    (Finset.univ.filter (fun f : ↥(U.biUnion F) → Bool =>
      ∀ (v : ι) (hv : v ∈ U), P v (fun e => f ⟨e.1, Finset.mem_biUnion.mpr ⟨v, hv, e.2⟩⟩))).card =
      ∏ v ∈ U, (Finset.univ.filter (P v)).card := by
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hcard0 : (Finset.univ : Finset (↥((∅ : Finset ι).biUnion F) → Bool)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.biUnion_empty, Finset.card_empty]
      rfl
    have hfilt : Finset.univ.filter (fun f : ↥((∅ : Finset ι).biUnion F) → Bool =>
        ∀ (v : ι) (hv : v ∈ (∅ : Finset ι)),
          P v (fun e => f ⟨e.1, Finset.mem_biUnion.mpr ⟨v, hv, e.2⟩⟩)) = Finset.univ := by
      ext f; simp
    rw [hfilt, hcard0]
  | @insert a S ha ih =>
    have hdisjS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (F u) (F v) :=
      fun u hu v hv h => hdisj u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) h
    have hdisj_a : Disjoint (F a) (S.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro v hv
      exact hdisj a (Finset.mem_insert_self a S) v (Finset.mem_insert_of_mem hv) (fun h => ha (h ▸ hv))
    rw [Finset.prod_insert ha, ← ih hdisjS]
    have hbi : (insert a S).biUnion F = F a ∪ S.biUnion F := Finset.biUnion_insert
    let eCast : (↥((insert a S).biUnion F) → Bool) ≃ (↥(F a ∪ S.biUnion F) → Bool) :=
      Equiv.arrowCongr (Equiv.subtypeEquivRight (fun x => by rw [hbi])) (Equiv.refl Bool)
    let e := eCast.trans (splitDisjEquiv hdisj_a)
    let L := Finset.univ.filter (P a)
    let R := Finset.univ.filter (fun g : ↥(S.biUnion F) → Bool =>
      ∀ (v : ι) (hv : v ∈ S), P v (fun x => g ⟨x.1, Finset.mem_biUnion.mpr ⟨v, hv, x.2⟩⟩))
    have hbij : (Finset.univ.filter (fun f : ↥((insert a S).biUnion F) → Bool =>
        ∀ (v : ι) (hv : v ∈ insert a S),
          P v (fun x => f ⟨x.1, Finset.mem_biUnion.mpr ⟨v, hv, x.2⟩⟩))).card =
        (L ×ˢ R).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro f hf
        have hfa := (Finset.mem_filter.mp hf).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · have heq1 : (e f).1 = fun x : F a => f ⟨x.1, Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a S, x.2⟩⟩ := rfl
          rw [heq1]; exact hfa a (Finset.mem_insert_self a S)
        · intro v hv
          have heq2 : (fun x : F v => (e f).2 ⟨x.1, Finset.mem_biUnion.mpr ⟨v, hv, x.2⟩⟩) =
              (fun x : F v => f ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_of_mem hv, x.2⟩⟩) := rfl
          rw [heq2]; exact hfa v (Finset.mem_insert_of_mem hv)
      · intro ⟨ga, gS⟩ hp
        obtain ⟨hga, hgS⟩ := Finset.mem_product.mp hp
        refine ⟨e.symm (ga, gS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · have h1 : (fun x : F v => e.symm (ga, gS)
              ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self v S, x.2⟩⟩) = ga := by
            funext x; simp [e, eCast, splitDisjEquiv, x.2]
          rw [h1]; exact (Finset.mem_filter.mp hga).2
        · have h2 : (fun x : F v => e.symm (ga, gS)
              ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_of_mem hvS, x.2⟩⟩) =
              (fun x : F v => gS ⟨x.1, Finset.mem_biUnion.mpr ⟨v, hvS, x.2⟩⟩) := by
            funext x
            have hnot : x.1 ∉ F a :=
              Finset.disjoint_right.mp hdisj_a (Finset.mem_biUnion.mpr ⟨v, hvS, x.2⟩)
            simp [e, eCast, splitDisjEquiv, hnot]
          rw [h2]; exact (Finset.mem_filter.mp hgS).2 v hvS
    rw [hbij, Finset.card_product]

end FiberCounting

/-! ### Section 4: Alon's Two-Stage Bound for a Fixed Subset `I` -/

section AlonBound

/-- Edges strictly inside a vertex set `S : Finset (Fin n)`. -/
private def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (EdgeSet n) :=
  Finset.univ.filter (fun e => ∀ v ∈ e.1, v ∈ S)

/-- Edges with one endpoint in `A` and one endpoint in `B` (for disjoint `A, B`). -/
private def edgesBetween {n : ℕ} (A B : Finset (Fin n)) : Finset (EdgeSet n) :=
  Finset.univ.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e.1 = s(a, b))

private lemma card_edgesIn {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = S.card.choose 2 := by
  have hbij : (edgesIn S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro ⟨e, he⟩ hmem
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mk_not_isDiag.mp he
        have hsub : (s(u, v) : Sym2 (Fin n)).toFinset ⊆ S := by
          intro x hx
          have hx' : x ∈ s(u, v) := Sym2.mem_toFinset.mp hx
          exact (Finset.mem_filter.mp hmem).2 x hx'
        have hcard : (s(u, v) : Sym2 (Fin n)).toFinset.card = 2 := by
          have : (s(u, v) : Sym2 (Fin n)).toFinset = {u, v} := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [this, Finset.card_pair huv]
        exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
      apply Subtype.ext
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ≠ v₁ := mk_not_isDiag.mp he₁
          have h2 : u₂ ≠ v₂ := mk_not_isDiag.mp he₂
          have ht1 : (s(u₁, v₁) : Sym2 (Fin n)).toFinset = {u₁, v₁} := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          have ht2 : (s(u₂, v₂) : Sym2 (Fin n)).toFinset = {u₂, v₂} := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [ht1, ht2] at heq
          have hu1 : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u₁ {v₁}
          have hv1 : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          rcases Finset.mem_insert.mp hu1 with rfl | hu1'
          · rcases Finset.mem_insert.mp hv1 with hbad | hv1'
            · exact (h1 hbad.symm).elim
            · have hv1'' := Finset.mem_singleton.mp hv1'; subst hv1''; rfl
          · have hu1'' := Finset.mem_singleton.mp hu1'; subst hu1''
            rcases Finset.mem_insert.mp hv1 with rfl | hv1'
            · exact Sym2.eq_swap
            · exact (h1 (Finset.mem_singleton.mp hv1').symm).elim
    · intro T hT
      obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hTcard
      refine ⟨mkEdge huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hTS (Finset.mem_insert_self _ _)
        · exact hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · ext x; simp [mkEdge, Sym2.mem_toFinset, Sym2.mem_iff]
  rw [hbij, Finset.card_powersetCard]

private lemma card_edgesBetween {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    (edgesBetween A B).card = A.card * B.card := by
  have hbij : (edgesBetween A B).card = (A ×ˢ B).card := by
    refine Finset.card_bij
      (fun p hp => mkEdge (show p.1 ≠ p.2 from fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)))
      ?_ ?_ ?_ |>.symm
    · intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, ha, p.2, hb, rfl⟩
    · intro p₁ h1 p₂ h2 heq
      obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp h1
      obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp h2
      have hs : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22
      · exfalso; exact Finset.disjoint_left.mp hdisj ha1 (h12 ▸ hb2)
    · intro ⟨e, he⟩ hmem
      obtain ⟨a, ha, b, hb, hse⟩ := (Finset.mem_filter.mp hmem).2
      refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Subtype.ext hse.symm⟩
  rw [hbij, Finset.card_product]

/-- Probability that a fixed `k`-subset `I` is an independent set of `G` is `1 / 2^(k.choose 2)`. -/
private lemma prob_isIndepSet {n : ℕ} (I : Finset (Fin n)) :
    uniformGraphProb n (fun G => G.IsIndepSet (I : Set (Fin n))) =
      1 / (2 : ℝ) ^ (I.card.choose 2) := by
  let S := edgesIn I
  let Q : (S → Bool) → Prop := fun f => ∀ e : S, f e = false
  have heq : (fun G : SimpleGraph (Fin n) => G.IsIndepSet (I : Set (Fin n))) =
      (fun G => Q (restr S (graphEquiv n G))) := by
    funext G
    apply propext
    constructor
    · intro hI ⟨⟨e, he⟩, heS⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mk_not_isDiag.mp he
        have huI : u ∈ I := (Finset.mem_filter.mp heS).2 u (Sym2.mem_mk_left u v)
        have hvI : v ∈ I := (Finset.mem_filter.mp heS).2 v (Sym2.mem_mk_right u v)
        have hno : ¬ G.Adj u v := hI huI hvI huv
        simp [restr, graphEquiv, hno]
    · intro hQ u hu v hv huv hadj
      have heS : mkEdge huv ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
      have hf := hQ ⟨mkEdge huv, heS⟩
      have ht := (graphEquiv_adj G huv).mpr hadj
      rw [restr, ht] at hf; cases hf
  rw [heq, prob_restr_eq S Q]
  have hcard : (Finset.univ.filter Q).card = 1 := by
    have h1 := card_filter_eq_on_subset (Finset.Subset.refl S) false
    have h2 : (Finset.univ.filter Q).card =
        (Finset.univ.filter (fun f : S → Bool => ∀ e : S, e.1 ∈ S → f e = false)).card := by
      congr 1; ext f; simp [Q]
    rw [h2, h1, Nat.sub_self, pow_zero]
  have hcard' : ((Finset.univ.filter Q).card : ℝ) = 1 := by exact_mod_cast hcard
  have hgoal : ((Finset.univ.filter Q).card : ℝ) / (2 : ℝ) ^ S.card = 1 / (2 : ℝ) ^ (I.card.choose 2) := by
    rw [hcard']
    dsimp only [S]
    rw [card_edgesIn]
  convert hgoal

/-- Elementary inequality `1 - x ≤ Real.exp (-x)` and `(1 - x)^m ≤ Real.exp (- (m * x))`. -/
private lemma one_sub_pow_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (- ((m : ℝ) * x)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_neg] using h2

/-- Core Alon bound for a fixed subset `I` of size `k` (with `2 ≤ n - k`):
The probability that `I` is an independent set of `G` AND has NO non-adjacent twin pair outside `I`
is at most `(1 / 2^(k.choose 2)) * ((1 / 2)^(m / 2) + exp (- (m : ℝ)^2 / (2 : ℝ)^(k + 2)))`,
where `m = (n - k) / 2`. -/
private lemma prob_bad_fixed_I {n : ℕ} (I : Finset (Fin n)) (hm : 1 ≤ (n - I.card) / 2) :
    let m := (n - I.card) / 2
    uniformGraphProb n (fun G =>
        G.IsIndepSet (I : Set (Fin n)) ∧
        ∀ u ∈ Finset.univ \ I, ∀ v ∈ Finset.univ \ I, u ≠ v →
          I.filter (fun w => G.Adj u w) = I.filter (fun w => G.Adj v w) → G.Adj u v) ≤
      (1 / (2 : ℝ) ^ (I.card.choose 2)) *
        ((1 / 2 : ℝ) ^ (m / 2) + Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (I.card + 2)))) := by
  intro m
  -- Partition `Finset.univ \ I` into disjoint subsets `U₁, U₂`, each of cardinality `m`.
  let R := Finset.univ \ I
  have hRcard : R.card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin]
  have h2m : 2 * m ≤ R.card := by dsimp only [m]; omega
  let eR : Fin R.card ≃ R := R.equivFin.symm
  let U₁ : Finset (Fin n) := (Finset.univ : Finset (Fin m)).image (fun i => (eR ⟨i.val, by omega⟩).1)
  let U₂ : Finset (Fin n) := (Finset.univ : Finset (Fin m)).image (fun i => (eR ⟨m + i.val, by omega⟩).1)
  have hU1_sub : U₁ ⊆ R := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eR _).2
  have hU2_sub : U₂ ⊆ R := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eR _).2
  have hU1_card : U₁.card = m := by
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro i j h
    have := eR.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hU2_card : U₂.card = m := by
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro i j h
    have := eR.injective (Subtype.ext h)
    have hv := congrArg Fin.val this
    dsimp at hv; exact Fin.ext (by omega)
  have hU1_disj_I : Disjoint U₁ I :=
    Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hU1_sub hx)).2)
  have hU2_disj_I : Disjoint U₂ I :=
    Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hU2_sub hx)).2)
  have hU1_disj_U2 : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
    have := eR.injective (Subtype.ext hj)
    have hv := congrArg Fin.val this
    dsimp at hv; omega
  -- Define four pairwise disjoint edge sets: `E_I`, `E_cross`, `E_U1`, `E_U2`.
  let E_I := edgesIn I
  let E_cross := edgesBetween U₁ I
  let E_U1 := edgesIn U₁
  let E_U2 := edgesBetween U₂ (I ∪ U₁)
  let S₁ := E_I ∪ E_cross
  have hdisj_I_cross : Disjoint E_I E_cross := by
    rw [Finset.disjoint_left]
    intro e heI heC
    obtain ⟨a, ha, b, _, hs⟩ := (Finset.mem_filter.mp heC).2
    have haI : a ∈ I := (Finset.mem_filter.mp heI).2 a (by rw [hs]; exact Sym2.mem_mk_left a b)
    exact Finset.disjoint_left.mp hU1_disj_I ha haI
  have hdisj_S1_U1 : Disjoint S₁ E_U1 := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro ⟨e, he⟩ heI heU1
      induction e using Sym2.ind with
      | _ a b =>
        have haI : a ∈ I := (Finset.mem_filter.mp heI).2 a (Sym2.mem_mk_left a b)
        have haU1 : a ∈ U₁ := (Finset.mem_filter.mp heU1).2 a (Sym2.mem_mk_left a b)
        exact Finset.disjoint_left.mp hU1_disj_I haU1 haI
    · rw [Finset.disjoint_left]; intro e heC heU1
      obtain ⟨a, _, b, hb, hs⟩ := (Finset.mem_filter.mp heC).2
      have hbU1 : b ∈ U₁ := (Finset.mem_filter.mp heU1).2 b (by rw [hs]; exact Sym2.mem_mk_right a b)
      exact Finset.disjoint_left.mp hU1_disj_I hbU1 hb
  have hdisj_S1_U2 : Disjoint S₁ E_U2 := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e heI heU2
      obtain ⟨v, hv, w, _, hs⟩ := (Finset.mem_filter.mp heU2).2
      have hvI : v ∈ I := (Finset.mem_filter.mp heI).2 v (by rw [hs]; exact Sym2.mem_mk_left v w)
      exact Finset.disjoint_left.mp hU2_disj_I hv hvI
    · rw [Finset.disjoint_left]; intro e heC heU2
      obtain ⟨a, ha, b, hb, hs1⟩ := (Finset.mem_filter.mp heC).2
      obtain ⟨v, hv, w, _, hs2⟩ := (Finset.mem_filter.mp heU2).2
      have hv_mem : v ∈ s(a, b) := by rw [← hs1, hs2]; exact Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
      · exact Finset.disjoint_left.mp hU1_disj_U2 ha hv
      · exact Finset.disjoint_left.mp hU2_disj_I hv hb
  -- Helper: from `g₁ : S₁ → Bool`, extract `I`-neighborhood of any `u : U₁`.
  let nbrIG (g₁ : S₁ → Bool) (u : U₁) : Finset (Fin n) :=
    I.filter (fun w =>
      if hw : w ∈ I then
        have hne : u.1 ≠ w := fun h => Finset.disjoint_left.mp hU1_disj_I u.2 (h ▸ hw)
        g₁ ⟨mkEdge hne, Finset.mem_union_right E_I
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, u.2, w, hw, rfl⟩)⟩ = true
      else False)
  have hnbrIG_eq : ∀ (G : SimpleGraph (Fin n)) (u : U₁),
      nbrIG (restr S₁ (graphEquiv n G)) u = I.filter (fun w => G.Adj u.1 w) := by
    intro G u; ext w
    simp only [nbrIG, Finset.mem_filter]
    constructor
    · rintro ⟨hw, h⟩
      simp only [dite_eq_left hw] at h
      have hne : u.1 ≠ w := fun h' => Finset.disjoint_left.mp hU1_disj_I u.2 (h' ▸ hw)
      exact ⟨hw, (graphEquiv_adj G hne).mp h⟩
    · rintro ⟨hw, hadj⟩
      refine ⟨hw, ?_⟩
      simp only [dite_eq_left hw]
      have hne : u.1 ≠ w := fun h' => Finset.disjoint_left.mp hU1_disj_I u.2 (h' ▸ hw)
      exact (graphEquiv_adj G hne).mpr hadj
  let imgSize (g₁ : S₁ → Bool) : ℕ := ((Finset.univ : Finset U₁).image (nbrIG g₁)).card
  let indepQ (g₁ : S₁ → Bool) : Prop := ∀ e : S₁, e.1 ∈ E_I → g₁ e = false
  have hindepQ_card : ((Finset.univ.filter indepQ).card : ℝ) / (2 : ℝ) ^ S₁.card =
      1 / (2 : ℝ) ^ (I.card.choose 2) := by
    have hsub : E_I ⊆ S₁ := Finset.subset_union_left
    have hcard := card_filter_eq_on_subset hsub false
    have hEq : (Finset.univ.filter indepQ).card = 2 ^ (S₁.card - E_I.card) := hcard
    rw [hEq, Finset.card_union_of_disjoint hdisj_I_cross, Nat.add_sub_cancel_left, pow_add,
      card_edgesIn]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (I.card.choose 2) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ E_cross.card := by positivity
    push_cast
    field_simp
  -- Define Case A (`imgSize ≤ m / 2`) and Case B (`m / 2 < imgSize`) predicates!
  let Q1A : (S₁ → Bool) → Prop := fun g₁ => indepQ g₁ ∧ imgSize g₁ ≤ m / 2
  let Q2A' : (S₁ → Bool) → (E_U1 → Bool) → Prop := fun g₁ g₂ =>
    ∀ (u v : U₁) (huv : u ≠ v), nbrIG g₁ u = nbrIG g₁ v →
      g₂ ⟨mkEdge (Subtype.val_injective.ne huv),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact u.2
          · exact v.2⟩⟩ = true
  let Q1B : (S₁ → Bool) → Prop := fun g₁ => indepQ g₁ ∧ m / 2 < imgSize g₁
  let Q2B : (S₁ → Bool) → (E_U2 → Bool) → Prop := fun g₁ g₂ =>
    ∀ v : U₂, ∀ u : U₁,
      (I.filter (fun w =>
        if hw : w ∈ I then
          have hne : v.1 ≠ w := fun h => Finset.disjoint_left.mp hU2_disj_I v.2 (h ▸ hw)
          g₂ ⟨mkEdge hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.1, v.2, w,
            Finset.mem_union_left U₁ hw, rfl⟩⟩ = true
        else False) = nbrIG g₁ u) →
      g₂ ⟨mkEdge (show v.1 ≠ u.1 from fun h => Finset.disjoint_left.mp hU1_disj_U2 u.2 (h ▸ v.2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.1, v.2, u.1,
          Finset.mem_union_right I u.2, rfl⟩⟩ = true
  -- Show our Bad event implies Case A or Case B!
  have hsplit : uniformGraphProb n (fun G =>
        G.IsIndepSet (I : Set (Fin n)) ∧
        ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
          I.filter (fun w => G.Adj u w) = I.filter (fun w => G.Adj v w) → G.Adj u v) ≤
      uniformGraphProb n (fun G =>
        Q1A (restr S₁ (graphEquiv n G)) ∧ Q2A' (restr S₁ (graphEquiv n G)) (restr E_U1 (graphEquiv n G))) +
      uniformGraphProb n (fun G =>
        Q1B (restr S₁ (graphEquiv n G)) ∧ Q2B (restr S₁ (graphEquiv n G)) (restr E_U2 (graphEquiv n G))) := by
    refine (uniformGraphProb_mono (fun G ⟨hI, hnotwin⟩ => ?_)).trans (uniformGraphProb_or_le _ _)
    have hind : indepQ (restr S₁ (graphEquiv n G)) := by
      intro ⟨⟨e, he⟩, _⟩ heI
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mk_not_isDiag.mp he
        have haI : a ∈ I := (Finset.mem_filter.mp heI).2 a (Sym2.mem_mk_left a b)
        have hbI : b ∈ I := (Finset.mem_filter.mp heI).2 b (Sym2.mem_mk_right a b)
        have hno : ¬ G.Adj a b := hI haI hbI hab
        simp [restr, graphEquiv, hno]
    by_cases hsz : imgSize (restr S₁ (graphEquiv n G)) ≤ m / 2
    · left
      refine ⟨⟨hind, hsz⟩, fun u v huv heqn => ?_⟩
      rw [hnbrIG_eq G u, hnbrIG_eq G v] at heqn
      have hadj := hnotwin u.1 (hU1_sub u.2) v.1 (hU1_sub v.2) (Subtype.val_injective.ne huv) heqn
      exact (graphEquiv_adj G (Subtype.val_injective.ne huv)).mpr hadj
    · right
      refine ⟨⟨hind, by omega⟩, fun v u heqn => ?_⟩
      have hv_eq : I.filter (fun w =>
          if hw : w ∈ I then
            have hne : v.1 ≠ w := fun h => Finset.disjoint_left.mp hU2_disj_I v.2 (h ▸ hw)
            restr E_U2 (graphEquiv n G) ⟨mkEdge hne, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, v.1, v.2, w, Finset.mem_union_left U₁ hw, rfl⟩⟩ = true
          else False) = I.filter (fun w => G.Adj v.1 w) := by
        ext w; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, h⟩; simp only [dite_eq_left hw] at h
          have hne : v.1 ≠ w := fun h' => Finset.disjoint_left.mp hU2_disj_I v.2 (h' ▸ hw)
          exact ⟨hw, (graphEquiv_adj G hne).mp h⟩
        · rintro ⟨hw, hadj⟩; refine ⟨hw, ?_⟩
          simp only [dite_eq_left hw]
          have hne : v.1 ≠ w := fun h' => Finset.disjoint_left.mp hU2_disj_I v.2 (h' ▸ hw)
          exact (graphEquiv_adj G hne).mpr hadj
      rw [hv_eq, hnbrIG_eq G u] at heqn
      have hne : v.1 ≠ u.1 := fun h => Finset.disjoint_left.mp hU1_disj_U2 u.2 (h ▸ v.2)
      have hadj := hnotwin v.1 (hU2_sub v.2) u.1 (hU1_sub u.2) hne heqn
      exact (graphEquiv_adj G hne).mpr hadj
  -- Bound Case A via `prob_pair_le`!
  have hcondA : ∀ g₁ : S₁ → Bool, Q1A g₁ →
      ((Finset.univ.filter (fun g₂ : E_U1 → Bool => Q2A' g₁ g₂)).card : ℝ) ≤
        (1 / 2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ E_U1.card := by
    rintro g₁ ⟨_, hsz⟩
    -- Construct a set `T ⊆ E_U1` of at least `m / 2` twin edges inside `U₁`!
    let img := (Finset.univ : Finset U₁).image (nbrIG g₁)
    let bucket (B : Finset (Fin n)) : Finset U₁ := Finset.univ.filter (fun u : U₁ => nbrIG g₁ u = B)
    have hrep_ex : ∀ B : Finset (Fin n), ∃ r : U₁, B ∈ img → r ∈ bucket B := by
      intro B
      by_cases hB : B ∈ img
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
        exact ⟨u, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
        exact ⟨⟨u₀, hu₀⟩, fun h => absurd h hB⟩
    choose rep hrep using hrep_ex
    let T : Finset (EdgeSet n) := E_U1.filter (fun e =>
      ∃ (u v : U₁) (huv : u ≠ v), nbrIG g₁ u = nbrIG g₁ v ∧ e = mkEdge (Subtype.val_injective.ne huv))
    have hTsub : T ⊆ E_U1 := Finset.filter_subset _ _
    let pairs := img.sigma (fun B => (bucket B).erase (rep B))
    let mapPair : {p // p ∈ pairs} → EdgeSet n := fun ⟨⟨B, u⟩, hp⟩ =>
      mkEdge (Subtype.val_injective.ne (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm)
    have hmap_mem : ∀ p : {p // p ∈ pairs}, mapPair p ∈ T := by
      rintro ⟨⟨B, u⟩, hp⟩
      obtain ⟨hB, hu_er⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu_er
      have hrB : rep B ∈ bucket B := hrep B hB
      have heq_n : nbrIG g₁ (rep B) = nbrIG g₁ u :=
        (Finset.mem_filter.mp hrB).2.trans (Finset.mem_filter.mp huB).2.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩,
        rep B, u, hne.symm, heq_n, rfl⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact (rep B).2
      · exact u.2
    have hmap_inj : Function.Injective mapPair := by
      rintro ⟨⟨B₁, u₁⟩, h1⟩ ⟨⟨B₂, u₂⟩, h2⟩ heq
      obtain ⟨hB1, hu1_er⟩ := Finset.mem_sigma.mp h1
      obtain ⟨hB2, hu2_er⟩ := Finset.mem_sigma.mp h2
      obtain ⟨hne1, hu1B⟩ := Finset.mem_erase.mp hu1_er
      obtain ⟨hne2, hu2B⟩ := Finset.mem_erase.mp hu2_er
      have hr1 : nbrIG g₁ (rep B₁) = B₁ := (Finset.mem_filter.mp (hrep B₁ hB1)).2
      have hr2 : nbrIG g₁ (rep B₂) = B₂ := (Finset.mem_filter.mp (hrep B₂ hB2)).2
      have hu1_eq : nbrIG g₁ u₁ = B₁ := (Finset.mem_filter.mp hu1B).2
      have hu2_eq : nbrIG g₁ u₂ = B₂ := (Finset.mem_filter.mp hu2B).2
      have hs : s((rep B₁).1, u₁.1) = s((rep B₂).1, u₂.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hB : B₁ = B₂ := by
          have : u₁ = u₂ := Subtype.ext hb
          rw [← hu1_eq, ← hu2_eq, this]
        subst hB
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext hb)))
      · have hB : B₁ = B₂ := by
          have : rep B₁ = u₂ := Subtype.ext ha
          rw [← hr1, ← hu2_eq, this]
        subst hB
        exact (hne2 (Subtype.ext ha.symm)).elim
    have hTcard : pairs.card ≤ T.card := by
      have h1 : (pairs.attach.image mapPair).card ≤ T.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr (fun p _ => hmap_mem p))
      rwa [Finset.card_image_of_injective _ hmap_inj, Finset.card_attach] at h1
    have hpairs_card : m / 2 ≤ pairs.card := by
      have hsum_buckets : ∑ B ∈ img, (bucket B).card = m := by
        have hdisj_b : ∀ B₁ ∈ img, ∀ B₂ ∈ img, B₁ ≠ B₂ → Disjoint (bucket B₁) (bucket B₂) := by
          intro B₁ _ B₂ _ hne
          rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcov : img.biUnion bucket = Finset.univ := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
          exact ⟨nbrIG g₁ u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        rw [← Finset.card_biUnion hdisj_b, hcov, Finset.card_univ, Fintype.card_coe, hU1_card]
      have hpt : ∀ B ∈ img, ((bucket B).erase (rep B)).card + 1 = (bucket B).card := by
        intro B hB
        have hmem : rep B ∈ bucket B := hrep B hB
        have hpos : 1 ≤ (bucket B).card := Finset.card_pos.mpr ⟨rep B, hmem⟩
        rw [Finset.card_erase_of_mem hmem]; omega
      have htot : pairs.card + img.card = m := by
        dsimp only [pairs]
        rw [Finset.card_sigma]
        have := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_buckets] at this
        exact this
      change img.card ≤ m / 2 at hsz
      omega
    have hm2_le_T : m / 2 ≤ T.card := hpairs_card.trans hTcard
    have hT_le_E : T.card ≤ E_U1.card := Finset.card_le_card hTsub
    have hsub_f : Finset.univ.filter (Q2A' g₁) ⊆
        Finset.univ.filter (fun g₂ : E_U1 → Bool => ∀ e : E_U1, e.1 ∈ T → g₂ e = true) := by
      intro g₂ hg₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e heT => ?_⟩
      obtain ⟨_, u, v, huv, heq_n, heq_e⟩ := Finset.mem_filter.mp heT
      have hQ := (Finset.mem_filter.mp hg₂).2 u v huv heq_n
      have he_sub : e = ⟨mkEdge (Subtype.val_injective.ne huv), heq_e ▸ e.2⟩ := Subtype.ext heq_e
      rwa [he_sub]
    have hcard_le : (Finset.univ.filter (Q2A' g₁)).card ≤ 2 ^ (E_U1.card - T.card) := by
      rw [← card_filter_eq_on_subset hTsub true]
      exact Finset.card_le_card hsub_f
    have hpow_le : (2 : ℝ) ^ (E_U1.card - T.card) ≤ (1 / 2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ E_U1.card := by
      have hle_exp : E_U1.card - T.card + m / 2 ≤ E_U1.card := by omega
      have h1 : (2 : ℝ) ^ (E_U1.card - T.card) * (2 : ℝ) ^ (m / 2) ≤ (2 : ℝ) ^ E_U1.card := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hle_exp
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hcard_R : ((Finset.univ.filter (Q2A' g₁)).card : ℝ) ≤ (2 : ℝ) ^ (E_U1.card - T.card) := by
      exact_mod_cast hcard_le
    exact hcard_R.trans hpow_le
  have hboundA : uniformGraphProb n (fun G =>
      Q1A (restr S₁ (graphEquiv n G)) ∧ Q2A' (restr S₁ (graphEquiv n G)) (restr E_U1 (graphEquiv n G))) ≤
      (1 / (2 : ℝ) ^ (I.card.choose 2)) * (1 / 2 : ℝ) ^ (m / 2) := by
    have h1 := prob_pair_le hdisj_S1_U1 Q1A Q2A' (fun g₁ hg₁ => by convert hcondA g₁ hg₁)
    have hle_ind : ((Finset.univ.filter Q1A).card : ℝ) / (2 : ℝ) ^ S₁.card ≤
        1 / (2 : ℝ) ^ (I.card.choose 2) := by
      rw [← hindepQ_card]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card (fun g hg =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩))
    exact h1.trans (mul_le_mul_of_nonneg_right (by convert hle_ind) (by positivity))
  -- Bound Case B via `prob_pair_le` and `card_filter_forall_disj`!
  have hcondB : ∀ g₁ : S₁ → Bool, Q1B g₁ →
      ((Finset.univ.filter (fun g₂ : E_U2 → Bool => Q2B g₁ g₂)).card : ℝ) ≤
        Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (I.card + 2))) * (2 : ℝ) ^ E_U2.card := by
    rintro g₁ ⟨_, hsz⟩
    -- Fix `g₁` with `m / 2 < img.card`.
    let img := (Finset.univ : Finset U₁).image (nbrIG g₁)
    have himg_gt : m / 2 < img.card := hsz
    have himg_sub_pow : img ⊆ I.powerset := by
      intro B hB
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have himg_le_pow : img.card ≤ 2 ^ I.card := by
      have := Finset.card_le_card himg_sub_pow
      rwa [Finset.card_powerset] at this
    have hrep_ex : ∀ B : Finset (Fin n), ∃ u : U₁, B ∈ img → nbrIG g₁ u = B := by
      intro B
      by_cases hB : B ∈ img
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hB
        exact ⟨u, fun _ => hu⟩
      · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
        exact ⟨⟨u₀, hu₀⟩, fun h => absurd h hB⟩
    choose rep hrep using hrep_ex
    -- Decompose `E_U2` as disjoint union over `v ∈ U₂` of `Fv v = edgesBetween {v} (I ∪ U₁)`.
    let Fv (v : Fin n) : Finset (EdgeSet n) := edgesBetween {v} (I ∪ U₁)
    have hU2_disj_IU1 : Disjoint U₂ (I ∪ U₁) :=
      Finset.disjoint_union_right.mpr ⟨hU2_disj_I, hU1_disj_U2.symm⟩
    have hEU2_eq : E_U2 = U₂.biUnion Fv := by
      ext e
      simp only [E_U2, Fv, edgesBetween, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, w, hw, hs⟩; exact ⟨v, hv, v, rfl, w, hw, hs⟩
      · rintro ⟨v, hv, a, rfl, w, hw, hs⟩; exact ⟨a, hv, w, hw, hs⟩
    have hFv_disj : ∀ v₁ ∈ U₂, ∀ v₂ ∈ U₂, v₁ ≠ v₂ → Disjoint (Fv v₁) (Fv v₂) := by
      intro v₁ hv1 v₂ hv2 hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨a₁, ha1, w₁, hw1, hs1⟩ := (Finset.mem_filter.mp he1).2
      obtain ⟨a₂, ha2, w₂, hw2, hs2⟩ := (Finset.mem_filter.mp he2).2
      rw [Finset.mem_singleton.mp ha1] at hs1
      rw [Finset.mem_singleton.mp ha2] at hs2
      have hseq : s(v₁, w₁) = s(v₂, w₂) := hs1.symm.trans hs2
      rcases Sym2.eq_iff.mp hseq with ⟨h12, _⟩ | ⟨h12, _⟩
      · exact hne h12
      · exact Finset.disjoint_left.mp hU2_disj_IU1 hv1 (h12 ▸ hw2)
    have hFv_card : ∀ v ∈ U₂, (Fv v).card = I.card + m := by
      intro v hv
      have hdisj_v : Disjoint ({v} : Finset (Fin n)) (I ∪ U₁) := by
        rw [Finset.disjoint_singleton_left]
        exact Finset.disjoint_left.mp hU2_disj_IU1 hv
      rw [card_edgesBetween hdisj_v, Finset.card_singleton, one_mul,
        Finset.card_union_of_disjoint hU1_disj_I.symm, hU1_card]
    -- Per-vertex predicate `Pv v`: `v` does not form a non-adjacent twin with `rep B` for any `B ∈ img`.
    let Pv (v : Fin n) (hv : Fv v → Bool) : Prop :=
      ∀ (hvU2 : v ∈ U₂), ∀ B ∈ img,
        (I.filter (fun w =>
          if hw : w ∈ I then
            have hne : v ≠ w := fun h => Finset.disjoint_left.mp hU2_disj_I hvU2 (h ▸ hw)
            hv ⟨mkEdge hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v,
              w, Finset.mem_union_left U₁ hw, rfl⟩⟩ = true
          else False) = B) →
        hv ⟨mkEdge (show v ≠ (rep B).1 from fun h =>
              Finset.disjoint_left.mp hU1_disj_U2 (rep B).2 (h ▸ hvU2)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, (rep B).1,
              Finset.mem_union_right I (rep B).2, rfl⟩⟩ = true
    -- Bound `(Finset.univ.filter (Pv v)).card` for each `v ∈ U₂`!
    have hPv_card : ∀ v ∈ U₂,
        ((Finset.univ.filter (Pv v)).card : ℝ) ≤
          (2 : ℝ) ^ (I.card + m) * (1 - (m : ℝ) / (2 : ℝ) ^ (I.card + 2)) := by
      intro v hvU2
      let FI := edgesBetween {v} I
      let FU := edgesBetween {v} U₁
      have hdisj_FI_FU : Disjoint FI FU := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨a1, ha1, w1, hw1, hs1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨a2, ha2, w2, hw2, hs2⟩ := (Finset.mem_filter.mp h2).2
        rw [Finset.mem_singleton.mp ha1] at hs1; rw [Finset.mem_singleton.mp ha2] at hs2
        rcases Sym2.eq_iff.mp (hs1.symm.trans hs2) with ⟨_, h12⟩ | ⟨h12, _⟩
        · exact Finset.disjoint_left.mp hU1_disj_I (h12 ▸ hw2) hw1
        · exact Finset.disjoint_left.mp hU1_disj_U2 (h12 ▸ hw2) hvU2
      have hFv_un : Fv v = FI ∪ FU := by
        ext e; simp only [Fv, FI, FU, edgesBetween, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, w, hw, hs⟩
          rcases hw with hwI | hwU
          · exact Or.inl ⟨a, ha, w, hwI, hs⟩
          · exact Or.inr ⟨a, ha, w, hwU, hs⟩
        · rintro (⟨a, ha, w, hwI, hs⟩ | ⟨a, ha, w, hwU, hs⟩)
          · exact ⟨a, ha, w, Or.inl hwI, hs⟩
          · exact ⟨a, ha, w, Or.inr hwU, hs⟩
      have hFI_card : FI.card = I.card := by
        rw [card_edgesBetween (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hU2_disj_I hvU2)),
          Finset.card_singleton, one_mul]
      have hFU_card : FU.card = m := by
        rw [card_edgesBetween (Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hU1_disj_U2 hvU2)),
          Finset.card_singleton, one_mul, hU1_card]
      -- Count good assignments `¬ Pv v` via `splitDisjEquiv`: at least `img.card * 2 ^ (m - 1)`!
      let eSplit : (Fv v → Bool) ≃ (FI → Bool) × (FU → Bool) :=
        (Equiv.arrowCongr (Equiv.subtypeEquivRight (fun x => by rw [hFv_un]))
          (Equiv.refl Bool)).trans (splitDisjEquiv hdisj_FI_FU)
      let fOfB (B : Finset (Fin n)) : FI → Bool := fun e =>
        decide (∃ w ∈ B, e.1.1 = s(v, w))
      have hfOfB_inj : Set.InjOn fOfB (img : Set (Finset (Fin n))) := by
        intro B₁ hB1 B₂ hB2 heq
        have hB1I : B₁ ⊆ I := Finset.mem_powerset.mp (himg_sub_pow hB1)
        have hB2I : B₂ ⊆ I := Finset.mem_powerset.mp (himg_sub_pow hB2)
        ext w
        by_cases hwI : w ∈ I
        · have hne : v ≠ w := fun h => Finset.disjoint_left.mp hU2_disj_I hvU2 (h ▸ hwI)
          let e : FI := ⟨mkEdge hne, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, w, hwI, rfl⟩⟩
          have hval := congrFun heq e
          have h1 : fOfB B₁ e = true ↔ w ∈ B₁ := by
            simp only [fOfB, decide_eq_true_eq, e, mkEdge]
            constructor
            · rintro ⟨w', hw', hs⟩
              rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨hvw', _⟩
              · exact hw'
              · exact (Finset.disjoint_left.mp hU2_disj_I hvU2 (hvw' ▸ hB1I hw')).elim
            · intro hw'; exact ⟨w, hw', rfl⟩
          have h2 : fOfB B₂ e = true ↔ w ∈ B₂ := by
            simp only [fOfB, decide_eq_true_eq, e, mkEdge]
            constructor
            · rintro ⟨w', hw', hs⟩
              rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨hvw', _⟩
              · exact hw'
              · exact (Finset.disjoint_left.mp hU2_disj_I hvU2 (hvw' ▸ hB2I hw')).elim
            · intro hw'; exact ⟨w, hw', rfl⟩
          rw [← h1, ← h2, hval]
        · exact ⟨fun h => (hwI (hB1I h)).elim, fun h => (hwI (hB2I h)).elim⟩
      let badFU (B : Finset (Fin n)) : Finset (FU → Bool) :=
        Finset.univ.filter (fun g : FU → Bool =>
          g ⟨mkEdge (show v ≠ (rep B).1 from fun h =>
              Finset.disjoint_left.mp hU1_disj_U2 (rep B).2 (h ▸ hvU2)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v,
              (rep B).1, (rep B).2, rfl⟩⟩ = false)
      have hbadFU_card : ∀ B ∈ img, (badFU B).card = 2 ^ (m - 1) := by
        intro B _
        let e0 : EdgeSet n := mkEdge (show v ≠ (rep B).1 from fun h =>
          Finset.disjoint_left.mp hU1_disj_U2 (rep B).2 (h ▸ hvU2))
        have he0 : e0 ∈ FU := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, (rep B).1, (rep B).2, rfl⟩
        have h1 := card_filter_eq_on_subset (Finset.singleton_subset_iff.mpr he0) false
        have h2 : (badFU B).card =
            (Finset.univ.filter (fun g : FU → Bool => ∀ e : FU, e.1 ∈ ({e0} : Finset (EdgeSet n)) → g e = false)).card := by
          congr 1; ext g; simp only [badFU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hg e he; have : e = ⟨e0, he0⟩ := Subtype.ext he; rwa [this]
          · intro h; exact h ⟨e0, he0⟩ rfl
        rw [h2, h1, Finset.card_singleton, hFU_card]
      let goodPairs := img.sigma badFU
      let toGood : (Σ _ : Finset (Fin n), (FU → Bool)) → (Fv v → Bool) :=
        fun p => eSplit.symm (fOfB p.1, p.2)
      have htoGood_inj : Set.InjOn toGood (goodPairs : Set _) := by
        intro p₁ h1 p₂ h2 heq
        have hp := eSplit.symm.injective heq
        have hB : p₁.1 = p₂.1 := hfOfB_inj (Finset.mem_sigma.mp h1).1 (Finset.mem_sigma.mp h2).1 (congrArg Prod.fst hp)
        exact Sigma.ext hB (heq_of_eq (congrArg Prod.snd hp))
      have htoGood_notPv : ∀ p ∈ goodPairs, ¬ Pv v (toGood p) := by
        rintro ⟨B, g⟩ hp hPv
        obtain ⟨hBimg, hg⟩ := Finset.mem_sigma.mp hp
        have hBI : B ⊆ I := Finset.mem_powerset.mp (himg_sub_pow hBimg)
        have hnbr : I.filter (fun w =>
            if hw : w ∈ I then
              have hne : v ≠ w := fun h => Finset.disjoint_left.mp hU2_disj_I hvU2 (h ▸ hw)
              toGood ⟨B, g⟩ ⟨mkEdge hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v,
                w, Finset.mem_union_left U₁ hw, rfl⟩⟩ = true
            else False) = B := by
          ext w; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hw, h⟩
            simp only [dite_eq_left hw] at h
            have hmemFI : mkEdge (show v ≠ w from fun h' => Finset.disjoint_left.mp hU2_disj_I hvU2 (h' ▸ hw)) ∈ FI :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, w, hw, rfl⟩
            have heval : toGood ⟨B, g⟩ ⟨mkEdge (show v ≠ w from fun h' => Finset.disjoint_left.mp hU2_disj_I hvU2 (h' ▸ hw)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, w, Finset.mem_union_left U₁ hw, rfl⟩⟩ =
                fOfB B ⟨mkEdge _, hmemFI⟩ := by
              simp [toGood, eSplit, splitDisjEquiv, hmemFI]
            rw [heval] at h
            simp only [fOfB, decide_eq_true_eq, mkEdge] at h
            obtain ⟨w', hw', hs⟩ := h
            rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨hvw', _⟩
            · exact hw'
            · exact (Finset.disjoint_left.mp hU2_disj_I hvU2 (hvw' ▸ hBI hw')).elim
          · intro hwB
            have hw : w ∈ I := hBI hwB
            refine ⟨hw, ?_⟩
            simp only [dite_eq_left hw]
            have hmemFI : mkEdge (show v ≠ w from fun h' => Finset.disjoint_left.mp hU2_disj_I hvU2 (h' ▸ hw)) ∈ FI :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, w, hw, rfl⟩
            have heval : toGood ⟨B, g⟩ ⟨mkEdge (show v ≠ w from fun h' => Finset.disjoint_left.mp hU2_disj_I hvU2 (h' ▸ hw)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, w, Finset.mem_union_left U₁ hw, rfl⟩⟩ =
                fOfB B ⟨mkEdge _, hmemFI⟩ := by
              simp [toGood, eSplit, splitDisjEquiv, hmemFI]
            rw [heval]
            simp only [fOfB, decide_eq_true_eq, mkEdge]
            exact ⟨w, hwB, rfl⟩
        have htrue := hPv hvU2 B hBimg hnbr
        have hne_rep : v ≠ (rep B).1 := fun h =>
          Finset.disjoint_left.mp hU1_disj_U2 (rep B).2 (h ▸ hvU2)
        have hmemFU : mkEdge hne_rep ∈ FU :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, (rep B).1, (rep B).2, rfl⟩
        have hnotFI : mkEdge hne_rep ∉ FI :=
          Finset.disjoint_right.mp hdisj_FI_FU hmemFU
        have hevalU : toGood ⟨B, g⟩ ⟨mkEdge hne_rep, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, (rep B).1, Finset.mem_union_right I (rep B).2, rfl⟩⟩ =
            g ⟨mkEdge hne_rep, hmemFU⟩ := by
          simp [toGood, eSplit, splitDisjEquiv, hnotFI]
        rw [hevalU] at htrue
        have hfalse : g ⟨mkEdge hne_rep, hmemFU⟩ = false := (Finset.mem_filter.mp hg).2
        rw [hfalse] at htrue; cases htrue
      have hgood_ge : img.card * 2 ^ (m - 1) ≤ (Finset.univ.filter (fun hv : Fv v → Bool => ¬ Pv v hv)).card := by
        have h1 : (goodPairs.image toGood).card ≤ (Finset.univ.filter (fun hv : Fv v → Bool => ¬ Pv v hv)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr (fun p hp =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoGood_notPv p hp⟩))
        rw [Finset.card_image_of_injOn htoGood_inj] at h1
        have hgp : goodPairs.card = img.card * 2 ^ (m - 1) := by
          dsimp only [goodPairs]
          rw [Finset.card_sigma, Finset.sum_congr rfl hbadFU_card, Finset.sum_const, smul_eq_mul]
        omega
      have htot_v : (Finset.univ.filter (Pv v)).card +
          (Finset.univ.filter (fun hv : Fv v → Bool => ¬ Pv v hv)).card = 2 ^ (I.card + m) := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_coe, hFv_card v hvU2]
      have hle_R : ((Finset.univ.filter (Pv v)).card : ℝ) + (img.card : ℝ) * (2 : ℝ) ^ (m - 1) ≤
          (2 : ℝ) ^ (I.card + m) := by exact_mod_cast (by omega : (Finset.univ.filter (Pv v)).card + img.card * 2 ^ (m - 1) ≤ 2 ^ (I.card + m))
      have hm_le_2img : (m : ℝ) ≤ 2 * (img.card : ℝ) := by
        have : m ≤ 2 * img.card := by omega
        exact_mod_cast this
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      have hpow_alg : (2 : ℝ) ^ (I.card + m) * ((m : ℝ) / (2 : ℝ) ^ (I.card + 2)) =
          (m : ℝ) / 2 * (2 : ℝ) ^ (m - 1) := by
        rw [pow_add, pow_add, h2m]
        have hposI : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
        field_simp
      have hterm : (m : ℝ) / 2 * (2 : ℝ) ^ (m - 1) ≤ (img.card : ℝ) * (2 : ℝ) ^ (m - 1) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
        nlinarith
      linarith
    -- Now combine over all `v ∈ U₂` using `card_filter_forall_disj`!
    let eEU2 : (E_U2 → Bool) ≃ (↥(U₂.biUnion Fv) → Bool) :=
      Equiv.arrowCongr (Equiv.subtypeEquivRight (fun x => by rw [hEU2_eq]))
        (Equiv.refl Bool)
    have hsub_all : (Finset.univ.filter (Q2B g₁)).card ≤
        ∏ v ∈ U₂, (Finset.univ.filter (Pv v)).card := by
      have h1 : (Finset.univ.filter (Q2B g₁)).card ≤
          (Finset.univ.filter (fun f : ↥(U₂.biUnion Fv) → Bool =>
            ∀ (v : Fin n) (hv : v ∈ U₂), Pv v (fun e => f ⟨e.1, Finset.mem_biUnion.mpr ⟨v, hv, e.2⟩⟩))).card := by
        refine Finset.card_le_card_of_injOn eEU2 ?_ (fun _ _ _ _ h => eEU2.injective h)
        intro g₂ hg₂
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv hv' B hB hnbr => ?_⟩
        have hQ := (Finset.mem_filter.mp hg₂).2 ⟨v, hv⟩ (rep B)
        rw [hrep B hB] at hQ
        exact hQ hnbr
      have hcf := card_filter_forall_disj U₂ Fv hFv_disj Pv
      exact h1.trans (le_of_eq (by convert hcf))
    have hprod_R : ((Finset.univ.filter (Q2B g₁)).card : ℝ) ≤
        ∏ v ∈ U₂, ((2 : ℝ) ^ (I.card + m) * (1 - (m : ℝ) / (2 : ℝ) ^ (I.card + 2))) := by
      have hcast : ((Finset.univ.filter (Q2B g₁)).card : ℝ) ≤
          ∏ v ∈ U₂, ((Finset.univ.filter (Pv v)).card : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast hsub_all
      have hprod_mono : ∀ (S : Finset (Fin n)), S ⊆ U₂ →
          ∏ v ∈ S, ((Finset.univ.filter (Pv v)).card : ℝ) ≤
          ∏ v ∈ S, ((2 : ℝ) ^ (I.card + m) * (1 - (m : ℝ) / (2 : ℝ) ^ (I.card + 2))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S' ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haU : a ∈ U₂ := hsub (Finset.mem_insert_self a S')
          have hS'U : S' ⊆ U₂ := (Finset.subset_insert a S').trans hsub
          have h1 := hPv_card a haU
          have h2 := ih hS'U
          have hnn1 : (0 : ℝ) ≤ ((Finset.univ.filter (Pv a)).card : ℝ) := Nat.cast_nonneg _
          have hnn2 : (0 : ℝ) ≤ ∏ v ∈ S', ((Finset.univ.filter (Pv v)).card : ℝ) :=
            Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
          exact mul_le_mul h1 h2 hnn2 (hnn1.trans h1)
      exact hcast.trans (hprod_mono U₂ (Finset.Subset.refl U₂))
    rw [Finset.prod_const, hU2_card, mul_pow] at hprod_R
    have hEU2_card : E_U2.card = m * (I.card + m) := by
      rw [card_edgesBetween hU2_disj_IU1, hU2_card, Finset.card_union_of_disjoint hU1_disj_I.symm, hU1_card]
    have hpow_tot : ((2 : ℝ) ^ (I.card + m)) ^ m = (2 : ℝ) ^ E_U2.card := by
      rw [← pow_mul, hEU2_card, mul_comm]
    have hx_le1 : (m : ℝ) / (2 : ℝ) ^ (I.card + 2) ≤ 1 := by
      have hm_lt : m ≤ 2 * 2 ^ I.card := by omega
      have hle : (m : ℝ) ≤ (2 : ℝ) ^ (I.card + 2) := by
        have : m ≤ 2 ^ (I.card + 2) := by
          have : 2 ^ (I.card + 2) = 4 * 2 ^ I.card := by rw [pow_add]; ring
          omega
        exact_mod_cast this
      exact (div_le_one (by positivity)).mpr hle
    have hexp_le := one_sub_pow_le_exp (x := (m : ℝ) / (2 : ℝ) ^ (I.card + 2)) (by positivity) hx_le1 m
    have harg : - ((m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (I.card + 2))) =
        - ((m : ℝ) ^ 2 / (2 : ℝ) ^ (I.card + 2)) := by ring
    rw [harg] at hexp_le
    rw [hpow_tot] at hprod_R
    exact hprod_R.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hboundB : uniformGraphProb n (fun G =>
      Q1B (restr S₁ (graphEquiv n G)) ∧ Q2B (restr S₁ (graphEquiv n G)) (restr E_U2 (graphEquiv n G))) ≤
      (1 / (2 : ℝ) ^ (I.card.choose 2)) * Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (I.card + 2))) := by
    have h1 := prob_pair_le hdisj_S1_U2 Q1B Q2B (fun g₁ hg₁ => by convert hcondB g₁ hg₁)
    have hle_ind : ((Finset.univ.filter Q1B).card : ℝ) / (2 : ℝ) ^ S₁.card ≤
        1 / (2 : ℝ) ^ (I.card.choose 2) := by
      rw [← hindepQ_card]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card (fun g hg =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩))
    exact h1.trans (mul_le_mul_of_nonneg_right (by convert hle_ind) (le_of_lt (Real.exp_pos _)))
  linarith

end AlonBound

/-! ### Section 5: Elementary Asymptotic Bounds & Main Theorems -/

section MainTheorem

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hhalf
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf (le_of_lt hpos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    linarith
  have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [h1]; nlinarith

private lemma pow_le_four_pow_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hratio : ((m + 2 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) ≤ 4 := by
        have h1 : (m + 2 : ℝ) / (m + 1 : ℝ) = 1 + 1 / (m + 1 : ℝ) := by field_simp; ring
        rw [h1]
        have h2 : (1 + 1 / (m + 1 : ℝ)) ^ (m + 1) ≤ (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m + 1 : ℝ))]) _
        rw [← Real.exp_nat_mul] at h2
        have h3 : ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ)) = 1 := by push_cast; field_simp
        rw [h3] at h2
        exact h2.trans exp_one_le_four
      have hpow_step : ((m + 2 : ℝ)) ^ (m + 1) ≤ 4 * ((m + 1 : ℝ)) ^ (m + 1) := by
        rw [div_pow, div_le_iff₀ (by positivity)] at hratio
        exact hratio
      have hfac : ((m + 1 + 1).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hcast_eq : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
      have hcast_eq1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast_eq]
      rw [hcast_eq1] at ih
      calc ((m : ℝ) + 2) ^ (m + 1 + 1)
          = ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (m + 1) := by rw [pow_succ']
        _ ≤ ((m : ℝ) + 2) * (4 * ((m : ℝ) + 1) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hpow_step (by positivity)
        _ ≤ ((m : ℝ) + 2) * (4 * (4 ^ (m + 1) * ((m + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
        _ = 4 ^ (m + 1 + 1) * (((m : ℝ) + 2) * ((m + 1).factorial : ℝ)) := by
            rw [pow_succ]; ring
        _ = 4 ^ (m + 1 + 1) * (((m + 1 + 1).factorial : ℝ)) := by rw [hfac]

private lemma choose_le_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h2 : n.choose k ≤ n ^ k :=
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans h1
  exact_mod_cast h2

private lemma choose_le_four_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (4 * (n : ℝ) / (k : ℝ)) ^ k := by
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hfac := pow_le_four_pow_mul_factorial k
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_pow, mul_pow, le_div_iff₀ hk_pos]
  calc (n.choose k : ℝ) * (k : ℝ) ^ k
      ≤ (n.choose k : ℝ) * (4 ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
    _ = 4 ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
    _ ≤ 4 ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx h1

private lemma two_pow_le_exp (a : ℕ) : (2 : ℝ) ^ a ≤ Real.exp (a : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one a
  rwa [← Real.exp_nat_mul, mul_one] at h

private lemma two_pow_ge_million (ℓ : ℕ) (hℓ : 30 ≤ ℓ) : 1000000 * (ℓ + 10) ≤ 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]; omega

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

private lemma two_pow_ge_hundred_sq (L : ℕ) (hL : 30 ≤ L) : 100 * L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hlin : 2 * m + 1 ≤ m ^ 2 := by
      have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : m ^ 2 = m * m := sq m
      omega
    have hstep : 100 * (m + 1) ^ 2 = 100 * m ^ 2 + 100 * (2 * m + 1) := by ring
    have h100 : 100 * (2 * m + 1) ≤ 100 * m ^ 2 := Nat.mul_le_mul_left 100 hlin
    rw [pow_succ 2 m, mul_comm (2 ^ m) 2]
    omega

/-- **Noga Alon (2015), *JCTB* 113, 220–235:**
In `G(n, 1/2)`, with probability tending to `1` as `n → ∞`, `τ(G) ≤ n - α(G) - 1`. -/
theorem alon_2015_bipartition_random :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - ε ≤ uniformGraphProb n (fun G => bipartitionNumber G + independenceNumber G + 1 ≤ n) := by
  intro ε hε
  let L₀ : ℕ := max (2 ^ 30) (Nat.ceil (100000 / ε) + 100)
  refine ⟨2 ^ L₀, fun n hn => ?_⟩
  let L : ℕ := Nat.log 2 n
  have hL_ge : L₀ ≤ L := by
    have := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hL30 : 2 ^ 30 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_eps : Nat.ceil (100000 / ε) + 100 ≤ L := (le_max_right _ _).trans hL_ge
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h2L_le_n : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_2L1 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  let ℓ : ℕ := Nat.log 2 L
  have hℓ30 : 30 ≤ ℓ := by
    have := Nat.log_mono_right (b := 2) hL30
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have h2ℓ_le_L : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_2ℓ1 : L < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have hmil : 1000000 * (ℓ + 10) ≤ L := (two_pow_ge_million ℓ hℓ30).trans h2ℓ_le_L
  have hLsq : 100 * L ^ 2 ≤ 2 ^ L := two_pow_ge_hundred_sq L (by omega)
  let k₀ : ℕ := 2 * L - 2 * ℓ + 8
  let k₁ : ℕ := 2 * L - 4 * ℓ
  have hk₀_even : k₀ = 2 * (L - ℓ + 4) := by dsimp only [k₀]; omega
  have hk₀_le : k₀ ≤ 2 * L + 8 := by dsimp only [k₀]; omega
  have hk₀_ge : L ≤ k₀ := by dsimp only [k₀]; omega
  -- Rewrite target via complement: enough to show failure probability `≤ ε`.
  suffices hfail : uniformGraphProb n (fun G => ¬ (bipartitionNumber G + independenceNumber G + 1 ≤ n)) ≤ ε by
    have hcomp := uniformGraphProb_compl n (fun G => bipartitionNumber G + independenceNumber G + 1 ≤ n)
    linarith
  -- Every failing graph EITHER has `α(G) ≥ k₀` (some independent set of size `k₀`)
  -- OR has a max independent set `I` of size `k < k₀` with NO non-adjacent twin outside `I`.
  let EvTail : SimpleGraph (Fin n) → Prop := fun G =>
    ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀, G.IsIndepSet (I : Set (Fin n))
  let BadI (I : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
    G.IsIndepSet (I : Set (Fin n)) ∧
    ∀ u ∈ Finset.univ \ I, ∀ v ∈ Finset.univ \ I, u ≠ v →
      I.filter (fun w => G.Adj u w) = I.filter (fun w => G.Adj v w) → G.Adj u v
  let EvSmall : SimpleGraph (Fin n) → Prop := fun G =>
    ∃ k ∈ Finset.range k₀, ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BadI I G
  have hcover : uniformGraphProb n (fun G => ¬ (bipartitionNumber G + independenceNumber G + 1 ≤ n)) ≤
      uniformGraphProb n EvTail + uniformGraphProb n EvSmall := by
    refine (uniformGraphProb_mono (fun G hG => ?_)).trans (uniformGraphProb_or_le _ _)
    obtain ⟨I, hIcard, hIind⟩ := exists_max_indepSet G
    by_cases hk : k₀ ≤ I.card
    · left
      obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hk
      exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩,
        fun u hu v hv huv hadj => hIind (hJI hu) (hJI hv) huv hadj⟩
    · right
      refine ⟨I.card, Finset.mem_range.mpr (by omega),
        I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hIind, ?_⟩
      intro u hu v hv huv htwin
      by_contra hno
      have hgood := bipartition_le_sub_one_of_nonadj_twin G hIind
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2 huv hno htwin
      rw [hIcard] at hgood
      exact hG hgood
  -- **Bound 1 (`EvTail`, `k = k₀`):** `≤ 1 / L`!
  have hTail : uniformGraphProb n EvTail ≤ 1 / (L : ℝ) := by
    have h1 := uniformGraphProb_exists_le ((Finset.univ : Finset (Fin n)).powersetCard k₀)
      (fun I G => G.IsIndepSet (I : Set (Fin n)))
    have h2 : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀,
        uniformGraphProb n (fun G => G.IsIndepSet (I : Set (Fin n))) =
        (n.choose k₀ : ℝ) / (2 : ℝ) ^ (k₀.choose 2) := by
      have hpt : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀,
          uniformGraphProb n (fun G => G.IsIndepSet (I : Set (Fin n))) =
          1 / (2 : ℝ) ^ (k₀.choose 2) := by
        intro I hI; rw [prob_isIndepSet, (Finset.mem_powersetCard.mp hI).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    rw [h2] at h1
    have hch := choose_le_four_div_pow n k₀ (by omega)
    have hsq : ((n.choose k₀ : ℝ) / (2 : ℝ) ^ (k₀.choose 2)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (L - ℓ + 4)) ^ 2 := by
      have h2ch : 2 * k₀.choose 2 = k₀ * (k₀ - 1) := two_mul_choose_two k₀
      rw [div_pow, ← pow_mul, mul_comm (k₀.choose 2) 2, h2ch]
      have hnum : (n.choose k₀ : ℝ) ^ 2 ≤ ((4 * (n : ℝ) / (k₀ : ℝ)) ^ 2) ^ k₀ := by
        rw [← pow_mul, mul_comm 2 k₀, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
      have hden : (2 : ℝ) ^ (k₀ * (k₀ - 1)) = ((2 : ℝ) ^ (k₀ - 1)) ^ k₀ := by
        rw [← pow_mul, mul_comm]
      rw [hden]
      have hbase : (4 * (n : ℝ) / (k₀ : ℝ)) ^ 2 / (2 : ℝ) ^ (k₀ - 1) ≤ (1 / 2 : ℝ) := by
        have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast le_of_lt hn_lt_2L1
        have hk_ge : (2 : ℝ) ^ ℓ ≤ (k₀ : ℝ) := by exact_mod_cast h2ℓ_le_L.trans hk₀_ge
        have hfrac : 4 * (n : ℝ) / (k₀ : ℝ) ≤ 4 * (2 : ℝ) ^ (L + 1) / (2 : ℝ) ^ ℓ := by
          have h1' : 4 * (n : ℝ) ≤ 4 * (2 : ℝ) ^ (L + 1) := by linarith
          exact div_le_div₀ (by positivity) h1' (by positivity) hk_ge
        have hsq_b : (4 * (n : ℝ) / (k₀ : ℝ)) ^ 2 ≤ (4 * (2 : ℝ) ^ (L + 1) / (2 : ℝ) ^ ℓ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfrac 2
        have hident : (4 * (2 : ℝ) ^ (L + 1) / (2 : ℝ) ^ ℓ) ^ 2 / (2 : ℝ) ^ (k₀ - 1) = 1 / 2 := by
          have hexp : k₀ - 1 + 2 * ℓ = 2 * L + 7 := by dsimp only [k₀]; omega
          rw [div_pow, mul_pow, div_div, ← pow_mul, ← pow_mul, mul_comm ℓ 2, ← pow_add,
            add_comm (2 * ℓ), hexp]
          have h2L : (2 : ℝ) ^ (2 * L + 7) = 32 * (2 : ℝ) ^ ((L + 1) * 2) := by
            have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
            rw [h32, ← pow_add]; congr 1; ring
          rw [h2L]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ ((L + 1) * 2) := by positivity
          field_simp; norm_num
        calc (4 * (n : ℝ) / (k₀ : ℝ)) ^ 2 / (2 : ℝ) ^ (k₀ - 1)
            ≤ (4 * (2 : ℝ) ^ (L + 1) / (2 : ℝ) ^ ℓ) ^ 2 / (2 : ℝ) ^ (k₀ - 1) :=
              div_le_div_of_nonneg_right hsq_b (by positivity)
          _ = 1 / 2 := hident
      have hpow_b : ((4 * (n : ℝ) / (k₀ : ℝ)) ^ 2) ^ k₀ / ((2 : ℝ) ^ (k₀ - 1)) ^ k₀ ≤ (1 / 2 : ℝ) ^ k₀ := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hbase k₀
      have hfin : (1 / 2 : ℝ) ^ k₀ = ((1 / 2 : ℝ) ^ (L - ℓ + 4)) ^ 2 := by
        rw [← pow_mul, mul_comm, ← hk₀_even]
      rw [← hfin]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hpow_b
    have hle_half : (n.choose k₀ : ℝ) / (2 : ℝ) ^ (k₀.choose 2) ≤ (1 / 2 : ℝ) ^ (L - ℓ + 4) := by
      have hnn1 : 0 ≤ (n.choose k₀ : ℝ) / (2 : ℝ) ^ (k₀.choose 2) := by positivity
      have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ (L - ℓ + 4) := by positivity
      nlinarith
    have hhalf_le_inv : (1 / 2 : ℝ) ^ (L - ℓ + 4) ≤ 1 / (L : ℝ) := by
      rw [one_div, inv_pow, one_div]
      apply inv_anti₀ (by positivity)
      have hL_le : L ≤ 2 ^ (L - ℓ + 4) := by
        have h1 : ℓ + 1 ≤ L - ℓ + 4 := by omega
        exact (le_of_lt hL_lt_2ℓ1).trans (Nat.pow_le_pow_right (by norm_num) h1)
      exact_mod_cast hL_le
    exact h1.trans (hle_half.trans hhalf_le_inv)
  -- **Bound 2 (`EvSmall`, sum over `k < k₀`):** each `k` contributes `≤ 25000 / L^2`!
  have hSmall : uniformGraphProb n EvSmall ≤ (k₀ : ℝ) * (25000 / (L : ℝ) ^ 2) := by
    have h1 := uniformGraphProb_exists_le (Finset.range k₀)
      (fun k G => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BadI I G)
    refine h1.trans ?_
    have hper_k : ∀ k ∈ Finset.range k₀,
        uniformGraphProb n (fun G => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BadI I G) ≤
          25000 / (L : ℝ) ^ 2 := by
      intro k hk_mem
      have hk_lt : k < k₀ := Finset.mem_range.mp hk_mem
      have hL_le_sq : L ≤ L ^ 2 := by
        calc L = L * 1 := (mul_one L).symm
          _ ≤ L * L := Nat.mul_le_mul_left L (by omega)
          _ = L ^ 2 := (sq L).symm
      have hk_prod_le : (L + 1) * k ≤ 3 * L ^ 2 := by
        have h1 : k ≤ 2 * L + 8 := by omega
        have h2 : (L + 1) * (2 * L + 8) = 2 * L ^ 2 + 10 * L + 8 := by ring
        have h3 : 10 * L + 8 ≤ L ^ 2 := by
          have : 11 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
          have : L ^ 2 = L * L := sq L
          omega
        exact (Nat.mul_le_mul_left (L + 1) h1).trans (by omega)
      let m : ℕ := (n - k) / 2
      have h3k12 : 3 * (k + 4) ≤ 2 ^ L := by omega
      have hm_pos : 1 ≤ m := by dsimp only [m]; omega
      have hm_real : (2 : ℝ) ^ L / 3 ≤ (m : ℝ) := by
        have h3m : 2 ^ L ≤ 3 * m := by dsimp only [m]; omega
        have h3mR : (2 : ℝ) ^ L ≤ 3 * (m : ℝ) := by exact_mod_cast h3m
        linarith
      have hsum_I := uniformGraphProb_exists_le ((Finset.univ : Finset (Fin n)).powersetCard k) BadI
      have hterm_I : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          uniformGraphProb n (BadI I) ≤
            (1 / (2 : ℝ) ^ (k.choose 2)) *
              ((1 / 2 : ℝ) ^ (m / 2) + Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)))) := by
        intro I hI
        have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
        have hbd := prob_bad_fixed_I I (by rw [hIc]; exact hm_pos)
        simpa [hIc, m, BadI] using hbd
      have hcomb : uniformGraphProb n (fun G => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BadI I G) ≤
          (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) *
            ((1 / 2 : ℝ) ^ (m / 2) + Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)))) := by
        refine hsum_I.trans ((Finset.sum_le_sum hterm_I).trans ?_)
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring_nf; exact le_refl _
      -- Bound Part A (`(n.choose k) / 2^(k.choose 2) * (1/2)^(m / 2) ≤ 1 / L^2`) uniformly for all `k < k₀`:
      have hPartA : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) * (1 / 2 : ℝ) ^ (m / 2) ≤ 1 / (L : ℝ) ^ 2 := by
        have hch_le : (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((L + 1) * k) := by
          calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k := choose_le_pow_real n k
            _ ≤ ((2 : ℝ) ^ (L + 1)) ^ k :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt hn_lt_2L1) k
            _ = (2 : ℝ) ^ ((L + 1) * k) := by rw [← pow_mul]
        have h1 : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) ≤ (2 : ℝ) ^ ((L + 1) * k) :=
          (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_two_pow)).trans hch_le
        have hexp_le : (L + 1) * k + L ≤ m / 2 := by
          have h6m : 2 ^ L ≤ 6 * (m / 2) + 12 := by dsimp only [m]; omega
          omega
        have hmul : (2 : ℝ) ^ ((L + 1) * k) * (1 / 2 : ℝ) ^ (m / 2) ≤ (1 / 2 : ℝ) ^ L := by
          rw [one_div, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) hexp_le
        have hinv : (1 / 2 : ℝ) ^ L ≤ 1 / (L : ℝ) ^ 2 := by
          rw [one_div, inv_pow, one_div]
          apply inv_anti₀ (by positivity)
          have : L ^ 2 ≤ 2 ^ L := by omega
          exact_mod_cast this
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hmul.trans hinv)
      -- Bound Part B depending on Regime 2 (`k ≤ k₁`) vs Regime 3 (`k₁ < k < k₀`)!
      have hPartB : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) *
            Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) ≤ 24999 / (L : ℝ) ^ 2 := by
        by_cases hk_reg : k ≤ k₁
        · -- **Regime 2 (`k ≤ 2 L - 4 ℓ`):** `m^2 / 2^{k+2} ≥ L^4 / 576`, beating `exp(3 L^2)`!
          have hch_le : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) ≤ Real.exp (3 * (L : ℝ) ^ 2) := by
            have h1 : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) ≤ (2 : ℝ) ^ ((L + 1) * k) := by
              refine (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_two_pow)).trans ?_
              calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k := choose_le_pow_real n k
                _ ≤ ((2 : ℝ) ^ (L + 1)) ^ k :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt hn_lt_2L1) k
                _ = (2 : ℝ) ^ ((L + 1) * k) := by rw [← pow_mul]
            have h2 := h1.trans (two_pow_le_exp ((L + 1) * k))
            refine h2.trans (Real.exp_le_exp.mpr ?_)
            exact_mod_cast hk_prod_le
          have harg_ge : (L : ℝ) ^ 4 / 576 ≤ (m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) := by
            have hm2 : (2 : ℝ) ^ (2 * L) / 9 ≤ (m : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hm_real 2
              rw [div_pow, ← pow_mul, mul_comm L 2] at this
              linarith
            have h2k : (2 : ℝ) ^ (k + 2) ≤ 4 * (2 : ℝ) ^ (2 * L) / (2 : ℝ) ^ (4 * ℓ) := by
              rw [le_div_iff₀ (by positivity), ← pow_add]
              have hexp : k + 2 + 4 * ℓ ≤ 2 * L + 2 := by dsimp only [k₁] at hk_reg; omega
              calc (2 : ℝ) ^ (k + 2 + 4 * ℓ) ≤ (2 : ℝ) ^ (2 * L + 2) :=
                    pow_le_pow_right₀ (by norm_num) hexp
                _ = 4 * (2 : ℝ) ^ (2 * L) := by rw [pow_add]; ring
            have h2ℓ4 : (L : ℝ) ^ 4 / 16 ≤ (2 : ℝ) ^ (4 * ℓ) := by
              have hlt : (L : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
                have : L ≤ 2 * 2 ^ ℓ := by rw [← pow_succ']; exact le_of_lt hL_lt_2ℓ1
                exact_mod_cast this
              have hp4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlt 4
              rw [mul_pow, ← pow_mul, mul_comm ℓ 4] at hp4
              linarith
            have h2k' : (2 : ℝ) ^ (k + 2) ≤ 64 * (2 : ℝ) ^ (2 * L) / (L : ℝ) ^ 4 := by
              refine h2k.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hmul' : 4 * (2 : ℝ) ^ (2 * L) * (L : ℝ) ^ 4 ≤ 4 * (2 : ℝ) ^ (2 * L) * (16 * (2 : ℝ) ^ (4 * ℓ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            have hdiv := div_le_div₀ (by positivity) hm2 (by positivity) h2k'
            have hsimp : ((2 : ℝ) ^ (2 * L) / 9) / (64 * (2 : ℝ) ^ (2 * L) / (L : ℝ) ^ 4) =
                (L : ℝ) ^ 4 / 576 := by
              have hposL : (0 : ℝ) < (2 : ℝ) ^ (2 * L) := by positivity
              have hpos4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
              field_simp; ring
            rwa [hsimp] at hdiv
          have hdiff : (L : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) - 3 * (L : ℝ) ^ 2 := by
            have hL2_ge : (10000 : ℝ) ≤ (L : ℝ) ^ 2 := by
              have : 10000 ≤ L ^ 2 := (by omega : 10000 ≤ L).trans hL_le_sq
              exact_mod_cast this
            have hL4_ge : 10000 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := by
              calc 10000 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_right hL2_ge (by positivity)
                _ = (L : ℝ) ^ 4 := by ring
            linarith
          calc (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) * Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)))
              ≤ Real.exp (3 * (L : ℝ) ^ 2) * Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) :=
                mul_le_mul_of_nonneg_right hch_le (le_of_lt (Real.exp_pos _))
            _ = Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) - 3 * (L : ℝ) ^ 2)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (- (L : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1 / (L : ℝ) ^ 2 := exp_neg_le_inv (by positivity)
            _ ≤ 24999 / (L : ℝ) ^ 2 := by apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · -- **Regime 3 (`2 L - 4 ℓ < k < 2 L - 2 ℓ + 8`):**
          -- `C(n, k) / 2^{C(k, 2)} ≤ exp (L^2 / 300000)` while `m^2 / 2^{k + 2} ≥ L^2 / 18432`!
          have hk_gt : k₁ < k := by omega
          have hk_ge_L : L ≤ k := by dsimp only [k₁] at hk_gt; omega
          have hch_exp : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) ≤ Real.exp ((L : ℝ) ^ 2 / 300000) := by
            have hch := choose_le_four_div_pow n k (by omega)
            have hsq : ((n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2)) ^ 2 ≤ ((2 : ℝ) ^ (k * (3 + ℓ))) ^ 2 := by
              have h2ch : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
              rw [div_pow, ← pow_mul, mul_comm (k.choose 2) 2, h2ch]
              have hnum : (n.choose k : ℝ) ^ 2 ≤ ((4 * (n : ℝ) / (k : ℝ)) ^ 2) ^ k := by
                rw [← pow_mul, mul_comm 2 k, pow_mul]
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
              have hden : (2 : ℝ) ^ (k * (k - 1)) = ((2 : ℝ) ^ (k - 1)) ^ k := by
                rw [← pow_mul, mul_comm]
              rw [hden]
              have hbase : (4 * (n : ℝ) / (k : ℝ)) ^ 2 / (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (6 + 2 * ℓ) := by
                have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast le_of_lt hn_lt_2L1
                have hk_ge : (2 : ℝ) ^ ℓ ≤ (k : ℝ) := by exact_mod_cast h2ℓ_le_L.trans hk_ge_L
                have hfrac : 4 * (n : ℝ) / (k : ℝ) ≤ 4 * (2 : ℝ) ^ (L + 1) / (2 : ℝ) ^ ℓ :=
                  div_le_div₀ (by positivity) (by linarith) (by positivity) hk_ge
                have hsq_b := pow_le_pow_left₀ (by positivity) hfrac 2
                refine (div_le_div_of_nonneg_right hsq_b (by positivity)).trans ?_
                rw [div_pow, mul_pow, div_div, ← pow_mul, ← pow_mul, mul_comm ℓ 2, ← pow_add]
                rw [div_le_iff₀ (by positivity), ← pow_add]
                have hexp_ok : 2 * L + 6 ≤ 6 + 2 * ℓ + (2 * ℓ + (k - 1)) := by
                  dsimp only [k₁] at hk_gt; omega
                have hlhs : (4 : ℝ) ^ 2 * (2 : ℝ) ^ ((L + 1) * 2) = (2 : ℝ) ^ (2 * L + 6) := by
                  have : (4 : ℝ) ^ 2 = (2 : ℝ) ^ 4 := by norm_num
                  rw [this, ← pow_add]; congr 1; omega
                rw [hlhs]
                exact pow_le_pow_right₀ (by norm_num) hexp_ok
              have hpow_b : ((4 * (n : ℝ) / (k : ℝ)) ^ 2) ^ k / ((2 : ℝ) ^ (k - 1)) ^ k ≤
                  ((2 : ℝ) ^ (6 + 2 * ℓ)) ^ k := by
                rw [← div_pow]
                exact pow_le_pow_left₀ (by positivity) hbase k
              have hrhs : ((2 : ℝ) ^ (6 + 2 * ℓ)) ^ k = ((2 : ℝ) ^ (k * (3 + ℓ))) ^ 2 := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
              rw [← hrhs]
              exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hpow_b
            have hle_2 : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) ≤ (2 : ℝ) ^ (k * (3 + ℓ)) := by
              have hnn1 : 0 ≤ (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) := by positivity
              have hnn2 : 0 ≤ (2 : ℝ) ^ (k * (3 + ℓ)) := by positivity
              by_contra hlt
              push Not at hlt
              have hgt2 : ((2 : ℝ) ^ (k * (3 + ℓ))) ^ 2 < ((n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2)) ^ 2 :=
                sq_lt_sq' (by linarith) hlt
              linarith
            refine (hle_2.trans (two_pow_le_exp (k * (3 + ℓ)))).trans (Real.exp_le_exp.mpr ?_)
            have hbound_nat : 300000 * (k * (3 + ℓ)) ≤ L ^ 2 := by
              have h1 : k ≤ 3 * L := by omega
              have h2 : 300000 * (3 * (3 + ℓ)) ≤ 1000000 * (ℓ + 10) := by omega
              calc 300000 * (k * (3 + ℓ))
                  ≤ 300000 * (3 * L * (3 + ℓ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
                _ = L * (300000 * (3 * (3 + ℓ))) := by ring
                _ ≤ L * (1000000 * (ℓ + 10)) := Nat.mul_le_mul_left L h2
                _ ≤ L * L := Nat.mul_le_mul_left L hmil
                _ = L ^ 2 := by ring
            have hbound_R : 300000 * ((k * (3 + ℓ) : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hbound_nat
            linarith
          have harg_ge : (L : ℝ) ^ 2 / 18432 ≤ (m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) := by
            have hm2 : (2 : ℝ) ^ (2 * L) / 9 ≤ (m : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hm_real 2
              rw [div_pow, ← pow_mul, mul_comm L 2] at this
              linarith
            have h2k : (2 : ℝ) ^ (k + 2) ≤ 512 * (2 : ℝ) ^ (2 * L) / (2 : ℝ) ^ (2 * ℓ) := by
              rw [le_div_iff₀ (by positivity), ← pow_add]
              have hexp : k + 2 + 2 * ℓ ≤ 2 * L + 9 := by dsimp only [k₀] at hk_lt; omega
              calc (2 : ℝ) ^ (k + 2 + 2 * ℓ) ≤ (2 : ℝ) ^ (2 * L + 9) :=
                    pow_le_pow_right₀ (by norm_num) hexp
                _ = 512 * (2 : ℝ) ^ (2 * L) := by rw [pow_add]; ring
            have h2ℓ2 : (L : ℝ) ^ 2 / 4 ≤ (2 : ℝ) ^ (2 * ℓ) := by
              have hlt : (L : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
                have : L ≤ 2 * 2 ^ ℓ := by rw [← pow_succ']; exact le_of_lt hL_lt_2ℓ1
                exact_mod_cast this
              have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlt 2
              rw [mul_pow, ← pow_mul, mul_comm ℓ 2] at hp2
              linarith
            have h2k' : (2 : ℝ) ^ (k + 2) ≤ 2048 * (2 : ℝ) ^ (2 * L) / (L : ℝ) ^ 2 := by
              refine h2k.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hmul' : 512 * (2 : ℝ) ^ (2 * L) * (L : ℝ) ^ 2 ≤ 512 * (2 : ℝ) ^ (2 * L) * (4 * (2 : ℝ) ^ (2 * ℓ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            have hdiv := div_le_div₀ (by positivity) hm2 (by positivity) h2k'
            have hsimp : ((2 : ℝ) ^ (2 * L) / 9) / (2048 * (2 : ℝ) ^ (2 * L) / (L : ℝ) ^ 2) =
                (L : ℝ) ^ 2 / 18432 := by
              have hposL : (0 : ℝ) < (2 : ℝ) ^ (2 * L) := by positivity
              have hpos2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
              field_simp; ring
            rwa [hsimp] at hdiv
          have hdiff : (L : ℝ) ^ 2 / 24999 ≤ (m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) - (L : ℝ) ^ 2 / 300000 := by
            have hL2pos : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
            linarith
          calc (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) * Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)))
              ≤ Real.exp ((L : ℝ) ^ 2 / 300000) * Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) :=
                mul_le_mul_of_nonneg_right hch_exp (le_of_lt (Real.exp_pos _))
            _ = Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) - (L : ℝ) ^ 2 / 300000)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (- ((L : ℝ) ^ 2 / 24999)) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1 / ((L : ℝ) ^ 2 / 24999) := exp_neg_le_inv (by positivity)
            _ = 24999 / (L : ℝ) ^ 2 := by ring
      have hsum_AB : (n.choose k : ℝ) / (2 : ℝ) ^ (k.choose 2) *
          ((1 / 2 : ℝ) ^ (m / 2) + Real.exp (- ((m : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)))) ≤
          25000 / (L : ℝ) ^ 2 := by
        rw [mul_add]
        have hadd : 1 / (L : ℝ) ^ 2 + 24999 / (L : ℝ) ^ 2 = 25000 / (L : ℝ) ^ 2 := by ring
        linarith
      exact hcomb.trans hsum_AB
    calc ∑ k ∈ Finset.range k₀,
          uniformGraphProb n (fun G => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BadI I G)
        ≤ ∑ _k ∈ Finset.range k₀, (25000 / (L : ℝ) ^ 2) := Finset.sum_le_sum hper_k
      _ = (k₀ : ℝ) * (25000 / (L : ℝ) ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combine Bound 1 + Bound 2 ≤ `100000 / L ≤ ε`!
  have hcomb_all : uniformGraphProb n EvTail + uniformGraphProb n EvSmall ≤ 100000 / (L : ℝ) := by
    have hk0_R : (k₀ : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by omega : k₀ ≤ 3 * L)
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hSmall' : (k₀ : ℝ) * (25000 / (L : ℝ) ^ 2) ≤ 75000 / (L : ℝ) := by
      calc (k₀ : ℝ) * (25000 / (L : ℝ) ^ 2)
          ≤ (3 * (L : ℝ)) * (25000 / (L : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hk0_R (by positivity)
        _ = 75000 / (L : ℝ) := by field_simp; ring
    have hsum_L : 1 / (L : ℝ) + 75000 / (L : ℝ) ≤ 100000 / (L : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hLpos)
    linarith
  have h100k_le : 100000 / (L : ℝ) ≤ ε := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hceil : 100000 / ε ≤ (L : ℝ) := by
      have h1 : 100000 / ε ≤ (Nat.ceil (100000 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (100000 / ε) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (100000 / ε) ≤ L)
      exact h1.trans h2
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hε] at hceil
    linarith
  exact hcover.trans (hcomb_all.trans h100k_le)

/-- **Disproof of Erdős Problem #807 (JSP-000664) — Resolved by Noga Alon (2015):**
The conjecture of Erdős, Kratzke, Reznick, and West (`[KRW88]`) that `τ(G) = n - α(G)` almost
surely in `G(n, 1/2)` is **FALSE**: in fact `Pr_{G ~ G(n, 1/2)}[τ(G) = n - α(G)] → 0` as `n → ∞`. -/
theorem erdos_807_disproof :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      uniformGraphProb n (fun G => bipartitionNumber G + independenceNumber G = n) ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := alon_2015_bipartition_random ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 := uniformGraphProb_compl n (fun G => bipartitionNumber G + independenceNumber G + 1 ≤ n)
  have h3 : uniformGraphProb n (fun G => bipartitionNumber G + independenceNumber G = n) ≤
      uniformGraphProb n (fun G => ¬ (bipartitionNumber G + independenceNumber G + 1 ≤ n)) :=
    uniformGraphProb_mono (fun _ heq hle => by omega)
  linarith

end MainTheorem

end JSP000664
