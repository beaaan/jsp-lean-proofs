/-
Clean-room Lean 4 formalization of Erdős Problem #1031 (JSP-000857):
Prömel–Rödl (1999) / Fox–Sudakov (2008) theorem on induced universality and
non-trivial regular induced subgraphs of Ramsey graphs.

Catalog entry: TheJustinSunPrize/awards `problems/catalog-0801-0900.md#JSP-000857`.
Statement (Erdős #1031, [Er93, p. 340], [PrRo99]):
  If G is a graph on n vertices which contains no trivial (empty or complete)
  subgraph on ≥ 10 log n vertices, then G contains an induced non-trivial
  regular subgraph on ≫ log n vertices.

We prove:
1. Monochromatic pair lemma (Erdős–Szekeres) in exact integer form.
2. Sparse/dense Ramsey lemma (Erdős–Szemerédi / Sudakov Lemma 2.3).
3. Deterministic Erdős–Hajnal bipartite density lemma (Fox–Sudakov Lemma 2.1).
4. Regularity-free Rödl density theorem (Fox–Sudakov Theorem 1.1).
5. Prömel–Rödl c log n-universality theorem for every C₁ > 0.
6. Erdős Problem #1031 (both natural log and base-2 log forms) via the 2-regular cycle C_m.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset BigOperators

namespace JSP000857

/-! ## Public definitions -/

/-- `H` occurs as an induced subgraph of `G`. -/
def HasInducedCopy {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, ∀ u v : W, G.Adj (f u) (f v) ↔ H.Adj u v

/-- `G` is `k`-universal if it contains every graph on `Fin k` as an induced subgraph. -/
def IsUniversal {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin k), HasInducedCopy G H

/-- A vertex subset `S` is homogeneous (trivial) if it induces either a clique or an
independent set. -/
def IsHomogeneous {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

/-- A vertex subset `S` induces a non-trivial regular subgraph of `G` if every vertex
in `S` has the same degree `d` inside `S`, with `0 < d` (not empty) and `d + 1 < |S|`
(not complete). -/
def IsNonTrivialRegular {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d + 1 < S.card ∧ ∀ v ∈ S, (S.filter (G.Adj v)).card = d

/-! ## Section 1: Graph edge counts and averaging over subsets -/

section GraphCounting

variable {V : Type*} [DecidableEq V]

/-- Twice the number of edges of `G` inside a vertex subset `U`. -/
private def twiceEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ v ∈ U, (U.filter (G.Adj v)).card

/-- Number of edges between disjoint subsets `A` and `B`. -/
private def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

private lemma twiceEdges_le_sq (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    twiceEdges G U ≤ U.card * (U.card - 1) := by
  unfold twiceEdges
  calc ∑ v ∈ U, (U.filter (G.Adj v)).card
      ≤ ∑ _v ∈ U, (U.card - 1) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hsub : U.filter (G.Adj v) ⊆ U.erase v := by
          intro w hw
          have ⟨hwU, hvw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hvw), hwU⟩
        calc (U.filter (G.Adj v)).card ≤ (U.erase v).card := Finset.card_le_card hsub
          _ = U.card - 1 := Finset.card_erase_of_mem hv
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma twiceEdges_compl (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    twiceEdges G U + twiceEdges Gᶜ U = U.card * (U.card - 1) := by
  unfold twiceEdges
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ v ∈ U,
      (U.filter (G.Adj v)).card + (U.filter (Gᶜ.Adj v)).card = U.card - 1 := by
    intro v hv
    have hdisj : Disjoint (U.filter (G.Adj v)) (U.filter (Gᶜ.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2.2 (Finset.mem_filter.mp hw1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : U.filter (G.Adj v) ∪ U.filter (Gᶜ.Adj v) = U.erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
      constructor
      · rintro (⟨hw, hadj⟩ | ⟨hw, hne, _⟩)
        · exact ⟨fun h => G.loopless.irrefl v (h ▸ hadj), hw⟩
        · exact ⟨hne.symm, hw⟩
      · rintro ⟨hne, hw⟩
        by_cases hadj : G.Adj v w
        · exact Or.inl ⟨hw, hadj⟩
        · exact Or.inr ⟨hw, Ne.symm hne, hadj⟩
    rw [hunion, Finset.card_erase_of_mem hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

omit [DecidableEq V] in
private lemma crossEdges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun hb => h hb.symm
    simp [h, h']

private lemma twiceEdges_union_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    twiceEdges G (A ∪ B) = twiceEdges G A + twiceEdges G B + 2 * crossEdges G A B := by
  unfold twiceEdges crossEdges
  rw [Finset.sum_union hAB]
  have hA : ∑ v ∈ A, ((A ∪ B).filter (G.Adj v)).card =
      ∑ v ∈ A, (A.filter (G.Adj v)).card + ∑ v ∈ A, (B.filter (G.Adj v)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hAB))]
  have hB : ∑ v ∈ B, ((A ∪ B).filter (G.Adj v)).card =
      ∑ v ∈ B, (A.filter (G.Adj v)).card + ∑ v ∈ B, (B.filter (G.Adj v)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hAB))]
  have hsym : ∑ v ∈ B, (A.filter (G.Adj v)).card = ∑ v ∈ A, (B.filter (G.Adj v)).card :=
    crossEdges_symm G B A
  omega

private lemma twiceEdges_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {v : V} (hv : v ∈ U) :
    twiceEdges G U = twiceEdges G (U.erase v) + 2 * (U.filter (G.Adj v)).card := by
  have hdisj : Disjoint (U.erase v) {v} := by simp
  have hunion : U.erase v ∪ {v} = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨_, hx⟩ | rfl) <;> assumption
    · intro hx; by_cases hxv : x = v
      · exact Or.inr hxv
      · exact Or.inl ⟨hxv, hx⟩
  have h := twiceEdges_union_disjoint G hdisj
  rw [hunion] at h
  have hsing : twiceEdges G ({v} : Finset V) = 0 := by
    unfold twiceEdges
    simp
  have hcross : crossEdges G (U.erase v) {v} = (U.filter (G.Adj v)).card := by
    rw [crossEdges_symm]
    unfold crossEdges
    simp only [Finset.sum_singleton]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hw⟩, hvw⟩ => ⟨hw, hvw⟩,
           fun ⟨hw, hvw⟩ => ⟨⟨fun h => G.loopless.irrefl v (h ▸ hvw), hw⟩, hvw⟩⟩
  omega

/-- Number of `m`-element subsets of `U` containing two distinct elements `u, v ∈ U`. -/
private lemma card_powersetCard_containing_pair (U : Finset V) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (m : ℕ) (hm : 2 ≤ m) :
    ((U.powersetCard m).filter (fun W => u ∈ W ∧ v ∈ W)).card =
      (U.card - 2).choose (m - 2) := by
  let U' := (U.erase u).erase v
  have hU'card : U'.card = U.card - 2 := by
    have hv' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
    omega
  rw [← hU'card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun W _ => (W.erase u).erase v) ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW
    obtain ⟨⟨hWU, hWcard⟩, huW, hvW⟩ := hW
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [U', Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hx.2.1, hWU hx.2.2⟩
    · have hvW' : v ∈ W.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvW⟩
      rw [Finset.card_erase_of_mem hvW', Finset.card_erase_of_mem huW, hWcard]
      omega
  · intro W₁ hW₁ W₂ hW₂ heq
    simp only [Finset.mem_filter] at hW₁ hW₂
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [hW₁.2.1, hW₂.2.1]
    · by_cases hxv : x = v
      · subst hxv; simp [hW₁.2.2, hW₂.2.2]
      · have := Finset.ext_iff.mp heq x
        simpa [Finset.mem_erase, hxu, hxv] using this
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSU', hScard⟩ := hS
    have huS : u ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSU' h)).2).1 rfl
    have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hSU' h)).1 rfl
    refine ⟨insert u (insert v S), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self u _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxS
        · exact hu
        · exact hv
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hSU' hxS)).2).2
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvS, hScard]
        · omega
        · simp [huv, huS]
    · ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxv, hxu, rfl | rfl | hxS⟩
        · exact absurd rfl hxu
        · exact absurd rfl hxv
        · exact hxS
      · intro hxS
        exact ⟨fun h => hvS (h ▸ hxS), fun h => huS (h ▸ hxS), Or.inr (Or.inr hxS)⟩

/-- Double counting `twiceEdges` over all `m`-element subsets of `U`. -/
private lemma sum_twiceEdges_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (m : ℕ) (hm : 2 ≤ m) :
    ∑ W ∈ U.powersetCard m, twiceEdges G W = (U.card - 2).choose (m - 2) * twiceEdges G U := by
  have hW : ∀ W ∈ U.powersetCard m,
      twiceEdges G W = ∑ u ∈ U, ∑ v ∈ U, if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0 := by
    intro W hWmem
    have hWU : W ⊆ U := (Finset.mem_powersetCard.mp hWmem).1
    unfold twiceEdges
    have h1 : ∑ u ∈ U, ∑ v ∈ U, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) =
        ∑ u ∈ W, ∑ v ∈ U, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) := by
      rw [← Finset.sum_subset hWU]
      intro u _ huW
      refine Finset.sum_eq_zero (fun v _ => by simp [huW])
    rw [h1]
    refine Finset.sum_congr rfl (fun u huW => ?_)
    rw [Finset.card_filter]
    have h2 : ∑ v ∈ U, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) =
        ∑ v ∈ W, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) := by
      rw [← Finset.sum_subset hWU]
      intro v _ hvW
      simp [hvW]
    rw [h2]
    refine Finset.sum_congr rfl (fun v hvW => by simp [huW, hvW])
  rw [Finset.sum_congr rfl hW]
  rw [Finset.sum_comm]
  have hswap : ∀ u ∈ U,
      ∑ W ∈ U.powersetCard m, ∑ v ∈ U, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) =
      ∑ v ∈ U, ∑ W ∈ U.powersetCard m, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hinner : ∀ u ∈ U,
      ∑ v ∈ U, ∑ W ∈ U.powersetCard m, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) =
      (U.card - 2).choose (m - 2) * (U.filter (G.Adj u)).card := by
    intro u hu
    have hterm : ∀ v ∈ U,
        ∑ W ∈ U.powersetCard m, (if u ∈ W ∧ v ∈ W ∧ G.Adj u v then 1 else 0) =
        if G.Adj u v then (U.card - 2).choose (m - 2) else 0 := by
      intro v hv
      by_cases hadj : G.Adj u v
      · have huv : u ≠ v := fun h => G.loopless.irrefl u (h ▸ hadj)
        simp only [hadj, and_true, ↓reduceIte, ← Finset.card_filter]
        exact card_powersetCard_containing_pair U hu hv huv m hm
      · simp [hadj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rfl

/-- Averaging downward: if `U` has edge density `≤ α`, some `m`-subset `W ⊆ U` has
edge density `≤ α`. -/
private lemma exists_subset_density_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (m : ℕ) (hm : 2 ≤ m) (hmU : m ≤ U.card) (α : ℝ)
    (hα : (twiceEdges G U : ℝ) ≤ α * (U.card : ℝ) * ((U.card : ℝ) - 1)) :
    ∃ W ⊆ U, W.card = m ∧ (twiceEdges G W : ℝ) ≤ α * (m : ℝ) * ((m : ℝ) - 1) := by
  by_contra hnone
  push Not at hnone
  have hsum_gt : (U.powersetCard m).card * (α * (m : ℝ) * ((m : ℝ) - 1)) <
      ∑ W ∈ U.powersetCard m, (twiceEdges G W : ℝ) := by
    have hne : (U.powersetCard m).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
      omega
    have hlt : ∑ _W ∈ U.powersetCard m, (α * (m : ℝ) * ((m : ℝ) - 1)) <
        ∑ W ∈ U.powersetCard m, (twiceEdges G W : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne (fun W hW => ?_)
      obtain ⟨hWU, hWc⟩ := Finset.mem_powersetCard.mp hW
      exact hnone W hWU hWc
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hsum_eq : ∑ W ∈ U.powersetCard m, (twiceEdges G W : ℝ) =
      ((U.card - 2).choose (m - 2) : ℝ) * (twiceEdges G U : ℝ) := by
    exact_mod_cast sum_twiceEdges_powersetCard G U m hm
  rw [hsum_eq, Finset.card_powersetCard] at hsum_gt
  -- Identity: `C(|U|, m) * m * (m - 1) = C(|U| - 2, m - 2) * |U| * (|U| - 1)`.
  have hidNat : U.card.choose m * (m * (m - 1)) =
      (U.card - 2).choose (m - 2) * (U.card * (U.card - 1)) := by
    have h1 : U.card * (U.card - 1).choose (m - 1) = m * U.card.choose m := by
      obtain ⟨n', hn'⟩ : ∃ n', U.card = n' + 1 := ⟨U.card - 1, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hn', hm']
      simpa [Nat.add_sub_cancel, mul_comm] using Nat.add_one_mul_choose_eq n' m'
    have h2 : (U.card - 1) * (U.card - 2).choose (m - 2) =
        (m - 1) * (U.card - 1).choose (m - 1) := by
      obtain ⟨n', hn'⟩ : ∃ n', U.card - 1 = n' + 1 := ⟨U.card - 2, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', m - 1 = m' + 1 := ⟨m - 2, by omega⟩
      have hn'' : U.card - 2 = n' := by omega
      have hm'' : m - 2 = m' := by omega
      rw [hn', hm', hn'', hm'']
      simpa [mul_comm] using Nat.add_one_mul_choose_eq n' m'
    calc U.card.choose m * (m * (m - 1))
        = (m * U.card.choose m) * (m - 1) := by ring
      _ = U.card * ((m - 1) * (U.card - 1).choose (m - 1)) := by rw [← h1]; ring
      _ = U.card * ((U.card - 1) * (U.card - 2).choose (m - 2)) := by rw [← h2]
      _ = (U.card - 2).choose (m - 2) * (U.card * (U.card - 1)) := by ring
  have hidR : (U.card.choose m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) =
      ((U.card - 2).choose (m - 2) : ℝ) * ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
    have hcast : ((U.card.choose m * (m * (m - 1)) : ℕ) : ℝ) =
        (((U.card - 2).choose (m - 2) * (U.card * (U.card - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hidNat
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hU1 : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast at hcast
    rw [hm1, hU1] at hcast
    exact hcast
  have hle : ((U.card - 2).choose (m - 2) : ℝ) * (twiceEdges G U : ℝ) ≤
      (U.card.choose m : ℝ) * (α * (m : ℝ) * ((m : ℝ) - 1)) := by
    calc ((U.card - 2).choose (m - 2) : ℝ) * (twiceEdges G U : ℝ)
        ≤ ((U.card - 2).choose (m - 2) : ℝ) * (α * (U.card : ℝ) * ((U.card : ℝ) - 1)) := by
          gcongr
      _ = α * (((U.card - 2).choose (m - 2) : ℝ) * ((U.card : ℝ) * ((U.card : ℝ) - 1))) := by ring
      _ = α * ((U.card.choose m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) := by rw [← hidR]
      _ = (U.card.choose m : ℝ) * (α * (m : ℝ) * ((m : ℝ) - 1)) := by ring
  linarith

/-- Complementary averaging downward: if `U` has edge density `≥ 1 - α`, some `m`-subset
`W ⊆ U` has edge density `≥ 1 - α`. -/
private lemma exists_subset_density_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (m : ℕ) (hm : 2 ≤ m) (hmU : m ≤ U.card) (α : ℝ)
    (hα : (1 - α) * (U.card : ℝ) * ((U.card : ℝ) - 1) ≤ (twiceEdges G U : ℝ)) :
    ∃ W ⊆ U, W.card = m ∧ (1 - α) * (m : ℝ) * ((m : ℝ) - 1) ≤ (twiceEdges G W : ℝ) := by
  have hcomplU : (twiceEdges Gᶜ U : ℝ) ≤ α * (U.card : ℝ) * ((U.card : ℝ) - 1) := by
    have hc : (twiceEdges G U : ℝ) + (twiceEdges Gᶜ U : ℝ) =
        (U.card : ℝ) * ((U.card : ℝ) - 1) := by
      have hNat := twiceEdges_compl G U
      have hcast : ((twiceEdges G U + twiceEdges Gᶜ U : ℕ) : ℝ) =
          ((U.card * (U.card - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
      have hU1 : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast at hcast; rw [hU1] at hcast; exact hcast
    linarith
  obtain ⟨W, hWU, hWc, hWle⟩ := exists_subset_density_le Gᶜ U m hm hmU α hcomplU
  refine ⟨W, hWU, hWc, ?_⟩
  have hcW : (twiceEdges G W : ℝ) + (twiceEdges Gᶜ W : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hNat := twiceEdges_compl G W
    have hcast : ((twiceEdges G W + twiceEdges Gᶜ W : ℕ) : ℝ) =
        ((W.card * (W.card - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
    rw [hWc] at hcast
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast at hcast; rw [hm1] at hcast; exact hcast
  linarith

end GraphCounting

/-! ## Section 2: Erdős–Szekeres monochromatic pairs and Erdős–Szemerédi Ramsey bound -/

section ErdosSzemeredi

variable {V : Type*} [DecidableEq V]

/-- Exact integer monochromatic pair lemma (Erdős–Szekeres / Sudakov Lemma 2.2):
If `|U| ≥ C(k + ℓ, k) * m` with `m ≥ 1`, then `U` contains disjoint `X, Y` with `|Y| ≥ m`
such that either `X` has size `k` and every pair in `X × (X ∪ Y)` is an edge, or `X` has
size `ℓ` and every pair in `X × (X ∪ Y)` is a non-edge. -/
private lemma monochromatic_pair_nat (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ s k ℓ : ℕ, k + ℓ = s →
    ∀ (U : Finset V) (m : ℕ), 1 ≤ m → (k + ℓ).choose k * m ≤ U.card →
    ∃ X Y : Finset V, X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ m ≤ Y.card ∧
      ((X.card = k ∧ ∀ x ∈ X, ∀ y ∈ X ∪ Y, x ≠ y → G.Adj x y) ∨
       (X.card = ℓ ∧ ∀ x ∈ X, ∀ y ∈ X ∪ Y, x ≠ y → ¬ G.Adj x y)) := by
  intro s
  induction s with
  | zero =>
    intro k ℓ hkl U m _ hU
    have hk : k = 0 := by omega
    subst hk
    refine ⟨∅, U, Finset.empty_subset U, Subset.refl U, Finset.disjoint_empty_left U, ?_, Or.inl ⟨rfl, by simp⟩⟩
    simpa using hU
  | succ s ih =>
    intro k ℓ hkl U m hm hU
    cases k with
    | zero =>
      refine ⟨∅, U, Finset.empty_subset U, Subset.refl U, Finset.disjoint_empty_left U, ?_,
        Or.inl ⟨rfl, by simp⟩⟩
      simpa using hU
    | succ k' =>
      cases ℓ with
      | zero =>
        refine ⟨∅, U, Finset.empty_subset U, Subset.refl U, Finset.disjoint_empty_left U, ?_,
          Or.inr ⟨rfl, by simp⟩⟩
        simpa using hU
      | succ ℓ' =>
        have hpascal : (k' + 1 + (ℓ' + 1)).choose (k' + 1) =
            (k' + (ℓ' + 1)).choose k' + (k' + 1 + ℓ').choose (k' + 1) := by
          have h1 : k' + 1 + (ℓ' + 1) = (k' + ℓ' + 1) + 1 := by omega
          have h2 : k' + (ℓ' + 1) = k' + ℓ' + 1 := by omega
          have h3 : k' + 1 + ℓ' = k' + ℓ' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpos1 : 1 ≤ (k' + (ℓ' + 1)).choose k' * m :=
          Nat.mul_pos (Nat.choose_pos (by omega)) hm
        have hU_pos : 0 < U.card := by
          rw [hpascal, add_mul] at hU; omega
        obtain ⟨v, hvU⟩ := Finset.card_pos.mp hU_pos
        let N_R := (U.erase v).filter (G.Adj v)
        let N_B := (U.erase v).filter (fun w => ¬ G.Adj v w)
        have hsplit : N_R.card + N_B.card = U.card - 1 := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hvU]
        rw [hpascal, add_mul] at hU
        by_cases hR : (k' + (ℓ' + 1)).choose k' * m ≤ N_R.card
        · obtain ⟨X, Y, hXR, hYR, hXY, hYm, hcol⟩ :=
            ih k' (ℓ' + 1) (by omega) N_R m hm hR
          have hNRU : N_R ⊆ U := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _)
          rcases hcol with ⟨hXc, hXadj⟩ | ⟨hXc, hXnon⟩
          · have hvX : v ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hXR h)).1).1 rfl
            have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hYR h)).1).1 rfl
            refine ⟨insert v X, Y, Finset.insert_subset hvU (hXR.trans hNRU), hYR.trans hNRU,
              Finset.disjoint_insert_left.mpr ⟨hvY, hXY⟩, hYm, Or.inl ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem hvX, hXc]
            · intro x hx y hy hxy
              simp only [Finset.mem_insert] at hx
              simp only [Finset.mem_union, Finset.mem_insert] at hy
              rcases hx with rfl | hxX
              · rcases hy with (rfl | hyX) | hyY
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (hXR hyX)).2
                · exact (Finset.mem_filter.mp (hYR hyY)).2
              · rcases hy with (rfl | hyX) | hyY
                · exact (Finset.mem_filter.mp (hXR hxX)).2.symm
                · exact hXadj x hxX y (Finset.mem_union_left Y hyX) hxy
                · exact hXadj x hxX y (Finset.mem_union_right X hyY) hxy
          · exact ⟨X, Y, hXR.trans hNRU, hYR.trans hNRU, hXY, hYm, Or.inr ⟨hXc, hXnon⟩⟩
        · have hB : (k' + 1 + ℓ').choose (k' + 1) * m ≤ N_B.card := by omega
          obtain ⟨X, Y, hXB, hYB, hXY, hYm, hcol⟩ :=
            ih (k' + 1) ℓ' (by omega) N_B m hm hB
          have hNBU : N_B ⊆ U := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _)
          rcases hcol with ⟨hXc, hXadj⟩ | ⟨hXc, hXnon⟩
          · exact ⟨X, Y, hXB.trans hNBU, hYB.trans hNBU, hXY, hYm, Or.inl ⟨hXc, hXadj⟩⟩
          · have hvX : v ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hXB h)).1).1 rfl
            have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hYB h)).1).1 rfl
            refine ⟨insert v X, Y, Finset.insert_subset hvU (hXB.trans hNBU), hYB.trans hNBU,
              Finset.disjoint_insert_left.mpr ⟨hvY, hXY⟩, hYm, Or.inr ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem hvX, hXc]
            · intro x hx y hy hxy
              simp only [Finset.mem_insert] at hx
              simp only [Finset.mem_union, Finset.mem_insert] at hy
              rcases hx with rfl | hxX
              · rcases hy with (rfl | hyX) | hyY
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (hXB hyX)).2
                · exact (Finset.mem_filter.mp (hYB hyY)).2
              · rcases hy with (rfl | hyX) | hyY
                · intro hadj; exact (Finset.mem_filter.mp (hXB hxX)).2 hadj.symm
                · exact hXnon x hxX y (Finset.mem_union_left Y hyX) hxy
                · exact hXnon x hxX y (Finset.mem_union_right X hyY) hxy

/-- Binomial tail bound via `(1 + x)^a ≥ C(a, b) x^b`:
for `0 < x`, `(a.choose b : ℝ) ≤ x⁻¹ ^ b * exp (x * a)`. -/
private lemma choose_le_inv_pow_mul_exp (a b : ℕ) {x : ℝ} (hx : 0 < x) :
    (a.choose b : ℝ) ≤ x⁻¹ ^ b * Real.exp (x * (a : ℝ)) := by
  by_cases hba : b ≤ a
  · have hterm : (a.choose b : ℝ) * x ^ b ≤ (1 + x) ^ a := by
      have hbin : (x + 1) ^ a = ∑ i ∈ Finset.range (a + 1), x ^ i * (1 : ℝ) ^ (a - i) * (a.choose i : ℝ) :=
        add_pow x 1 a
      rw [add_comm 1 x, hbin]
      have hmem : b ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun i => x ^ i * (1 : ℝ) ^ (a - i) * (a.choose i : ℝ))
        (fun i _ => by positivity) hmem
      simp only [one_pow, mul_one] at hle ⊢
      linarith
    have hexp : (1 + x) ^ a ≤ Real.exp (x * (a : ℝ)) := by
      calc (1 + x) ^ a ≤ (Real.exp x) ^ a := by
            gcongr; linarith [Real.add_one_le_exp x]
        _ = Real.exp ((a : ℝ) * x) := (Real.exp_nat_mul x a).symm
        _ = Real.exp (x * (a : ℝ)) := by ring_nf
    have h1 : (a.choose b : ℝ) * x ^ b ≤ Real.exp (x * (a : ℝ)) := hterm.trans hexp
    have hxb : 0 < x ^ b := pow_pos hx b
    rw [inv_pow]
    have h2 : (a.choose b : ℝ) ≤ Real.exp (x * (a : ℝ)) / x ^ b := (le_div_iff₀ hxb).mpr h1
    linarith [div_eq_inv_mul (Real.exp (x * (a : ℝ))) (x ^ b)]
  · have hzero : a.choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero]
    positivity

/-- Greedy deletion of high-degree vertices inside `U`: if `twiceEdges G U ≤ ε * |U|^2`,
there is `S ⊆ U` with `|S| ≥ |U| / 2` and every `v ∈ S` has `< ε * |U|` neighbors in `S`. -/
private lemma greedy_degree_prune (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ε : ℝ) (hε : 0 < ε)
    (hedge : (twiceEdges G U : ℝ) ≤ ε * (U.card : ℝ) ^ 2) :
    ∃ S ⊆ U, (U.card : ℝ) / 2 ≤ (S.card : ℝ) ∧
      ∀ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) < ε * (U.card : ℝ) := by
  -- Prove by induction on `k` that for every subset `S ⊆ U` satisfying the invariant
  -- `2 * (|U| - |S|) * (ε * |U|) + twiceEdges G S ≤ twiceEdges G U`, either every vertex in `S`
  -- has degree `< ε |U|` (done), or we can delete one vertex and preserve the invariant.
  have haux : ∀ k : ℕ, ∀ S ⊆ U, S.card = k →
      2 * ((U.card : ℝ) - (S.card : ℝ)) * (ε * (U.card : ℝ)) + (twiceEdges G S : ℝ) ≤
        (twiceEdges G U : ℝ) →
      ∃ T ⊆ S, (U.card : ℝ) / 2 ≤ (T.card : ℝ) ∧
        ∀ v ∈ T, ((T.filter (G.Adj v)).card : ℝ) < ε * (U.card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S hSU hSc hinv
      refine ⟨S, Subset.refl S, ?_, by simp [Finset.card_eq_zero.mp hSc]⟩
      rw [hSc, Nat.cast_zero, sub_zero] at hinv
      have hnonneg : (0 : ℝ) ≤ (twiceEdges G S : ℝ) := Nat.cast_nonneg _
      have hU0 : (U.card : ℝ) = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < (U.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
        have : 2 * ε * (U.card : ℝ) ^ 2 ≤ ε * (U.card : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hpos]
      rw [hSc, Nat.cast_zero, hU0]; norm_num
    | succ k' ih =>
      intro S hSU hSc hinv
      by_cases hall : ∀ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) < ε * (U.card : ℝ)
      · refine ⟨S, Subset.refl S, ?_, hall⟩
        have hnonneg : (0 : ℝ) ≤ (twiceEdges G S : ℝ) := Nat.cast_nonneg _
        by_cases hU0 : U.card = 0
        · rw [hU0, Nat.cast_zero]
          have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          linarith
        · have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)
          have h1 : 2 * ((U.card : ℝ) - (S.card : ℝ)) * (ε * (U.card : ℝ)) ≤
              ε * (U.card : ℝ) ^ 2 := by linarith
          have h2 : (2 * ((U.card : ℝ) - (S.card : ℝ)) - (U.card : ℝ)) * (ε * (U.card : ℝ)) ≤ 0 := by
            linarith
          have h3 : 2 * ((U.card : ℝ) - (S.card : ℝ)) - (U.card : ℝ) ≤ 0 := by
            nlinarith [mul_pos hε hUpos]
          linarith
      · push Not at hall
        obtain ⟨v, hvS, hvdeg⟩ := hall
        let S' := S.erase v
        have hS'sub : S' ⊆ S := Finset.erase_subset v S
        have hS'card : S'.card = k' := by
          rw [Finset.card_erase_of_mem hvS, hSc]; omega
        have hdrop : (twiceEdges G S : ℝ) =
            (twiceEdges G S' : ℝ) + 2 * ((S.filter (G.Adj v)).card : ℝ) := by
          exact_mod_cast twiceEdges_erase G S hvS
        have hcardR : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
          rw [hS'card, hSc]; push_cast; ring
        have hinv' : 2 * ((U.card : ℝ) - (S'.card : ℝ)) * (ε * (U.card : ℝ)) +
            (twiceEdges G S' : ℝ) ≤ (twiceEdges G U : ℝ) := by
          rw [hcardR]
          nlinarith [hdrop, hvdeg]
        obtain ⟨T, hTS', hTcard, hTdeg⟩ := ih S' (hS'sub.trans hSU) hS'card hinv'
        exact ⟨T, hTS'.trans hS'sub, hTcard, hTdeg⟩
  exact haux U.card U (Subset.refl U) rfl (by simp)

/-- Erdős–Szemerédi sparse Ramsey theorem (Sudakov Lemma 2.3, homogeneous-set form):
If `0 < ε ≤ 1/7`, `t ≥ 1 / ε`, `twiceEdges G U ≤ ε * |U|^2`, and `|U| ≥ t * ε ^ (-16 * ε * t)`,
then `U` contains a homogeneous subset `X` of size `t`. -/
private lemma erdos_szemeredi_sparse (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 7)
    (t : ℕ) (ht : 1 / ε ≤ (t : ℝ))
    (hedge : (twiceEdges G U : ℝ) ≤ ε * (U.card : ℝ) ^ 2)
    (hU : (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (U.card : ℝ)) :
    ∃ X ⊆ U, X.card = t ∧ IsHomogeneous G X := by
  have hεt : 1 ≤ ε * (t : ℝ) := by
    have := (div_le_iff₀ hε_pos).mp ht
    linarith
  have ht_ge7 : 7 ≤ t := by
    have : (7 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]; linarith
    have : (7 : ℝ) ≤ (t : ℝ) := this.trans ht
    exact_mod_cast this
  have hεinv_ge7 : (7 : ℝ) ≤ ε⁻¹ := by
    rw [← one_div, le_div_iff₀ hε_pos]; linarith
  -- Lower bound `N = |U| ≥ 84 * t`.
  have hN_ge_42t : 84 * (t : ℝ) ≤ (U.card : ℝ) := by
    have hpow : (343 : ℝ) ≤ ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
      have h1 : (7 : ℝ) ^ (3 : ℝ) ≤ (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) := by
        calc (7 : ℝ) ^ (3 : ℝ) ≤ (ε⁻¹) ^ (3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hεinv_ge7 (by norm_num)
          _ ≤ (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) = ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
        rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]
        congr 1; ring
      have h343 : (7 : ℝ) ^ (3 : ℝ) = 343 := by norm_num
      linarith
    nlinarith
  -- Step 1: Prune vertices of degree ≥ ε * |U|.
  obtain ⟨S, hSU, hScard, hSdeg⟩ := greedy_degree_prune G U ε hε_pos hedge
  -- Step 2: Choose a blue clique (independent set) `B ⊆ S` of maximum size subject to `|B| ≤ 2 * t`.
  let blueCliques := S.powerset.filter (fun B => B.card ≤ 2 * t ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
  have hbc_ne : blueCliques.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S),
      Nat.zero_le _, by simp⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image blueCliques Finset.card hbc_ne
  have hBS : B ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hBmem).1
  have hB_le_2t : B.card ≤ 2 * t := (Finset.mem_filter.mp hBmem).2.1
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := (Finset.mem_filter.mp hBmem).2.2
  -- Step 3: Delete vertices in `S \ B` with `≥ 3 * ε * |B|` red neighbors in `B`.
  let bad := (S \ B).filter (fun w => 3 * ε * (B.card : ℝ) ≤ ((B.filter (G.Adj w)).card : ℝ))
  let S' := (S \ B) \ bad
  have hbad_le : (bad.card : ℝ) ≤ (U.card : ℝ) / 3 := by
    by_cases hB0 : B.card = 0
    · -- Actually if `B.card = 0`, `B` is empty so no vertex has any neighbors in `B`;
      -- wait: `3 * ε * 0 = 0 ≤ 0` would put everything in `bad`! So rule out `B.card = 0`!
      exfalso
      have hS_pos : 0 < S.card := by
        have ht7R : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge7
        have : (0 : ℝ) < (S.card : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨v, hvS⟩ := Finset.card_pos.mp hS_pos
      have hv_mem : ({v} : Finset V) ∈ blueCliques := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hvS),
          by rw [Finset.card_singleton]; omega, ?_⟩
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact G.loopless.irrefl v
      have := hBmax {v} hv_mem
      rw [Finset.card_singleton, hB0] at this
      omega
    · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
      have hsum_lo : (bad.card : ℝ) * (3 * ε * (B.card : ℝ)) ≤
          (crossEdges G bad B : ℝ) := by
        unfold crossEdges
        push_cast
        calc (bad.card : ℝ) * (3 * ε * (B.card : ℝ))
            = ∑ _w ∈ bad, (3 * ε * (B.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ bad, ((B.filter (G.Adj w)).card : ℝ) :=
              Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
      have hsum_hi : (crossEdges G bad B : ℝ) ≤ (B.card : ℝ) * (ε * (U.card : ℝ)) := by
        rw [crossEdges_symm]
        unfold crossEdges
        push_cast
        calc ∑ b ∈ B, ((bad.filter (G.Adj b)).card : ℝ)
            ≤ ∑ b ∈ B, ((S.filter (G.Adj b)).card : ℝ) := by
              refine Finset.sum_le_sum (fun b _ => ?_)
              have hsub : bad.filter (G.Adj b) ⊆ S.filter (G.Adj b) :=
                Finset.filter_subset_filter _
                  ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ _b ∈ B, (ε * (U.card : ℝ)) :=
              Finset.sum_le_sum (fun b hb => le_of_lt (hSdeg b (hBS hb)))
          _ = (B.card : ℝ) * (ε * (U.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmul : (bad.card : ℝ) * (3 * ε * (B.card : ℝ)) ≤
          ((U.card : ℝ) / 3) * (3 * ε * (B.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
  have hS'_card : (U.card : ℝ) / 7 ≤ (S'.card : ℝ) := by
    have h1 : (S'.card : ℝ) = ((S \ B).card : ℝ) - (bad.card : ℝ) := by
      have hsub : bad ⊆ S \ B := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub]
      rw [Nat.cast_sub (Finset.card_le_card hsub)]
    have h2 : ((S \ B).card : ℝ) = (S.card : ℝ) - (B.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hBS, Nat.cast_sub (Finset.card_le_card hBS)]
    have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
    linarith
  -- Step 4: Pigeonhole over `r`-element subsets of `B`, where `r = ⌊3 * ε * |B|⌋₊`.
  let r := Nat.floor (3 * ε * (B.card : ℝ))
  have hr_le : (r : ℝ) ≤ 3 * ε * (B.card : ℝ) := Nat.floor_le (by positivity)
  have hr_le_B : r ≤ B.card := by
    have : (r : ℝ) ≤ (B.card : ℝ) := by nlinarith
    exact_mod_cast this
  -- Every vertex `w ∈ S'` has `< 3 * ε * |B|` red neighbors in `B`, hence `≤ r` red neighbors,
  -- so its neighborhood in `B` is contained in some `R ∈ B.powersetCard r`.
  have hcover : ∀ w ∈ S', ∃ R ∈ B.powersetCard r, B.filter (G.Adj w) ⊆ R := by
    intro w hw
    have hwSB : w ∈ S \ B := (Finset.mem_sdiff.mp hw).1
    have hwnbad : w ∉ bad := (Finset.mem_sdiff.mp hw).2
    have hlt : ((B.filter (G.Adj w)).card : ℝ) < 3 * ε * (B.card : ℝ) := by
      by_contra hge
      push Not at hge
      exact hwnbad (Finset.mem_filter.mpr ⟨hwSB, hge⟩)
    have hle_r : (B.filter (G.Adj w)).card ≤ r := by
      exact Nat.le_floor (le_of_lt hlt)
    -- Extend `B.filter (G.Adj w)` to a subset of `B` of exact cardinality `r`.
    have hrem : r - (B.filter (G.Adj w)).card ≤ (B \ B.filter (G.Adj w)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    refine ⟨B.filter (G.Adj w) ∪ E, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_left⟩
    · exact Finset.union_subset (Finset.filter_subset _ _) (hEsub.trans Finset.sdiff_subset)
    · have hdisj : Disjoint (B.filter (G.Adj w)) E :=
        Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hEcard]
      omega
  -- Pick `R ∈ B.powersetCard r` maximizing `|S_R|`.
  let SR : Finset V → Finset V := fun R => S'.filter (fun w => B.filter (G.Adj w) ⊆ R)
  have hpow_ne : (B.powersetCard r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
    omega
  obtain ⟨R, hRmem, hRmax⟩ := Finset.exists_max_image (B.powersetCard r) (fun R => (SR R).card) hpow_ne
  have hRB : R ⊆ B := (Finset.mem_powersetCard.mp hRmem).1
  have hRcard : R.card = r := (Finset.mem_powersetCard.mp hRmem).2
  have hSR_pigeon : (S'.card : ℝ) ≤ (B.card.choose r : ℝ) * ((SR R).card : ℝ) := by
    have hsub : S' ⊆ (B.powersetCard r).biUnion SR := by
      intro w hw
      obtain ⟨R', hR'm, hR'sub⟩ := hcover w hw
      exact Finset.mem_biUnion.mpr ⟨R', hR'm, Finset.mem_filter.mpr ⟨hw, hR'sub⟩⟩
    have h1 : S'.card ≤ ∑ R' ∈ B.powersetCard r, (SR R').card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ R' ∈ B.powersetCard r, (SR R').card ≤
        (B.powersetCard r).card * (SR R).card := by
      calc ∑ R' ∈ B.powersetCard r, (SR R').card
          ≤ ∑ _R' ∈ B.powersetCard r, (SR R).card := Finset.sum_le_sum (fun R' hR' => hRmax R' hR')
        _ = (B.powersetCard r).card * (SR R).card := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.card_powersetCard] at h2
    exact_mod_cast h1.trans h2
  -- Bound `C(|B|, r) ≤ ε ^ (-3 * ε * |B|)` via the binomial theorem!
  have hchoose_B : (B.card.choose r : ℝ) ≤ ε ^ (-(3 : ℝ) * ε * (B.card : ℝ)) := by
    have h1 := choose_le_inv_pow_mul_exp B.card r (show (0 : ℝ) < 3 * ε by positivity)
    have h3ε_le1 : 3 * ε ≤ 1 := by linarith
    have hpow_le : (3 * ε)⁻¹ ^ r ≤ (3 * ε)⁻¹ ^ (3 * ε * (B.card : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by rw [one_le_inv₀ (by positivity)]; linarith) hr_le
    have hexp_eq : Real.exp (3 * ε * (B.card : ℝ)) = (Real.exp 1) ^ (3 * ε * (B.card : ℝ)) := by
      rw [← Real.exp_mul, one_mul]
    have hcomb : (3 * ε)⁻¹ ^ (3 * ε * (B.card : ℝ)) * (Real.exp 1) ^ (3 * ε * (B.card : ℝ)) =
        (Real.exp 1 / (3 * ε)) ^ (3 * ε * (B.card : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), inv_mul_eq_div]
    have he3 : Real.exp 1 / (3 * ε) ≤ ε⁻¹ := by
      have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div,
        mul_div_cancel_right₀ _ (ne_of_gt hε_pos)]
      linarith
    calc (B.card.choose r : ℝ)
        ≤ (3 * ε)⁻¹ ^ r * Real.exp (3 * ε * (B.card : ℝ)) := h1
      _ ≤ (3 * ε)⁻¹ ^ (3 * ε * (B.card : ℝ)) * Real.exp (3 * ε * (B.card : ℝ)) := by
          gcongr
      _ = (Real.exp 1 / (3 * ε)) ^ (3 * ε * (B.card : ℝ)) := by rw [hexp_eq, hcomb]
      _ ≤ (ε⁻¹) ^ (3 * ε * (B.card : ℝ)) :=
          Real.rpow_le_rpow (by positivity) he3 (by positivity)
      _ = ε ^ (-(3 : ℝ) * ε * (B.card : ℝ)) := by
          rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]
          congr 1; ring
  -- Step 5: Case split on `|B| = 2 * t` vs `|B| < 2 * t`.
  by_cases hBfull : B.card = 2 * t
  · -- `B` is already a blue clique of size `2 * t ≥ t`! Take any `t`-subset of `B`.
    obtain ⟨X, hXB, hXc⟩ := Finset.exists_subset_card_eq (show t ≤ B.card by omega)
    exact ⟨X, hXB.trans (hBS.trans hSU), hXc, Or.inr (fun x hx y hy => hB_indep x (hXB hx) y (hXB hy))⟩
  · -- `|B| < 2 * t`. Then `SR R` has NO blue clique of size `r + 1`!
    have hno_blue : ∀ Q ⊆ SR R, Q.card = r + 1 → ¬ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) := by
      intro Q hQSR hQcard hQindep
      let B' := (B \ R) ∪ Q
      have hBR_disj_Q : Disjoint (B \ R) Q := by
        rw [Finset.disjoint_left]
        intro x hxBR hxQ
        have hxB : x ∈ B := (Finset.mem_sdiff.mp hxBR).1
        have hxS' : x ∈ S' := (Finset.mem_filter.mp (hQSR hxQ)).1
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxS').1).2 hxB
      have hB'card : B'.card = B.card + 1 := by
        rw [Finset.card_union_of_disjoint hBR_disj_Q, Finset.card_sdiff_of_subset hRB, hRcard, hQcard]
        omega
      have hB'S : B' ⊆ S := Finset.union_subset
        (Finset.sdiff_subset.trans hBS)
        (hQSR.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
      have hB'indep : ∀ x ∈ B', ∀ y ∈ B', ¬ G.Adj x y := by
        intro x hx y hy
        simp only [B', Finset.mem_union] at hx hy
        rcases hx with hxBR | hxQ <;> rcases hy with hyBR | hyQ
        · exact hB_indep x (Finset.mem_sdiff.mp hxBR).1 y (Finset.mem_sdiff.mp hyBR).1
        · intro hadj
          have hsub := (Finset.mem_filter.mp (hQSR hyQ)).2
          have hxR : x ∈ R := hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxBR).1, hadj.symm⟩)
          exact (Finset.mem_sdiff.mp hxBR).2 hxR
        · intro hadj
          have hsub := (Finset.mem_filter.mp (hQSR hxQ)).2
          have hyR : y ∈ R := hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyBR).1, hadj⟩)
          exact (Finset.mem_sdiff.mp hyBR).2 hyR
        · exact hQindep x hxQ y hyQ
      have hB'mem : B' ∈ blueCliques := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hB'S, by omega, hB'indep⟩
      have := hBmax B' hB'mem
      omega
    -- Apply `monochromatic_pair_nat` to `SR R` with `k = t`, `ℓ = r + 1`, `m = 1`!
    let ℓ := r + 1
    have hℓ_le : (ℓ : ℝ) ≤ 7 * ε * (t : ℝ) := by
      have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
      have : (r : ℝ) ≤ 6 * ε * (t : ℝ) := by nlinarith
      dsimp only [ℓ]; push_cast; linarith
    -- Show `(t + ℓ).choose t ≤ (SR R).card` so `monochromatic_pair_nat` applies!
    have hchoose_tl : ((t + ℓ).choose t : ℝ) ≤ ε ^ (-(8 : ℝ) * ε * (t : ℝ)) := by
      rw [show (t + ℓ).choose t = (t + ℓ).choose ℓ by
        rw [Nat.choose_symm_add]]
      have h1 := choose_le_inv_pow_mul_exp (t + ℓ) ℓ (show (0 : ℝ) < 7 * ε by positivity)
      have h7ε_le1 : 7 * ε ≤ 1 := by linarith
      have hinv_ge1 : 1 ≤ (7 * ε)⁻¹ := by rw [one_le_inv₀ (by positivity)]; exact h7ε_le1
      have hpow_le : (7 * ε)⁻¹ ^ ℓ ≤ (7 * ε)⁻¹ ^ (7 * ε * (t : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 hℓ_le
      have hexp_le : Real.exp (7 * ε * ((t + ℓ : ℕ) : ℝ)) ≤
          (Real.exp 2) ^ (7 * ε * (t : ℝ)) := by
        rw [← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      have hcomb : (7 * ε)⁻¹ ^ (7 * ε * (t : ℝ)) * (Real.exp 2) ^ (7 * ε * (t : ℝ)) =
          (Real.exp 2 / 7) ^ (7 * ε * (t : ℝ)) * ε ^ (-(7 : ℝ) * ε * (t : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), inv_mul_eq_div]
        have heq : Real.exp 2 / (7 * ε) = (Real.exp 2 / 7) * ε⁻¹ := by field_simp
        rw [heq, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]
        congr 2; ring
      have he2_7 : (Real.exp 2 / 7) ^ (7 : ℝ) ≤ 7 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he2 : Real.exp 2 < 7.4 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        have hbase : Real.exp 2 / 7 ≤ 1.06 := by linarith
        calc (Real.exp 2 / 7) ^ (7 : ℝ) ≤ (1.06 : ℝ) ^ (7 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hbase (by norm_num)
          _ ≤ 7 := by norm_num
      have hfactor : (Real.exp 2 / 7) ^ (7 * ε * (t : ℝ)) ≤ ε ^ (-(1 : ℝ) * ε * (t : ℝ)) := by
        have hrw : 7 * ε * (t : ℝ) = (7 : ℝ) * (ε * (t : ℝ)) := by ring
        rw [hrw, Real.rpow_mul (by positivity)]
        calc ((Real.exp 2 / 7) ^ (7 : ℝ)) ^ (ε * (t : ℝ))
            ≤ (7 : ℝ) ^ (ε * (t : ℝ)) :=
              Real.rpow_le_rpow (by positivity) he2_7 (by positivity)
          _ ≤ (ε⁻¹) ^ (ε * (t : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) hεinv_ge7 (by positivity)
          _ = ε ^ (-(1 : ℝ) * ε * (t : ℝ)) := by
              rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]
              congr 1; ring
      calc ((t + ℓ).choose ℓ : ℝ)
          ≤ (7 * ε)⁻¹ ^ ℓ * Real.exp (7 * ε * ((t + ℓ : ℕ) : ℝ)) := h1
        _ ≤ (7 * ε)⁻¹ ^ (7 * ε * (t : ℝ)) * (Real.exp 2) ^ (7 * ε * (t : ℝ)) :=
            mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
        _ = (Real.exp 2 / 7) ^ (7 * ε * (t : ℝ)) * ε ^ (-(7 : ℝ) * ε * (t : ℝ)) := hcomb
        _ ≤ ε ^ (-(1 : ℝ) * ε * (t : ℝ)) * ε ^ (-(7 : ℝ) * ε * (t : ℝ)) := by gcongr
        _ = ε ^ (-(8 : ℝ) * ε * (t : ℝ)) := by
            rw [← Real.rpow_add hε_pos]; congr 1; ring
    -- Combine: `C(|B|, r) * C(t + ℓ, t) ≤ ε^{-14 ε t}`, while `|U| / 7 ≥ ε^{-16 ε t} * t / 7 ≥ ε^{-14 ε t}`.
    have hSR_ge : (t + ℓ).choose t ≤ (SR R).card := by
      have hR_le : (B.card.choose r : ℝ) ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) := by
        have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
        have hexp : -(6 : ℝ) * ε * (t : ℝ) ≤ -(3 : ℝ) * ε * (B.card : ℝ) := by nlinarith
        exact hchoose_B.trans (Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) hexp)
      have hprod : (B.card.choose r : ℝ) * ((t + ℓ).choose t : ℝ) ≤
          ε ^ (-(14 : ℝ) * ε * (t : ℝ)) := by
        calc (B.card.choose r : ℝ) * ((t + ℓ).choose t : ℝ)
            ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) * ε ^ (-(8 : ℝ) * ε * (t : ℝ)) :=
              mul_le_mul hR_le hchoose_tl (by positivity) (by positivity)
          _ = ε ^ (-(14 : ℝ) * ε * (t : ℝ)) := by
              rw [← Real.rpow_add hε_pos]; congr 1; ring
      have hU7_ge : ε ^ (-(14 : ℝ) * ε * (t : ℝ)) ≤ (U.card : ℝ) / 7 := by
        have hstep : (7 : ℝ) * ε ^ (-(14 : ℝ) * ε * (t : ℝ)) ≤
            (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
          have ht7R : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge7
          have hexp : ε ^ (-(14 : ℝ) * ε * (t : ℝ)) ≤ ε ^ (-(16 : ℝ) * ε * (t : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by linarith)
          exact mul_le_mul ht7R hexp (by positivity) (by positivity)
        linarith
      have hfin : (B.card.choose r : ℝ) * ((t + ℓ).choose t : ℝ) ≤
          (B.card.choose r : ℝ) * ((SR R).card : ℝ) := by
        calc (B.card.choose r : ℝ) * ((t + ℓ).choose t : ℝ)
            ≤ ε ^ (-(14 : ℝ) * ε * (t : ℝ)) := hprod
          _ ≤ (U.card : ℝ) / 7 := hU7_ge
          _ ≤ (S'.card : ℝ) := hS'_card
          _ ≤ (B.card.choose r : ℝ) * ((SR R).card : ℝ) := hSR_pigeon
      have hch_pos : (0 : ℝ) < (B.card.choose r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hr_le_B)
      exact_mod_cast le_of_mul_le_mul_left hfin hch_pos
    obtain ⟨X, Y, hXSR, _, _, _, hcol⟩ :=
      monochromatic_pair_nat G (t + ℓ) t ℓ rfl (SR R) 1 le_rfl (by simpa using hSR_ge)
    have hSRU : SR R ⊆ U :=
      (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hSU))
    rcases hcol with ⟨hXc, hXadj⟩ | ⟨hXc, hXnon⟩
    · refine ⟨X, hXSR.trans hSRU, hXc, Or.inl ?_⟩
      intro x hx y hy hxy
      exact hXadj x hx y (Finset.mem_union_left Y hy) hxy
    · exfalso
      refine hno_blue X hXSR hXc ?_
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; exact G.loopless.irrefl x
      · exact hXnon x hx y (Finset.mem_union_left Y hy) hxy

/-- Two-sided Erdős–Szemerédi lemma: handles BOTH low density (`≤ ε`) and high density
(`≥ 1 - ε`). -/
private lemma erdos_szemeredi_hom (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 7)
    (t : ℕ) (ht : 1 / ε ≤ (t : ℝ))
    (hdens : (twiceEdges G U : ℝ) ≤ ε * (U.card : ℝ) * ((U.card : ℝ) - 1) ∨
             (1 - ε) * (U.card : ℝ) * ((U.card : ℝ) - 1) ≤ (twiceEdges G U : ℝ))
    (hU : (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (U.card : ℝ)) :
    ∃ X ⊆ U, X.card = t ∧ IsHomogeneous G X := by
  have hU_ge2 : 1 ≤ U.card := by
    have ht7 : (7 : ℝ) ≤ (t : ℝ) := by
      have : (7 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
      linarith
    have hpow : (1 : ℝ) ≤ ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
      rw [show -(16 : ℝ) * ε * (t : ℝ) = -((16 : ℝ) * ε * (t : ℝ)) by ring,
        Real.rpow_neg (le_of_lt hε_pos), one_le_inv₀ (by positivity)]
      exact Real.rpow_le_one (le_of_lt hε_pos) (by linarith) (by positivity)
    have : (1 : ℝ) ≤ (U.card : ℝ) := by nlinarith
    exact_mod_cast this
  rcases hdens with hlow | hhigh
  · refine erdos_szemeredi_sparse G U ε hε_pos hε_le t ht ?_ hU
    nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
  · have hcompl : (twiceEdges Gᶜ U : ℝ) ≤ ε * (U.card : ℝ) ^ 2 := by
      have hc : (twiceEdges G U : ℝ) + (twiceEdges Gᶜ U : ℝ) =
          (U.card : ℝ) * ((U.card : ℝ) - 1) := by
        have hNat := twiceEdges_compl G U
        have hcast : ((twiceEdges G U + twiceEdges Gᶜ U : ℕ) : ℝ) =
            ((U.card * (U.card - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
        have hU1 : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
          rw [Nat.cast_sub hU_ge2, Nat.cast_one]
        push_cast at hcast; rw [hU1] at hcast; exact hcast
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    obtain ⟨X, hXU, hXc, hXhom⟩ := erdos_szemeredi_sparse Gᶜ U ε hε_pos hε_le t ht hcompl hU
    refine ⟨X, hXU, hXc, ?_⟩
    rcases hXhom with hcliq | hindep
    · refine Or.inr (fun u hu v hv hadj => ?_)
      have huv : u ≠ v := fun h => G.loopless.irrefl u (h ▸ hadj)
      exact (hcliq u hu v hv huv).2 hadj
    · refine Or.inl (fun u hu v hv huv => ?_)
      by_contra hnadj
      exact hindep u hu v hv ⟨huv, hnadj⟩

end ErdosSzemeredi

/-! ## Section 3: Deterministic Erdős–Hajnal bipartite lemma (Fox–Sudakov Lemma 2.1) -/

section ErdosHajnal

variable {V : Type*} [DecidableEq V]

/-- Partition a finset `U` into `k` pairwise disjoint subsets each of cardinality `U.card / k`. -/
private lemma exists_balanced_partition (U : Finset V) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ P : Fin k → Finset V,
      (∀ i, P i ⊆ U) ∧
      (∀ i, (P i).card = U.card / k) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  let q := U.card / k
  have haux : ∀ m : ℕ, m ≤ k →
      ∃ P : Fin m → Finset V,
        (∀ i, P i ⊆ U) ∧
        (∀ i, (P i).card = q) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m' ih =>
      intro hm
      obtain ⟨P, hPU, hPc, hPdisj⟩ := ih (by omega)
      let used := Finset.univ.biUnion P
      have hused_sub : used ⊆ U := Finset.biUnion_subset.mpr (fun i _ => hPU i)
      have hused_card : used.card = m' * q := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hPdisj i j hij)]
        simp [hPc]
      have hrem : q ≤ (U \ used).card := by
        rw [Finset.card_sdiff_of_subset hused_sub, hused_card]
        have hmul : (m' + 1) * q ≤ k * q := Nat.mul_le_mul_right q hm
        have hkq : k * q ≤ U.card := Nat.mul_div_le U.card k
        have : m' * q + q = (m' + 1) * q := by ring
        omega
      obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨Fin.snoc P Q, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hQsub.trans Finset.sdiff_subset
        · intro j; simpa using hPU j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hQcard
        · intro j; simpa using hPc j
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro h; exact absurd rfl h
          · intro j' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            refine Finset.disjoint_of_subset_left hQsub ?_
            have hjused : P j' ⊆ used := Finset.subset_biUnion_of_mem P (Finset.mem_univ j')
            exact Finset.disjoint_of_subset_right hjused disjoint_sdiff_self_left
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            refine Finset.disjoint_of_subset_right hQsub ?_
            have hiused : P i' ⊆ used := Finset.subset_biUnion_of_mem P (Finset.mem_univ i')
            exact Finset.disjoint_of_subset_left hiused disjoint_sdiff_self_right
          · intro j' hij
            simp only [Fin.snoc_castSucc]
            exact hPdisj i' j' (fun h => hij (congrArg Fin.castSucc h))
  exact haux k le_rfl

/-- Deterministic Erdős–Hajnal bipartite lemma (Fox–Sudakov Lemma 2.1):
If `G` restricted to `U` contains no induced copy of `H` (on `k ≥ 2` vertices), and `0 < ε < 1/2`,
and `(U.card : ℝ) ≥ 2 * k * ε⁻¹ ^ (k - 1)`, then there exist disjoint `A, B ⊆ U` with
`|A|, |B| ≥ ε ^ (k - 1) * |U| / (2 * k ^ 2)` such that either every vertex in `A` has
`< ε * |B|` neighbors in `B`, or every vertex in `A` has `> (1 - ε) * |B|` neighbors in `B`. -/
private lemma erdos_hajnal_bipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (U : Finset V) (hfree : ¬ ∃ f : Fin k ↪ V, (∀ i, f i ∈ U) ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hU_big : 2 * (k : ℝ) * ε⁻¹ ^ (k - 1) ≤ (U.card : ℝ)) :
    ∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
      ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (A.card : ℝ) ∧
      ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (B.card : ℝ) ∧
      ((∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ε * (B.card : ℝ)) ∨
       (∀ a ∈ A, (1 - ε) * (B.card : ℝ) ≤ ((B.filter (G.Adj a)).card : ℝ))) := by
  let q := U.card / k
  have hq_ge : (U.card : ℝ) / (2 * (k : ℝ)) ≤ (q : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hε_pow : (1 : ℝ) ≤ ε⁻¹ ^ (k - 1) :=
      one_le_pow₀ (by rw [one_le_inv₀ hε_pos]; linarith)
    have hUk : 2 * (k : ℝ) ≤ (U.card : ℝ) := by nlinarith
    have hdiv : U.card < k * (q + 1) := by
      dsimp only [q]
      have := Nat.lt_div_mul_add (a := U.card) (b := k) (by omega)
      linarith
    have hdivR : (U.card : ℝ) < (k : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hdiv
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 2 * k ≤ U.card := by exact_mod_cast hUk
      have : 2 ≤ q := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      exact_mod_cast (show 1 ≤ q by omega)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hεq_ge1 : (1 : ℝ) ≤ ε ^ (k - 1) * (q : ℝ) := by
    have h1 : ε⁻¹ ^ (k - 1) ≤ (U.card : ℝ) / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε⁻¹ ^ (k - 1) ≤ (q : ℝ) := h1.trans hq_ge
    calc (1 : ℝ) = ε ^ (k - 1) * ε⁻¹ ^ (k - 1) := by
          rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hε_pos), one_pow]
      _ ≤ ε ^ (k - 1) * (q : ℝ) := by gcongr
  obtain ⟨P, hPU, hPc, hPdisj⟩ := exists_balanced_partition U k (by omega)
  -- `Ntilde v S i j` keeps neighbors of `v` in `S` if `H.Adj i j`, non-neighbors otherwise.
  let Ntilde : V → Finset V → Fin k → Fin k → Finset V :=
    fun v S i j => if H.Adj i j then S.filter (G.Adj v) else S.filter (fun w => ¬ G.Adj v w)
  -- Assume for contradiction that no such sparse/dense pair `(A, B)` exists, and build
  -- an induced copy of `H` in `U` inductively!
  by_contra hnoPair
  -- Induction on `r ≤ k`: build partial embedding on `Fin r` + surviving candidate sets `W l` for `l ≥ r`.
  have hbuild : ∀ r : ℕ, ∀ (hr : r ≤ k),
      ∃ (emb : Fin r → V) (W : Fin k → Finset V),
        (∀ i : Fin r, emb i ∈ P ⟨i.1, by omega⟩) ∧
        (∀ i j : Fin r, G.Adj (emb i) (emb j) ↔ H.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ∧
        (∀ l : Fin k, r ≤ l.1 → W l ⊆ P l ∧ ε ^ r * (q : ℝ) ≤ ((W l).card : ℝ) ∧
          ∀ i : Fin r, ∀ w ∈ W l, G.Adj (emb i) w ↔ H.Adj ⟨i.1, by omega⟩ l) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i => Fin.elim0 i, P, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      intro l _
      refine ⟨Subset.refl _, ?_, fun i => Fin.elim0 i⟩
      rw [pow_zero, one_mul, hPc l]
    | succ r' ih =>
      intro hr
      obtain ⟨emb, W, hembP, hembAdj, hW⟩ := ih (by omega)
      let i0 : Fin k := ⟨r', by omega⟩
      have hWi0 := hW i0 (le_refl r')
      -- Call `v ∈ W i0` good if `|Ntilde v (W l) i0 l| ≥ ε * |W l|` for all `l > i0`.
      by_cases hgood : ∃ v ∈ W i0, ∀ l : Fin k, r' + 1 ≤ l.1 →
          ε * ((W l).card : ℝ) ≤ ((Ntilde v (W l) i0 l).card : ℝ)
      · obtain ⟨v, hvW, hvgood⟩ := hgood
        let emb' : Fin (r' + 1) → V := Fin.snoc emb v
        let W' : Fin k → Finset V := fun l =>
          if r' + 1 ≤ l.1 then Ntilde v (W l) i0 l else W l
        refine ⟨emb', W', ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [emb', i0] using hWi0.1 hvW
          · intro j; simpa [emb'] using hembP j
        · intro i j
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · simp [emb']
          · intro j'
            simp only [emb', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hrel := hWi0.2.2 j' v hvW
            exact ⟨fun h => (hrel.mp h.symm).symm, fun h => (hrel.mpr h.symm).symm⟩
          · intro i'
            simp only [emb', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            exact hWi0.2.2 i' v hvW
          · intro i' j'
            simp only [emb', Fin.snoc_castSucc, Fin.val_castSucc]
            exact hembAdj j' i'
        · intro l hl
          have hWl := hW l (by omega)
          have hW'l : W' l = Ntilde v (W l) i0 l := by simp only [W', hl, ↓reduceIte]
          have hsub : W' l ⊆ W l := by
            rw [hW'l]; dsimp only [Ntilde]; split_ifs <;> exact Finset.filter_subset _ _
          refine ⟨hsub.trans hWl.1, ?_, ?_⟩
          · rw [hW'l]
            calc ε ^ (r' + 1) * (q : ℝ) = ε * (ε ^ r' * (q : ℝ)) := by ring
              _ ≤ ε * ((W l).card : ℝ) := by gcongr; exact hWl.2.1
              _ ≤ ((Ntilde v (W l) i0 l).card : ℝ) := hvgood l hl
          · intro i w hw
            refine Fin.lastCases ?_ ?_ i
            · simp only [emb', Fin.snoc_last, Fin.val_last]
              rw [hW'l] at hw
              dsimp only [Ntilde] at hw
              by_cases hadj : H.Adj i0 l
              · simp only [hadj, ↓reduceIte, Finset.mem_filter] at hw
                exact ⟨fun _ => hadj, fun _ => hw.2⟩
              · simp only [hadj, ↓reduceIte, Finset.mem_filter] at hw
                exact ⟨fun h => absurd h hw.2, fun h => absurd h hadj⟩
            · intro j'
              simp only [emb', Fin.snoc_castSucc, Fin.val_castSucc]
              exact hWl.2.2 j' w (hsub hw)
      · -- No good vertex in `W i0` -> pigeonhole over `l > i0` gives the forbidden pair `(A, B)`!
        exfalso
        push Not at hgood
        let future := Finset.univ.filter (fun l : Fin k => r' + 1 ≤ l.1)
        have hfut_card : future.card ≤ k := by
          calc future.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
            _ = k := Fintype.card_fin k
        let badFor : Fin k → Finset V :=
          fun l => (W i0).filter (fun v => ((Ntilde v (W l) i0 l).card : ℝ) < ε * ((W l).card : ℝ))
        have hcov : W i0 ⊆ future.biUnion badFor := by
          intro v hv
          obtain ⟨l, hl, hlt⟩ := hgood v hv
          exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩,
            Finset.mem_filter.mpr ⟨hv, hlt⟩⟩
        have hWi0_pos : 0 < (W i0).card := by
          have h1 : ε ^ (k - 1) ≤ ε ^ r' :=
            pow_le_pow_of_le_one (le_of_lt hε_pos) (by linarith) (by omega)
          have h2 : (1 : ℝ) ≤ ((W i0).card : ℝ) := by
            calc (1 : ℝ) ≤ ε ^ (k - 1) * (q : ℝ) := hεq_ge1
              _ ≤ ε ^ r' * (q : ℝ) := by gcongr
              _ ≤ ((W i0).card : ℝ) := hWi0.2.1
          exact_mod_cast (lt_of_lt_of_le zero_lt_one h2)
        have hfut_ne : future.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub0 : W i0 ⊆ ∅ := by simpa [hemp] using hcov
          have h0 : (W i0).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub0)
          omega
        obtain ⟨l, hlmem, hlmax⟩ := Finset.exists_max_image future (fun l => (badFor l).card) hfut_ne
        have hlr' : r' + 1 ≤ l.1 := (Finset.mem_filter.mp hlmem).2
        have hA_card_nat : (W i0).card ≤ k * (badFor l).card := by
          calc (W i0).card ≤ ∑ l' ∈ future, (badFor l').card :=
                (Finset.card_le_card hcov).trans Finset.card_biUnion_le
            _ ≤ ∑ _l' ∈ future, (badFor l).card :=
                Finset.sum_le_sum (fun l' hl' => hlmax l' hl')
            _ = future.card * (badFor l).card := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ k * (badFor l).card := Nat.mul_le_mul_right _ hfut_card
        let A := badFor l
        let B := W l
        have hWl := hW l (by omega)
        have hAU : A ⊆ U := (Finset.filter_subset _ _).trans (hWi0.1.trans (hPU i0))
        have hBU : B ⊆ U := hWl.1.trans (hPU l)
        have hAB_disj : Disjoint A B := by
          have hne : i0 ≠ l := fun h => by
            have := congrArg Fin.val h; dsimp only [i0] at this; omega
          exact Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hWi0.1)
            (Finset.disjoint_of_subset_right hWl.1 (hPdisj i0 l hne))
        have hε_pow_le : ε ^ (k - 1) ≤ ε ^ r' :=
          pow_le_pow_of_le_one (le_of_lt hε_pos) (by linarith) (by omega)
        have hA_size : ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (A.card : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hnn1 : 0 ≤ (U.card : ℝ) / (2 * (k : ℝ)) := div_nonneg (Nat.cast_nonneg _) (by linarith)
          have hnn2 : 0 ≤ ε ^ r' := pow_nonneg (le_of_lt hε_pos) r'
          have h1 : ((W i0).card : ℝ) / (k : ℝ) ≤ (A.card : ℝ) := by
            rw [div_le_iff₀ hk_pos]
            have : ((W i0).card : ℝ) ≤ (k : ℝ) * (A.card : ℝ) := by exact_mod_cast hA_card_nat
            linarith
          have h2 : ε ^ (k - 1) * ((U.card : ℝ) / (2 * (k : ℝ))) ≤ ((W i0).card : ℝ) :=
            (mul_le_mul hε_pow_le hq_ge hnn1 hnn2).trans hWi0.2.1
          have h4 : ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) =
              (ε ^ (k - 1) * ((U.card : ℝ) / (2 * (k : ℝ)))) / (k : ℝ) := by ring
          rw [h4]
          exact (div_le_div_of_nonneg_right h2 (le_of_lt hk_pos)).trans h1
        have hB_size : ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (B.card : ℝ) := by
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          have hnn0 : 0 ≤ ε ^ (k - 1) * (U.card : ℝ) :=
            mul_nonneg (pow_nonneg (le_of_lt hε_pos) _) (Nat.cast_nonneg _)
          have hnn1 : 0 ≤ (U.card : ℝ) / (2 * (k : ℝ)) := div_nonneg (Nat.cast_nonneg _) (by linarith)
          have hnn2 : 0 ≤ ε ^ r' := pow_nonneg (le_of_lt hε_pos) r'
          have hdenom : 2 * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
          have h1 : ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤
              ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ)) :=
            div_le_div_of_nonneg_left hnn0 (by linarith) hdenom
          have h2 : ε ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ)) =
              ε ^ (k - 1) * ((U.card : ℝ) / (2 * (k : ℝ))) := by ring
          have h3 : ε ^ (k - 1) * ((U.card : ℝ) / (2 * (k : ℝ))) ≤ ε ^ r' * (q : ℝ) :=
            mul_le_mul hε_pow_le hq_ge hnn1 hnn2
          exact h1.trans (h2 ▸ h3.trans hWl.2.1)
        have hdeg : (∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ε * (B.card : ℝ)) ∨
            (∀ a ∈ A, (1 - ε) * (B.card : ℝ) ≤ ((B.filter (G.Adj a)).card : ℝ)) := by
          by_cases hadj : H.Adj i0 l
          · left
            intro a ha
            have hlt := (Finset.mem_filter.mp ha).2
            dsimp only [Ntilde] at hlt
            simp only [hadj, ↓reduceIte] at hlt
            exact le_of_lt hlt
          · right
            intro a ha
            have hlt := (Finset.mem_filter.mp ha).2
            dsimp only [Ntilde] at hlt
            simp only [hadj, ↓reduceIte] at hlt
            have hsum : (B.filter (G.Adj a)).card + (B.filter (fun w => ¬ G.Adj a w)).card = B.card :=
              Finset.card_filter_add_card_filter_not (G.Adj a)
            have hsumR : ((B.filter (G.Adj a)).card : ℝ) +
                ((B.filter (fun w => ¬ G.Adj a w)).card : ℝ) = (B.card : ℝ) := by
              exact_mod_cast hsum
            linarith
        exact hnoPair ⟨A, B, hAU, hBU, hAB_disj, hA_size, hB_size, hdeg⟩
  -- Apply `hbuild k` to construct the forbidden induced copy of `H` in `U`!
  obtain ⟨emb, _, hembP, hembAdj, _⟩ := hbuild k le_rfl
  have hinj : Function.Injective emb := by
    intro i j hij
    by_contra hne
    have hdisj := hPdisj i j hne
    exact Finset.disjoint_left.mp hdisj (hembP i) (hij ▸ hembP j)
  exact hfree ⟨⟨emb, hinj⟩, fun i => hPU i (hembP i), hembAdj⟩

end ErdosHajnal

/-! ## Section 4: Regularity-free Rödl density theorem (Fox–Sudakov Theorem 1.1) -/

section FoxSudakovRodl

variable {V : Type*} [DecidableEq V]

/-- Inductive core of Fox–Sudakov Lemma 2.2 + Theorem 1.1:
For `t : ℕ`, `k ≥ 2`, `H` on `Fin k`, `0 < ε₁, ε₂` with `(3/2)^t * ε₁ * ε₂ ≥ 1/4`,
let `ε = min (min ε₁ ε₂) (1/2)` and `β = (ε / 4)^k / (4 * k^2)`.
If `G` on `U` is `H`-free and `2 ≤ m ≤ β^t * |U|`, then there is `W ⊆ U` of exact
cardinality `m` with edge density `≤ ε₁` or `≥ 1 - ε₂`. -/
private lemma rodl_induction (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    ∀ t : ℕ, ∀ (U : Finset V) (ε₁ ε₂ : ℝ) (m : ℕ),
      (¬ ∃ f : Fin k ↪ V, (∀ i, f i ∈ U) ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) →
      0 < ε₁ → 0 < ε₂ →
      (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ t * ε₁ * ε₂ →
      2 ≤ m →
      (m : ℝ) ≤ ((min (min ε₁ ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t * (U.card : ℝ) →
      ∃ W ⊆ U, W.card = m ∧
        ((twiceEdges G W : ℝ) ≤ ε₁ * (m : ℝ) * ((m : ℝ) - 1) ∨
         (1 - ε₂) * (m : ℝ) * ((m : ℝ) - 1) ≤ (twiceEdges G W : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro U ε₁ ε₂ m _ hε₁ hε₂ hprod hm hmU
    rw [pow_zero, one_mul] at hprod hmU
    have hmU_nat : m ≤ U.card := by exact_mod_cast hmU
    -- `(ε₁ - ε₂)² ≥ 0` and `4 ε₁ ε₂ ≥ 1` imply `ε₁ + ε₂ ≥ 1`, so `1 - ε₂ ≤ ε₁`.
    have hsum1 : 1 ≤ ε₁ + ε₂ := by
      have : (1 : ℝ) ≤ (ε₁ + ε₂) ^ 2 := by nlinarith [sq_nonneg (ε₁ - ε₂)]
      nlinarith
    by_cases hlow : (twiceEdges G U : ℝ) ≤ ε₁ * (U.card : ℝ) * ((U.card : ℝ) - 1)
    · obtain ⟨W, hWU, hWc, hWle⟩ := exists_subset_density_le G U m hm hmU_nat ε₁ hlow
      exact ⟨W, hWU, hWc, Or.inl hWle⟩
    · push Not at hlow
      have hhigh : (1 - ε₂) * (U.card : ℝ) * ((U.card : ℝ) - 1) ≤ (twiceEdges G U : ℝ) := by
        have hUU : (0 : ℝ) ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (le_trans hm hmU_nat)
          nlinarith
        nlinarith
      obtain ⟨W, hWU, hWc, hWge⟩ := exists_subset_density_ge G U m hm hmU_nat ε₂ hhigh
      exact ⟨W, hWU, hWc, Or.inr hWge⟩
  | succ t' ih =>
    intro U ε₁ ε₂ m hfree hε₁ hε₂ hprod hm hmU
    let ε := min (min ε₁ ε₂) (1 / 2)
    let β := (ε / 4) ^ k / (4 * (k : ℝ) ^ 2)
    have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) (by norm_num)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    have hε_le_ε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_ε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hβ_pos : 0 < β := by positivity
    have hβ_le_one : β ≤ 1 := by
      dsimp only [β]
      have h1 : (ε / 4) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have h2 : (1 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      rw [div_le_one (by positivity)]
      linarith
    -- Check `U` is large enough for `erdos_hajnal_bipartite` with `ε / 4`:
    -- From `2 ≤ m ≤ β^{t'+1} * |U| ≤ β * |U|`, we get `|U| ≥ 2 / β = 8 k² (ε/4)^{-k} ≥ 2 k (ε/4)^{-(k-1)}`.
    have hU_ge_EH : 2 * (k : ℝ) * (ε / 4)⁻¹ ^ (k - 1) ≤ (U.card : ℝ) := by
      have hβpow_le : β ^ (t' + 1) ≤ β := by
        rw [pow_succ]
        calc β ^ t' * β ≤ 1 * β := by gcongr; exact pow_le_one₀ (le_of_lt hβ_pos) hβ_le_one
          _ = β := one_mul β
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2le : (2 : ℝ) ≤ β * (U.card : ℝ) := by
        calc (2 : ℝ) ≤ (m : ℝ) := hm2
          _ ≤ β ^ (t' + 1) * (U.card : ℝ) := hmU
          _ ≤ β * (U.card : ℝ) := by gcongr
      have hU_ge : 2 / β ≤ (U.card : ℝ) := by
        rw [div_le_iff₀ hβ_pos]; linarith
      have h2β : 2 / β = 8 * (k : ℝ) ^ 2 * (ε / 4)⁻¹ ^ k := by
        dsimp only [β]
        rw [div_div_eq_mul_div, inv_pow, ← div_eq_mul_inv]
        ring
      have hstep : 2 * (k : ℝ) * (ε / 4)⁻¹ ^ (k - 1) ≤ 8 * (k : ℝ) ^ 2 * (ε / 4)⁻¹ ^ k := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hinv1 : (1 : ℝ) ≤ (ε / 4)⁻¹ := by rw [one_le_inv₀ (by positivity)]; linarith
        have hpow : (ε / 4)⁻¹ ^ (k - 1) ≤ (ε / 4)⁻¹ ^ k :=
          pow_le_pow_right₀ hinv1 (by omega)
        have hcoeff : 2 * (k : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hcoeff hpow (by positivity) (by positivity)
      linarith
    -- Apply `erdos_hajnal_bipartite` with `ε / 4 < 1 / 2`.
    obtain ⟨A, B, hAU, hBU, hAB_disj, hA_size, hB_size, hAB_deg⟩ :=
      erdos_hajnal_bipartite G hk H U hfree (ε / 4) (by positivity) (by linarith) hU_ge_EH
    have hfree_sub : ∀ S ⊆ U,
        ¬ ∃ f : Fin k ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j := by
      intro S hSU ⟨f, hfS, hfadj⟩
      exact hfree ⟨f, fun i => hSU (hfS i), hfadj⟩
    -- Notice `β * |U| ≤ |A|` and `β * |U| ≤ |B| / 2`.
    have hβU_le_B2 : β * (U.card : ℝ) ≤ (B.card : ℝ) / 2 := by
      have h1 : (ε / 4) ^ k ≤ (ε / 4) ^ (k - 1) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      calc β * (U.card : ℝ)
          = ((ε / 4) ^ k * (U.card : ℝ) / (2 * (k : ℝ) ^ 2)) / 2 := by dsimp only [β]; ring
        _ ≤ ((ε / 4) ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2)) / 2 := by gcongr
        _ ≤ (B.card : ℝ) / 2 := by gcongr
    have hβU_le_A : β * (U.card : ℝ) ≤ (A.card : ℝ) := by
      have h1 : (ε / 4) ^ k ≤ (ε / 4) ^ (k - 1) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      have h2 : β * (U.card : ℝ) ≤ (ε / 4) ^ k * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) := by
        have hrew : β * (U.card : ℝ) = ((ε / 4) ^ k * (U.card : ℝ) / (2 * (k : ℝ) ^ 2)) / 2 := by
          dsimp only [β]; ring
        have hnn : (0 : ℝ) ≤ (ε / 4) ^ k * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) := by positivity
        linarith
      calc β * (U.card : ℝ)
          ≤ (ε / 4) ^ k * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) := h2
        _ ≤ (ε / 4) ^ (k - 1) * (U.card : ℝ) / (2 * (k : ℝ) ^ 2) := by gcongr
        _ ≤ (A.card : ℝ) := hA_size
    -- Split on whether `(A, B)` is sparse (`≤ ε/4`) or dense (`≥ 1 - ε/4`).
    rcases hAB_deg with hsparse | hdense
    · -- Case 1: Sparse pair `(A, B)` -> apply IH with `(3/2 * ε₁, ε₂)`.
      let ε₁' := (3 / 2 : ℝ) * ε₁
      have hε'_ge : ε ≤ min (min ε₁' ε₂) (1 / 2) := by
        refine le_min (le_min ?_ hε_le_ε₂) hε_le_half
        dsimp only [ε₁']; linarith
      have hβ_le_β' : β ≤ ((min (min ε₁' ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) := by
        dsimp only [β]; gcongr
      have hprod' : (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ t' * ε₁' * ε₂ := by
        dsimp only [ε₁']; rw [pow_succ] at hprod; linarith
      have hmA : (m : ℝ) ≤
          ((min (min ε₁' ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (A.card : ℝ) := by
        calc (m : ℝ) ≤ β ^ (t' + 1) * (U.card : ℝ) := hmU
          _ = β ^ t' * (β * (U.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ β ^ t' * (A.card : ℝ) := by gcongr
          _ ≤ ((min (min ε₁' ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (A.card : ℝ) := by
              gcongr
      obtain ⟨A', hA'A, hA'c, hA'dens⟩ :=
        ih A ε₁' ε₂ m (hfree_sub A hAU) (by positivity) hε₂ hprod' hm hmA
      rcases hA'dens with hA'low | hA'high
      · -- Filter `B₁ = {b ∈ B : |N(b) ∩ A'| ≤ (ε / 2) * |A'|}`.
        let B₁ := B.filter (fun b => ((A'.filter (G.Adj b)).card : ℝ) ≤ (ε / 2) * (A'.card : ℝ))
        have hB₁_size : (B.card : ℝ) / 2 ≤ (B₁.card : ℝ) := by
          have hbad : ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ)) ≤
              (crossEdges G A' B : ℝ) := by
            rw [crossEdges_symm]
            unfold crossEdges
            push_cast
            calc ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ))
                = ∑ _b ∈ B \ B₁, ((ε / 2) * (A'.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ b ∈ B \ B₁, ((A'.filter (G.Adj b)).card : ℝ) := by
                  refine Finset.sum_le_sum (fun b hb => ?_)
                  have hbB := (Finset.mem_sdiff.mp hb).1
                  have hbnot := (Finset.mem_sdiff.mp hb).2
                  by_contra hlt
                  push Not at hlt
                  exact hbnot (Finset.mem_filter.mpr ⟨hbB, le_of_lt hlt⟩)
              _ ≤ ∑ b ∈ B, ((A'.filter (G.Adj b)).card : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
          have hcross_hi : (crossEdges G A' B : ℝ) ≤ (A'.card : ℝ) * ((ε / 4) * (B.card : ℝ)) := by
            unfold crossEdges
            push_cast
            calc ∑ a ∈ A', ((B.filter (G.Adj a)).card : ℝ)
                ≤ ∑ _a ∈ A', ((ε / 4) * (B.card : ℝ)) :=
                  Finset.sum_le_sum (fun a ha => hsparse a (hA'A ha))
              _ = (A'.card : ℝ) * ((ε / 4) * (B.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by rw [hA'c]; exact_mod_cast (by omega : 0 < m)
          have h1 : ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ)) ≤
              ((B.card : ℝ) / 2) * ((ε / 2) * (A'.card : ℝ)) := by linarith
          have h2 : ((B \ B₁).card : ℝ) ≤ (B.card : ℝ) / 2 :=
            le_of_mul_le_mul_right h1 (by positivity)
          have h3 : ((B \ B₁).card : ℝ) = (B.card : ℝ) - (B₁.card : ℝ) := by
            have hsub : B₁ ⊆ B := Finset.filter_subset _ _
            rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
          linarith
        have hmB₁ : (m : ℝ) ≤
            ((min (min ε₁' ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (B₁.card : ℝ) := by
          calc (m : ℝ) ≤ β ^ (t' + 1) * (U.card : ℝ) := hmU
            _ = β ^ t' * (β * (U.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ β ^ t' * ((B.card : ℝ) / 2) := by gcongr
            _ ≤ β ^ t' * (B₁.card : ℝ) := by gcongr
            _ ≤ ((min (min ε₁' ε₂) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (B₁.card : ℝ) := by
                gcongr
        have hB₁U : B₁ ⊆ U := (Finset.filter_subset _ _).trans hBU
        obtain ⟨B', hB'B₁, hB'c, hB'dens⟩ :=
          ih B₁ ε₁' ε₂ m (hfree_sub B₁ hB₁U) (by positivity) hε₂ hprod' hm hmB₁
        rcases hB'dens with hB'low | hB'high
        · -- Combine `A' ∪ B'` (size `2m`, density `≤ ε₁`) and average down to size `m`!
          have hA'B'_disj : Disjoint A' B' :=
            Finset.disjoint_of_subset_left hA'A
              (Finset.disjoint_of_subset_right (hB'B₁.trans (Finset.filter_subset _ _)) hAB_disj)
          have hunion_card : (A' ∪ B').card = 2 * m := by
            rw [Finset.card_union_of_disjoint hA'B'_disj, hA'c, hB'c]; ring
          have hcross_le : (crossEdges G A' B' : ℝ) ≤ (ε₁ / 2) * (m : ℝ) * (m : ℝ) := by
            rw [crossEdges_symm]
            unfold crossEdges
            push_cast
            calc ∑ b ∈ B', ((A'.filter (G.Adj b)).card : ℝ)
                ≤ ∑ _b ∈ B', ((ε / 2) * (A'.card : ℝ)) :=
                  Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp (hB'B₁ hb)).2)
              _ = (B'.card : ℝ) * ((ε / 2) * (A'.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (ε / 2) * (m : ℝ) * (m : ℝ) := by rw [hA'c, hB'c]; ring
              _ ≤ (ε₁ / 2) * (m : ℝ) * (m : ℝ) := by gcongr
          have hunion_dens : (twiceEdges G (A' ∪ B') : ℝ) ≤
              ε₁ * ((A' ∪ B').card : ℝ) * (((A' ∪ B').card : ℝ) - 1) := by
            have htot : (twiceEdges G (A' ∪ B') : ℝ) =
                (twiceEdges G A' : ℝ) + (twiceEdges G B' : ℝ) + 2 * (crossEdges G A' B' : ℝ) := by
              exact_mod_cast twiceEdges_union_disjoint G hA'B'_disj
            rw [htot, hunion_card]
            push_cast
            dsimp only [ε₁'] at hA'low hB'low
            have hdiff : (3 / 2 * ε₁) * (m : ℝ) * ((m : ℝ) - 1) +
                (3 / 2 * ε₁) * (m : ℝ) * ((m : ℝ) - 1) + 2 * ((ε₁ / 2) * (m : ℝ) * (m : ℝ)) ≤
                ε₁ * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
              have h1 : ε₁ * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) -
                  ((3 / 2 * ε₁) * (m : ℝ) * ((m : ℝ) - 1) +
                   (3 / 2 * ε₁) * (m : ℝ) * ((m : ℝ) - 1) +
                   2 * ((ε₁ / 2) * (m : ℝ) * (m : ℝ))) = ε₁ * (m : ℝ) := by ring
              have h2 : 0 ≤ ε₁ * (m : ℝ) := mul_nonneg (le_of_lt hε₁) (Nat.cast_nonneg m)
              linarith
            linarith
          obtain ⟨W, hWsub, hWc, hWle⟩ :=
            exists_subset_density_le G (A' ∪ B') m hm (by omega) ε₁ hunion_dens
          exact ⟨W, hWsub.trans (Finset.union_subset (hA'A.trans hAU) (hB'B₁.trans hB₁U)), hWc, Or.inl hWle⟩
        · exact ⟨B', hB'B₁.trans hB₁U, hB'c, Or.inr hB'high⟩
      · exact ⟨A', hA'A.trans hAU, hA'c, Or.inr hA'high⟩
    · -- Case 2: Dense pair `(A, B)` -> symmetric argument with `(ε₁, 3/2 * ε₂)`!
      let ε₂' := (3 / 2 : ℝ) * ε₂
      have hε'_ge : ε ≤ min (min ε₁ ε₂') (1 / 2) := by
        refine le_min (le_min hε_le_ε₁ ?_) hε_le_half
        dsimp only [ε₂']; linarith
      have hβ_le_β' : β ≤ ((min (min ε₁ ε₂') (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) := by
        dsimp only [β]; gcongr
      have hprod' : (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ t' * ε₁ * ε₂' := by
        dsimp only [ε₂']; rw [pow_succ] at hprod; linarith
      have hmA : (m : ℝ) ≤
          ((min (min ε₁ ε₂') (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (A.card : ℝ) := by
        calc (m : ℝ) ≤ β ^ (t' + 1) * (U.card : ℝ) := hmU
          _ = β ^ t' * (β * (U.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ β ^ t' * (A.card : ℝ) := by gcongr
          _ ≤ ((min (min ε₁ ε₂') (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (A.card : ℝ) := by
              gcongr
      obtain ⟨A', hA'A, hA'c, hA'dens⟩ :=
        ih A ε₁ ε₂' m (hfree_sub A hAU) hε₁ (by positivity) hprod' hm hmA
      rcases hA'dens with hA'low | hA'high
      · exact ⟨A', hA'A.trans hAU, hA'c, Or.inl hA'low⟩
      · -- Filter `B₁ = {b ∈ B : |N(b) ∩ A'| ≥ (1 - ε / 2) * |A'|}`.
        let B₁ := B.filter (fun b => (1 - ε / 2) * (A'.card : ℝ) ≤ ((A'.filter (G.Adj b)).card : ℝ))
        have hB₁_size : (B.card : ℝ) / 2 ≤ (B₁.card : ℝ) := by
          -- Count non-edges between `A'` and `B`.
          have hnon : ∀ a ∈ A', ((B.filter (fun b => ¬ G.Adj a b)).card : ℝ) ≤
              (ε / 4) * (B.card : ℝ) := by
            intro a ha
            have hsum : (B.filter (G.Adj a)).card + (B.filter (fun b => ¬ G.Adj a b)).card = B.card :=
              Finset.card_filter_add_card_filter_not (G.Adj a)
            have hsumR : ((B.filter (G.Adj a)).card : ℝ) +
                ((B.filter (fun b => ¬ G.Adj a b)).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum
            have hge := hdense a (hA'A ha)
            linarith
          have hbad_non : ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ)) ≤
              ∑ b ∈ B, ((A'.filter (fun a => ¬ G.Adj b a)).card : ℝ) := by
            calc ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ))
                = ∑ _b ∈ B \ B₁, ((ε / 2) * (A'.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ b ∈ B \ B₁, ((A'.filter (fun a => ¬ G.Adj b a)).card : ℝ) := by
                  refine Finset.sum_le_sum (fun b hb => ?_)
                  have hbB := (Finset.mem_sdiff.mp hb).1
                  have hbnot := (Finset.mem_sdiff.mp hb).2
                  have hlt : ((A'.filter (G.Adj b)).card : ℝ) < (1 - ε / 2) * (A'.card : ℝ) := by
                    by_contra hge; push Not at hge
                    exact hbnot (Finset.mem_filter.mpr ⟨hbB, hge⟩)
                  have hsum : (A'.filter (G.Adj b)).card +
                      (A'.filter (fun a => ¬ G.Adj b a)).card = A'.card :=
                    Finset.card_filter_add_card_filter_not (G.Adj b)
                  have hsumR : ((A'.filter (G.Adj b)).card : ℝ) +
                      ((A'.filter (fun a => ¬ G.Adj b a)).card : ℝ) = (A'.card : ℝ) := by
                    exact_mod_cast hsum
                  linarith
              _ ≤ ∑ b ∈ B, ((A'.filter (fun a => ¬ G.Adj b a)).card : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
          have hswap_non : ∑ b ∈ B, ((A'.filter (fun a => ¬ G.Adj b a)).card : ℝ) =
              ∑ a ∈ A', ((B.filter (fun b => ¬ G.Adj a b)).card : ℝ) := by
            have hNat : ∑ b ∈ B, (A'.filter (fun a => ¬ G.Adj b a)).card =
                ∑ a ∈ A', (B.filter (fun b => ¬ G.Adj a b)).card := by
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              by_cases h : G.Adj a b
              · simp [h, h.symm]
              · have h' : ¬ G.Adj b a := fun hb => h hb.symm
                simp [h, h']
            exact_mod_cast hNat
          have hnon_hi : ∑ a ∈ A', ((B.filter (fun b => ¬ G.Adj a b)).card : ℝ) ≤
              (A'.card : ℝ) * ((ε / 4) * (B.card : ℝ)) := by
            calc ∑ a ∈ A', ((B.filter (fun b => ¬ G.Adj a b)).card : ℝ)
                ≤ ∑ _a ∈ A', ((ε / 4) * (B.card : ℝ)) :=
                  Finset.sum_le_sum (fun a ha => hnon a ha)
              _ = (A'.card : ℝ) * ((ε / 4) * (B.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by rw [hA'c]; exact_mod_cast (by omega : 0 < m)
          have h1 : ((B \ B₁).card : ℝ) * ((ε / 2) * (A'.card : ℝ)) ≤
              ((B.card : ℝ) / 2) * ((ε / 2) * (A'.card : ℝ)) := by linarith
          have h2 : ((B \ B₁).card : ℝ) ≤ (B.card : ℝ) / 2 :=
            le_of_mul_le_mul_right h1 (by positivity)
          have h3 : ((B \ B₁).card : ℝ) = (B.card : ℝ) - (B₁.card : ℝ) := by
            have hsub : B₁ ⊆ B := Finset.filter_subset _ _
            rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
          linarith
        have hmB₁ : (m : ℝ) ≤
            ((min (min ε₁ ε₂') (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (B₁.card : ℝ) := by
          calc (m : ℝ) ≤ β ^ (t' + 1) * (U.card : ℝ) := hmU
            _ = β ^ t' * (β * (U.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ β ^ t' * ((B.card : ℝ) / 2) := by gcongr
            _ ≤ β ^ t' * (B₁.card : ℝ) := by gcongr
            _ ≤ ((min (min ε₁ ε₂') (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ t' * (B₁.card : ℝ) := by
                gcongr
        have hB₁U : B₁ ⊆ U := (Finset.filter_subset _ _).trans hBU
        obtain ⟨B', hB'B₁, hB'c, hB'dens⟩ :=
          ih B₁ ε₁ ε₂' m (hfree_sub B₁ hB₁U) hε₁ (by positivity) hprod' hm hmB₁
        rcases hB'dens with hB'low | hB'high
        · exact ⟨B', hB'B₁.trans hB₁U, hB'c, Or.inl hB'low⟩
        · -- Combine `A' ∪ B'` (size `2m`, density `≥ 1 - ε₂`) and average down to size `m`!
          have hA'B'_disj : Disjoint A' B' :=
            Finset.disjoint_of_subset_left hA'A
              (Finset.disjoint_of_subset_right (hB'B₁.trans (Finset.filter_subset _ _)) hAB_disj)
          have hunion_card : (A' ∪ B').card = 2 * m := by
            rw [Finset.card_union_of_disjoint hA'B'_disj, hA'c, hB'c]; ring
          have hcross_ge : (1 - ε₂ / 2) * (m : ℝ) * (m : ℝ) ≤ (crossEdges G A' B' : ℝ) := by
            rw [crossEdges_symm]
            unfold crossEdges
            push_cast
            calc (1 - ε₂ / 2) * (m : ℝ) * (m : ℝ)
                ≤ (1 - ε / 2) * (m : ℝ) * (m : ℝ) := by
                  have : 1 - ε₂ / 2 ≤ 1 - ε / 2 := by linarith
                  gcongr
              _ = (B'.card : ℝ) * ((1 - ε / 2) * (A'.card : ℝ)) := by rw [hA'c, hB'c]; ring
              _ = ∑ _b ∈ B', ((1 - ε / 2) * (A'.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ b ∈ B', ((A'.filter (G.Adj b)).card : ℝ) :=
                  Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp (hB'B₁ hb)).2)
          have hunion_dens : (1 - ε₂) * ((A' ∪ B').card : ℝ) * (((A' ∪ B').card : ℝ) - 1) ≤
              (twiceEdges G (A' ∪ B') : ℝ) := by
            have htot : (twiceEdges G (A' ∪ B') : ℝ) =
                (twiceEdges G A' : ℝ) + (twiceEdges G B' : ℝ) + 2 * (crossEdges G A' B' : ℝ) := by
              exact_mod_cast twiceEdges_union_disjoint G hA'B'_disj
            rw [htot, hunion_card]
            push_cast
            dsimp only [ε₂'] at hA'high hB'high
            have hdiff : (1 - ε₂) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) ≤
                (1 - 3 / 2 * ε₂) * (m : ℝ) * ((m : ℝ) - 1) +
                (1 - 3 / 2 * ε₂) * (m : ℝ) * ((m : ℝ) - 1) +
                2 * ((1 - ε₂ / 2) * (m : ℝ) * (m : ℝ)) := by
              have h1 : ((1 - 3 / 2 * ε₂) * (m : ℝ) * ((m : ℝ) - 1) +
                  (1 - 3 / 2 * ε₂) * (m : ℝ) * ((m : ℝ) - 1) +
                  2 * ((1 - ε₂ / 2) * (m : ℝ) * (m : ℝ))) -
                  (1 - ε₂) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) = ε₂ * (m : ℝ) := by ring
              have h2 : 0 ≤ ε₂ * (m : ℝ) := mul_nonneg (le_of_lt hε₂) (Nat.cast_nonneg m)
              linarith
            linarith
          obtain ⟨W, hWsub, hWc, hWge⟩ :=
            exists_subset_density_ge G (A' ∪ B') m hm (by omega) ε₂ hunion_dens
          exact ⟨W, hWsub.trans (Finset.union_subset (hA'A.trans hAU) (hB'B₁.trans hB₁U)), hWc, Or.inr hWge⟩

/-- Power-of-two specialization of Fox–Sudakov Theorem 1.1:
For any integer `L ≥ 3`, `k ≥ 2`, `H` on `Fin k`, and `H`-free graph `G` on `U`:
every `m ≥ 2` with `m ≤ 2 ^ (-12 * L^2 * k) * |U|` is achieved by a subset `W ⊆ U` of size `m`
with edge density `≤ 2 ^ (-L)` or `≥ 1 - 2 ^ (-L)`. -/
private lemma fox_sudakov_rodl_dyadic (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (U : Finset V) (hfree : ¬ ∃ f : Fin k ↪ V, (∀ i, f i ∈ U) ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j)
    (L : ℕ) (hL : 3 ≤ L) (m : ℕ) (hm : 2 ≤ m)
    (hmU : (m : ℝ) ≤ ((2 : ℝ) ^ (12 * L ^ 2 * k))⁻¹ * (U.card : ℝ)) :
    ∃ W ⊆ U, W.card = m ∧
      ((twiceEdges G W : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ * (m : ℝ) * ((m : ℝ) - 1) ∨
       (1 - ((2 : ℝ) ^ L)⁻¹) * (m : ℝ) * ((m : ℝ) - 1) ≤ (twiceEdges G W : ℝ)) := by
  let ε : ℝ := ((2 : ℝ) ^ L)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmin_eq : min (min ε ε) (1 / 2) = ε := by
    rw [min_self, min_eq_left hε_le_half]
  -- `t = 4 * L` gives `(3/2)^(4*L) * ε² ≥ (81/16)^L / 4^L ≥ 1 ≥ 1/4`.
  have hprod : (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 * L) * ε * ε := by
    have hstep : (4 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ (4 * L) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 4) L
    have h4eq : (4 : ℝ) ^ L = (2 : ℝ) ^ L * (2 : ℝ) ^ L := by
      rw [← mul_pow]; norm_num
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 * L) * ε * ε := by
      dsimp only [ε]
      rw [mul_assoc, ← mul_inv, ← h4eq, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hstep
    linarith
  -- Compare `((2 : ℝ) ^ (12 * L^2 * k))⁻¹ ≤ ((ε / 4)^k / (4 * k^2)) ^ (4 * L)`.
  have hβ_ge : ((2 : ℝ) ^ (12 * L ^ 2 * k))⁻¹ ≤
      ((min (min ε ε) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ (4 * L) := by
    rw [hmin_eq]
    have h4k2 : 4 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * k) := by
      have hk_pow : ∀ n : ℕ, 2 ≤ n → 4 * n ^ 2 ≤ 2 ^ (3 * n) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n' hn' ih =>
          have h1 : 2 ^ (3 * (n' + 1)) = 8 * 2 ^ (3 * n') := by
            rw [show 3 * (n' + 1) = 3 * n' + 3 by omega, pow_add]; ring
          rw [h1]
          nlinarith
      exact_mod_cast hk_pow k hk
    have hbase : ((2 : ℝ) ^ ((L + 5) * k))⁻¹ ≤ (ε / 4) ^ k / (4 * (k : ℝ) ^ 2) := by
      have hε4 : ε / 4 = ((2 : ℝ) ^ (L + 2))⁻¹ := by
        dsimp only [ε]
        rw [div_eq_mul_inv, ← mul_inv, pow_add]; norm_num
      rw [hε4, inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv]
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      calc (2 : ℝ) ^ ((L + 2) * k) * (4 * (k : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ ((L + 2) * k) * (2 : ℝ) ^ (3 * k) := by gcongr
        _ = (2 : ℝ) ^ ((L + 5) * k) := by rw [← pow_add]; congr 1; ring
    have hexp_le : 4 * L * ((L + 5) * k) ≤ 12 * L ^ 2 * k := by
      have : L + 5 ≤ 3 * L := by omega
      calc 4 * L * ((L + 5) * k) ≤ 4 * L * ((3 * L) * k) := by gcongr
        _ = 12 * L ^ 2 * k := by ring
    calc ((2 : ℝ) ^ (12 * L ^ 2 * k))⁻¹
        ≤ ((2 : ℝ) ^ (4 * L * ((L + 5) * k)))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hexp_le
      _ = (((2 : ℝ) ^ ((L + 5) * k))⁻¹) ^ (4 * L) := by
          rw [inv_pow, ← pow_mul, mul_comm ((L + 5) * k) (4 * L)]
      _ ≤ ((ε / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ (4 * L) :=
          pow_le_pow_left₀ (by positivity) hbase (4 * L)
  have hmU' : (m : ℝ) ≤
      ((min (min ε ε) (1 / 2) / 4) ^ k / (4 * (k : ℝ) ^ 2)) ^ (4 * L) * (U.card : ℝ) :=
    hmU.trans (mul_le_mul_of_nonneg_right hβ_ge (Nat.cast_nonneg _))
  exact rodl_induction G hk H (4 * L) U ε ε m hfree hε_pos hε_pos hprod hm hmU'

end FoxSudakovRodl

/-! ## Section 5: Prömel–Rödl `c log n`-universality and Erdős Problem #1031 -/

section MainTheorems

/-- Elementary exponential growth bound: `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n' hn' ih =>
    have h1 : (n' + 1) ^ 2 = n' ^ 2 + 2 * n' + 1 := by ring
    have h2 : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ]; ring
    have h3 : 2 * n' + 1 ≤ n' ^ 2 := by nlinarith
    omega

/-- Elementary growth bound: `x ≤ 2 ^ (x / 4)`? Even simpler: `C * log n ≤ n ^ (1 / 4)`
for all sufficiently large `n`! Proved cleanly via `Real.log x ≤ x - 1`. -/
private lemma eventually_log_le_rpow (A : ℝ) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → A * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / 4 := by
  -- Use `Real.log y ≤ y` for `y = n^(1/8)`: `log n = 8 * log (n^(1/8)) ≤ 8 * n^(1/8)`.
  -- Then `A * log n + 1 ≤ 8 A * n^(1/8) + 1 ≤ n^(1/4) / 4` once `n^(1/8) ≥ 32 A + 4`.
  let M : ℕ := Nat.ceil ((32 * A + 4) ^ (8 : ℕ)) + 2
  refine ⟨M, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast (show 0 < n by omega)
  have hy_ge : 32 * A + 4 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (32 * A + 4) ^ (8 : ℕ) ≤ (n : ℝ) := by
      have hceil : (32 * A + 4) ^ (8 : ℕ) ≤ (Nat.ceil ((32 * A + 4) ^ (8 : ℕ)) : ℝ) := Nat.le_ceil _
      have hM : (Nat.ceil ((32 * A + 4) ^ (8 : ℕ)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil ((32 * A + 4) ^ (8 : ℕ)) ≤ n by omega)
      linarith
    have h2 : ((32 * A + 4) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ (1 / 8 : ℝ)) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ))]
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hsq : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hy_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  nlinarith

/-- **Prömel–Rödl (1999) / Fox–Sudakov (2008) Theorem:**
For every `C₁ > 0`, there exist `c₂ > 0` and `N₀ : ℕ` such that every graph `G` on `n ≥ N₀`
vertices containing no homogeneous subset (clique or independent set) of size `≥ C₁ * log n`
is `⌊c₂ * log n⌋₊`-universal (contains every graph on `⌊c₂ * log n⌋₊` vertices as an
induced subgraph). -/
theorem promel_rodl_universal (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ S : Finset (Fin n), IsHomogeneous G S → (S.card : ℝ) < C₁ * Real.log (n : ℝ)) →
        IsUniversal G (Nat.floor (c₂ * Real.log (n : ℝ))) := by
  -- Choose integer `L ≥ 4` such that `128 * L * C₁ ≤ 2 ^ L * Real.log 2`!
  -- Using `2^L ≥ L^2` for `L ≥ 4`, `2^L / L ≥ L`, so `L = max 4 (⌈128 * C₁ / log 2⌉ + 1)` works!
  let L : ℕ := max 4 (Nat.ceil (128 * C₁ / Real.log 2) + 1)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL3 : 3 ≤ L := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL_bound : 128 * (L : ℝ) * C₁ ≤ (2 : ℝ) ^ L * Real.log 2 := by
    have h1 : 128 * C₁ / Real.log 2 ≤ (L : ℝ) := by
      have hc : 128 * C₁ / Real.log 2 ≤ (Nat.ceil (128 * C₁ / Real.log 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (128 * C₁ / Real.log 2) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show Nat.ceil (128 * C₁ / Real.log 2) ≤ L by omega)
      linarith
    have h2 : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by exact_mod_cast sq_le_two_pow L hL4
    have h3 : 128 * C₁ ≤ (L : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  -- Set `c₂ = 1 / (24 * L^2 * Real.log 2)`.
  let c₂ : ℝ := 1 / (24 * (L : ℝ) ^ 2 * Real.log 2)
  have hc₂_pos : 0 < c₂ := by positivity
  -- Threshold `N₀` ensuring `k = ⌊c₂ log n⌋ ≥ 2`, `C₁ log n ≥ 2^L`, `C₁ log n ≥ 1`,
  -- `n^(1/2) ≥ 4`, and `C₁ log n + 1 ≤ n^(1/4) / 4`.
  obtain ⟨N₁, hN₁⟩ := eventually_log_le_rpow C₁ hC₁
  let B_log : ℝ := max (3 / c₂) (max ((2 : ℝ) ^ L / C₁) (1 / C₁))
  let N₀ : ℕ := max N₁ (max 16 (Nat.ceil (Real.exp B_log) + 2))
  refine ⟨c₂, hc₂_pos, N₀, fun n hn G _ hnoHom H => ?_⟩
  classical
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_ge : B_log ≤ Real.log (n : ℝ) := by
    have hexp_le : Real.exp B_log ≤ (n : ℝ) := by
      have hc : Real.exp B_log ≤ (Nat.ceil (Real.exp B_log) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp B_log) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp B_log) ≤ n by omega)
      linarith
    calc B_log = Real.log (Real.exp B_log) := (Real.log_exp B_log).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have : (0 : ℝ) < 3 / c₂ := by positivity
    exact lt_of_lt_of_le (this.trans_le (le_max_left _ _)) hlogn_ge
  let k := Nat.floor (c₂ * Real.log (n : ℝ))
  have hk2 : 2 ≤ k := by
    have h1 : 3 / c₂ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlogn_ge
    have h2 : (3 : ℝ) ≤ c₂ * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hc₂_pos).mp h1; linarith
    exact Nat.le_floor (by norm_num; linarith)
  -- Assume for contradiction that `G` has no induced copy of `H`!
  by_contra hfree
  have hfreeU : ¬ ∃ f : Fin k ↪ Fin n, (∀ i, f i ∈ (Finset.univ : Finset (Fin n))) ∧
      ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j := by
    rintro ⟨f, _, hfadj⟩
    exact hfree ⟨f, hfadj⟩
  -- Check `12 * L^2 * k * log 2 ≤ (1/2) * log n`, so `2^(12 L^2 k) ≤ n^(1/2)`.
  have h2pow_le : (2 : ℝ) ^ (12 * L ^ 2 * k) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hk_le : (k : ℝ) ≤ c₂ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hlog_cmp : ((12 * L ^ 2 * k : ℕ) : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      push_cast
      have : 12 * (L : ℝ) ^ 2 * c₂ * Real.log 2 = 1 / 2 := by
        dsimp only [c₂]; field_simp; ring
      nlinarith
    have hrw1 : (2 : ℝ) ^ (12 * L ^ 2 * k) = Real.exp (((12 * L ^ 2 * k : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hrw2 : (n : ℝ) ^ (1 / 2 : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hrw1, hrw2]
    exact Real.exp_le_exp.mpr hlog_cmp
  -- Choose `m = Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ))` (`≥ 4`, and `m ≤ 2^(-12 L^2 k) * n`).
  let m := Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ))
  have hsqrt_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hn16R (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hm2 : 2 ≤ m := Nat.le_floor (by linarith)
  have hm_ge_half : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (m : ℝ) := by
    have hlt : (n : ℝ) ^ (1 / 2 : ℝ) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 2 : ℝ))]
    linarith
  have hmU : (m : ℝ) ≤ ((2 : ℝ) ^ (12 * L ^ 2 * k))⁻¹ * ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (12 * L ^ 2 * k))⁻¹ * (n : ℝ) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (12 * L ^ 2 * k)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = (n : ℝ) := h2
    exact h1.trans h3
  -- Apply Fox–Sudakov dyadic Rödl theorem!
  obtain ⟨W, _, hWc, hWdens⟩ :=
    fox_sudakov_rodl_dyadic G hk2 H Finset.univ hfreeU L hL3 m hm2 hmU
  -- Now apply Erdős–Szemerédi to `W` with `ε = 2 ^ (-L) ≤ 1 / 8 ≤ 1 / 7` and `t = ⌈C₁ log n⌉`!
  let ε : ℝ := ((2 : ℝ) ^ L)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le7 : ε ≤ 1 / 7 := by
    dsimp only [ε]
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    calc (7 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL3
  let t := Nat.ceil (C₁ * Real.log (n : ℝ))
  have ht_ge_C1 : C₁ * Real.log (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_ge_inv : 1 / ε ≤ (t : ℝ) := by
    have h1 : (2 : ℝ) ^ L / C₁ ≤ Real.log (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogn_ge
    have h2 : (2 : ℝ) ^ L ≤ C₁ * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hC₁).mp h1; linarith
    have h3 : 1 / ε = (2 : ℝ) ^ L := by dsimp only [ε]; rw [one_div, inv_inv]
    linarith
  have ht_le_2C1 : (t : ℝ) ≤ 2 * C₁ * Real.log (n : ℝ) := by
    have h1 : 1 / C₁ ≤ Real.log (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogn_ge
    have h2 : (1 : ℝ) ≤ C₁ * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hC₁).mp h1; linarith
    have h3 : (t : ℝ) < C₁ * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Check `t * ε^(-16 ε t) ≤ |W| = m`!
  have hW_ge_ES : (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (W.card : ℝ) := by
    rw [hWc]
    -- Show `ε^(-16 ε t) ≤ n^(1/4)`:
    -- `log(ε^(-16 ε t)) = 16 ε t * L log 2 ≤ 16 * 2^(-L) * (2 C₁ log n) * L log 2 = (32 L C₁ log 2 / 2^L) log n ≤ (1/4) log n`!
    have hexp_bound : ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hε_pos, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      have hlogε : Real.log ε = -((L : ℝ) * Real.log 2) := by
        dsimp only [ε]; rw [Real.log_inv, Real.log_pow]
      rw [hlogε]
      have h1 : -((L : ℝ) * Real.log 2) * (-(16 : ℝ) * ε * (t : ℝ)) =
          16 * (L : ℝ) * Real.log 2 * ε * (t : ℝ) := by ring
      rw [h1]
      -- Since `128 L C₁ ≤ 2^L log 2` and `log 2 < 1`, we have `32 L C₁ log 2 ≤ (1/4) * 2^L`!
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have h32 : 32 * (L : ℝ) * C₁ * Real.log 2 ≤ (2 : ℝ) ^ L / 4 := by
        have h1' : 128 * (L : ℝ) * C₁ * Real.log 2 ≤ (2 : ℝ) ^ L * Real.log 2 * Real.log 2 := by
          nlinarith
        have h2' : Real.log 2 * Real.log 2 ≤ 1 := by nlinarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) L]
      have hstep : 16 * (L : ℝ) * Real.log 2 * ε * (t : ℝ) ≤
          (32 * (L : ℝ) * C₁ * Real.log 2 * ε) * Real.log (n : ℝ) := by
        have : 16 * (L : ℝ) * Real.log 2 * ε * (t : ℝ) ≤
            16 * (L : ℝ) * Real.log 2 * ε * (2 * C₁ * Real.log (n : ℝ)) := by
          gcongr
        linarith
      have hcoeff : 32 * (L : ℝ) * C₁ * Real.log 2 * ε ≤ 1 / 4 := by
        dsimp only [ε]
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      calc 16 * (L : ℝ) * Real.log 2 * ε * (t : ℝ)
          ≤ (32 * (L : ℝ) * C₁ * Real.log 2 * ε) * Real.log (n : ℝ) := hstep
        _ ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by gcongr
        _ = Real.log (n : ℝ) * (1 / 4 : ℝ) := by ring
    -- Show `t ≤ n^(1/4) / 2` via `hN₁`.
    have ht_le_quarter : (t : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have h1 := hN₁ n hnN1
      have h2 : (t : ℝ) ≤ C₁ * Real.log (n : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      linarith [Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)]
    have hmul_quarter : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ))
        ≤ ((n : ℝ) ^ (1 / 4 : ℝ) / 2) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul ht_le_quarter hexp_bound (by positivity) (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by rw [div_mul_eq_mul_div, hmul_quarter]
      _ ≤ (m : ℝ) := hm_ge_half
  have hWdens' : (twiceEdges G W : ℝ) ≤ ε * (W.card : ℝ) * ((W.card : ℝ) - 1) ∨
      (1 - ε) * (W.card : ℝ) * ((W.card : ℝ) - 1) ≤ (twiceEdges G W : ℝ) := by
    simpa [hWc, ε] using hWdens
  obtain ⟨X, _, hXc, hXhom⟩ := erdos_szemeredi_hom G W ε hε_pos hε_le7 t ht_ge_inv hWdens' hW_ge_ES
  have hlt := hnoHom X hXhom
  rw [hXc] at hlt
  linarith

/-- The 2-regular cycle graph `C_m` on `Fin m` (`m ≥ 4`). -/
private def cycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance cycleGraphDecidableRel (m : ℕ) : DecidableRel (cycleGraph m).Adj :=
  fun i j => by unfold cycleGraph; dsimp; infer_instance

private lemma cycleGraph_deg (m : ℕ) (hm : 4 ≤ m) (i : Fin m) :
    (Finset.univ.filter ((cycleGraph m).Adj i)).card = 2 := by
  let next : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne_np : next ≠ prev := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [next, prev] at hv
    -- `(i + 1) % m = (i + m - 1) % m` implies `2 ≡ 0 (mod m)`, impossible for `m ≥ 4`.
    have hi : i.1 < m := i.2
    have h1 : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i.1 + 1 = m := by omega
        rw [this, Nat.mod_self]
    have h2 : (i.1 + m - 1) % m = if i.1 = 0 then m - 1 else i.1 - 1 := by
      split_ifs with hz
      · rw [hz, zero_add, Nat.mod_eq_of_lt (by omega)]
      · have : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv
    split_ifs at hv <;> omega
  have hset : Finset.univ.filter ((cycleGraph m).Adj i) = {next, prev} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hi : i.1 < m := i.2
    have hj : j.1 < m := j.2
    have hnext_val : next.1 = (i.1 + 1) % m := rfl
    have hprev_val : prev.1 = (i.1 + m - 1) % m := rfl
    have hprev_cases : prev.1 = if i.1 = 0 then m - 1 else i.1 - 1 := by
      rw [hprev_val]
      split_ifs with hz
      · rw [hz, zero_add, Nat.mod_eq_of_lt (by omega)]
      · have : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev_succ : (prev.1 + 1) % m = i.1 := by
      rw [hprev_cases]
      split_ifs with hz
      · rw [hz, show m - 1 + 1 = m by omega, Nat.mod_self]
      · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]
    constructor
    · rintro ⟨_, _, h1 | h2⟩
      · left; exact Fin.ext h1.symm
      · right
        apply Fin.ext
        rw [hprev_cases]
        by_cases hj1 : j.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hj1] at h2
          split_ifs with hz <;> omega
        · have hjm : j.1 + 1 = m := by omega
          rw [hjm, Nat.mod_self] at h2
          split_ifs with hz <;> omega
    · rintro (rfl | rfl)
      · refine ⟨Finset.mem_univ _, ?_, Or.inl rfl⟩
        intro heq
        have hv := congrArg Fin.val heq
        rw [hnext_val] at hv
        by_cases h1 : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have : i.1 + 1 = m := by omega
          rw [this, Nat.mod_self] at hv; omega
      · refine ⟨Finset.mem_univ _, ?_, Or.inr hprev_succ⟩
        intro heq
        have hv := congrArg Fin.val heq
        rw [hprev_cases] at hv
        split_ifs at hv <;> omega
  rw [hset, Finset.card_pair hne_np]

/-- **Erdős Problem #1031 (JSP-000857) — Natural Logarithm Form:**
There exist `c > 0` and `N₀ : ℕ` such that every graph `G` on `n ≥ N₀` vertices with no
homogeneous (empty or complete) subset of size `≥ 10 * Real.log n` contains an induced
non-trivial regular subgraph on at least `c * Real.log n` vertices. -/
theorem erdos_1031 :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ S : Finset (Fin n), IsHomogeneous G S → (S.card : ℝ) < 10 * Real.log (n : ℝ)) →
        ∃ S : Finset (Fin n), c * Real.log (n : ℝ) ≤ (S.card : ℝ) ∧ IsNonTrivialRegular G S := by
  obtain ⟨c₂, hc₂_pos, N₁, hPR⟩ := promel_rodl_universal 10 (by norm_num)
  let N₀ : ℕ := max N₁ (Nat.ceil (Real.exp (8 / c₂)) + 2)
  refine ⟨c₂ / 2, by positivity, N₀, fun n hn G _ hnoHom => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hlog_ge : 8 / c₂ ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (8 / c₂) ≤ (n : ℝ) := by
      have hc : Real.exp (8 / c₂) ≤ (Nat.ceil (Real.exp (8 / c₂)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp (8 / c₂)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (8 / c₂)) ≤ n by omega)
      linarith
    calc 8 / c₂ = Real.log (Real.exp (8 / c₂)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hc₂log_ge8 : 8 ≤ c₂ * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hc₂_pos).mp hlog_ge; linarith
  let m := Nat.floor (c₂ * Real.log (n : ℝ))
  have hm4 : 4 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_ge : (c₂ / 2) * Real.log (n : ℝ) ≤ (m : ℝ) := by
    have hlt : c₂ * Real.log (n : ℝ) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one (c₂ * Real.log (n : ℝ))]
    linarith
  have huniv := hPR n hn1 G hnoHom
  obtain ⟨f, hfadj⟩ := huniv (cycleGraph m)
  let S : Finset (Fin n) := Finset.univ.map f
  have hScard : S.card = m := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨S, by rw [hScard]; exact hm_ge, 2, by norm_num, by omega, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  have hbij : S.filter (G.Adj (f i)) = (Finset.univ.filter ((cycleGraph m).Adj i)).map f := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hadj⟩
      exact ⟨j, (hfadj i j).mp hadj, rfl⟩
    · rintro ⟨j, hadj, rfl⟩
      exact ⟨⟨j, rfl⟩, (hfadj i j).mpr hadj⟩
  rw [hbij, Finset.card_map]
  exact cycleGraph_deg m hm4 i

/-- **Erdős Problem #1031 (JSP-000857) — Base-2 Logarithm Form:**
Identical statement using `Real.logb 2 n` in place of `Real.log n`. -/
theorem erdos_1031_log2 :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ S : Finset (Fin n), IsHomogeneous G S → (S.card : ℝ) < 10 * Real.logb 2 (n : ℝ)) →
        ∃ S : Finset (Fin n), c * Real.logb 2 (n : ℝ) ≤ (S.card : ℝ) ∧ IsNonTrivialRegular G S := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c₂, hc₂_pos, N₁, hPR⟩ := promel_rodl_universal (10 / Real.log 2) (by positivity)
  let N₀ : ℕ := max N₁ (Nat.ceil (Real.exp (8 / c₂)) + 2)
  refine ⟨(c₂ / 2) * Real.log 2, by positivity, N₀, fun n hn G _ hnoHom => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnoHom' : ∀ S : Finset (Fin n), IsHomogeneous G S →
      (S.card : ℝ) < (10 / Real.log 2) * Real.log (n : ℝ) := by
    intro S hS
    have := hnoHom S hS
    rw [Real.logb] at this
    linarith [show (10 / Real.log 2) * Real.log (n : ℝ) = 10 * (Real.log (n : ℝ) / Real.log 2) by ring]
  have hlog_ge : 8 / c₂ ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (8 / c₂) ≤ (n : ℝ) := by
      have hc : Real.exp (8 / c₂) ≤ (Nat.ceil (Real.exp (8 / c₂)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp (8 / c₂)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (8 / c₂)) ≤ n by omega)
      linarith
    calc 8 / c₂ = Real.log (Real.exp (8 / c₂)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hc₂log_ge8 : 8 ≤ c₂ * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hc₂_pos).mp hlog_ge; linarith
  let m := Nat.floor (c₂ * Real.log (n : ℝ))
  have hm4 : 4 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_ge : ((c₂ / 2) * Real.log 2) * Real.logb 2 (n : ℝ) ≤ (m : ℝ) := by
    rw [Real.logb]
    have heq : (c₂ / 2) * Real.log 2 * (Real.log (n : ℝ) / Real.log 2) = (c₂ / 2) * Real.log (n : ℝ) := by
      field_simp
    rw [heq]
    have hlt : c₂ * Real.log (n : ℝ) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one (c₂ * Real.log (n : ℝ))]
    linarith
  have huniv := hPR n hn1 G hnoHom'
  obtain ⟨f, hfadj⟩ := huniv (cycleGraph m)
  let S : Finset (Fin n) := Finset.univ.map f
  have hScard : S.card = m := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨S, by rw [hScard]; exact hm_ge, 2, by norm_num, by omega, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  have hbij : S.filter (G.Adj (f i)) = (Finset.univ.filter ((cycleGraph m).Adj i)).map f := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hadj⟩
      exact ⟨j, (hfadj i j).mp hadj, rfl⟩
    · rintro ⟨j, hadj, rfl⟩
      exact ⟨⟨j, rfl⟩, (hfadj i j).mpr hadj⟩
  rw [hbij, Finset.card_map]
  exact cycleGraph_deg m hm4 i

end MainTheorems

end JSP000857
