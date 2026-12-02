/-
Clean-room Lean 4 formalization of Erdős Problem #546 (JSP-000437):
Benny Sudakov (2011), "A conjecture of Erdős on graph Ramsey numbers",
Advances in Mathematics 227 (2011), 601–609 (arXiv:1002.0095).

Catalog entry: TheJustinSunPrize/awards `problems/catalog-0401-0500.md#JSP-000437`.
Statement (Erdős #546, [Er84b], [Su11]):
  There exists an absolute constant C > 0 such that for every graph G with m ≥ 1 edges
  and no isolated vertices, the 2-color Ramsey number satisfies R(G) ≤ 2 ^ (C * √m).

We prove every ingredient cleanly and deterministically from Mathlib:
1. Monochromatic pair lemma (Erdős–Szekeres / Sudakov Lemma 2.2) in exact integer form.
2. Sparse monochromatic pair lemma (Erdős–Szemerédi / Sudakov Lemma 2.3).
3. Deterministic bounded-degree sparse-pair lemma (Graham–Rödl–Ruciński / Sudakov Lemma 2.4).
4. Iterative sparse-set extraction (Fox–Sudakov Corollary 3.4 / Sudakov Lemma 2.5 & Cor. 2.6).
5. Sudakov's amplification step (Lemma 3.1) parametrized by integer doubling `a_i = 5 * 2^i`.
6. Main theorem `erdos_546` (`R(G) ≤ 2 ^ (C * √m)` for all graphs `G` without isolated vertices).
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset BigOperators

namespace JSP000437

/-! ## Public definitions -/

/-- `H` contains a (not necessarily induced) copy of `G`. -/
def HasCopy {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, ∀ u v : W, G.Adj u v → H.Adj (f u) (f v)

/-- `G` has no isolated vertices. -/
def HasNoIsolatedVertices {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ v : W, ∃ w : W, G.Adj v w

/-- `H` restricted to `U` contains a copy of `G`. -/
private def HasCopyIn {V W : Type*} (H : SimpleGraph V) (U : Finset V) (G : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, (∀ w : W, f w ∈ U) ∧ ∀ u v : W, G.Adj u v → H.Adj (f u) (f v)

/-! ## Section 1: Graph counting helpers and monochromatic pairs -/

section BasicGraph

variable {V : Type*} [DecidableEq V]

private def twiceEdges (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ :=
  ∑ v ∈ U, (U.filter (H.Adj v)).card

private def crossEdges (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (H.Adj a)).card

omit [DecidableEq V] in
private lemma crossEdges_symm (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    crossEdges H A B = crossEdges H B A := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases h : H.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ H.Adj b a := fun hb => h hb.symm
    simp [h, h']

omit [DecidableEq V] in
private lemma twiceEdges_le_sq (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    twiceEdges H U ≤ U.card * U.card := by
  unfold twiceEdges
  calc ∑ v ∈ U, (U.filter (H.Adj v)).card
      ≤ ∑ _v ∈ U, U.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
    _ = U.card * U.card := by rw [Finset.sum_const, smul_eq_mul]

private lemma twiceEdges_union_disjoint (H : SimpleGraph V) [DecidableRel H.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    twiceEdges H (A ∪ B) = twiceEdges H A + twiceEdges H B + 2 * crossEdges H A B := by
  unfold twiceEdges crossEdges
  rw [Finset.sum_union hAB]
  have hA : ∑ v ∈ A, ((A ∪ B).filter (H.Adj v)).card =
      ∑ v ∈ A, (A.filter (H.Adj v)).card + ∑ v ∈ A, (B.filter (H.Adj v)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hAB))]
  have hB : ∑ v ∈ B, ((A ∪ B).filter (H.Adj v)).card =
      ∑ v ∈ B, (A.filter (H.Adj v)).card + ∑ v ∈ B, (B.filter (H.Adj v)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hAB))]
  have hsym : ∑ v ∈ B, (A.filter (H.Adj v)).card = ∑ v ∈ A, (B.filter (H.Adj v)).card :=
    crossEdges_symm H B A
  omega

private lemma twiceEdges_erase (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) {v : V} (hv : v ∈ U) :
    twiceEdges H U = twiceEdges H (U.erase v) + 2 * (U.filter (H.Adj v)).card := by
  have hdisj : Disjoint (U.erase v) {v} := by simp
  have hunion : U.erase v ∪ {v} = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨_, hx⟩ | rfl) <;> assumption
    · intro hx; by_cases hxv : x = v
      · exact Or.inr hxv
      · exact Or.inl ⟨hxv, hx⟩
  have h := twiceEdges_union_disjoint H hdisj
  rw [hunion] at h
  have hsing : twiceEdges H ({v} : Finset V) = 0 := by unfold twiceEdges; simp
  have hcross : crossEdges H (U.erase v) {v} = (U.filter (H.Adj v)).card := by
    rw [crossEdges_symm]; unfold crossEdges; simp only [Finset.sum_singleton]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hw⟩, hvw⟩ => ⟨hw, hvw⟩,
           fun ⟨hw, hvw⟩ => ⟨⟨fun h => H.loopless.irrefl v (h ▸ hvw), hw⟩, hvw⟩⟩
  omega

/-- `twiceEdges` over a disjoint `biUnion` splits into internal edges plus pairwise cross edges. -/
private lemma twiceEdges_biUnion_disjoint {ι : Type*} [DecidableEq ι]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (I : Finset ι) (W : ι → Finset V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j)) :
    twiceEdges H (I.biUnion W) =
      ∑ i ∈ I, twiceEdges H (W i) +
      ∑ i ∈ I, ∑ j ∈ I.erase i, crossEdges H (W i) (W j) := by
  induction I using Finset.induction_on with
  | empty => simp [twiceEdges]
  | insert a s ha ih =>
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j) :=
      fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdisj_a : Disjoint (W a) (s.biUnion W) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Finset.biUnion_insert, twiceEdges_union_disjoint H hdisj_a, ih hdisj_s]
    have hcross_a : crossEdges H (W a) (s.biUnion W) = ∑ i ∈ s, crossEdges H (W a) (W i) := by
      unfold crossEdges
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i hi j hj hij
      exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_s i hi j hj hij))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, crossEdges H (W i) (W j) =
        ∑ i ∈ s, crossEdges H (W i) (W a) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, crossEdges H (W i) (W j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxs⟩
        · rintro (rfl | ⟨hxi, hxs⟩)
          · exact ⟨hia, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxs⟩
      rw [her, Finset.sum_insert (fun h => ha (Finset.mem_erase.mp h).2)]
    have hsym : ∑ i ∈ s, crossEdges H (W i) (W a) = ∑ i ∈ s, crossEdges H (W a) (W i) :=
      Finset.sum_congr rfl (fun i _ => crossEdges_symm H (W i) (W a))
    rw [hsplit, hsym, hcross_a]
    omega

/-- Averaging `crossEdges H X Y` over all `s`-element subsets `Y ⊆ B`:
if `crossEdges H X B ≤ ε * |X| * |B|` and `1 ≤ s ≤ |B|`, there is `Y ⊆ B` of size `s`
with `crossEdges H X Y ≤ ε * |X| * s`. -/
private lemma exists_subset_crossEdges_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (X B : Finset V) (s : ℕ) (hs : 1 ≤ s) (hsB : s ≤ B.card) (ε : ℝ)
    (hcross : (crossEdges H X B : ℝ) ≤ ε * (X.card : ℝ) * (B.card : ℝ)) :
    ∃ Y ⊆ B, Y.card = s ∧ (crossEdges H X Y : ℝ) ≤ ε * (X.card : ℝ) * (s : ℝ) := by
  have hsum : ∑ Y ∈ B.powersetCard s, crossEdges H X Y =
      (B.card - 1).choose (s - 1) * crossEdges H X B := by
    have hY : ∀ Y ∈ B.powersetCard s,
        crossEdges H X Y = ∑ b ∈ B, if b ∈ Y then (X.filter (H.Adj b)).card else 0 := by
      intro Y hYmem
      have hYB : Y ⊆ B := (Finset.mem_powersetCard.mp hYmem).1
      rw [crossEdges_symm]
      unfold crossEdges
      rw [← Finset.sum_subset hYB]
      · refine Finset.sum_congr rfl (fun b hb => by simp [hb])
      · intro b _ hbY; simp [hbY]
    rw [Finset.sum_congr rfl hY, Finset.sum_comm]
    have hinner : ∀ b ∈ B,
        ∑ Y ∈ B.powersetCard s, (if b ∈ Y then (X.filter (H.Adj b)).card else 0) =
        (B.card - 1).choose (s - 1) * (X.filter (H.Adj b)).card := by
      intro b hb
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      -- Count `Y ∈ B.powersetCard s` containing `b`: bijection `Y ↦ Y.erase b` onto `(B.erase b).powersetCard (s - 1)`.
      have hcard : ((B.powersetCard s).filter (fun Y => b ∈ Y)).card =
          ((B.erase b).powersetCard (s - 1)).card := by
        refine Finset.card_bij (fun Y _ => Y.erase b) ?_ ?_ ?_
        · intro Y hY
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hY ⊢
          exact ⟨Finset.erase_subset_erase b hY.1.1, by rw [Finset.card_erase_of_mem hY.2, hY.1.2]⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          simp only [Finset.mem_filter] at hY₁ hY₂
          ext x
          by_cases hxb : x = b
          · subst hxb; simp [hY₁.2, hY₂.2]
          · have := Finset.ext_iff.mp heq x
            simpa [Finset.mem_erase, hxb] using this
        · intro Z hZ
          rw [Finset.mem_powersetCard] at hZ
          have hbZ : b ∉ Z := fun h => (Finset.mem_erase.mp (hZ.1 h)).1 rfl
          refine ⟨insert b Z, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hb (hZ.1.trans (Finset.erase_subset b B)), ?_⟩,
              Finset.mem_insert_self b Z⟩
            rw [Finset.card_insert_of_notMem hbZ, hZ.2]; omega
          · rw [Finset.erase_insert hbZ]
      rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem hb]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    exact (crossEdges_symm H X B).symm
  by_contra hnone
  push Not at hnone
  have hne : (B.powersetCard s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
    omega
  have hlt : (B.card.choose s : ℝ) * (ε * (X.card : ℝ) * (s : ℝ)) <
      ((B.card - 1).choose (s - 1) : ℝ) * (crossEdges H X B : ℝ) := by
    have h1 : ∑ _Y ∈ B.powersetCard s, (ε * (X.card : ℝ) * (s : ℝ)) <
        ∑ Y ∈ B.powersetCard s, (crossEdges H X Y : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne (fun Y hY => ?_)
      obtain ⟨hYB, hYc⟩ := Finset.mem_powersetCard.mp hY
      exact hnone Y hYB hYc
    have h2 : ∑ Y ∈ B.powersetCard s, (crossEdges H X Y : ℝ) =
        ((B.card - 1).choose (s - 1) : ℝ) * (crossEdges H X B : ℝ) := by exact_mod_cast hsum
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, h2] at h1
    exact h1
  have hidNat : B.card.choose s * s = (B.card - 1).choose (s - 1) * B.card := by
    obtain ⟨n', hn'⟩ : ∃ n', B.card = n' + 1 := ⟨B.card - 1, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [hn', hs']
    simpa [Nat.add_sub_cancel, mul_comm] using (Nat.add_one_mul_choose_eq n' s').symm
  have hidR : (B.card.choose s : ℝ) * (s : ℝ) =
      ((B.card - 1).choose (s - 1) : ℝ) * (B.card : ℝ) := by exact_mod_cast hidNat
  have hle : ((B.card - 1).choose (s - 1) : ℝ) * (crossEdges H X B : ℝ) ≤
      (B.card.choose s : ℝ) * (ε * (X.card : ℝ) * (s : ℝ)) := by
    calc ((B.card - 1).choose (s - 1) : ℝ) * (crossEdges H X B : ℝ)
        ≤ ((B.card - 1).choose (s - 1) : ℝ) * (ε * (X.card : ℝ) * (B.card : ℝ)) := by gcongr
      _ = ε * (X.card : ℝ) * (((B.card - 1).choose (s - 1) : ℝ) * (B.card : ℝ)) := by ring
      _ = ε * (X.card : ℝ) * ((B.card.choose s : ℝ) * (s : ℝ)) := by rw [← hidR]
      _ = (B.card.choose s : ℝ) * (ε * (X.card : ℝ) * (s : ℝ)) := by ring
  linarith

/-- A red or blue monochromatic pair `(X, Y)` inside `U`. -/
private def IsRedMonoPair (H : SimpleGraph V) (U X Y : Finset V) : Prop :=
  X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ X ∪ Y, x ≠ y → H.Adj x y

private def IsBlueMonoPair (H : SimpleGraph V) (U X Y : Finset V) : Prop :=
  X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ X ∪ Y, x ≠ y → ¬ H.Adj x y

/-- Exact integer monochromatic pair lemma (Sudakov Lemma 2.2):
If `(k + ℓ).choose k * m ≤ U.card` with `1 ≤ m`, then `U` contains a monochromatic pair
`(X, Y)` with `m ≤ Y.card` that is either red with `|X| = k` or blue with `|X| = ℓ`. -/
private lemma monochromatic_pair_nat (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ s k ℓ : ℕ, k + ℓ = s →
    ∀ (U : Finset V) (m : ℕ), 1 ≤ m → (k + ℓ).choose k * m ≤ U.card →
    ∃ X Y : Finset V, m ≤ Y.card ∧
      ((X.card = k ∧ IsRedMonoPair H U X Y) ∨ (X.card = ℓ ∧ IsBlueMonoPair H U X Y)) := by
  intro s
  induction s with
  | zero =>
    intro k ℓ hkl U m _ hU
    have hk : k = 0 := by omega
    subst hk
    exact ⟨∅, U, by simpa using hU, Or.inl ⟨rfl, Finset.empty_subset U, Subset.refl U,
      Finset.disjoint_empty_left U, by simp⟩⟩
  | succ s ih =>
    intro k ℓ hkl U m hm hU
    cases k with
    | zero =>
      exact ⟨∅, U, by simpa using hU, Or.inl ⟨rfl, Finset.empty_subset U, Subset.refl U,
        Finset.disjoint_empty_left U, by simp⟩⟩
    | succ k' =>
      cases ℓ with
      | zero =>
        exact ⟨∅, U, by simpa using hU, Or.inr ⟨rfl, Finset.empty_subset U, Subset.refl U,
          Finset.disjoint_empty_left U, by simp⟩⟩
      | succ ℓ' =>
        have hpascal : (k' + 1 + (ℓ' + 1)).choose (k' + 1) =
            (k' + (ℓ' + 1)).choose k' + (k' + 1 + ℓ').choose (k' + 1) := by
          have h1 : k' + 1 + (ℓ' + 1) = (k' + ℓ' + 1) + 1 := by omega
          have h2 : k' + (ℓ' + 1) = k' + ℓ' + 1 := by omega
          have h3 : k' + 1 + ℓ' = k' + ℓ' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpos1 : 1 ≤ (k' + (ℓ' + 1)).choose k' * m :=
          Nat.mul_pos (Nat.choose_pos (by omega)) hm
        have hU_pos : 0 < U.card := by rw [hpascal, add_mul] at hU; omega
        obtain ⟨v, hvU⟩ := Finset.card_pos.mp hU_pos
        let N_R := (U.erase v).filter (H.Adj v)
        let N_B := (U.erase v).filter (fun w => ¬ H.Adj v w)
        have hsplit : N_R.card + N_B.card = U.card - 1 := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hvU]
        rw [hpascal, add_mul] at hU
        by_cases hR : (k' + (ℓ' + 1)).choose k' * m ≤ N_R.card
        · obtain ⟨X, Y, hYm, hcol⟩ := ih k' (ℓ' + 1) (by omega) N_R m hm hR
          have hNRU : N_R ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          rcases hcol with ⟨hXc, hXR, hYR, hXY, hXadj⟩ | ⟨hXc, hXR, hYR, hXY, hXnon⟩
          · have hvX : v ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hXR h)).1).1 rfl
            have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hYR h)).1).1 rfl
            refine ⟨insert v X, Y, hYm, Or.inl ⟨by rw [Finset.card_insert_of_notMem hvX, hXc],
              Finset.insert_subset hvU (hXR.trans hNRU), hYR.trans hNRU,
              Finset.disjoint_insert_left.mpr ⟨hvY, hXY⟩, ?_⟩⟩
            intro x hx y hy hxy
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
          · exact ⟨X, Y, hYm, Or.inr ⟨hXc, hXR.trans hNRU, hYR.trans hNRU, hXY, hXnon⟩⟩
        · have hB : (k' + 1 + ℓ').choose (k' + 1) * m ≤ N_B.card := by omega
          obtain ⟨X, Y, hYm, hcol⟩ := ih (k' + 1) ℓ' (by omega) N_B m hm hB
          have hNBU : N_B ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          rcases hcol with ⟨hXc, hXB, hYB, hXY, hXadj⟩ | ⟨hXc, hXB, hYB, hXY, hXnon⟩
          · exact ⟨X, Y, hYm, Or.inl ⟨hXc, hXB.trans hNBU, hYB.trans hNBU, hXY, hXadj⟩⟩
          · have hvX : v ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hXB h)).1).1 rfl
            have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hYB h)).1).1 rfl
            refine ⟨insert v X, Y, hYm, Or.inr ⟨by rw [Finset.card_insert_of_notMem hvX, hXc],
              Finset.insert_subset hvU (hXB.trans hNBU), hYB.trans hNBU,
              Finset.disjoint_insert_left.mpr ⟨hvY, hXY⟩, ?_⟩⟩
            intro x hx y hy hxy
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
      calc (1 + x) ^ a ≤ (Real.exp x) ^ a := by gcongr; linarith [Real.add_one_le_exp x]
        _ = Real.exp ((a : ℝ) * x) := (Real.exp_nat_mul x a).symm
        _ = Real.exp (x * (a : ℝ)) := by ring_nf
    have h1 : (a.choose b : ℝ) * x ^ b ≤ Real.exp (x * (a : ℝ)) := hterm.trans hexp
    have hxb : 0 < x ^ b := pow_pos hx b
    rw [inv_pow]
    have h2 : (a.choose b : ℝ) ≤ Real.exp (x * (a : ℝ)) / x ^ b := (le_div_iff₀ hxb).mpr h1
    linarith [div_eq_inv_mul (Real.exp (x * (a : ℝ))) (x ^ b)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; positivity

private lemma greedy_degree_prune (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (ε : ℝ) (hε : 0 < ε)
    (hedge : (twiceEdges H U : ℝ) ≤ ε * (U.card : ℝ) ^ 2) :
    ∃ S ⊆ U, (U.card : ℝ) / 2 ≤ (S.card : ℝ) ∧
      ∀ v ∈ S, ((S.filter (H.Adj v)).card : ℝ) < ε * (U.card : ℝ) := by
  have haux : ∀ k : ℕ, ∀ S ⊆ U, S.card = k →
      2 * ((U.card : ℝ) - (S.card : ℝ)) * (ε * (U.card : ℝ)) + (twiceEdges H S : ℝ) ≤
        (twiceEdges H U : ℝ) →
      ∃ T ⊆ S, (U.card : ℝ) / 2 ≤ (T.card : ℝ) ∧
        ∀ v ∈ T, ((T.filter (H.Adj v)).card : ℝ) < ε * (U.card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S _ hSc hinv
      refine ⟨S, Subset.refl S, ?_, by simp [Finset.card_eq_zero.mp hSc]⟩
      rw [hSc, Nat.cast_zero, sub_zero] at hinv
      have hnonneg : (0 : ℝ) ≤ (twiceEdges H S : ℝ) := Nat.cast_nonneg _
      have hU0 : (U.card : ℝ) = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < (U.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
        have : 2 * ε * (U.card : ℝ) ^ 2 ≤ ε * (U.card : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hpos]
      rw [hSc, Nat.cast_zero, hU0]; norm_num
    | succ k' ih =>
      intro S hSU hSc hinv
      by_cases hall : ∀ v ∈ S, ((S.filter (H.Adj v)).card : ℝ) < ε * (U.card : ℝ)
      · refine ⟨S, Subset.refl S, ?_, hall⟩
        have hnonneg : (0 : ℝ) ≤ (twiceEdges H S : ℝ) := Nat.cast_nonneg _
        by_cases hU0 : U.card = 0
        · rw [hU0, Nat.cast_zero]
          have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _; linarith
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
        have hS'card : S'.card = k' := by rw [Finset.card_erase_of_mem hvS, hSc]; omega
        have hdrop : (twiceEdges H S : ℝ) =
            (twiceEdges H S' : ℝ) + 2 * ((S.filter (H.Adj v)).card : ℝ) := by
          exact_mod_cast twiceEdges_erase H S hvS
        have hcardR : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
          rw [hS'card, hSc]; push_cast; ring
        have hinv' : 2 * ((U.card : ℝ) - (S'.card : ℝ)) * (ε * (U.card : ℝ)) +
            (twiceEdges H S' : ℝ) ≤ (twiceEdges H U : ℝ) := by
          rw [hcardR]; nlinarith [hdrop, hvdeg]
        obtain ⟨T, hTS', hTcard, hTdeg⟩ := ih S' (hS'sub.trans hSU) hS'card hinv'
        exact ⟨T, hTS'.trans hS'sub, hTcard, hTdeg⟩
  exact haux U.card U (Subset.refl U) rfl (by simp)

/-! ## Section 2: Sparse monochromatic pair lemma (Sudakov Lemma 2.3) -/

/-- Helper bound: `((t + ℓ).choose t : ℝ) ≤ ε ^ (-8 * ε * t)` when `ℓ ≤ 7 * ε * t`, `0 < ε ≤ 1/7`, `1 ≤ ε * t`. -/
private lemma choose_add_le_rpow (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 7)
    (t ℓ : ℕ) (hεt : 1 ≤ ε * (t : ℝ)) (hℓ_le : (ℓ : ℝ) ≤ 7 * ε * (t : ℝ)) :
    ((t + ℓ).choose t : ℝ) ≤ ε ^ (-(8 : ℝ) * ε * (t : ℝ)) := by
  have hεinv_ge7 : (7 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε_pos]; linarith
  rw [show (t + ℓ).choose t = (t + ℓ).choose ℓ by rw [Nat.choose_symm_add]]
  have h1 := choose_le_inv_pow_mul_exp (t + ℓ) ℓ (show (0 : ℝ) < 7 * ε by positivity)
  have hinv_ge1 : 1 ≤ (7 * ε)⁻¹ := by rw [one_le_inv₀ (by positivity)]; linarith
  have hpow_le : (7 * ε)⁻¹ ^ ℓ ≤ (7 * ε)⁻¹ ^ (7 * ε * (t : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 hℓ_le
  have hexp_le : Real.exp (7 * ε * ((t + ℓ : ℕ) : ℝ)) ≤ (Real.exp 2) ^ (7 * ε * (t : ℝ)) := by
    rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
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
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]
      calc Real.exp 1 * Real.exp 1 < 2.72 * 2.72 :=
            mul_lt_mul'' he1 he1 (le_of_lt (Real.exp_pos 1)) (le_of_lt (Real.exp_pos 1))
        _ < 7.4 := by norm_num
    have hbase : Real.exp 2 / 7 ≤ 1.06 := by linarith [he2]
    calc (Real.exp 2 / 7) ^ (7 : ℝ) ≤ (1.06 : ℝ) ^ (7 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ ≤ 7 := by norm_num
  have hfactor : (Real.exp 2 / 7) ^ (7 * ε * (t : ℝ)) ≤ ε ^ (-(1 : ℝ) * ε * (t : ℝ)) := by
    rw [show 7 * ε * (t : ℝ) = (7 : ℝ) * (ε * (t : ℝ)) by ring, Real.rpow_mul (by positivity)]
    calc ((Real.exp 2 / 7) ^ (7 : ℝ)) ^ (ε * (t : ℝ))
        ≤ (7 : ℝ) ^ (ε * (t : ℝ)) := Real.rpow_le_rpow (by positivity) he2_7 (by positivity)
      _ ≤ (ε⁻¹) ^ (ε * (t : ℝ)) := Real.rpow_le_rpow (by norm_num) hεinv_ge7 (by positivity)
      _ = ε ^ (-(1 : ℝ) * ε * (t : ℝ)) := by
          rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]; congr 1; ring
  calc ((t + ℓ).choose ℓ : ℝ)
      ≤ (7 * ε)⁻¹ ^ ℓ * Real.exp (7 * ε * ((t + ℓ : ℕ) : ℝ)) := h1
    _ ≤ (7 * ε)⁻¹ ^ (7 * ε * (t : ℝ)) * (Real.exp 2) ^ (7 * ε * (t : ℝ)) :=
        mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
    _ = (Real.exp 2 / 7) ^ (7 * ε * (t : ℝ)) * ε ^ (-(7 : ℝ) * ε * (t : ℝ)) := hcomb
    _ ≤ ε ^ (-(1 : ℝ) * ε * (t : ℝ)) * ε ^ (-(7 : ℝ) * ε * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor (le_of_lt (Real.rpow_pos_of_pos hε_pos _))
    _ = ε ^ (-(8 : ℝ) * ε * (t : ℝ)) := by rw [← Real.rpow_add hε_pos]; congr 1; ring

/-- Sudakov Lemma 2.3 (with exponent `16`):
If `0 < ε ≤ 1/7`, `1/ε ≤ t`, `twiceEdges H U ≤ ε * |U|^2`, and `t * ε^(-16 ε t) ≤ |U|`,
then `U` contains a monochromatic pair `(X, Y)` (red or blue) with `t ≤ |X|` and
`ε^(16 ε t) * |U| ≤ |Y|`. -/
private lemma sparse_monochromatic_pair (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 7)
    (t : ℕ) (ht : 1 / ε ≤ (t : ℝ))
    (hedge : (twiceEdges H U : ℝ) ≤ ε * (U.card : ℝ) ^ 2)
    (hU : (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (U.card : ℝ)) :
    ∃ X Y : Finset V, t ≤ X.card ∧ ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ) ≤ (Y.card : ℝ) ∧
      (IsRedMonoPair H U X Y ∨ IsBlueMonoPair H U X Y) := by
  have hεt : 1 ≤ ε * (t : ℝ) := by have := (div_le_iff₀ hε_pos).mp ht; linarith
  have ht_ge7 : 7 ≤ t := by
    have : (7 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
    exact_mod_cast (this.trans ht)
  have hεinv_ge7 : (7 : ℝ) ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε_pos]; linarith
  have hN_ge_84t : 84 * (t : ℝ) ≤ (U.card : ℝ) := by
    have hpow : (343 : ℝ) ≤ ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
      have h1 : (7 : ℝ) ^ (3 : ℝ) ≤ (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) := by
        calc (7 : ℝ) ^ (3 : ℝ) ≤ (ε⁻¹) ^ (3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hεinv_ge7 (by norm_num)
          _ ≤ (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (ε⁻¹) ^ ((16 : ℝ) * ε * (t : ℝ)) = ε ^ (-(16 : ℝ) * ε * (t : ℝ)) := by
        rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]; congr 1; ring
      have h343 : (7 : ℝ) ^ (3 : ℝ) = 343 := by norm_num
      linarith
    nlinarith
  obtain ⟨S, hSU, hScard, hSdeg⟩ := greedy_degree_prune H U ε hε_pos hedge
  let blueCliques := S.powerset.filter (fun B => B.card ≤ 2 * t ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
  have hbc_ne : blueCliques.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), Nat.zero_le _, by simp⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image blueCliques Finset.card hbc_ne
  have hBS : B ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hBmem).1
  have hB_le_2t : B.card ≤ 2 * t := (Finset.mem_filter.mp hBmem).2.1
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := (Finset.mem_filter.mp hBmem).2.2
  let bad := (S \ B).filter (fun w => 3 * ε * (B.card : ℝ) ≤ ((B.filter (H.Adj w)).card : ℝ))
  let S' := (S \ B) \ bad
  have hbad_le : (bad.card : ℝ) ≤ (U.card : ℝ) / 3 := by
    by_cases hB0 : B.card = 0
    · exfalso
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
        exact H.loopless.irrefl v
      have := hBmax {v} hv_mem
      rw [Finset.card_singleton, hB0] at this; omega
    · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
      have hsum_lo : (bad.card : ℝ) * (3 * ε * (B.card : ℝ)) ≤ (crossEdges H bad B : ℝ) := by
        unfold crossEdges; push_cast
        calc (bad.card : ℝ) * (3 * ε * (B.card : ℝ))
            = ∑ _w ∈ bad, (3 * ε * (B.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ bad, ((B.filter (H.Adj w)).card : ℝ) :=
              Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
      have hsum_hi : (crossEdges H bad B : ℝ) ≤ (B.card : ℝ) * (ε * (U.card : ℝ)) := by
        rw [crossEdges_symm]; unfold crossEdges; push_cast
        calc ∑ b ∈ B, ((bad.filter (H.Adj b)).card : ℝ)
            ≤ ∑ b ∈ B, ((S.filter (H.Adj b)).card : ℝ) := by
              refine Finset.sum_le_sum (fun b _ => ?_)
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
                ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
          _ ≤ ∑ _b ∈ B, (ε * (U.card : ℝ)) :=
              Finset.sum_le_sum (fun b hb => le_of_lt (hSdeg b (hBS hb)))
          _ = (B.card : ℝ) * (ε * (U.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmul : (bad.card : ℝ) * (3 * ε * (B.card : ℝ)) ≤
          ((U.card : ℝ) / 3) * (3 * ε * (B.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
  have hS'_card : (U.card : ℝ) / 7 ≤ (S'.card : ℝ) := by
    have h1 : (S'.card : ℝ) = ((S \ B).card : ℝ) - (bad.card : ℝ) := by
      have hsub : bad ⊆ S \ B := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h2 : ((S \ B).card : ℝ) = (S.card : ℝ) - (B.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hBS, Nat.cast_sub (Finset.card_le_card hBS)]
    have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
    linarith
  let r := Nat.floor (3 * ε * (B.card : ℝ))
  have hr_le : (r : ℝ) ≤ 3 * ε * (B.card : ℝ) := Nat.floor_le (by positivity)
  have hr_le_B : r ≤ B.card := by
    have : (r : ℝ) ≤ (B.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hcover : ∀ w ∈ S', ∃ R ∈ B.powersetCard r, B.filter (H.Adj w) ⊆ R := by
    intro w hw
    have hwSB : w ∈ S \ B := (Finset.mem_sdiff.mp hw).1
    have hwnbad : w ∉ bad := (Finset.mem_sdiff.mp hw).2
    have hlt : ((B.filter (H.Adj w)).card : ℝ) < 3 * ε * (B.card : ℝ) := by
      by_contra hge; push Not at hge
      exact hwnbad (Finset.mem_filter.mpr ⟨hwSB, hge⟩)
    have hle_r : (B.filter (H.Adj w)).card ≤ r := Nat.le_floor (le_of_lt hlt)
    have hrem : r - (B.filter (H.Adj w)).card ≤ (B \ B.filter (H.Adj w)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    refine ⟨B.filter (H.Adj w) ∪ E, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_left⟩
    · exact Finset.union_subset (Finset.filter_subset _ _) (hEsub.trans Finset.sdiff_subset)
    · have hdisj : Disjoint (B.filter (H.Adj w)) E :=
        Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  let SR : Finset V → Finset V := fun R => S'.filter (fun w => B.filter (H.Adj w) ⊆ R)
  have hpow_ne : (B.powersetCard r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]; omega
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
    have h2 : ∑ R' ∈ B.powersetCard r, (SR R').card ≤ (B.powersetCard r).card * (SR R).card := by
      calc ∑ R' ∈ B.powersetCard r, (SR R').card
          ≤ ∑ _R' ∈ B.powersetCard r, (SR R).card := Finset.sum_le_sum (fun R' hR' => hRmax R' hR')
        _ = (B.powersetCard r).card * (SR R).card := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.card_powersetCard] at h2
    exact_mod_cast h1.trans h2
  have hchoose_B : (B.card.choose r : ℝ) ≤ ε ^ (-(3 : ℝ) * ε * (B.card : ℝ)) := by
    have h1 := choose_le_inv_pow_mul_exp B.card r (show (0 : ℝ) < 3 * ε by positivity)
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
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_right₀ _ (ne_of_gt hε_pos)]
      linarith
    calc (B.card.choose r : ℝ)
        ≤ (3 * ε)⁻¹ ^ r * Real.exp (3 * ε * (B.card : ℝ)) := h1
      _ ≤ (3 * ε)⁻¹ ^ (3 * ε * (B.card : ℝ)) * Real.exp (3 * ε * (B.card : ℝ)) := by gcongr
      _ = (Real.exp 1 / (3 * ε)) ^ (3 * ε * (B.card : ℝ)) := by rw [hexp_eq, hcomb]
      _ ≤ (ε⁻¹) ^ (3 * ε * (B.card : ℝ)) := Real.rpow_le_rpow (by positivity) he3 (by positivity)
      _ = ε ^ (-(3 : ℝ) * ε * (B.card : ℝ)) := by
          rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]; congr 1; ring
  have hR_le : (B.card.choose r : ℝ) ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) := by
    have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
    exact hchoose_B.trans (Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by nlinarith))
  have hSRU : SR R ⊆ U :=
    (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hSU))
  have hBR_disj_SR : Disjoint (B \ R) (SR R) := by
    rw [Finset.disjoint_left]
    intro x hxBR hxSR
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxBR).1
    have hxS' : x ∈ S' := (Finset.mem_filter.mp hxSR).1
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxS').1).2 hxB
  by_cases hBfull : B.card = 2 * t
  · -- Case 1: `|B| = 2t`. Take `X = B \ R`, `Y = SR R` -> blue monochromatic pair!
    refine ⟨B \ R, SR R, ?_, ?_, Or.inr ⟨Finset.sdiff_subset.trans (hBS.trans hSU), hSRU,
      hBR_disj_SR, ?_⟩⟩
    · rw [Finset.card_sdiff_of_subset hRB, hRcard, hBfull]
      have : (r : ℝ) ≤ (t : ℝ) := by
        have hB2tR : (B.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hBfull
        nlinarith
      have : r ≤ t := by exact_mod_cast this
      omega
    · -- `|SR R| ≥ (|U| / 7) / C(|B|, r) ≥ (|U| / 7) * ε^{6 ε t} ≥ ε^{16 ε t} * |U|`.
      have hch_pos : (0 : ℝ) < (B.card.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_le_B)
      have hε10 : 7 * ε ^ ((10 : ℝ) * ε * (t : ℝ)) ≤ 1 := by
        have h1 : ε ^ ((10 : ℝ) * ε * (t : ℝ)) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by linarith)
        rw [Real.rpow_one] at h1; linarith
      have h1 : (B.card.choose r : ℝ) * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)) ≤
          (U.card : ℝ) / 7 := by
        calc (B.card.choose r : ℝ) * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ))
            ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)) := by
              gcongr
          _ = (ε ^ (-(6 : ℝ) * ε * (t : ℝ)) * ε ^ ((16 : ℝ) * ε * (t : ℝ))) * (U.card : ℝ) := by ring
          _ = ε ^ ((10 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ) := by
              rw [← Real.rpow_add hε_pos]; congr 2; ring
          _ ≤ (1 / 7) * (U.card : ℝ) := by
              have : ε ^ ((10 : ℝ) * ε * (t : ℝ)) ≤ 1 / 7 := by linarith
              gcongr
          _ = (U.card : ℝ) / 7 := by ring
      have h2 : (B.card.choose r : ℝ) * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)) ≤
          (B.card.choose r : ℝ) * ((SR R).card : ℝ) := h1.trans (hS'_card.trans hSR_pigeon)
      exact le_of_mul_le_mul_left h2 hch_pos
    · intro x hx y hy _
      simp only [Finset.mem_union] at hy
      rcases hy with hyBR | hySR
      · exact hB_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hyBR).1
      · intro hadj
        have hsub := (Finset.mem_filter.mp hySR).2
        have hxR : x ∈ R := hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hadj.symm⟩)
        exact (Finset.mem_sdiff.mp hx).2 hxR
  · -- Case 2: `|B| < 2t`. No blue clique of size `r + 1` in `SR R`.
    have hno_blue : ∀ Q ⊆ SR R, Q.card = r + 1 → ¬ (∀ x ∈ Q, ∀ y ∈ Q, ¬ H.Adj x y) := by
      intro Q hQSR hQcard hQindep
      let B' := (B \ R) ∪ Q
      have hdisj : Disjoint (B \ R) Q := Finset.disjoint_of_subset_right hQSR hBR_disj_SR
      have hB'card : B'.card = B.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hRB, hRcard, hQcard]; omega
      have hB'S : B' ⊆ S := Finset.union_subset (Finset.sdiff_subset.trans hBS)
        (hQSR.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
      have hB'indep : ∀ x ∈ B', ∀ y ∈ B', ¬ H.Adj x y := by
        intro x hx y hy
        simp only [B', Finset.mem_union] at hx hy
        rcases hx with hxBR | hxQ <;> rcases hy with hyBR | hyQ
        · exact hB_indep x (Finset.mem_sdiff.mp hxBR).1 y (Finset.mem_sdiff.mp hyBR).1
        · intro hadj
          have hsub := (Finset.mem_filter.mp (hQSR hyQ)).2
          exact (Finset.mem_sdiff.mp hxBR).2
            (hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxBR).1, hadj.symm⟩))
        · intro hadj
          have hsub := (Finset.mem_filter.mp (hQSR hxQ)).2
          exact (Finset.mem_sdiff.mp hyBR).2
            (hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyBR).1, hadj⟩))
        · exact hQindep x hxQ y hyQ
      have := hBmax B' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'S, by omega, hB'indep⟩)
      omega
    let ℓ := r + 1
    let mY := Nat.ceil (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ))
    have hmY_ge_t : (t : ℝ) ≤ ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ) := by
      have hmul : ε ^ ((16 : ℝ) * ε * (t : ℝ)) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) = 1 := by
        rw [← Real.rpow_add hε_pos]; simp
      calc (t : ℝ) = ε ^ ((16 : ℝ) * ε * (t : ℝ)) * ((t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ))) := by
            rw [← mul_assoc, mul_comm (ε ^ _) (t : ℝ), mul_assoc, hmul, mul_one]
        _ ≤ ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ) := by gcongr
    have hmY_pos : 1 ≤ mY := by
      have ht7R : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge7
      have : (1 : ℝ) ≤ (mY : ℝ) := (by linarith : (1 : ℝ) ≤ ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)).trans
        (Nat.le_ceil _)
      exact_mod_cast this
    have hmY_le_2 : (mY : ℝ) ≤ 2 * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)) := by
      have ht7R : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge7
      have hlt : (mY : ℝ) < ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hℓ_le : (ℓ : ℝ) ≤ 7 * ε * (t : ℝ) := by
      have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
      have : (r : ℝ) ≤ 6 * ε * (t : ℝ) := by nlinarith
      dsimp only [ℓ]; push_cast; linarith
    have hchoose_tl : ((t + ℓ).choose t : ℝ) ≤ ε ^ (-(8 : ℝ) * ε * (t : ℝ)) :=
      choose_add_le_rpow ε hε_pos hε_le t ℓ hεt hℓ_le
    have hSR_ge : (t + ℓ).choose t * mY ≤ (SR R).card := by
      have hε2 : 2 * ε ^ ((2 : ℝ) * ε * (t : ℝ)) ≤ 1 / 7 := by
        have h1 : ε ^ ((2 : ℝ) * ε * (t : ℝ)) ≤ ε ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by linarith)
        have h2 : ε ^ (2 : ℝ) ≤ (1 / 7 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hε_pos) hε_le (by norm_num)
        have h49 : (1 / 7 : ℝ) ^ (2 : ℝ) = 1 / 49 := by norm_num
        linarith
      have hprod : (B.card.choose r : ℝ) * (((t + ℓ).choose t : ℝ) * (mY : ℝ)) ≤ (U.card : ℝ) / 7 := by
        have hchoose_B_t : (B.card.choose r : ℝ) ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) := by
          have hB2tR : (B.card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hB_le_2t
          exact hchoose_B.trans (Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by nlinarith))
        have hprod1 : ((t + ℓ).choose t : ℝ) * (mY : ℝ) ≤
            ε ^ (-(8 : ℝ) * ε * (t : ℝ)) * (2 * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ))) :=
          mul_le_mul hchoose_tl hmY_le_2 (Nat.cast_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hε_pos _))
        have hprod2 : (B.card.choose r : ℝ) * (((t + ℓ).choose t : ℝ) * (mY : ℝ)) ≤
            ε ^ (-(6 : ℝ) * ε * (t : ℝ)) *
              (ε ^ (-(8 : ℝ) * ε * (t : ℝ)) * (2 * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)))) :=
          mul_le_mul hchoose_B_t hprod1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_of_lt (Real.rpow_pos_of_pos hε_pos _))
        calc (B.card.choose r : ℝ) * (((t + ℓ).choose t : ℝ) * (mY : ℝ))
            ≤ ε ^ (-(6 : ℝ) * ε * (t : ℝ)) *
              (ε ^ (-(8 : ℝ) * ε * (t : ℝ)) * (2 * (ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (U.card : ℝ)))) := hprod2
          _ = 2 * ((ε ^ (-(6 : ℝ) * ε * (t : ℝ)) * ε ^ (-(8 : ℝ) * ε * (t : ℝ))) *
                ε ^ ((16 : ℝ) * ε * (t : ℝ))) * (U.card : ℝ) := by ring
          _ = (2 * ε ^ ((2 : ℝ) * ε * (t : ℝ))) * (U.card : ℝ) := by
              rw [← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]; congr 3; ring
          _ ≤ (1 / 7) * (U.card : ℝ) := mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg _)
          _ = (U.card : ℝ) / 7 := by ring
      have hfin : (B.card.choose r : ℝ) * (((t + ℓ).choose t : ℝ) * (mY : ℝ)) ≤
          (B.card.choose r : ℝ) * ((SR R).card : ℝ) := hprod.trans (hS'_card.trans hSR_pigeon)
      have hch_pos : (0 : ℝ) < (B.card.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_le_B)
      exact_mod_cast le_of_mul_le_mul_left hfin hch_pos
    obtain ⟨X, Y, hYmY, hcol⟩ := monochromatic_pair_nat H (t + ℓ) t ℓ rfl (SR R) mY hmY_pos hSR_ge
    rcases hcol with ⟨hXc, hXR, hYR, hXY, hXadj⟩ | ⟨hXc, hXR, hYR, _, hXnon⟩
    · refine ⟨X, Y, by omega, (Nat.le_ceil _).trans (by exact_mod_cast hYmY),
        Or.inl ⟨hXR.trans hSRU, hYR.trans hSRU, hXY, hXadj⟩⟩
    · exfalso
      refine hno_blue X hXR hXc (fun x hx y hy => ?_)
      by_cases hxy : x = y
      · subst hxy; exact H.loopless.irrefl x
      · exact hXnon x hx y (Finset.mem_union_left Y hy) hxy

/-! ## Section 3: Bounded-degree sparse-pair lemma (Sudakov Lemma 2.4) -/

/-- Deterministic Graham–Rödl–Ruciński Lemma 2 (Sudakov Lemma 2.4):
Let `G` on `Fin n` (`n ≥ 1`) have max degree `≤ Δ` (`Δ ≥ 1`), `0 < ε ≤ 1/2`, and
`ρ = (ε / 2)^Δ / (2 * (Δ + 1))`. If `H` on `U` contains no copy of `G` and
`4 * (Δ + 1) * (ε / 2)⁻¹^Δ * n ≤ |U|`, then there exist disjoint `X, Y ⊆ U` with
`|X| = |Y| ≥ ρ * |U|` and `crossEdges H X Y ≤ ε * |X| * |Y|`. -/
private lemma bounded_deg_sparse_pair (H : SimpleGraph V) [DecidableRel H.Adj]
    {n Δ : ℕ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmaxdeg : ∀ i : Fin n, (Finset.univ.filter (G.Adj i)).card ≤ Δ)
    (U : Finset V) (hfree : ¬ HasCopyIn H U G)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hU_big : 4 * ((Δ : ℝ) + 1) * (ε / 2)⁻¹ ^ Δ * (n : ℝ) ≤ (U.card : ℝ)) :
    ∃ X Y : Finset V, X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧
      X.card = Y.card ∧
      ((ε / 2) ^ Δ / (2 * ((Δ : ℝ) + 1))) * (U.card : ℝ) ≤ (X.card : ℝ) ∧
      (crossEdges H X Y : ℝ) ≤ ε * (X.card : ℝ) * (Y.card : ℝ) := by
  let ε' := ε / 2
  let ρ := ε' ^ Δ / (2 * ((Δ : ℝ) + 1))
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / 4 := by dsimp only [ε']; linarith
  have hρ_pos : 0 < ρ := by positivity
  -- Key lower bound: `2 * n ≤ 2 * ρ * |U|` (in fact `2 * n ≤ ρ * |U|`, since `4(Δ+1)(ε')^{-Δ} n ≤ |U|`
  -- gives `ρ * |U| ≥ 2 * n`).
  have hρU_ge : 2 * (n : ℝ) ≤ ρ * (U.card : ℝ) := by
    have h1 : 4 * ((Δ : ℝ) + 1) * (n : ℝ) ≤ ε' ^ Δ * (U.card : ℝ) := by
      have hmul : ε' ^ Δ * (4 * ((Δ : ℝ) + 1) * ε'⁻¹ ^ Δ * (n : ℝ)) =
          4 * ((Δ : ℝ) + 1) * (n : ℝ) := by
        rw [show ε' ^ Δ * (4 * ((Δ : ℝ) + 1) * ε'⁻¹ ^ Δ * (n : ℝ)) =
          (ε' ^ Δ * ε'⁻¹ ^ Δ) * (4 * ((Δ : ℝ) + 1) * (n : ℝ)) by ring,
          ← mul_pow, mul_inv_cancel₀ (ne_of_gt hε'_pos), one_pow, one_mul]
      calc 4 * ((Δ : ℝ) + 1) * (n : ℝ)
          = ε' ^ Δ * (4 * ((Δ : ℝ) + 1) * ε'⁻¹ ^ Δ * (n : ℝ)) := hmul.symm
        _ ≤ ε' ^ Δ * (U.card : ℝ) := by gcongr
    dsimp only [ρ]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- Number of earlier neighbors of `j` among `{0, ..., r - 1}`.
  let prevDeg : ℕ → Fin n → ℕ :=
    fun r j => (Finset.univ.filter (fun i : Fin n => i.1 < r ∧ G.Adj i j)).card
  have hprevDeg_le : ∀ r j, prevDeg r j ≤ Δ := by
    intro r j
    calc prevDeg r j ≤ (Finset.univ.filter (G.Adj j)).card := by
          refine Finset.card_le_card (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2.symm
      _ ≤ Δ := hmaxdeg j
  by_contra hnoPair
  -- Inductively embed `0, ..., r - 1` into `U`, maintaining candidate pools `W j` for `j ≥ r`.
  have hbuild : ∀ r : ℕ, ∀ (hr : r ≤ n),
      ∃ (emb : Fin r → V) (W : Fin n → Finset V),
        Function.Injective emb ∧
        (∀ i : Fin r, emb i ∈ U) ∧
        (∀ i j : Fin r, G.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ → H.Adj (emb i) (emb j)) ∧
        (∀ j : Fin n, r ≤ j.1 → W j ⊆ U ∧ ε' ^ (prevDeg r j) * (U.card : ℝ) ≤ ((W j).card : ℝ) ∧
          ∀ i : Fin r, G.Adj ⟨i.1, by omega⟩ j → ∀ w ∈ W j, H.Adj (emb i) w) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i => Fin.elim0 i, fun _ => U, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, ?_⟩
      intro j _
      have h0 : prevDeg 0 j = 0 := by simp [prevDeg]
      rw [h0, pow_zero, one_mul]
      exact ⟨Subset.refl U, le_refl _, fun i => Fin.elim0 i⟩
    | succ r' ih =>
      intro hr
      obtain ⟨emb, W, hinj, hembU, hembAdj, hW⟩ := ih (by omega)
      let i0 : Fin n := ⟨r', by omega⟩
      have hWi0 := hW i0 (le_refl r')
      let used : Finset V := Finset.univ.image emb
      have hused_card : used.card ≤ r' := by
        calc used.card ≤ (Finset.univ : Finset (Fin r')).card := Finset.card_image_le
          _ = r' := Fintype.card_fin r'
      let avail : Finset V := W i0 \ used
      -- Future neighbors of `i0` in `G`.
      let F := Finset.univ.filter (fun j : Fin n => r' + 1 ≤ j.1 ∧ G.Adj i0 j)
      have hF_card : F.card ≤ Δ := by
        calc F.card ≤ (Finset.univ.filter (G.Adj i0)).card := by
              refine Finset.card_le_card (fun j hj => ?_)
              rw [Finset.mem_filter] at hj ⊢
              exact ⟨Finset.mem_univ j, hj.2.2⟩
          _ ≤ Δ := hmaxdeg i0
      -- Lower bound `|avail| ≥ 2 * Δ * ρ * |U|`:
      have havail_ge : 2 * (Δ : ℝ) * ρ * (U.card : ℝ) ≤ (avail.card : ℝ) := by
        have h1 : ε' ^ Δ * (U.card : ℝ) ≤ ((W i0).card : ℝ) := by
          have hpow : ε' ^ Δ ≤ ε' ^ (prevDeg r' i0) :=
            pow_le_pow_of_le_one (le_of_lt hε'_pos) (by linarith) (hprevDeg_le r' i0)
          exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hWi0.2.1
        have h2 : (W i0).card ≤ avail.card + used.card := by
          have : W i0 ⊆ avail ∪ used := by intro x hx; by_cases hxu : x ∈ used <;> simp [avail, hx, hxu]
          exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h2R : ((W i0).card : ℝ) ≤ (avail.card : ℝ) + (used.card : ℝ) := by exact_mod_cast h2
        have husedR : (used.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hused_card (by omega))
        have hdiff : ε' ^ Δ * (U.card : ℝ) - (n : ℝ) ≥ 2 * (Δ : ℝ) * ρ * (U.card : ℝ) := by
          have hrew : ε' ^ Δ * (U.card : ℝ) = 2 * ((Δ : ℝ) + 1) * ρ * (U.card : ℝ) := by
            dsimp only [ρ]; field_simp
          nlinarith [hρU_ge]
        linarith
      by_cases hgood : ∃ v ∈ avail, ∀ j ∈ F, ε' * ((W j).card : ℝ) ≤ (((W j).filter (H.Adj v)).card : ℝ)
      · obtain ⟨v, hvavail, hvgood⟩ := hgood
        have hvW : v ∈ W i0 := (Finset.mem_sdiff.mp hvavail).1
        have hvnotused : v ∉ used := (Finset.mem_sdiff.mp hvavail).2
        let emb' : Fin (r' + 1) → V := Fin.snoc emb v
        let W' : Fin n → Finset V := fun j =>
          if r' + 1 ≤ j.1 ∧ G.Adj i0 j then (W j).filter (H.Adj v) else W j
        refine ⟨emb', W', ?_, ?_, ?_, ?_⟩
        · intro a b
          refine Fin.lastCases ?_ ?_ a
          · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
            exfalso
            simp only [emb', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact hvnotused (Finset.mem_image.mpr ⟨b', Finset.mem_univ b', hab.symm⟩)
          · intro a'
            refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
            · exfalso
              simp only [emb', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact hvnotused (Finset.mem_image.mpr ⟨a', Finset.mem_univ a', hab⟩)
            · simp only [emb', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hinj hab)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [emb'] using hWi0.1 hvW
          · intro j; simpa [emb'] using hembU j
        · intro a b
          refine Fin.lastCases ?_ ?_ a
          · refine Fin.lastCases (fun hadj => absurd hadj (G.loopless.irrefl _)) (fun b' hadj => ?_) b
            simp only [emb', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hadj ⊢
            exact (hWi0.2.2 b' hadj.symm v hvW).symm
          · intro a'
            refine Fin.lastCases (fun hadj => ?_) (fun b' hadj => ?_) b
            · simp only [emb', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hadj ⊢
              exact hWi0.2.2 a' hadj v hvW
            · simp only [emb', Fin.snoc_castSucc, Fin.val_castSucc] at hadj ⊢
              exact hembAdj a' b' hadj
        · intro j hj
          have hWj := hW j (by omega)
          by_cases hadj : G.Adj i0 j
          · have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hadj⟩
            have hW'j : W' j = (W j).filter (H.Adj v) := by simp only [W', hj, hadj, and_self, ↓reduceIte]
            have hprev_succ : prevDeg (r' + 1) j = prevDeg r' j + 1 := by
              dsimp only [prevDeg]
              have hset : Finset.univ.filter (fun i : Fin n => i.1 < r' + 1 ∧ G.Adj i j) =
                  insert i0 (Finset.univ.filter (fun i : Fin n => i.1 < r' ∧ G.Adj i j)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hlt, hiadj⟩
                  by_cases heq : i.1 = r'
                  · left; exact Fin.ext heq
                  · right; exact ⟨by omega, hiadj⟩
                · rintro (rfl | ⟨hlt, hiadj⟩)
                  · exact ⟨by dsimp [i0]; omega, hadj⟩
                  · exact ⟨by omega, hiadj⟩
              rw [hset, Finset.card_insert_of_notMem]
              simp [i0]
            refine ⟨(hW'j ▸ Finset.filter_subset _ _).trans hWj.1, ?_, ?_⟩
            · rw [hW'j, hprev_succ, pow_succ]
              have h1 : ε' ^ prevDeg r' j * ε' * (U.card : ℝ) =
                  ε' * (ε' ^ prevDeg r' j * (U.card : ℝ)) := by ring
              rw [h1]
              exact (mul_le_mul_of_nonneg_left hWj.2.1 (le_of_lt hε'_pos)).trans (hvgood j hjF)
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · intro _ w hw
                rw [hW'j] at hw
                simp only [emb', Fin.snoc_last]; exact (Finset.mem_filter.mp hw).2
              · intro i' hiadj w hw
                rw [hW'j] at hw
                simp only [emb', Fin.snoc_castSucc, Fin.val_castSucc] at hiadj ⊢
                exact hWj.2.2 i' hiadj w (Finset.mem_filter.mp hw).1
          · have hW'j : W' j = W j := by simp only [W', hadj, and_false, ↓reduceIte]
            have hprev_eq : prevDeg (r' + 1) j = prevDeg r' j := by
              dsimp only [prevDeg]
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hiadj⟩
                refine ⟨?_, hiadj⟩
                by_contra hge
                have hi0 : i = i0 := Fin.ext (by dsimp [i0]; omega)
                exact hadj (hi0 ▸ hiadj)
              · rintro ⟨hlt, hiadj⟩; exact ⟨by omega, hiadj⟩
            refine ⟨hW'j ▸ hWj.1, by rw [hW'j, hprev_eq]; exact hWj.2.1, ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · intro hiadj _ _
              exact absurd hiadj hadj
            · intro i' hiadj w hw
              rw [hW'j] at hw
              simp only [emb', Fin.snoc_castSucc, Fin.val_castSucc] at hiadj ⊢
              exact hWj.2.2 i' hiadj w hw
      · -- No good vertex in `avail`: pigeonhole over `F` produces disjoint `(X, Y)` with `d(X, Y) ≤ ε`!
        exfalso
        push Not at hgood
        let badFor : Fin n → Finset V :=
          fun j => avail.filter (fun v => (((W j).filter (H.Adj v)).card : ℝ) < ε' * ((W j).card : ℝ))
        have hcov : avail ⊆ F.biUnion badFor := by
          intro v hv
          obtain ⟨j, hjF, hlt⟩ := hgood v hv
          exact Finset.mem_biUnion.mpr ⟨j, hjF, Finset.mem_filter.mpr ⟨hv, hlt⟩⟩
        have havail_pos : 0 < avail.card := by
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hΔ1R : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have : (0 : ℝ) < (avail.card : ℝ) := by nlinarith
          exact_mod_cast this
        have hF_ne : F.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : avail.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp (by simpa [hemp] using hcov))
          omega
        obtain ⟨j, hjF, hjmax⟩ := Finset.exists_max_image F (fun j => (badFor j).card) hF_ne
        have hj_ge : r' + 1 ≤ j.1 := (Finset.mem_filter.mp hjF).2.1
        have hWj := hW j (by omega)
        let A := badFor j
        have hA_card : 2 * ρ * (U.card : ℝ) ≤ (A.card : ℝ) := by
          have hnat : avail.card ≤ Δ * A.card := by
            calc avail.card ≤ ∑ j' ∈ F, (badFor j').card :=
                  (Finset.card_le_card hcov).trans Finset.card_biUnion_le
              _ ≤ ∑ _j' ∈ F, A.card := Finset.sum_le_sum (fun j' hj' => hjmax j' hj')
              _ = F.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ Δ * A.card := Nat.mul_le_mul_right _ hF_card
          have hR : (avail.card : ℝ) ≤ (Δ : ℝ) * (A.card : ℝ) := by exact_mod_cast hnat
          have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
          nlinarith
        have hWj_card : 4 * ρ * (U.card : ℝ) ≤ ((W j).card : ℝ) := by
          have hpow : ε' ^ Δ ≤ ε' ^ (prevDeg r' j) :=
            pow_le_pow_of_le_one (le_of_lt hε'_pos) (by linarith) (hprevDeg_le r' j)
          have h1 : ε' ^ Δ * (U.card : ℝ) ≤ ((W j).card : ℝ) :=
            (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hWj.2.1
          have h2 : 4 * ρ * (U.card : ℝ) ≤ ε' ^ Δ * (U.card : ℝ) := by
            have hrew : ε' ^ Δ * (U.card : ℝ) = 2 * ((Δ : ℝ) + 1) * ρ * (U.card : ℝ) := by
              dsimp only [ρ]; field_simp
            have hΔ1R : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
            nlinarith [mul_nonneg (le_of_lt hρ_pos) (Nat.cast_nonneg (α := ℝ) U.card)]
          linarith
        -- Choose `s = Nat.ceil (ρ * |U|)` (`1 ≤ s ≤ 2 * ρ * |U| ≤ |A|` and `2 * s ≤ 4 * ρ * |U| ≤ |W j|`).
        let s := Nat.ceil (ρ * (U.card : ℝ))
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hs_pos : 1 ≤ s := by
          have : (1 : ℝ) ≤ (s : ℝ) := (by linarith : (1 : ℝ) ≤ ρ * (U.card : ℝ)).trans (Nat.le_ceil _)
          exact_mod_cast this
        have hs_le_2ρ : (s : ℝ) ≤ 2 * ρ * (U.card : ℝ) := by
          have hlt : (s : ℝ) < ρ * (U.card : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith
        have hs_le_A : s ≤ A.card := by exact_mod_cast (hs_le_2ρ.trans hA_card)
        obtain ⟨X, hXA, hXcard⟩ := Finset.exists_subset_card_eq hs_le_A
        let B0 := W j \ X
        have hB0_half : ((W j).card : ℝ) / 2 ≤ (B0.card : ℝ) := by
          have h1 : (W j).card ≤ B0.card + X.card := by
            have : W j ⊆ B0 ∪ X := by intro x hx; by_cases hxX : x ∈ X <;> simp [B0, hx, hxX]
            exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
          have h1R : ((W j).card : ℝ) ≤ (B0.card : ℝ) + (X.card : ℝ) := by exact_mod_cast h1
          have hXle : (X.card : ℝ) ≤ ((W j).card : ℝ) / 2 := by rw [hXcard]; linarith
          linarith
        have hs_le_B0 : s ≤ B0.card := by
          have : (s : ℝ) ≤ (B0.card : ℝ) := by linarith
          exact_mod_cast this
        have hcross_B0 : (crossEdges H X B0 : ℝ) ≤ ε * (X.card : ℝ) * (B0.card : ℝ) := by
          have h1 : (crossEdges H X B0 : ℝ) ≤ (crossEdges H X (W j) : ℝ) := by
            unfold crossEdges; push_cast
            refine Finset.sum_le_sum (fun x _ => ?_)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have h2 : (crossEdges H X (W j) : ℝ) ≤ ε' * (X.card : ℝ) * ((W j).card : ℝ) := by
            unfold crossEdges; push_cast
            calc ∑ x ∈ X, (((W j).filter (H.Adj x)).card : ℝ)
                ≤ ∑ _x ∈ X, (ε' * ((W j).card : ℝ)) :=
                  Finset.sum_le_sum (fun x hx => le_of_lt (Finset.mem_filter.mp (hXA hx)).2)
              _ = (X.card : ℝ) * (ε' * ((W j).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ε' * (X.card : ℝ) * ((W j).card : ℝ) := by ring
          have h3 : ε' * (X.card : ℝ) * ((W j).card : ℝ) ≤ ε * (X.card : ℝ) * (B0.card : ℝ) := by
            have hrew : ε' * (X.card : ℝ) * ((W j).card : ℝ) =
                ε * (X.card : ℝ) * (((W j).card : ℝ) / 2) := by dsimp only [ε']; ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left hB0_half (by positivity)
          exact h1.trans (h2.trans h3)
        obtain ⟨Y, hYB0, hYcard, hcrossY⟩ :=
          exists_subset_crossEdges_le H X B0 s hs_pos hs_le_B0 ε hcross_B0
        have hXU : X ⊆ U := hXA.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hWi0.1))
        have hYU : Y ⊆ U := hYB0.trans (Finset.sdiff_subset.trans hWj.1)
        have hXY_disj : Disjoint X Y := Finset.disjoint_of_subset_right hYB0 disjoint_sdiff_self_right
        exact hnoPair ⟨X, Y, hXU, hYU, hXY_disj, by rw [hXcard, hYcard],
          by rw [hXcard]; exact Nat.le_ceil _, by rw [hYcard]; exact hcrossY⟩
  obtain ⟨emb, _, hinj, hembU, hembAdj, _⟩ := hbuild n le_rfl
  exact hfree ⟨⟨emb, hinj⟩, hembU, hembAdj⟩

/-! ## Section 4: Iterative sparse-set extraction (Fox–Sudakov Cor. 3.4 / Sudakov Lemma 2.5 & Cor. 2.6) -/

/-- `r = 1` case of Fox–Sudakov Corollary 3.3:
If every subset `U' ⊆ U` of size `≥ (ρ / 4)^h * |U|` contains disjoint `X, Y` of equal size
`≥ ρ * |U'|` with `crossEdges H X Y ≤ (ε / 4) * |X| * |Y|`, then for every `q ≥ 1` with
`q ≤ (ρ / 4)^h * |U|`, `U` contains `2^h` pairwise disjoint subsets `W_0, ..., W_{2^h - 1}`
all of exact cardinality `q` whose pairwise cross-edge sum is `≤ ε * 2^h * (2^h - 1) * q^2`. -/
private lemma sparse_tuple_iter (H : SimpleGraph V) [DecidableRel H.Adj]
    (ρ ε : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hε_pos : 0 < ε) :
    ∀ h : ℕ, 1 ≤ h → ∀ (U : Finset V) (q : ℕ),
      (∀ U' ⊆ U, (ρ / 4) ^ h * (U.card : ℝ) ≤ (U'.card : ℝ) →
        ∃ X Y : Finset V, X ⊆ U' ∧ Y ⊆ U' ∧ Disjoint X Y ∧ X.card = Y.card ∧
          ρ * (U'.card : ℝ) ≤ (X.card : ℝ) ∧
          (crossEdges H X Y : ℝ) ≤ (ε / 4) * (X.card : ℝ) * (Y.card : ℝ)) →
      1 ≤ q → (q : ℝ) ≤ (ρ / 4) ^ h * (U.card : ℝ) →
      ∃ W : Fin (2 ^ h) → Finset V,
        (∀ i, W i ⊆ U) ∧
        (∀ i, (W i).card = q) ∧
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
        (∑ i : Fin (2 ^ h), ∑ j ∈ Finset.univ.erase i, (crossEdges H (W i) (W j) : ℝ)) ≤
          ε * ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) - 1) * (q : ℝ) ^ 2 := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
    intro U q hsp hq1 hqU
    have hU_self : (ρ / 4) ^ 1 * (U.card : ℝ) ≤ (U.card : ℝ) := by
      rw [pow_one]; nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    obtain ⟨X, Y, hXU, hYU, hXY_disj, hXY_card, hX_size, hcross⟩ := hsp U (Subset.refl U) hU_self
    -- Average down `X` and `Y` to exact size `q` (`q ≤ |X| = |Y|`).
    have hq_le_X : q ≤ X.card := by
      have : (q : ℝ) ≤ (X.card : ℝ) := by
        rw [pow_one] at hqU
        have : (ρ / 4) * (U.card : ℝ) ≤ ρ * (U.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
        linarith
      exact_mod_cast this
    have hq_le_Y : q ≤ Y.card := by omega
    obtain ⟨Y', hY'Y, hY'c, hcross1⟩ := exists_subset_crossEdges_le H X Y q hq1 hq_le_Y (ε / 4) hcross
    have hcross1' : (crossEdges H Y' X : ℝ) ≤ (ε / 4) * (Y'.card : ℝ) * (X.card : ℝ) := by
      rw [crossEdges_symm, hY'c]; linarith
    obtain ⟨X', hX'X, hX'c, hcross2⟩ := exists_subset_crossEdges_le H Y' X q hq1 hq_le_X (ε / 4) hcross1'
    rw [crossEdges_symm, hY'c] at hcross2
    let W : Fin (2 ^ 1) → Finset V := fun i => if i.1 = 0 then X' else Y'
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [W]; split_ifs
      · exact hX'X.trans hXU
      · exact hY'Y.trans hYU
    · intro i; dsimp only [W]; split_ifs <;> assumption
    · intro i j hij
      have hi : i.1 = 0 ∨ i.1 = 1 := by omega
      have hj : j.1 = 0 ∨ j.1 = 1 := by omega
      have hdisj' : Disjoint X' Y' :=
        Finset.disjoint_of_subset_left hX'X (Finset.disjoint_of_subset_right hY'Y hXY_disj)
      rcases hi with h0 | h1 <;> rcases hj with h0' | h1'
      · exact absurd (Fin.ext (by omega)) hij
      · dsimp only [W]; simp only [h0, h1', Nat.one_ne_zero, ↓reduceIte]; exact hdisj'
      · dsimp only [W]; simp only [h1, h0', Nat.one_ne_zero, ↓reduceIte]; exact hdisj'.symm
      · exact absurd (Fin.ext (by omega)) hij
    · -- Sum over `(i, j)` with `i ≠ j` in `Fin 2` is `2 * crossEdges H X' Y' ≤ (ε / 2) * q^2 ≤ 2 ε q^2`.
      have hsum_eq : ∑ i : Fin (2 ^ 1), ∑ j ∈ Finset.univ.erase i, (crossEdges H (W i) (W j) : ℝ) =
          2 * (crossEdges H X' Y' : ℝ) := by
        change ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, (crossEdges H (W i) (W j) : ℝ) = _
        rw [Fin.sum_univ_two]
        have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
        have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
        rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
        have hW0 : W (0 : Fin 2) = X' := rfl
        have hW1 : W (1 : Fin 2) = Y' := rfl
        rw [hW0, hW1, crossEdges_symm H Y' X']; ring
      rw [hsum_eq]
      norm_num
      nlinarith [sq_nonneg (q : ℝ)]
  | succ h' hh' ih =>
    intro U q hsp hq1 hqU
    have hU_self : (ρ / 4) ^ (h' + 1) * (U.card : ℝ) ≤ (U.card : ℝ) := by
      have : (ρ / 4) ^ (h' + 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    obtain ⟨X, Y, hXU, hYU, hXY_disj, hXY_card, hX_size, hcross⟩ := hsp U (Subset.refl U) hU_self
    -- Filter `X₁ = {x ∈ X : |N(x) ∩ Y| ≤ (ε / 2) * |Y|}`, so `|X₁| ≥ |X| / 2 ≥ (ρ / 4) * |U|`.
    let X₁ := X.filter (fun x => ((Y.filter (H.Adj x)).card : ℝ) ≤ (ε / 2) * (Y.card : ℝ))
    have hX₁_card : (X.card : ℝ) / 2 ≤ (X₁.card : ℝ) := by
      have hbad : ((X \ X₁).card : ℝ) * ((ε / 2) * (Y.card : ℝ)) ≤ (crossEdges H X Y : ℝ) := by
        unfold crossEdges; push_cast
        calc ((X \ X₁).card : ℝ) * ((ε / 2) * (Y.card : ℝ))
            = ∑ _x ∈ X \ X₁, ((ε / 2) * (Y.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ X \ X₁, ((Y.filter (H.Adj x)).card : ℝ) := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hxX := (Finset.mem_sdiff.mp hx).1
              have hxnot := (Finset.mem_sdiff.mp hx).2
              by_contra hlt; push Not at hlt
              exact hxnot (Finset.mem_filter.mpr ⟨hxX, le_of_lt hlt⟩)
          _ ≤ ∑ x ∈ X, ((Y.filter (H.Adj x)).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
        rw [← hXY_card]
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have : (ρ / 4) ^ (h' + 1) ≤ ρ := by
          rw [pow_succ]
          calc (ρ / 4) ^ h' * (ρ / 4) ≤ 1 * (ρ / 4) := by
                gcongr; exact pow_le_one₀ (by positivity) (by linarith)
            _ ≤ ρ := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
      have h1 : ((X \ X₁).card : ℝ) * ((ε / 2) * (Y.card : ℝ)) ≤
          ((X.card : ℝ) / 2) * ((ε / 2) * (Y.card : ℝ)) := by linarith
      have h2 : ((X \ X₁).card : ℝ) ≤ (X.card : ℝ) / 2 := le_of_mul_le_mul_right h1 (by positivity)
      have hsub : X₁ ⊆ X := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)] at h2
      linarith
    have hX₁_ge_ρ4 : (ρ / 4) * (U.card : ℝ) ≤ (X₁.card : ℝ) := by linarith
    have hX₁U : X₁ ⊆ U := (Finset.filter_subset _ _).trans hXU
    have hsp_X₁ : ∀ U' ⊆ X₁, (ρ / 4) ^ h' * (X₁.card : ℝ) ≤ (U'.card : ℝ) →
        ∃ X' Y' : Finset V, X' ⊆ U' ∧ Y' ⊆ U' ∧ Disjoint X' Y' ∧ X'.card = Y'.card ∧
          ρ * (U'.card : ℝ) ≤ (X'.card : ℝ) ∧
          (crossEdges H X' Y' : ℝ) ≤ (ε / 4) * (X'.card : ℝ) * (Y'.card : ℝ) := by
      intro U' hU'X₁ hU'c
      refine hsp U' (hU'X₁.trans hX₁U) ?_
      calc (ρ / 4) ^ (h' + 1) * (U.card : ℝ) = (ρ / 4) ^ h' * ((ρ / 4) * (U.card : ℝ)) := by
            rw [pow_succ]; ring
        _ ≤ (ρ / 4) ^ h' * (X₁.card : ℝ) := by gcongr
        _ ≤ (U'.card : ℝ) := hU'c
    have hqX₁ : (q : ℝ) ≤ (ρ / 4) ^ h' * (X₁.card : ℝ) := by
      calc (q : ℝ) ≤ (ρ / 4) ^ (h' + 1) * (U.card : ℝ) := hqU
        _ = (ρ / 4) ^ h' * ((ρ / 4) * (U.card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (ρ / 4) ^ h' * (X₁.card : ℝ) := by gcongr
    obtain ⟨A, hAX₁, hAc, hAdisj, hAcross⟩ := ih X₁ q hsp_X₁ hq1 hqX₁
    -- Let `Atot = ⋃_i A i ⊆ X₁`, and filter `Y₁ = {y ∈ Y : |N(y) ∩ Atot| ≤ ε * |Atot|}`.
    let Atot := Finset.univ.biUnion A
    have hAtot_sub : Atot ⊆ X₁ := Finset.biUnion_subset.mpr (fun i _ => hAX₁ i)
    have hAtot_card : Atot.card = 2 ^ h' * q := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hAdisj i j hij)]
      simp [hAc]
    let Y₁ := Y.filter (fun y => ((Atot.filter (H.Adj y)).card : ℝ) ≤ ε * (Atot.card : ℝ))
    have hY₁_card : (Y.card : ℝ) / 2 ≤ (Y₁.card : ℝ) := by
      have hbad : ((Y \ Y₁).card : ℝ) * (ε * (Atot.card : ℝ)) ≤ (crossEdges H Atot Y : ℝ) := by
        rw [crossEdges_symm]; unfold crossEdges; push_cast
        calc ((Y \ Y₁).card : ℝ) * (ε * (Atot.card : ℝ))
            = ∑ _y ∈ Y \ Y₁, (ε * (Atot.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ Y \ Y₁, ((Atot.filter (H.Adj y)).card : ℝ) := by
              refine Finset.sum_le_sum (fun y hy => ?_)
              have hyY := (Finset.mem_sdiff.mp hy).1
              have hynot := (Finset.mem_sdiff.mp hy).2
              by_contra hlt; push Not at hlt
              exact hynot (Finset.mem_filter.mpr ⟨hyY, le_of_lt hlt⟩)
          _ ≤ ∑ y ∈ Y, ((Atot.filter (H.Adj y)).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
      have hhi : (crossEdges H Atot Y : ℝ) ≤ (Atot.card : ℝ) * ((ε / 2) * (Y.card : ℝ)) := by
        unfold crossEdges; push_cast
        calc ∑ x ∈ Atot, ((Y.filter (H.Adj x)).card : ℝ)
            ≤ ∑ _x ∈ Atot, ((ε / 2) * (Y.card : ℝ)) :=
              Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp (hAtot_sub hx)).2)
          _ = (Atot.card : ℝ) * ((ε / 2) * (Y.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hAtot_pos : (0 : ℝ) < (Atot.card : ℝ) := by
        rw [hAtot_card]; exact_mod_cast Nat.mul_pos (Nat.two_pow_pos h') (by omega)
      have h1 : ((Y \ Y₁).card : ℝ) * (ε * (Atot.card : ℝ)) ≤
          ((Y.card : ℝ) / 2) * (ε * (Atot.card : ℝ)) := by linarith
      have h2 : ((Y \ Y₁).card : ℝ) ≤ (Y.card : ℝ) / 2 := le_of_mul_le_mul_right h1 (by positivity)
      have hsub : Y₁ ⊆ Y := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)] at h2
      linarith
    have hY₁_ge_ρ4 : (ρ / 4) * (U.card : ℝ) ≤ (Y₁.card : ℝ) := by rw [← hXY_card] at hY₁_card; linarith
    have hY₁U : Y₁ ⊆ U := (Finset.filter_subset _ _).trans hYU
    have hsp_Y₁ : ∀ U' ⊆ Y₁, (ρ / 4) ^ h' * (Y₁.card : ℝ) ≤ (U'.card : ℝ) →
        ∃ X' Y' : Finset V, X' ⊆ U' ∧ Y' ⊆ U' ∧ Disjoint X' Y' ∧ X'.card = Y'.card ∧
          ρ * (U'.card : ℝ) ≤ (X'.card : ℝ) ∧
          (crossEdges H X' Y' : ℝ) ≤ (ε / 4) * (X'.card : ℝ) * (Y'.card : ℝ) := by
      intro U' hU'Y₁ hU'c
      refine hsp U' (hU'Y₁.trans hY₁U) ?_
      calc (ρ / 4) ^ (h' + 1) * (U.card : ℝ) = (ρ / 4) ^ h' * ((ρ / 4) * (U.card : ℝ)) := by
            rw [pow_succ]; ring
        _ ≤ (ρ / 4) ^ h' * (Y₁.card : ℝ) := by gcongr
        _ ≤ (U'.card : ℝ) := hU'c
    have hqY₁ : (q : ℝ) ≤ (ρ / 4) ^ h' * (Y₁.card : ℝ) := by
      calc (q : ℝ) ≤ (ρ / 4) ^ (h' + 1) * (U.card : ℝ) := hqU
        _ = (ρ / 4) ^ h' * ((ρ / 4) * (U.card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (ρ / 4) ^ h' * (Y₁.card : ℝ) := by gcongr
    obtain ⟨B, hBY₁, hBc, hBdisj, hBcross⟩ := ih Y₁ q hsp_Y₁ hq1 hqY₁
    -- Combine `A` and `B` into `W : Fin (2^(h'+1)) → Finset V` via `Fin (2^h') ⊕ Fin (2^h') ≃ Fin (2^(h'+1))`!
    let e : Fin (2 ^ (h' + 1)) ≃ Fin (2 ^ h') ⊕ Fin (2 ^ h') :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    let W : Fin (2 ^ (h' + 1)) → Finset V := fun i => Sum.elim A B (e i)
    have hdisj_AB : ∀ i j, Disjoint (A i) (B j) := fun i j =>
      Finset.disjoint_of_subset_left ((hAX₁ i).trans (Finset.filter_subset _ _))
        (Finset.disjoint_of_subset_right ((hBY₁ j).trans (Finset.filter_subset _ _)) hXY_disj)
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [W]; cases e i with
      | inl a => exact (hAX₁ a).trans hX₁U
      | inr b => exact (hBY₁ b).trans hY₁U
    · intro i; dsimp only [W]; cases e i with
      | inl a => exact hAc a
      | inr b => exact hBc b
    · intro i j hij
      dsimp only [W]
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      cases hi : e i <;> cases hj : e j
      · exact hAdisj _ _ (fun h => hne (by rw [hi, hj, h]))
      · exact hdisj_AB _ _
      · exact (hdisj_AB _ _).symm
      · exact hBdisj _ _ (fun h => hne (by rw [hi, hj, h]))
    · -- Compute total pairwise cross-edge sum via `e`!
      have hAB_sum : (∑ a : Fin (2 ^ h'), ∑ b : Fin (2 ^ h'), (crossEdges H (A a) (B b) : ℝ)) ≤
          ε * ((2 ^ h' : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
        let Btot := Finset.univ.biUnion B
        have hBtot_sub : Btot ⊆ Y₁ := Finset.biUnion_subset.mpr (fun j _ => hBY₁ j)
        have hBtot_card : Btot.card = 2 ^ h' * q := by
          rw [Finset.card_biUnion (fun i _ j _ hij => hBdisj i j hij)]
          simp [hBc]
        have hsum_nat : ∑ a : Fin (2 ^ h'), ∑ b : Fin (2 ^ h'), crossEdges H (A a) (B b) =
            crossEdges H Atot Btot := by
          unfold crossEdges
          have h1 : ∑ x ∈ Atot, (Btot.filter (H.Adj x)).card =
              ∑ a : Fin (2 ^ h'), ∑ x ∈ A a, (Btot.filter (H.Adj x)).card :=
            Finset.sum_biUnion (fun i _ j _ hij => hAdisj i j hij)
          rw [h1]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.filter_biUnion, Finset.card_biUnion]
          intro i _ j _ hij
          exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hBdisj i j hij))
        have hsum_R : ∑ a : Fin (2 ^ h'), ∑ b : Fin (2 ^ h'), (crossEdges H (A a) (B b) : ℝ) =
            (crossEdges H Atot Btot : ℝ) := by exact_mod_cast hsum_nat
        rw [hsum_R, crossEdges_symm]
        unfold crossEdges; rw [Nat.cast_sum]
        calc ∑ y ∈ Btot, ((Atot.filter (H.Adj y)).card : ℝ)
            ≤ ∑ _y ∈ Btot, (ε * (Atot.card : ℝ)) :=
              Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp (hBtot_sub hy)).2)
          _ = (Btot.card : ℝ) * (ε * (Atot.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ε * ((2 ^ h' : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
              rw [hBtot_card, hAtot_card]; simp only [Nat.cast_mul]; ring
      -- Split `∑ i, ∑ j ≠ i, crossEdges H (W i) (W j)` via `e` into `AA + BB + AB + BA`.
      have hdecomp :
          ∑ i : Fin (2 ^ (h' + 1)), ∑ j ∈ Finset.univ.erase i, (crossEdges H (W i) (W j) : ℝ) =
          (∑ a : Fin (2 ^ h'), ∑ a' ∈ Finset.univ.erase a, (crossEdges H (A a) (A a') : ℝ)) +
          (∑ b : Fin (2 ^ h'), ∑ b' ∈ Finset.univ.erase b, (crossEdges H (B b) (B b') : ℝ)) +
          2 * (∑ a : Fin (2 ^ h'), ∑ b : Fin (2 ^ h'), (crossEdges H (A a) (B b) : ℝ)) := by
        -- Rewrite `∑_{j ≠ i}` as `∑_j (if i = j then 0 else ...)` and transport along `e`!
        have hrew : ∀ (α : Type) [Fintype α] [DecidableEq α] (f : α → α → ℝ),
            ∑ i : α, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : α, ∑ j : α, if i = j then 0 else f i j := by
          intro α _ _ f
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        rw [hrew (Fin (2 ^ (h' + 1))) (fun i j => (crossEdges H (W i) (W j) : ℝ)),
          hrew (Fin (2 ^ h')) (fun a a' => (crossEdges H (A a) (A a') : ℝ)),
          hrew (Fin (2 ^ h')) (fun b b' => (crossEdges H (B b) (B b') : ℝ))]
        -- Transport outer and inner sums along `e.symm`!
        have htr : ∑ i : Fin (2 ^ (h' + 1)), ∑ j : Fin (2 ^ (h' + 1)),
              (if i = j then (0 : ℝ) else (crossEdges H (W i) (W j) : ℝ)) =
            ∑ x : Fin (2 ^ h') ⊕ Fin (2 ^ h'), ∑ y : Fin (2 ^ h') ⊕ Fin (2 ^ h'),
              (if x = y then (0 : ℝ) else (crossEdges H (Sum.elim A B x) (Sum.elim A B y) : ℝ)) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have heq : (e.symm x = e.symm y) ↔ (x = y) := e.symm.injective.eq_iff
          simp only [W, Equiv.apply_symm_apply, heq]
        rw [htr, Fintype.sum_sum_type]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte]
        have hBA : ∑ b : Fin (2 ^ h'), ∑ a : Fin (2 ^ h'), (crossEdges H (B b) (A a) : ℝ) =
            ∑ a : Fin (2 ^ h'), ∑ b : Fin (2 ^ h'), (crossEdges H (A a) (B b) : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
            rw [crossEdges_symm]))
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hBA]; ring
      rw [hdecomp]
      have hpow_eq : ((2 ^ (h' + 1) : ℕ) : ℝ) = 2 * ((2 ^ h' : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      rw [hpow_eq]
      linarith

/-- Sudakov Corollary 2.6 (dyadic form, `ε = 2 ^ (-L)`):
Let `G` on `Fin n` (`n ≥ 1`) have max degree `≤ Δ` (`Δ ≥ 1`), and let `L ≥ 3`.
If `H` on `U` contains no copy of `G` and `2 ^ (8 * L^2 * Δ) * n ≤ |U|`, then there is
`S ⊆ U` with `2 ^ (-6 * L^2 * Δ) * |U| ≤ |S|` and `twiceEdges H S ≤ 2 ^ (-L) * |S|^2`. -/
private lemma cor_2_6_dyadic (H : SimpleGraph V) [DecidableRel H.Adj]
    {n Δ : ℕ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmaxdeg : ∀ i : Fin n, (Finset.univ.filter (G.Adj i)).card ≤ Δ)
    (U : Finset V) (hfree : ¬ HasCopyIn H U G)
    (L : ℕ) (hL : 3 ≤ L)
    (hU_big : (2 : ℝ) ^ (8 * L ^ 2 * Δ) * (n : ℝ) ≤ (U.card : ℝ)) :
    ∃ S ⊆ U, ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ * (U.card : ℝ) ≤ (S.card : ℝ) ∧
      (twiceEdges H S : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ * (S.card : ℝ) ^ 2 := by
  let ε : ℝ := ((2 : ℝ) ^ L)⁻¹
  let ε₀ : ℝ := ε / 2
  let ε_pair : ℝ := ε₀ / 4
  -- `ε_pair = 2 ^ (-(L + 3)) ≤ 1/2`.
  let ρ : ℝ := (ε_pair / 2) ^ Δ / (2 * ((Δ : ℝ) + 1))
  let h : ℕ := L + 1
  have hε_pos : 0 < ε := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε_pair_pos : 0 < ε_pair := by positivity
  have hε_pair_le : ε_pair ≤ 1 / 2 := by
    have h2L : (8 : ℝ) ≤ (2 : ℝ) ^ L := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    have : ε ≤ 1 / 8 := by dsimp only [ε]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2L
    dsimp only [ε_pair, ε₀]; linarith
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp only [ρ]
    have h1 : (ε_pair / 2) ^ Δ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : (1 : ℝ) ≤ 2 * ((Δ : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    rw [div_le_one (by positivity)]; linarith
  -- Bound `ρ / 4 ≥ 2 ^ (-(L + 8) * Δ)` and `(ρ / 4) ^ h ≥ 2 ^ (-6 * L^2 * Δ)`.
  have h8Δ : 8 * ((Δ : ℝ) + 1) ≤ (2 : ℝ) ^ (4 * Δ) := by
    have hnat : ∀ d : ℕ, 1 ≤ d → 8 * (d + 1) ≤ 2 ^ (4 * d) := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base => decide
      | succ d' hd' ih =>
        have : 2 ^ (4 * (d' + 1)) = 16 * 2 ^ (4 * d') := by
          rw [show 4 * (d' + 1) = 4 * d' + 4 by omega, pow_add]; ring
        omega
    exact_mod_cast hnat Δ hΔ
  have hεp2 : ε_pair / 2 = ((2 : ℝ) ^ (L + 4))⁻¹ := by
    dsimp only [ε_pair, ε₀, ε]
    rw [div_div, div_div, div_eq_mul_inv, ← mul_inv, pow_add]; norm_num
  have hρ4_ge : ((2 : ℝ) ^ ((L + 8) * Δ))⁻¹ ≤ ρ / 4 := by
    dsimp only [ρ]
    rw [hεp2, inv_pow, ← pow_mul, div_div, div_eq_mul_inv, ← mul_inv]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    calc (2 : ℝ) ^ ((L + 4) * Δ) * (2 * ((Δ : ℝ) + 1) * 4)
        = (2 : ℝ) ^ ((L + 4) * Δ) * (8 * ((Δ : ℝ) + 1)) := by ring
      _ ≤ (2 : ℝ) ^ ((L + 4) * Δ) * (2 : ℝ) ^ (4 * Δ) := by gcongr
      _ = (2 : ℝ) ^ ((L + 8) * Δ) := by rw [← pow_add]; congr 1; ring
  have hρ4h_ge : ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ ≤ (ρ / 4) ^ h := by
    have hexp : (L + 8) * Δ * h ≤ 6 * L ^ 2 * Δ := by
      dsimp only [h]
      have h1 : (L + 8) * (L + 1) ≤ 6 * L ^ 2 := by nlinarith
      calc (L + 8) * Δ * (L + 1) = ((L + 8) * (L + 1)) * Δ := by ring
        _ ≤ (6 * L ^ 2) * Δ := Nat.mul_le_mul_right Δ h1
    calc ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹
        ≤ ((2 : ℝ) ^ ((L + 8) * Δ * h))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hexp
      _ = (((2 : ℝ) ^ ((L + 8) * Δ))⁻¹) ^ h := by rw [inv_pow, ← pow_mul]
      _ ≤ (ρ / 4) ^ h := pow_le_pow_left₀ (by positivity) hρ4_ge h
  -- Check that every `U' ⊆ U` with `|U'| ≥ (ρ / 4)^h * |U|` satisfies `bounded_deg_sparse_pair`!
  have hsp : ∀ U' ⊆ U, (ρ / 4) ^ h * (U.card : ℝ) ≤ (U'.card : ℝ) →
      ∃ X Y : Finset V, X ⊆ U' ∧ Y ⊆ U' ∧ Disjoint X Y ∧ X.card = Y.card ∧
        ρ * (U'.card : ℝ) ≤ (X.card : ℝ) ∧
        (crossEdges H X Y : ℝ) ≤ (ε₀ / 4) * (X.card : ℝ) * (Y.card : ℝ) := by
    intro U' hU'U hU'c
    have hfree' : ¬ HasCopyIn H U' G := fun ⟨f, hfU', hfadj⟩ => hfree ⟨f, fun w => hU'U (hfU' w), hfadj⟩
    have hU'_big : 4 * ((Δ : ℝ) + 1) * (ε_pair / 2)⁻¹ ^ Δ * (n : ℝ) ≤ (U'.card : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) ≤ (U'.card : ℝ) := by
        have hstep : (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) ≤ ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ * (U.card : ℝ) := by
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) * (2 : ℝ) ^ (6 * L ^ 2 * Δ)
              = ((2 : ℝ) ^ (2 * L ^ 2 * Δ) * (2 : ℝ) ^ (6 * L ^ 2 * Δ)) * (n : ℝ) := by ring
            _ = (2 : ℝ) ^ (8 * L ^ 2 * Δ) * (n : ℝ) := by rw [← pow_add]; congr 2; ring
            _ ≤ (U.card : ℝ) := hU_big
        calc (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ)
            ≤ ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ * (U.card : ℝ) := hstep
          _ ≤ (ρ / 4) ^ h * (U.card : ℝ) := by gcongr
          _ ≤ (U'.card : ℝ) := hU'c
      have h2 : 4 * ((Δ : ℝ) + 1) * (ε_pair / 2)⁻¹ ^ Δ ≤ (2 : ℝ) ^ (2 * L ^ 2 * Δ) := by
        rw [hεp2, inv_inv, ← pow_mul]
        have hexp : 4 * Δ + (L + 4) * Δ ≤ 2 * L ^ 2 * Δ := by
          have : L + 8 ≤ 2 * L ^ 2 := by nlinarith
          calc 4 * Δ + (L + 4) * Δ = (L + 8) * Δ := by ring
            _ ≤ (2 * L ^ 2) * Δ := Nat.mul_le_mul_right Δ this
        calc 4 * ((Δ : ℝ) + 1) * (2 : ℝ) ^ ((L + 4) * Δ)
            ≤ (8 * ((Δ : ℝ) + 1)) * (2 : ℝ) ^ ((L + 4) * Δ) := by gcongr; linarith
          _ ≤ (2 : ℝ) ^ (4 * Δ) * (2 : ℝ) ^ ((L + 4) * Δ) := by gcongr
          _ = (2 : ℝ) ^ (4 * Δ + (L + 4) * Δ) := (pow_add 2 _ _).symm
          _ ≤ (2 : ℝ) ^ (2 * L ^ 2 * Δ) := pow_le_pow_right₀ (by norm_num) hexp
      calc 4 * ((Δ : ℝ) + 1) * (ε_pair / 2)⁻¹ ^ Δ * (n : ℝ)
          ≤ (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) := by gcongr
        _ ≤ (U'.card : ℝ) := h1
    exact bounded_deg_sparse_pair H hn hΔ G hmaxdeg U' hfree' ε_pair hε_pair_pos hε_pair_le hU'_big
  -- Choose `q = Nat.floor ((ρ / 4)^h * |U|)` (`q ≥ 2`, so `2^h * q ≥ (ρ/4)^h * |U|`).
  let q := Nat.floor ((ρ / 4) ^ h * (U.card : ℝ))
  have hρ4hU_ge2 : (2 : ℝ) ≤ (ρ / 4) ^ h * (U.card : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) ≤ ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ * (U.card : ℝ) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) * (2 : ℝ) ^ (6 * L ^ 2 * Δ)
          = ((2 : ℝ) ^ (2 * L ^ 2 * Δ) * (2 : ℝ) ^ (6 * L ^ 2 * Δ)) * (n : ℝ) := by ring
        _ = (2 : ℝ) ^ (8 * L ^ 2 * Δ) * (n : ℝ) := by rw [← pow_add]; congr 2; ring
        _ ≤ (U.card : ℝ) := hU_big
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * L ^ 2 * Δ) * (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * L ^ 2 * Δ) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (2 * L ^ 2 * Δ) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      nlinarith
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hρ4h_ge (Nat.cast_nonneg _)))
  have hq1 : 1 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq_le : (q : ℝ) ≤ (ρ / 4) ^ h * (U.card : ℝ) := Nat.floor_le (by positivity)
  have hq_ge_half : ((ρ / 4) ^ h * (U.card : ℝ)) / 2 ≤ (q : ℝ) := by
    have hlt : (ρ / 4) ^ h * (U.card : ℝ) - 1 < (q : ℝ) := by
      linarith [Nat.lt_floor_add_one ((ρ / 4) ^ h * (U.card : ℝ))]
    linarith
  obtain ⟨W, hWU, hWc, hWdisj, hWcross⟩ :=
    sparse_tuple_iter H ρ ε₀ hρ_pos hρ_le1 hε₀_pos h (by omega) U q hsp hq1 hq_le
  -- Set `S = ⋃_i W i` (`|S| = 2^h * q`).
  let S := Finset.univ.biUnion W
  have hSU : S ⊆ U := Finset.biUnion_subset.mpr (fun i _ => hWU i)
  have hScard : S.card = 2 ^ h * q := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hWdisj i j hij)]
    simp [hWc]
  refine ⟨S, hSU, ?_, ?_⟩
  · -- `|S| = 2^h * q ≥ 2 * (1/2) * (ρ/4)^h * |U| ≥ 2^(-6 L^2 Δ) * |U|`.
    rw [hScard]; push_cast
    have h2h_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ h := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ * (U.card : ℝ)
        ≤ (ρ / 4) ^ h * (U.card : ℝ) := by gcongr
      _ = 2 * (((ρ / 4) ^ h * (U.card : ℝ)) / 2) := by ring
      _ ≤ (2 : ℝ) ^ h * (q : ℝ) := mul_le_mul h2h_ge2 hq_ge_half (by positivity) (by positivity)
  · -- `twiceEdges H S = ∑ twiceEdges H (W i) + ∑_{i ≠ j} crossEdges H (W i) (W j) ≤ ε * |S|^2`.
    have hdecomp := twiceEdges_biUnion_disjoint H Finset.univ W (fun i _ j _ hij => hWdisj i j hij)
    have hdecompR : (twiceEdges H S : ℝ) =
        (∑ i : Fin (2 ^ h), (twiceEdges H (W i) : ℝ)) +
        (∑ i : Fin (2 ^ h), ∑ j ∈ Finset.univ.erase i, (crossEdges H (W i) (W j) : ℝ)) := by
      exact_mod_cast hdecomp
    have hint : (∑ i : Fin (2 ^ h), (twiceEdges H (W i) : ℝ)) ≤ ((2 ^ h : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
      calc ∑ i : Fin (2 ^ h), (twiceEdges H (W i) : ℝ)
          ≤ ∑ _i : Fin (2 ^ h), ((q : ℝ) ^ 2) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have h1 := twiceEdges_le_sq H (W i)
            rw [hWc i, ← sq] at h1
            exact_mod_cast h1
        _ = ((2 ^ h : ℕ) : ℝ) * (q : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdecompR, hScard]; push_cast
    have h2h_eq : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ L := by dsimp only [h]; rw [pow_succ]; ring
    have h1 : (2 : ℝ) ^ h * (q : ℝ) ^ 2 = (ε / 2) * ((2 : ℝ) ^ h * (q : ℝ)) ^ 2 := by
      dsimp only [ε]; rw [h2h_eq]; field_simp
    have h2 : ε₀ * (2 : ℝ) ^ h * ((2 : ℝ) ^ h - 1) * (q : ℝ) ^ 2 ≤
        (ε / 2) * ((2 : ℝ) ^ h * (q : ℝ)) ^ 2 := by
      dsimp only [ε₀]
      have hpos : (0 : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ h * (q : ℝ) ^ 2 := by positivity
      nlinarith
    push_cast at hWcross hint
    linarith

/-! ## Section 5: Sudakov's amplification step (Lemma 3.1) and main theorem (Erdős #546) -/

section SudakovMain

/-- Removing the `r` highest-degree vertices from an `m`-edge graph `G` leaves an induced
subgraph `G'` of maximum degree `≤ 2 * m / r` (in fact `≤ 2 * m / (r + 1)`). -/
private lemma exists_high_deg_removal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m r : ℕ) (hm : G.edgeFinset.card = m) (hr : r ≤ n) :
    ∃ A : Finset (Fin n), A.card = r ∧
      ∀ v ∈ (Finset.univ \ A), (Finset.univ.filter (G.Adj v)).card * (r + 1) ≤ 2 * m := by
  -- Induction on `r ≤ n`: iteratively pick a maximum-degree remaining vertex!
  induction r with
  | zero =>
    refine ⟨∅, rfl, fun v _ => ?_⟩
    have hsum : ∑ w : Fin n, (Finset.univ.filter (G.Adj w)).card = 2 * m := by
      rw [← hm, ← G.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    have hle : (Finset.univ.filter (G.Adj v)).card ≤ ∑ w : Fin n, (Finset.univ.filter (G.Adj w)).card :=
      Finset.single_le_sum (f := fun w => (Finset.univ.filter (G.Adj w)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  | succ r' ih =>
    -- Prove a stronger monotonicity invariant: choose `A` of size `r` minimizing `max_{v ∉ A} deg v`
    -- (equivalently: `A` of size `r` maximizing `∑_{a ∈ A} deg a`, so `∀ a ∈ A, ∀ v ∉ A, deg v ≤ deg a`!).
    let deg : Fin n → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
    have hpow_ne : ((Finset.univ : Finset (Fin n)).powersetCard (r' + 1)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image
      ((Finset.univ : Finset (Fin n)).powersetCard (r' + 1)) (fun S => ∑ a ∈ S, deg a) hpow_ne
    have hAcard : A.card = r' + 1 := (Finset.mem_powersetCard.mp hAmem).2
    refine ⟨A, hAcard, fun v hv => ?_⟩
    have hvnotA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    -- Every `a ∈ A` satisfies `deg v ≤ deg a` (otherwise swap `a` for `v` to increase `∑ deg`!).
    have hge : ∀ a ∈ A, deg v ≤ deg a := by
      intro a ha
      let A' := insert v (A.erase a)
      have hv_not_er : v ∉ A.erase a := fun h => hvnotA (Finset.mem_erase.mp h).2
      have hA'mem : A' ∈ (Finset.univ : Finset (Fin n)).powersetCard (r' + 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem hv_not_er, Finset.card_erase_of_mem ha, hAcard]; omega
      have hmax := hAmax A' hA'mem
      have hsumA : ∑ x ∈ A, deg x = deg a + ∑ x ∈ A.erase a, deg x :=
        (Finset.add_sum_erase A deg ha).symm
      have hsumA' : ∑ x ∈ A', deg x = deg v + ∑ x ∈ A.erase a, deg x :=
        Finset.sum_insert hv_not_er
      omega
    have hsum_all : ∑ w : Fin n, deg w = 2 * m := by
      rw [← hm, ← G.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only [deg]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    have hsum_sub : deg v * (r' + 1 + 1) ≤ ∑ w ∈ insert v A, deg w := by
      rw [Finset.sum_insert hvnotA]
      have h1 : deg v * (r' + 1) ≤ ∑ a ∈ A, deg a := by
        calc deg v * (r' + 1) = ∑ _a ∈ A, deg v := by rw [Finset.sum_const, hAcard, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ A, deg a := Finset.sum_le_sum hge
      linarith
    have hsub_le : ∑ w ∈ insert v A, deg w ≤ ∑ w : Fin n, deg w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    dsimp only [deg] at hsum_sub hsub_le hsum_all
    omega

/-- A graph with `m` edges and no isolated vertices has at most `2 * m` vertices. -/
private lemma card_le_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnoiso : HasNoIsolatedVertices G) : n ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc n = ∑ _v : Fin n, 1 := by simp
    _ ≤ ∑ v : Fin n, G.degree v := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        obtain ⟨w, hvw⟩ := hnoiso v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩

/-- Elementary bound: `a ^ 2 ≤ 2 * 2 ^ a` for all `a : ℕ`. -/
private lemma sq_le_two_mul_two_pow (a : ℕ) : a ^ 2 ≤ 2 * 2 ^ a := by
  induction a with
  | zero => decide
  | succ a' ih =>
    rcases a' with _ | _ | _ | _ | a''
    · decide
    · decide
    · decide
    · decide
    · have h1 : (a'' + 4 + 1) ^ 2 ≤ 2 * (a'' + 4) ^ 2 := by
        have hsq1 : (a'' + 4 + 1) ^ 2 = a'' ^ 2 + 10 * a'' + 25 := by ring
        have hsq2 : (a'' + 4) ^ 2 = a'' ^ 2 + 8 * a'' + 16 := by ring
        nlinarith
      have h2 : 2 * 2 ^ (a'' + 4 + 1) = 2 * (2 * 2 ^ (a'' + 4)) := by rw [pow_succ]; ring
      change (a'' + 4) ^ 2 ≤ 2 * 2 ^ (a'' + 4) at ih
      change (a'' + 4 + 1) ^ 2 ≤ 2 * 2 ^ (a'' + 4 + 1)
      omega

/-- Elementary bound: `(2 * a) ^ 3 ≤ 2 ^ (2 * a)` for all `a ≥ 5`. -/
private lemma cube_two_mul_le_two_pow (a : ℕ) (ha : 5 ≤ a) : (2 * a) ^ 3 ≤ 2 ^ (2 * a) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a' ha' ih =>
    have h1 : (2 * (a' + 1)) ^ 3 ≤ 4 * (2 * a') ^ 3 := by
      have he1 : (2 * (a' + 1)) ^ 3 = 8 * a' ^ 3 + 24 * a' ^ 2 + 24 * a' + 8 := by ring
      have he2 : 4 * (2 * a') ^ 3 = 32 * a' ^ 3 := by ring
      have h3 : 24 * a' ^ 2 ≤ 8 * a' ^ 3 := by nlinarith
      have h4 : 24 * a' + 8 ≤ 8 * a' ^ 3 := by nlinarith
      omega
    have h2 : 2 ^ (2 * (a' + 1)) = 4 * 2 ^ (2 * a') := by
      rw [show 2 * (a' + 1) = 2 * a' + 2 by omega, pow_add]; ring
    omega

/-- Pure real-arithmetic bounds for Sudakov's amplification step (`m ≥ 2^24`, `5 ≤ a ≤ (log₂ m)/2`). -/
private lemma sudakov_poly_bounds {m a : ℕ} (hm_big : 2 ^ 24 ≤ m) (ha5 : 5 ≤ a)
    (ha_hi : (a : ℝ) ≤ Real.logb 2 (m : ℝ) / 2) :
    (Real.logb 2 (m : ℝ)) ^ 3 ≤ 16 * Real.sqrt (m : ℝ) ∧
    10 * Real.logb 2 (m : ℝ) ≤ (50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ) ∧
    (24 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hlogm_ge24 : (24 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h1 : (2 : ℝ) ^ (24 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm_big
    calc (24 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (24 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  let x := Real.logb 2 (m : ℝ)
  let y := x - 24
  have hy : 0 ≤ y := by dsimp only [y, x]; linarith
  have hx_eq : x = 24 + y := by dsimp only [y]; ring
  have hsqrt_eq : Real.sqrt (m : ℝ) = 4096 * Real.exp (y * (Real.log 2 / 2)) := by
    have hm_eq_pow : (m : ℝ) = (2 : ℝ) ^ x := (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
    rw [Real.sqrt_eq_rpow, hm_eq_pow, ← Real.rpow_mul (by norm_num), hx_eq,
      show (24 + y) * (1 / 2 : ℝ) = 12 + y / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (12 : ℝ) = 4096 by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  let u := y * (Real.log 2 / 2)
  have hu : 0 ≤ u := by positivity
  have htaylor : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have h4 := Real.sum_le_exp_of_nonneg hu 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hu_ge : (0.34 : ℝ) * y ≤ u := by dsimp only [u]; nlinarith
  have hexp_ge : 1 + (0.34 : ℝ) * y + (0.05 : ℝ) * y ^ 2 + (0.006 : ℝ) * y ^ 3 ≤ Real.exp u := by
    have hu2 : (0.34 * y) ^ 2 ≤ u ^ 2 := by nlinarith
    have hu3 : (0.34 * y) ^ 3 ≤ u ^ 3 := by
      have h1 : (0.34 * y) ^ 2 * (0.34 * y) ≤ u ^ 2 * u :=
        mul_le_mul hu2 hu_ge (by positivity) (by positivity)
      linarith [show (0.34 * y) ^ 3 = (0.34 * y) ^ 2 * (0.34 * y) by ring, show u ^ 3 = u ^ 2 * u by ring]
    nlinarith
  have hsqrt_ge : 4096 * (1 + (0.34 : ℝ) * y + (0.05 : ℝ) * y ^ 2 + (0.006 : ℝ) * y ^ 3) ≤
      Real.sqrt (m : ℝ) := by rw [hsqrt_eq]; linarith
  refine ⟨?_, ?_, hlogm_ge24⟩
  · rw [show (Real.logb 2 (m : ℝ)) ^ 3 = (24 + y) ^ 3 by rw [← hx_eq]]
    have h1 : (24 + y) ^ 3 = 13824 + 1728 * y + 72 * y ^ 2 + y ^ 3 := by ring
    nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    have h1 : 10 * x * (a : ℝ) ≤ 5 * x ^ 2 := by nlinarith [ha_hi]
    have h2 : 5 * x ^ 2 = 5 * (24 + y) ^ 2 := by rw [← hx_eq]
    have h3 : 5 * (24 + y) ^ 2 ≤ 50 * Real.sqrt (m : ℝ) := by
      nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]
    linarith

/-- Pure real-arithmetic bounds for Step 2 (`sparse_monochromatic_pair` parameters) of Sudakov's amplification. -/
private lemma sudakov_step2_bounds {m a : ℕ} (hm_big : 2 ^ 24 ≤ m) (ha5 : 5 ≤ a)
    (ha_hi : (a : ℝ) ≤ Real.logb 2 (m : ℝ) / 2)
    (hpoly : 10 * Real.logb 2 (m : ℝ) ≤ (50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ))
    (hlogm_ge24 : (24 : ℝ) ≤ Real.logb 2 (m : ℝ)) :
    let L := 3 * a
    let ε : ℝ := ((2 : ℝ) ^ L)⁻¹
    let t : ℕ := Nat.ceil (2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ))
    0 < ε ∧ ε ≤ 1 / 7 ∧ 1 / ε ≤ (t : ℝ) ∧
    (2 : ℝ) ^ (-(288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) ≤ ε ^ ((16 : ℝ) * ε * (t : ℝ)) ∧
    (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤
      (2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
        (2 : ℝ) ^ ((450 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
  intro L ε t
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hL3 : 3 ≤ L := by omega
  have hε_pos : 0 < ε := by positivity
  have hε_le7 : ε ≤ 1 / 7 := by
    dsimp only [ε]
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    calc (7 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL3
  have h2a_le_sqrtm : (2 : ℝ) ^ a ≤ Real.sqrt (m : ℝ) := by
    have hm_eq_pow : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
    rw [Real.sqrt_eq_rpow, hm_eq_pow, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht_ge_inv : 1 / ε ≤ (t : ℝ) := by
    have h1 : 1 / ε = (2 : ℝ) ^ (3 * a) := by dsimp only [ε, L]; rw [one_div, inv_inv]
    have h2 : (2 : ℝ) ^ (3 * a) ≤ 2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (3 * a) = (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ a := by
        rw [← pow_add]; congr 1; ring
      have hstep : (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left h2a_le_sqrtm (pow_nonneg (by norm_num) _)
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) :=
        mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
      rw [hpow]; linarith
    rw [h1]
    exact h2.trans (Nat.le_ceil _)
  have ht_le_3 : (t : ℝ) ≤ 3 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) := by
      have h2a : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * a) := one_le_pow₀ (by norm_num)
      have hsq : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hm_pos)]; exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
    have hlt : (t : ℝ) < 2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hexp_ES : 16 * (L : ℝ) * ε * (t : ℝ) ≤ 288 / (a : ℝ) * Real.sqrt (m : ℝ) := by
    have h1 : 16 * (L : ℝ) * ε * (t : ℝ) ≤
        16 * (3 * (a : ℝ)) * ((2 : ℝ) ^ (3 * a))⁻¹ * (3 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ)) := by
      dsimp only [L, ε]; push_cast
      exact mul_le_mul_of_nonneg_left ht_le_3 (by positivity)
    have h2 : 16 * (3 * (a : ℝ)) * ((2 : ℝ) ^ (3 * a))⁻¹ * (3 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ)) =
        144 * (a : ℝ) / (2 : ℝ) ^ a * Real.sqrt (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (3 * a) = (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ a := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]; field_simp; ring
    have h3 : 144 * (a : ℝ) / (2 : ℝ) ^ a ≤ 288 / (a : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ha_pos]
      have hsq : (a : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ a := by exact_mod_cast sq_le_two_mul_two_pow a
      nlinarith
    calc 16 * (L : ℝ) * ε * (t : ℝ)
        ≤ 144 * (a : ℝ) / (2 : ℝ) ^ a * Real.sqrt (m : ℝ) := h1.trans (le_of_eq h2)
      _ ≤ 288 / (a : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hε_rpow_eq : ∀ s : ℝ, ε ^ s = (2 : ℝ) ^ (-((L : ℝ) * s)) := by
    intro s; dsimp only [ε]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hε_pos_bound : (2 : ℝ) ^ (-(288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) ≤
      ε ^ ((16 : ℝ) * ε * (t : ℝ)) := by
    rw [hε_rpow_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (L : ℝ) * ((16 : ℝ) * ε * (t : ℝ)) = 16 * (L : ℝ) * ε * (t : ℝ) := by ring
    have h2 : -(288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ) = -(288 / (a : ℝ) * Real.sqrt (m : ℝ)) := by ring
    linarith
  have hε_neg_bound : ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤
      (2 : ℝ) ^ ((288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [hε_rpow_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show -((L : ℝ) * (-(16 : ℝ) * ε * (t : ℝ))) = 16 * (L : ℝ) * ε * (t : ℝ) by ring]
  have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ ((50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
    have h2_2a : (2 : ℝ) ^ (2 * a) ≤ (m : ℝ) := by
      have : ((2 : ℝ) ^ a) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2a_le_sqrtm 2
      rw [← pow_mul, mul_comm a 2, Real.sq_sqrt (le_of_lt hm_pos)] at this
      exact this
    have ht_le_3m2 : (t : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
      have hsq_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        rw [Real.sqrt_le_left (le_of_lt hm_pos)]
        nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (show 1 ≤ m by omega)]
      have hprod : (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul h2_2a hsq_le (Real.sqrt_nonneg _) (le_of_lt hm_pos)
      nlinarith
    have h3m2_le : 3 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 * Real.logb 2 (m : ℝ)) := by
      have hm_eq_pow : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
      calc 3 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ (Real.logb 2 (m : ℝ))) ^ (2 : ℕ) := by
            rw [← hm_eq_pow]; norm_num; nlinarith [sq_nonneg (m : ℝ)]
        _ = (2 : ℝ) ^ (2 + 2 * Real.logb 2 (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (10 * Real.logb 2 (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ht_le_3m2.trans (h3m2_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly))
  refine ⟨hε_pos, hε_le7, ht_ge_inv, hε_pos_bound, ?_⟩
  calc (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ))
      ≤ (2 : ℝ) ^ ((50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
        (2 : ℝ) ^ ((288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) :=
        mul_le_mul ht_le_pow hε_neg_bound (le_of_lt (Real.rpow_pos_of_pos hε_pos _))
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    _ = (2 : ℝ) ^ ((338 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ = (2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
        (2 : ℝ) ^ ((446 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
        (2 : ℝ) ^ ((450 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (le_of_lt ha_pos))
              (Real.sqrt_nonneg _)))
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))

/-- **Sudakov's Amplification Step (Lemma 3.1, integer `a` form):**
Let `G` on `Fin n` have `m ≥ 2^24` edges and no isolated vertices, and let `a : ℕ` satisfy
`5 ≤ a` and `(a : ℝ) ≤ Real.logb 2 (m : ℝ) / 2`.
Suppose a 2-coloring `H` of `K_N` has no monochromatic copy of `G` and contains a monochromatic
pair `(X, Y)` with `a^3 * √m ≤ |X|` and `2 ^ (450 / a * √m) ≤ |Y|`.
Then `H` contains a monochromatic pair `(X', Y')` with
`2 * 2^(2 * a) * √m ≤ |X'|` and `2 ^ (-396 / a * √m) * |Y| ≤ |Y'|`. -/
private lemma sudakov_amplification {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (hm_eq : G.edgeFinset.card = m) (hnoiso : HasNoIsolatedVertices G)
    (hm_big : 2 ^ 24 ≤ m)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hnoRed : ¬ HasCopy H G) (hnoBlue : ¬ HasCopy Hᶜ G)
    (a : ℕ) (ha5 : 5 ≤ a) (ha_hi : (a : ℝ) ≤ Real.logb 2 (m : ℝ) / 2)
    (X Y : Finset (Fin N))
    (hX_ge : (a : ℝ) ^ 3 * Real.sqrt (m : ℝ) ≤ (X.card : ℝ))
    (hY_ge : (2 : ℝ) ^ ((450 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) ≤ (Y.card : ℝ))
    (hmono : IsRedMonoPair H Finset.univ X Y ∨ IsBlueMonoPair H Finset.univ X Y) :
    ∃ X' Y' : Finset (Fin N),
      2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) ≤ (X'.card : ℝ) ∧
      (2 : ℝ) ^ (-(396 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) * (Y.card : ℝ) ≤ (Y'.card : ℝ) ∧
      (IsRedMonoPair H Finset.univ X' Y' ∨ IsBlueMonoPair H Finset.univ X' Y') := by
  -- Prove the WLOG red version for an arbitrary graph `H₀` and apply to `H` or `Hᶜ`!
  suffices hred : ∀ (H₀ : SimpleGraph (Fin N)) [DecidableRel H₀.Adj],
      ¬ HasCopy H₀ G →
      IsRedMonoPair H₀ Finset.univ X Y →
      ∃ X' Y' : Finset (Fin N),
        2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) ≤ (X'.card : ℝ) ∧
        (2 : ℝ) ^ (-(396 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) * (Y.card : ℝ) ≤ (Y'.card : ℝ) ∧
        (IsRedMonoPair H₀ Finset.univ X' Y' ∨ IsBlueMonoPair H₀ Finset.univ X' Y') by
    rcases hmono with hR | hB
    · exact hred H hnoRed hR
    · have hR_compl : IsRedMonoPair Hᶜ Finset.univ X Y :=
        ⟨hB.1, hB.2.1, hB.2.2.1, fun x hx y hy hxy => ⟨hxy, hB.2.2.2 x hx y hy hxy⟩⟩
      obtain ⟨X', Y', hX', hY', hcol'⟩ := hred Hᶜ hnoBlue hR_compl
      refine ⟨X', Y', hX', hY', ?_⟩
      rcases hcol' with hRc | hBc
      · exact Or.inr ⟨hRc.1, hRc.2.1, hRc.2.2.1, fun x hx y hy hxy => (hRc.2.2.2 x hx y hy hxy).2⟩
      · refine Or.inl ⟨hBc.1, hBc.2.1, hBc.2.2.1, fun x hx y hy hxy => ?_⟩
        by_contra hnadj
        exact hBc.2.2.2 x hx y hy hxy ⟨hxy, hnadj⟩
  intro H₀ _ hnoCopy hRpair
  have hn_le_2m : n ≤ 2 * m := hm_eq ▸ card_le_two_mul_edges G hnoiso
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrtm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  -- If `n ≤ |X|`, then `G` embeds directly into the red clique `X` — contradiction!
  have hX_lt_n : X.card < n := by
    by_contra hge
    push Not at hge
    obtain ⟨X₀, hX₀X, hX₀card⟩ := Finset.exists_subset_card_eq hge
    have heq : Fintype.card X₀ = n := by rw [Fintype.card_coe, hX₀card]
    let e : Fin n ≃ X₀ := (Fintype.equivFinOfCardEq heq).symm
    let f : Fin n ↪ Fin N := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
    refine hnoCopy ⟨f, fun u v huv => ?_⟩
    have hne : f u ≠ f v := fun h => G.loopless.irrefl u (f.injective h ▸ huv)
    exact hRpair.2.2.2 (f u) (hX₀X (e u).2) (f v) (Finset.mem_union_left Y (hX₀X (e v).2)) hne
  -- Remove `|X|` highest-degree vertices `A` from `G`; let `G'` be induced on `V' = univ \ A`.
  obtain ⟨A, hAcard, hAdeg⟩ := exists_high_deg_removal G m X.card hm_eq (le_of_lt hX_lt_n)
  let V' : Finset (Fin n) := Finset.univ \ A
  have hV'card : V'.card = n - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hAcard]
  have hn'_pos : 1 ≤ V'.card := by omega
  let eV' : Fin V'.card ≃ V' := (Fintype.equivFinOfCardEq (Fintype.card_coe V')).symm
  let G' : SimpleGraph (Fin V'.card) :=
    { Adj := fun i j => G.Adj (eV' i).1 (eV' j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
  let : DecidableRel G'.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (eV' i).1 (eV' j).1))
  -- `H₀` restricted to `Y` has NO copy of `G'` (otherwise extend by `A ≃ X` to copy `G`!).
  have hfree_Y : ¬ HasCopyIn H₀ Y G' := by
    rintro ⟨f', hf'Y, hf'adj⟩
    have heA : Fintype.card A = Fintype.card X := by rw [Fintype.card_coe, Fintype.card_coe, hAcard]
    let eAX : A ≃ X := Fintype.equivOfCardEq heA
    let embFun : Fin n → Fin N := fun v =>
      if hv : v ∈ A then (eAX ⟨v, hv⟩).1 else f' (eV'.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    have hemb_inj : Function.Injective embFun := by
      intro u v huv
      dsimp only [embFun] at huv
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp only [hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (eAX.injective (Subtype.ext huv))
      · exfalso
        simp only [hu, hv, ↓reduceDIte] at huv
        exact Finset.disjoint_left.mp hRpair.2.2.1 (eAX ⟨u, hu⟩).2 (huv ▸ hf'Y _)
      · exfalso
        simp only [hu, hv, ↓reduceDIte] at huv
        exact Finset.disjoint_left.mp hRpair.2.2.1 (eAX ⟨v, hv⟩).2 (huv.symm ▸ hf'Y _)
      · simp only [hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (eV'.symm.injective (f'.injective huv))
    refine hnoCopy ⟨⟨embFun, hemb_inj⟩, fun u v huv => ?_⟩
    change H₀.Adj (embFun u) (embFun v)
    have hne_uv : embFun u ≠ embFun v := fun h => G.loopless.irrefl u (hemb_inj h ▸ huv)
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · have hu_eq : embFun u = (eAX ⟨u, hu⟩).1 := by simp only [embFun, hu, ↓reduceDIte]
      have hv_eq : embFun v = (eAX ⟨v, hv⟩).1 := by simp only [embFun, hv, ↓reduceDIte]
      rw [hu_eq, hv_eq] at hne_uv ⊢
      exact hRpair.2.2.2 _ (eAX ⟨u, hu⟩).2 _ (Finset.mem_union_left Y (eAX ⟨v, hv⟩).2) hne_uv
    · have hu_eq : embFun u = (eAX ⟨u, hu⟩).1 := by simp only [embFun, hu, ↓reduceDIte]
      have hv_eq : embFun v = f' (eV'.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) := by
        simp only [embFun, hv, ↓reduceDIte]
      rw [hu_eq, hv_eq] at hne_uv ⊢
      exact hRpair.2.2.2 _ (eAX ⟨u, hu⟩).2 _ (Finset.mem_union_right X (hf'Y _)) hne_uv
    · have hu_eq : embFun u = f' (eV'.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩) := by
        simp only [embFun, hu, ↓reduceDIte]
      have hv_eq : embFun v = (eAX ⟨v, hv⟩).1 := by simp only [embFun, hv, ↓reduceDIte]
      rw [hu_eq, hv_eq] at hne_uv ⊢
      exact (hRpair.2.2.2 _ (eAX ⟨v, hv⟩).2 _ (Finset.mem_union_right X (hf'Y _)) hne_uv.symm).symm
    · have hu_eq : embFun u = f' (eV'.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩) := by
        simp only [embFun, hu, ↓reduceDIte]
      have hv_eq : embFun v = f' (eV'.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) := by
        simp only [embFun, hv, ↓reduceDIte]
      rw [hu_eq, hv_eq]
      refine hf'adj _ _ ?_
      change G.Adj (eV' (eV'.symm _)).1 (eV' (eV'.symm _)).1
      simpa using huv
  -- Bound the maximum degree of `G'`: `Δ = max 1 (Nat.floor (2 * √m / a^3))`.
  let Δ : ℕ := max 1 (Nat.floor (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3))
  have hΔ1 : 1 ≤ Δ := le_max_left _ _
  have hmaxdeg_G' : ∀ i : Fin V'.card, (Finset.univ.filter (G'.Adj i)).card ≤ Δ := by
    intro i
    have hdeg_le : (Finset.univ.filter (G'.Adj i)).card ≤ (Finset.univ.filter (G.Adj (eV' i).1)).card := by
      have hinj : ∀ x ∈ Finset.univ.filter (G'.Adj i), (eV' x).1 ∈ Finset.univ.filter (G.Adj (eV' i).1) := by
        intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      exact Finset.card_le_card_of_injOn (fun x => (eV' x).1) hinj
        (fun x _ y _ h => eV'.injective (Subtype.ext h))
    have hmul := hAdeg (eV' i).1 (eV' i).2
    have hdegR : ((Finset.univ.filter (G.Adj (eV' i).1)).card : ℝ) ≤
        2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3 := by
      have hmulR : ((Finset.univ.filter (G.Adj (eV' i).1)).card : ℝ) * ((X.card : ℝ) + 1) ≤ 2 * (m : ℝ) := by
        exact_mod_cast hmul
      have hXpos : (0 : ℝ) < (a : ℝ) ^ 3 * Real.sqrt (m : ℝ) := by positivity
      have h1 : ((Finset.univ.filter (G.Adj (eV' i).1)).card : ℝ) * ((a : ℝ) ^ 3 * Real.sqrt (m : ℝ)) ≤
          2 * (m : ℝ) := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
      nlinarith
    exact hdeg_le.trans ((Nat.le_floor hdegR).trans (le_max_right _ _))
  obtain ⟨hpoly1, hpoly2, hlogm_ge24⟩ := sudakov_poly_bounds hm_big ha5 ha_hi
  have ha3_le : (a : ℝ) ^ 3 ≤ 2 * Real.sqrt (m : ℝ) := by
    have h1 : (a : ℝ) ^ 3 ≤ (Real.logb 2 (m : ℝ) / 2) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt ha_pos) ha_hi 3
    have h2 : (Real.logb 2 (m : ℝ) / 2) ^ 3 = (Real.logb 2 (m : ℝ)) ^ 3 / 8 := by ring
    linarith [hpoly1]
  have hΔ_le : (Δ : ℝ) ≤ 2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos ha_pos 3)]; linarith
    have h2 : (Nat.floor (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3) : ℝ) ≤
        2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg (le_of_lt ha_pos) 3))
    dsimp only [Δ]
    push_cast
    exact max_le h1 h2
  -- Step 1: Apply `cor_2_6_dyadic` to `H₀` on `Y` with `L = 3 * a`!
  let L := 3 * a
  have hL3 : 3 ≤ L := by omega
  have h6L2Δ : ((6 * L ^ 2 * Δ : ℕ) : ℝ) ≤ 108 / (a : ℝ) * Real.sqrt (m : ℝ) := by
    push_cast
    dsimp only [L]; push_cast
    have hmul : 6 * (3 * (a : ℝ)) ^ 2 * (Δ : ℝ) ≤
        6 * (3 * (a : ℝ)) ^ 2 * (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg (by norm_num) (sq_nonneg _))
    have heq : 6 * (3 * (a : ℝ)) ^ 2 * (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3) =
        108 / (a : ℝ) * Real.sqrt (m : ℝ) := by field_simp; ring
    linarith
  have h8L2Δ : ((8 * L ^ 2 * Δ : ℕ) : ℝ) ≤ 144 / (a : ℝ) * Real.sqrt (m : ℝ) := by
    push_cast
    dsimp only [L]; push_cast
    have hmul : 8 * (3 * (a : ℝ)) ^ 2 * (Δ : ℝ) ≤
        8 * (3 * (a : ℝ)) ^ 2 * (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg (by norm_num) (sq_nonneg _))
    have heq : 8 * (3 * (a : ℝ)) ^ 2 * (2 * Real.sqrt (m : ℝ) / (a : ℝ) ^ 3) =
        144 / (a : ℝ) * Real.sqrt (m : ℝ) := by field_simp; ring
    linarith
  have h2m_le : (2 * m : ℝ) ≤ (2 : ℝ) ^ ((50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
    have h1 : (2 * m : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 (m : ℝ)) := by
      have hm_eq_pow : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
      have h2m : (2 * m : ℝ) = (2 : ℝ) ^ (1 + Real.logb 2 (m : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, ← hm_eq_pow]
      rw [h2m]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly2)
  have hY_cor26 : (2 : ℝ) ^ (8 * L ^ 2 * Δ) * (V'.card : ℝ) ≤ (Y.card : ℝ) := by
    have hV'le : (V'.card : ℝ) ≤ (2 * m : ℝ) := by
      have : V'.card ≤ 2 * m := by omega
      exact_mod_cast this
    calc (2 : ℝ) ^ (8 * L ^ 2 * Δ) * (V'.card : ℝ)
        ≤ (2 : ℝ) ^ ((144 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
          (2 : ℝ) ^ ((50 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) h8L2Δ)
              (hV'le.trans h2m_le) (Nat.cast_nonneg _)
              (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      _ = (2 : ℝ) ^ ((194 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((450 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (le_of_lt ha_pos))
              (Real.sqrt_nonneg _))
      _ ≤ (Y.card : ℝ) := hY_ge
  obtain ⟨S, hSY, hS_ge, hS_edges⟩ :=
    cor_2_6_dyadic H₀ hn'_pos hΔ1 G' hmaxdeg_G' Y hfree_Y L hL3 hY_cor26
  have hS_ge_pow : (2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) * (Y.card : ℝ) ≤ (S.card : ℝ) := by
    have h1 : (2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) ≤
        ((2 : ℝ) ^ (6 * L ^ 2 * Δ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      have hneg : -(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ) = -(108 / (a : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [hneg]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h6L2Δ)
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hS_ge
  -- Step 2: Apply `sparse_monochromatic_pair` to `H₀` on `S`!
  let ε : ℝ := ((2 : ℝ) ^ L)⁻¹
  let t : ℕ := Nat.ceil (2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ))
  obtain ⟨hε_pos, hε_le7, ht_ge_inv, hε_pos_bound, ht_bound⟩ :=
    sudakov_step2_bounds hm_big ha5 ha_hi hpoly2 hlogm_ge24
  have hS_big_ES : (t : ℝ) * ε ^ (-(16 : ℝ) * ε * (t : ℝ)) ≤ (S.card : ℝ) :=
    ht_bound.trans ((mul_le_mul_of_nonneg_left hY_ge
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))).trans hS_ge_pow)
  obtain ⟨X', Y', hX'c, hY'c, hcol'⟩ :=
    sparse_monochromatic_pair H₀ S ε hε_pos hε_le7 t ht_ge_inv hS_edges hS_big_ES
  have hSU : S ⊆ Finset.univ := Finset.subset_univ S
  refine ⟨X', Y', ?_, ?_, ?_⟩
  · have h1 : 2 * (2 : ℝ) ^ (2 * a) * Real.sqrt (m : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have h2 : (t : ℝ) ≤ (X'.card : ℝ) := by exact_mod_cast hX'c
    linarith
  · calc (2 : ℝ) ^ (-(396 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) * (Y.card : ℝ)
        = (2 : ℝ) ^ (-(288 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) *
          ((2 : ℝ) ^ (-(108 : ℝ) / (a : ℝ) * Real.sqrt (m : ℝ)) * (Y.card : ℝ)) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ ε ^ ((16 : ℝ) * ε * (t : ℝ)) * (S.card : ℝ) :=
          mul_le_mul hε_pos_bound hS_ge_pow
            (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (Nat.cast_nonneg _))
            (le_of_lt (Real.rpow_pos_of_pos hε_pos _))
      _ ≤ (Y'.card : ℝ) := hY'c
  · rcases hcol' with hR' | hB'
    · exact Or.inl ⟨hR'.1.trans hSU, hR'.2.1.trans hSU, hR'.2.2.1, hR'.2.2.2⟩
    · exact Or.inr ⟨hB'.1.trans hSU, hB'.2.1.trans hSU, hB'.2.2.1, hB'.2.2.2⟩

/-- **Erdős Problem #546 (JSP-000437) — Explicit Constant Form (Sudakov 2011):**
For every graph `G` on `Fin n` with `m ≥ 1` edges and no isolated vertices, and every
`N ≥ 2 ^ (16384 * √m)`, every 2-edge-coloring `H` of `K_N` contains a monochromatic copy of `G`. -/
theorem erdos_546_explicit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnoiso : HasNoIsolatedVertices G) (hm1 : 1 ≤ G.edgeFinset.card)
    (N : ℕ) (hN : (2 : ℝ) ^ ((16384 : ℝ) * Real.sqrt (G.edgeFinset.card : ℝ)) ≤ (N : ℝ))
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    HasCopy H G ∨ HasCopy Hᶜ G := by
  let m := G.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_le_2m : n ≤ 2 * m := card_le_two_mul_edges G hnoiso
  -- Helper: any monochromatic clique of size `≥ n` embeds `G`!
  have hembed_cliq : ∀ X : Finset (Fin N), n ≤ X.card →
      ((∀ x ∈ X, ∀ y ∈ X, x ≠ y → H.Adj x y) ∨ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ H.Adj x y)) →
      HasCopy H G ∨ HasCopy Hᶜ G := by
    intro X hXn hhom
    obtain ⟨X₀, hX₀X, hX₀c⟩ := Finset.exists_subset_card_eq hXn
    let e : Fin n ≃ X₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX₀c])).symm
    let f : Fin n ↪ Fin N := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
    rcases hhom with hcliq | hindep
    · left
      refine ⟨f, fun u v huv => ?_⟩
      have hne : f u ≠ f v := fun h => G.loopless.irrefl u (f.injective h ▸ huv)
      exact hcliq _ (hX₀X (e u).2) _ (hX₀X (e v).2) hne
    · right
      refine ⟨f, fun u v huv => ?_⟩
      have hne : f u ≠ f v := fun h => G.loopless.irrefl u (f.injective h ▸ huv)
      exact ⟨hne, hindep _ (hX₀X (e u).2) _ (hX₀X (e v).2) hne⟩
  -- Case 1: Small `m < 2^24` -> Erdős–Szekeres `R(2m, 2m) ≤ C(4m, 2m) ≤ 2^(4m) ≤ 2^(16384 √m)`!
  by_cases hsmall : m < 2 ^ 24
  · have hchoose_le : (2 * m + 2 * m).choose (2 * m) ≤ N := by
      have h1 : ((2 * m + 2 * m).choose (2 * m) : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by
        have : (2 * m + 2 * m).choose (2 * m) ≤ 2 ^ (4 * m) := by
          rw [show 2 * m + 2 * m = 4 * m by omega]
          exact Nat.choose_le_two_pow (4 * m) (2 * m)
        exact_mod_cast this
      have h2 : (4 * (m : ℝ)) ≤ 16384 * Real.sqrt (m : ℝ) := by
        have hsq : Real.sqrt (m : ℝ) ≤ 4096 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by exact_mod_cast (show m ≤ 4096 ^ 2 by omega)⟩
        have hmul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      have h3 : (2 : ℝ) ^ (4 * m) ≤ (2 : ℝ) ^ ((16384 : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      exact_mod_cast (h1.trans (h3.trans hN))
    obtain ⟨X, Y, _, hcol⟩ := monochromatic_pair_nat H (2 * m + 2 * m) (2 * m) (2 * m) rfl
      Finset.univ 1 le_rfl (by simpa [Finset.card_univ, Fintype.card_fin] using hchoose_le)
    rcases hcol with ⟨hXc, _, _, _, hXadj⟩ | ⟨hXc, _, _, _, hXnon⟩
    · exact hembed_cliq X (by omega) (Or.inl (fun x hx y hy hxy => hXadj x hx y (Finset.mem_union_left Y hy) hxy))
    · exact hembed_cliq X (by omega) (Or.inr (fun x hx y hy hxy => hXnon x hx y (Finset.mem_union_left Y hy) hxy))
  · -- Case 2: Large `m ≥ 2^24` -> Sudakov's iterative amplification with `a_i = 5 * 2^i`!
    push Not at hsmall
    by_contra hnoMono
    push Not at hnoMono
    obtain ⟨hnoRed, hnoBlue⟩ := hnoMono
    -- Initial monochromatic pair `(X₀, Y₀)` via Lemma 2.2 with `k = ℓ = ⌈125 * √m⌉` and `mY = ⌈2^(500 √m)⌉`!
    let k0 := Nat.ceil ((125 : ℝ) * Real.sqrt (m : ℝ))
    let mY0 := Nat.ceil ((2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)))
    have hsqrt_ge : (4096 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hm_pos)]
      exact_mod_cast (show 4096 ^ 2 ≤ m by omega)
    have hmY0_pos : 1 ≤ mY0 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have hinit_le : (k0 + k0).choose k0 * mY0 ≤ N := by
      have hk0_le : (k0 : ℝ) ≤ 126 * Real.sqrt (m : ℝ) := by
        have hlt : (k0 : ℝ) < 125 * Real.sqrt (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hmY0_le : (mY0 : ℝ) ≤ 2 * (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hlt : (mY0 : ℝ) < (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      have hch : ((k0 + k0).choose k0 : ℝ) ≤ (2 : ℝ) ^ ((252 : ℝ) * Real.sqrt (m : ℝ)) := by
        have h1 : ((k0 + k0).choose k0 : ℝ) ≤ (2 : ℝ) ^ (2 * k0) := by
          have : (k0 + k0).choose k0 ≤ 2 ^ (2 * k0) := by
            rw [show k0 + k0 = 2 * k0 by omega]; exact Nat.choose_le_two_pow _ _
          exact_mod_cast this
        rw [← Real.rpow_natCast] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))
      have hprod : ((k0 + k0).choose k0 : ℝ) * (mY0 : ℝ) ≤
          (2 : ℝ) ^ ((16384 : ℝ) * Real.sqrt (m : ℝ)) := by
        calc ((k0 + k0).choose k0 : ℝ) * (mY0 : ℝ)
            ≤ (2 : ℝ) ^ ((252 : ℝ) * Real.sqrt (m : ℝ)) *
              (2 * (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ))) :=
              mul_le_mul hch hmY0_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (1 + (752 : ℝ) * Real.sqrt (m : ℝ)) := by
              rw [show (2 : ℝ) ^ ((252 : ℝ) * Real.sqrt (m : ℝ)) *
                  (2 * (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ))) =
                (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ ((252 : ℝ) * Real.sqrt (m : ℝ)) *
                  (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ))) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ ((16384 : ℝ) * Real.sqrt (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact_mod_cast (hprod.trans hN)
    obtain ⟨X0, Y0, hY0c, hcol0⟩ := monochromatic_pair_nat H (k0 + k0) k0 k0 rfl
      Finset.univ mY0 hmY0_pos (by simpa [Finset.card_univ, Fintype.card_fin] using hinit_le)
    have hX0_ge : ((5 : ℕ) : ℝ) ^ 3 * Real.sqrt (m : ℝ) ≤ (X0.card : ℝ) := by
      have hk0 : X0.card = k0 := by rcases hcol0 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      rw [hk0]; norm_num; exact Nat.le_ceil _
    have hY0_ge : (2 : ℝ) ^ ((500 : ℝ) * Real.sqrt (m : ℝ)) ≤ (Y0.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hY0c)
    have hmono0 : IsRedMonoPair H Finset.univ X0 Y0 ∨ IsBlueMonoPair H Finset.univ X0 Y0 := by
      rcases hcol0 with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    -- Define `a i = 5 * 2^i`. By induction on `i`, while `a j ≤ log₂ m / 2` for all `j < i`,
    -- we have `(X_i, Y_i)` with `|X_i| ≥ (a i)^3 √m` and `|Y_i| ≥ 2 ^ ((341 + 792 / (a i)) * √m)`.
    let aSeq : ℕ → ℕ := fun i => 5 * 2 ^ i
    have hiter : ∀ i : ℕ, (∀ j < i, (aSeq j : ℝ) ≤ Real.logb 2 (m : ℝ) / 2) →
        ∃ Xi Yi : Finset (Fin N),
          (aSeq i : ℝ) ^ 3 * Real.sqrt (m : ℝ) ≤ (Xi.card : ℝ) ∧
          (2 : ℝ) ^ (((341 : ℝ) + (792 : ℝ) / (aSeq i : ℝ)) * Real.sqrt (m : ℝ)) ≤ (Yi.card : ℝ) ∧
          (IsRedMonoPair H Finset.univ Xi Yi ∨ IsBlueMonoPair H Finset.univ Xi Yi) := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨X0, Y0, by simpa [aSeq] using hX0_ge, ?_, hmono0⟩
        have hexp : ((341 : ℝ) + (792 : ℝ) / (aSeq 0 : ℝ)) * Real.sqrt (m : ℝ) ≤
            500 * Real.sqrt (m : ℝ) := by
          dsimp only [aSeq]; norm_num; nlinarith [Real.sqrt_nonneg (m : ℝ)]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hY0_ge
      | succ i' ih =>
        intro hle_all
        obtain ⟨Xi, Yi, hXi_ge, hYi_ge, hmonoi⟩ :=
          ih (fun j hj => hle_all j (Nat.lt_succ_of_lt hj))
        have hai_ge5 : 5 ≤ aSeq i' := by
          dsimp only [aSeq]
          have : 1 ≤ 2 ^ i' := Nat.one_le_two_pow
          omega
        have hai_hi : (aSeq i' : ℝ) ≤ Real.logb 2 (m : ℝ) / 2 := hle_all i' (Nat.lt_succ_self i')
        have hYi_450 : (2 : ℝ) ^ ((450 : ℝ) / (aSeq i' : ℝ) * Real.sqrt (m : ℝ)) ≤ (Yi.card : ℝ) := by
          have hexp : (450 : ℝ) / (aSeq i' : ℝ) * Real.sqrt (m : ℝ) ≤
              ((341 : ℝ) + (792 : ℝ) / (aSeq i' : ℝ)) * Real.sqrt (m : ℝ) := by
            have ha_pos : (0 : ℝ) < (aSeq i' : ℝ) := by exact_mod_cast (show 0 < aSeq i' by omega)
            have h1 : (450 : ℝ) / (aSeq i' : ℝ) ≤ 792 / (aSeq i' : ℝ) := by gcongr; norm_num
            nlinarith [Real.sqrt_nonneg (m : ℝ)]
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hYi_ge
        obtain ⟨X', Y', hX'_ge, hY'_ge, hmono'⟩ :=
          sudakov_amplification G m rfl hnoiso hsmall H hnoRed hnoBlue (aSeq i') hai_ge5 hai_hi
            Xi Yi hXi_ge hYi_450 hmonoi
        refine ⟨X', Y', ?_, ?_, hmono'⟩
        · -- `(aSeq (i' + 1))^3 = (2 * aSeq i')^3 ≤ 2^(2 * aSeq i') ≤ 2 * 2^(2 * aSeq i')`!
          have hcube : (aSeq (i' + 1) : ℝ) ^ 3 ≤ 2 * (2 : ℝ) ^ (2 * aSeq i') := by
            have h1 : aSeq (i' + 1) = 2 * aSeq i' := by dsimp only [aSeq]; rw [pow_succ]; ring
            have hnat : (2 * aSeq i') ^ 3 ≤ 2 ^ (2 * aSeq i') := cube_two_mul_le_two_pow (aSeq i') hai_ge5
            have hR : ((2 * aSeq i' : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * aSeq i') := by exact_mod_cast hnat
            rw [h1]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * aSeq i')]
          exact (mul_le_mul_of_nonneg_right hcube (Real.sqrt_nonneg _)).trans hX'_ge
        · -- `792 / a_i - 396 / a_i = 396 / a_i = 792 / (2 a_i) = 792 / a_{i+1}`!!
          have h1 : aSeq (i' + 1) = 2 * aSeq i' := by dsimp only [aSeq]; rw [pow_succ]; ring
          have ha_ne : (aSeq i' : ℝ) ≠ 0 := by exact_mod_cast (show aSeq i' ≠ 0 by omega)
          have hexp_eq : ((341 : ℝ) + (792 : ℝ) / (aSeq (i' + 1) : ℝ)) * Real.sqrt (m : ℝ) =
              (-(396 : ℝ) / (aSeq i' : ℝ) * Real.sqrt (m : ℝ)) +
              (((341 : ℝ) + (792 : ℝ) / (aSeq i' : ℝ)) * Real.sqrt (m : ℝ)) := by
            rw [h1]; push_cast; field_simp; ring
          calc (2 : ℝ) ^ (((341 : ℝ) + (792 : ℝ) / (aSeq (i' + 1) : ℝ)) * Real.sqrt (m : ℝ))
              = (2 : ℝ) ^ (-(396 : ℝ) / (aSeq i' : ℝ) * Real.sqrt (m : ℝ)) *
                (2 : ℝ) ^ (((341 : ℝ) + (792 : ℝ) / (aSeq i' : ℝ)) * Real.sqrt (m : ℝ)) := by
                  rw [hexp_eq, Real.rpow_add (by norm_num)]
            _ ≤ (2 : ℝ) ^ (-(396 : ℝ) / (aSeq i' : ℝ) * Real.sqrt (m : ℝ)) * (Yi.card : ℝ) := by gcongr
            _ ≤ (Y'.card : ℝ) := hY'_ge
    -- Pick the smallest `i` such that `Real.logb 2 m / 4 ≤ aSeq i`!
    have hex_cross : ∃ i : ℕ, Real.logb 2 (m : ℝ) / 4 ≤ (aSeq i : ℝ) := by
      refine ⟨Nat.ceil (Real.logb 2 (m : ℝ)), ?_⟩
      have h1 : Real.logb 2 (m : ℝ) ≤ (Nat.ceil (Real.logb 2 (m : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.logb 2 (m : ℝ)) : ℝ) ≤ (aSeq (Nat.ceil (Real.logb 2 (m : ℝ))) : ℝ) := by
        dsimp only [aSeq]
        have hlt : Nat.ceil (Real.logb 2 (m : ℝ)) < 2 ^ Nat.ceil (Real.logb 2 (m : ℝ)) :=
          Nat.lt_two_pow_self
        have : Nat.ceil (Real.logb 2 (m : ℝ)) ≤ 5 * 2 ^ Nat.ceil (Real.logb 2 (m : ℝ)) := by omega
        exact_mod_cast this
      linarith
    classical
    let iStar := Nat.find hex_cross
    have hiStar_ge : Real.logb 2 (m : ℝ) / 4 ≤ (aSeq iStar : ℝ) := Nat.find_spec hex_cross
    have hiStar_min : ∀ j < iStar, (aSeq j : ℝ) < Real.logb 2 (m : ℝ) / 4 := by
      intro j hj
      by_contra hge; push Not at hge
      exact Nat.find_min hex_cross hj hge
    have hlogm_ge24 : (24 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h1 : (2 : ℝ) ^ (24 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hsmall
      calc (24 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (24 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    have hiStar_pos : 1 ≤ iStar := by
      by_contra h0
      have hi0 : iStar = 0 := by omega
      rw [hi0] at hiStar_ge
      dsimp only [aSeq] at hiStar_ge
      norm_num at hiStar_ge
      linarith
    -- Since `iStar ≥ 1`, `aSeq (iStar - 1) < log₂ m / 4`, so `aSeq iStar = 2 * aSeq (iStar - 1) < log₂ m / 2`!
    have hiStar_hi : (aSeq iStar : ℝ) ≤ Real.logb 2 (m : ℝ) / 2 := by
      have hprev := hiStar_min (iStar - 1) (by omega)
      have h2eq : aSeq iStar = 2 * aSeq (iStar - 1) := by
        dsimp only [aSeq]
        have : iStar = (iStar - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [h2eq]; push_cast; linarith
    have hprev_all : ∀ j < iStar, (aSeq j : ℝ) ≤ Real.logb 2 (m : ℝ) / 2 := by
      intro j hj
      have := hiStar_min j hj
      linarith
    obtain ⟨Xi, Yi, hXi_ge, hYi_ge, hmonoi⟩ := hiter iStar hprev_all
    -- One final application of `sudakov_amplification` at `a = aSeq iStar` produces `X'` of size `≥ 2 * m ≥ n`!
    have hai_ge5 : 5 ≤ aSeq iStar := by
      dsimp only [aSeq]; have : 1 ≤ 2 ^ iStar := Nat.one_le_two_pow; omega
    have hYi_450 : (2 : ℝ) ^ ((450 : ℝ) / (aSeq iStar : ℝ) * Real.sqrt (m : ℝ)) ≤ (Yi.card : ℝ) := by
      have hexp : (450 : ℝ) / (aSeq iStar : ℝ) * Real.sqrt (m : ℝ) ≤
          ((341 : ℝ) + (792 : ℝ) / (aSeq iStar : ℝ)) * Real.sqrt (m : ℝ) := by
        have ha_pos : (0 : ℝ) < (aSeq iStar : ℝ) := by exact_mod_cast (show 0 < aSeq iStar by omega)
        have h1 : (450 : ℝ) / (aSeq iStar : ℝ) ≤ 792 / (aSeq iStar : ℝ) := by gcongr; norm_num
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hYi_ge
    obtain ⟨X', Y', hX'_ge, _, hmono'⟩ :=
      sudakov_amplification G m rfl hnoiso hsmall H hnoRed hnoBlue (aSeq iStar) hai_ge5 hiStar_hi
        Xi Yi hXi_ge hYi_450 hmonoi
    -- `|X'| ≥ 2 * 2^(2 * aSeq iStar) * √m ≥ 2 * √m * √m = 2 * m ≥ n`!
    have hX'_ge_n : n ≤ X'.card := by
      have h2pow : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ (2 * aSeq iStar) := by
        have hm_eq_pow : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
        rw [Real.sqrt_eq_rpow, hm_eq_pow, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      have h2m_le_X' : (2 * m : ℝ) ≤ (X'.card : ℝ) := by
        have hmul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
        calc (2 * m : ℝ) = 2 * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by nlinarith
          _ ≤ 2 * (2 : ℝ) ^ (2 * aSeq iStar) * Real.sqrt (m : ℝ) := by gcongr
          _ ≤ (X'.card : ℝ) := hX'_ge
      have h2m_nat : 2 * m ≤ X'.card := by exact_mod_cast h2m_le_X'
      omega
    have hmono_copy : HasCopy H G ∨ HasCopy Hᶜ G := by
      rcases hmono' with hR' | hB'
      · exact hembed_cliq X' hX'_ge_n (Or.inl (fun x hx y hy hxy => hR'.2.2.2 x hx y (Finset.mem_union_left Y' hy) hxy))
      · exact hembed_cliq X' hX'_ge_n (Or.inr (fun x hx y hy hxy => hB'.2.2.2 x hx y (Finset.mem_union_left Y' hy) hxy))
    rcases hmono_copy with hR | hB
    · exact hnoRed hR
    · exact hnoBlue hB

/-- **Erdős Problem #546 (JSP-000437) — General Finite Graph Form (Sudakov 2011):**
There exists an absolute constant `C > 0` such that for every finite graph `G` with `m ≥ 1`
edges and no isolated vertices, and every `N ≥ 2 ^ (C * √m)`, every 2-edge-coloring `H` of `K_N`
contains a monochromatic copy of `G`. -/
theorem erdos_546 :
    ∃ C > (0 : ℝ), ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      HasNoIsolatedVertices G → 1 ≤ G.edgeFinset.card →
      ∀ N : ℕ, (2 : ℝ) ^ (C * Real.sqrt (G.edgeFinset.card : ℝ)) ≤ (N : ℝ) →
      ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj],
        HasCopy H G ∨ HasCopy Hᶜ G := by
  refine ⟨16384, by norm_num, fun {W} _ _ G _ hnoiso hm1 N hN H _ => ?_⟩
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G0 : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
  let : DecidableRel G0.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
  have hnoiso0 : HasNoIsolatedVertices G0 := by
    intro i
    obtain ⟨w, hw⟩ := hnoiso (e.symm i)
    exact ⟨e w, by simpa [G0] using hw⟩
  -- `G0.edgeFinset.card = G.edgeFinset.card` via `Sym2.map e`.
  have hedge_eq : G0.edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun s _ => Sym2.map e.symm s) ?_ ?_ ?_
    · intro s hs
      rw [SimpleGraph.mem_edgeFinset] at hs ⊢
      induction s using Sym2.ind with
      | _ i j => simpa [G0] using hs
    · intro s₁ _ s₂ _ h
      exact Sym2.map.injective e.symm.injective h
    · intro s hs
      rw [SimpleGraph.mem_edgeFinset] at hs
      refine ⟨Sym2.map e s, ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        induction s using Sym2.ind with
        | _ u v => simpa [G0] using hs
      · rw [Sym2.map_map]
        have : (e.symm ∘ e) = id := funext (fun x => e.symm_apply_apply x)
        rw [this, Sym2.map_id]; rfl
  have hres := erdos_546_explicit G0 hnoiso0 (hedge_eq.symm ▸ hm1) N (hedge_eq.symm ▸ hN) H
  rcases hres with ⟨f, hf⟩ | ⟨f, hf⟩
  · left
    refine ⟨e.toEmbedding.trans f, fun u v huv => ?_⟩
    exact hf (e u) (e v) (by simpa [G0] using huv)
  · right
    refine ⟨e.toEmbedding.trans f, fun u v huv => ?_⟩
    exact hf (e u) (e v) (by simpa [G0] using huv)

end SudakovMain

end BasicGraph

end JSP000437
