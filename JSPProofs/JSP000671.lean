import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Erdős Problem #814 (JSP-000671) — Subgraphs of Minimum Degree k

Formalization of **Lisa Sauermann (2018/2019)**,
*"A proof of a conjecture of Erdős, Faudree, Rousseau and Schelp on subgraphs of minimum degree k"*,
J. Combin. Theory Ser. B 134 (2019), 36–75 (`arXiv:1705.09979`), resolving Erdős Problem #814
(Conjecture 1.2 of Erdős–Faudree–Rousseau–Schelp 1990) for every integer `k ≥ 2`.
-/

open scoped BigOperators
open Finset

namespace JSP000671

/-! ## Public Definitions -/

/-- The degree of vertex `v` inside the induced subgraph on `U`. -/
def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card

/-- A subset `U` of vertices induces a nonempty subgraph of minimum degree at least `k`. -/
def HasMinDegSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) : Prop :=
  U.Nonempty ∧ ∀ v ∈ U, k ≤ degIn G U v

/-- `G` has a nonempty induced subgraph on at most `(1 - ε) * |V|` vertices of minimum degree `≥ k`. -/
def HasSmallMinDegSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) : Prop :=
  ∃ S : Finset V, HasMinDegSubgraph G S k ∧ (S.card : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ)

/-! ## Section 1: Graph-Subset Primitives -/

section CorePrimitives

variable {V : Type*} [Fintype V] [DecidableEq V]

private def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)

private def numEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (edgesIn G U).card

private def incEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U X : Finset V) : Finset (Sym2 V) :=
  (edgesIn G U).filter (fun e => ∃ v ∈ e, v ∈ X)

private def eBar (G : SimpleGraph V) [DecidableRel G.Adj] (U X : Finset V) : ℕ :=
  (incEdges G U X).card

private def phi (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (U : Finset V) : ℤ :=
  ((k - 1 : ℕ) : ℤ) * (U.card : ℤ) - (numEdges G U : ℤ)

private def AdjToSet (G : SimpleGraph V) (v : V) (X : Finset V) : Prop :=
  ∃ x ∈ X, G.Adj v x

private def HasEdgeBetween (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

private def lowDeg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : ℕ) : Finset V :=
  U.filter (fun v => degIn G U v ≤ d)

private def eqDeg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : ℕ) : Finset V :=
  U.filter (fun v => degIn G U v = d)

private lemma mem_edgesIn {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u v : V} :
    s(u, v) ∈ edgesIn G U ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U := by
  simp only [edgesIn, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, h⟩; exact ⟨hadj, h u (Or.inl rfl), h v (Or.inr rfl)⟩
  · rintro ⟨hadj, hu, hv⟩
    refine ⟨hadj, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> assumption

private lemma mem_incEdges {G : SimpleGraph V} [DecidableRel G.Adj] {U X : Finset V} {u v : V} :
    s(u, v) ∈ incEdges G U X ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U ∧ (u ∈ X ∨ v ∈ X) := by
  simp only [incEdges, mem_filter, mem_edgesIn, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨hadj, hu, hv⟩, w, hw, hwX⟩
    rcases hw with rfl | rfl
    · exact ⟨hadj, hu, hv, Or.inl hwX⟩
    · exact ⟨hadj, hu, hv, Or.inr hwX⟩
  · rintro ⟨hadj, hu, hv, h⟩
    rcases h with huX | hvX
    · exact ⟨⟨hadj, hu, hv⟩, u, Or.inl rfl, huX⟩
    · exact ⟨⟨hadj, hu, hv⟩, v, Or.inr rfl, hvX⟩

private lemma numEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    numEdges G Finset.univ = G.edgeFinset.card := by
  unfold numEdges edgesIn; congr 1; ext e; simp

private lemma numEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    numEdges G ∅ = 0 := by
  unfold numEdges edgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  induction e using Sym2.ind with
  | _ u v => exact absurd (h u (Sym2.mem_mk_left u v)) (Finset.notMem_empty u)

private lemma degIn_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) (v : V) : degIn G U₁ v ≤ degIn G U₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma degIn_sdiff_lt {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U Y : Finset V} {v x : V} (hxU : x ∈ U) (hxY : x ∈ Y) (hadj : G.Adj v x) :
    degIn G (U \ Y) v + 1 ≤ degIn G U v := by
  have hsub : (U \ Y).filter (G.Adj v) ⊂ U.filter (G.Adj v) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun heq => ?_⟩
    have hx1 : x ∈ U.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxU, hadj⟩
    rw [← heq] at hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hxY
  exact Finset.card_lt_card hsub

private lemma degIn_eq_of_no_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) {v : V} (hno : ∀ w ∈ U₂ \ U₁, ¬ G.Adj v w) :
    degIn G U₁ v = degIn G U₂ v := by
  unfold degIn; congr 1; ext w
  simp only [mem_filter]
  constructor
  · rintro ⟨hw, hadj⟩; exact ⟨hsub hw, hadj⟩
  · rintro ⟨hw, hadj⟩
    by_cases hw1 : w ∈ U₁
    · exact ⟨hw1, hadj⟩
    · exact absurd hadj (hno w (Finset.mem_sdiff.mpr ⟨hw, hw1⟩))

private lemma degIn_le_card_sub_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v : V} (hv : v ∈ U) : degIn G U v ≤ U.card - 1 := by
  have hsub : U.filter (G.Adj v) ⊆ U.erase v := by
    intro w hw
    rw [mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hw.2), hw.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at this
  exact this

private lemma degIn_insert_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v w : V} (hv : v ∉ U) :
    degIn G (insert v U) w = degIn G U w + if G.Adj w v then 1 else 0 := by
  unfold degIn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hv (Finset.mem_filter.mp hm).1)]
  · omega

private lemma degIn_insert_self {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v : V} : degIn G (insert v U) v = degIn G U v := by
  unfold degIn; rw [Finset.filter_insert]; simp

private lemma edgesIn_sdiff_disjoint_incEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X : Finset V) : Disjoint (edgesIn G (U \ X)) (incEdges G U X) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [edgesIn, mem_filter] at he1
  rw [incEdges, mem_filter] at he2
  obtain ⟨v, hve, hvX⟩ := he2.2
  exact (Finset.mem_sdiff.mp (he1.2 v hve)).2 hvX

private lemma edgesIn_eq_sdiff_union_incEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X : Finset V) : edgesIn G U = edgesIn G (U \ X) ∪ incEdges G U X := by
  ext e
  simp only [edgesIn, incEdges, mem_union, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨he, hU⟩
    by_cases h : ∃ v ∈ e, v ∈ X
    · exact Or.inr ⟨⟨he, hU⟩, h⟩
    · push Not at h
      exact Or.inl ⟨he, fun v hv => ⟨hU v hv, h v hv⟩⟩
  · rintro (⟨he, h⟩ | ⟨⟨he, hU⟩, _⟩)
    · exact ⟨he, fun v hv => (h v hv).1⟩
    · exact ⟨he, hU⟩

private lemma numEdges_eq_sdiff_add_eBar (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X : Finset V) : numEdges G U = numEdges G (U \ X) + eBar G U X := by
  unfold numEdges eBar
  rw [edgesIn_eq_sdiff_union_incEdges G U X,
    Finset.card_union_of_disjoint (edgesIn_sdiff_disjoint_incEdges G U X)]

private lemma phi_sdiff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {U X : Finset V} (hXU : X ⊆ U) :
    phi G k (U \ X) = phi G k U - (((k - 1 : ℕ) : ℤ) * (X.card : ℤ) - (eBar G U X : ℤ)) := by
  unfold phi
  have hc : ((U \ X).card : ℤ) + (X.card : ℤ) = (U.card : ℤ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hXU
  have he : (numEdges G U : ℤ) = (numEdges G (U \ X) : ℤ) + (eBar G U X : ℤ) := by
    exact_mod_cast numEdges_eq_sdiff_add_eBar G U X
  nlinarith

private lemma eBar_mono_left {G : SimpleGraph V} [DecidableRel G.Adj] {U₁ U₂ X : Finset V}
    (h : U₁ ⊆ U₂) : eBar G U₁ X ≤ eBar G U₂ X := by
  refine Finset.card_le_card (fun e he => ?_)
  rw [incEdges, mem_filter] at he ⊢
  rw [edgesIn, mem_filter] at he ⊢
  exact ⟨⟨he.1.1, fun v hv => h (he.1.2 v hv)⟩, he.2⟩

private lemma eBar_union_eq_add_sdiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X Y : Finset V) : eBar G U (X ∪ Y) = eBar G U X + eBar G (U \ X) Y := by
  have h1 := numEdges_eq_sdiff_add_eBar G U (X ∪ Y)
  have h2 := numEdges_eq_sdiff_add_eBar G U X
  have h3 := numEdges_eq_sdiff_add_eBar G (U \ X) Y
  have hsd : (U \ X) \ Y = U \ (X ∪ Y) := by
    ext x; simp only [mem_sdiff, mem_union]; tauto
  rw [hsd] at h3
  omega

private lemma eBar_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) : eBar G U {v} = degIn G U v := by
  unfold eBar degIn
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    exact mem_incEdges.mpr ⟨hw.2, hv, hw.1, Or.inl (Finset.mem_singleton_self v)⟩
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_incEdges] at he
      rcases he with ⟨hadj, haU, hbU, ha | hb⟩
      · rw [Finset.mem_singleton] at ha; subst ha
        exact ⟨b, Finset.mem_filter.mpr ⟨hbU, hadj⟩, rfl⟩
      · rw [Finset.mem_singleton] at hb; subst hb
        exact ⟨a, Finset.mem_filter.mpr ⟨haU, hadj.symm⟩, Sym2.eq_swap⟩

private lemma eBar_union_add_inter_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X Y : Finset V) : eBar G U (X ∪ Y) + eBar G U (X ∩ Y) ≤ eBar G U X + eBar G U Y := by
  unfold eBar
  have hun : incEdges G U (X ∪ Y) = incEdges G U X ∪ incEdges G U Y := by
    ext e; simp only [incEdges, mem_filter, mem_union]
    constructor
    · rintro ⟨he, v, hve, hvX | hvY⟩
      · exact Or.inl ⟨he, v, hve, hvX⟩
      · exact Or.inr ⟨he, v, hve, hvY⟩
    · rintro (⟨he, v, hve, hvX⟩ | ⟨he, v, hve, hvY⟩)
      · exact ⟨he, v, hve, Or.inl hvX⟩
      · exact ⟨he, v, hve, Or.inr hvY⟩
  have hint : incEdges G U (X ∩ Y) ⊆ incEdges G U X ∩ incEdges G U Y := by
    intro e he
    rw [incEdges, mem_filter] at he
    obtain ⟨v, hve, hv⟩ := he.2
    rw [mem_inter] at hv ⊢
    exact ⟨mem_filter.mpr ⟨he.1, v, hve, hv.1⟩, mem_filter.mpr ⟨he.1, v, hve, hv.2⟩⟩
  rw [hun]
  have h1 := Finset.card_union_add_card_inter (incEdges G U X) (incEdges G U Y)
  have h2 := Finset.card_le_card hint
  omega

private lemma eBar_union_le_of_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {U X Y : Finset V} {x y : V} (hxU : x ∈ U) (hyU : y ∈ U) (hxX : x ∈ X) (hyY : y ∈ Y)
    (hadj : G.Adj x y) : eBar G U (X ∪ Y) + 1 ≤ eBar G U X + eBar G U Y := by
  unfold eBar
  have hun : incEdges G U (X ∪ Y) = incEdges G U X ∪ incEdges G U Y := by
    ext e; simp only [incEdges, mem_filter, mem_union]
    constructor
    · rintro ⟨he, v, hve, hvX | hvY⟩
      · exact Or.inl ⟨he, v, hve, hvX⟩
      · exact Or.inr ⟨he, v, hve, hvY⟩
    · rintro (⟨he, v, hve, hvX⟩ | ⟨he, v, hve, hvY⟩)
      · exact ⟨he, v, hve, Or.inl hvX⟩
      · exact ⟨he, v, hve, Or.inr hvY⟩
  have hmem : s(x, y) ∈ incEdges G U X ∩ incEdges G U Y := by
    rw [mem_inter, mem_incEdges, mem_incEdges]
    exact ⟨⟨hadj, hxU, hyU, Or.inl hxX⟩, ⟨hadj, hxU, hyU, Or.inr hyY⟩⟩
  have hpos : 1 ≤ (incEdges G U X ∩ incEdges G U Y).card := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
  rw [hun]
  have h1 := Finset.card_union_add_card_inter (incEdges G U X) (incEdges G U Y)
  omega

private lemma eBar_sdiff_lt_of_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {U Y D : Finset V} {y d : V} (hyU : y ∈ U) (hdU : d ∈ U) (hyY : y ∈ Y) (hdD : d ∈ D)
    (hadj : G.Adj y d) : eBar G (U \ Y) D + 1 ≤ eBar G U D := by
  have hsub : incEdges G (U \ Y) D ⊂ incEdges G U D := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he => ?_, fun heq => ?_⟩
    · rw [incEdges, mem_filter] at he ⊢
      rw [edgesIn, mem_filter] at he ⊢
      exact ⟨⟨he.1.1, fun v hv => (Finset.mem_sdiff.mp (he.1.2 v hv)).1⟩, he.2⟩
    · have hmem : s(y, d) ∈ incEdges G U D := mem_incEdges.mpr ⟨hadj, hyU, hdU, Or.inr hdD⟩
      rw [← heq, mem_incEdges] at hmem
      exact (Finset.mem_sdiff.mp hmem.2.1).2 hyY
  exact Finset.card_lt_card hsub

private lemma eBar_biUnion_le {ι : Type*} [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (I : Finset ι) (f : ι → Finset V) :
    eBar G U (I.biUnion f) ≤ ∑ i ∈ I, eBar G U (f i) := by
  have hsub : incEdges G U (I.biUnion f) ⊆ I.biUnion (fun i => incEdges G U (f i)) := by
    intro e he
    rw [incEdges, mem_filter] at he
    obtain ⟨v, hve, hv⟩ := he.2
    rw [mem_biUnion] at hv ⊢
    obtain ⟨i, hi, hvf⟩ := hv
    exact ⟨i, hi, mem_filter.mpr ⟨he.1, v, hve, hvf⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma eBar_union_le (G : SimpleGraph V) [DecidableRel G.Adj] (U X Y : Finset V) :
    eBar G U (X ∪ Y) ≤ eBar G U X + eBar G U Y := by
  have := eBar_union_add_inter_le G U X Y; omega

private lemma eBar_empty (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    eBar G U ∅ = 0 := by
  unfold eBar incEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ ⟨v, _, hv⟩; exact Finset.notMem_empty v hv

private lemma eBar_self (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    eBar G U U = numEdges G U := by
  have h := numEdges_eq_sdiff_add_eBar G U U
  rw [Finset.sdiff_self, numEdges_empty] at h
  omega

private lemma sum_degIn_eq_two_mul_numEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ v ∈ U, degIn G U v = 2 * numEdges G U := by
  induction U using Finset.induction_on with
  | empty => simp [numEdges_empty]
  | insert v U hv ih =>
    have h1 : numEdges G (insert v U) = numEdges G U + degIn G U v := by
      have h := numEdges_eq_sdiff_add_eBar G (insert v U) {v}
      rw [show insert v U \ {v} = U by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | hx, hne⟩; exact absurd rfl hne; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hv (h ▸ hx)⟩] at h
      rw [eBar_singleton G (Finset.mem_insert_self v U), degIn_insert_self] at h
      exact h
    rw [Finset.sum_insert hv, degIn_insert_self]
    have hsum : ∑ w ∈ U, degIn G (insert v U) w =
        (∑ w ∈ U, degIn G U w) + ∑ w ∈ U, (if G.Adj w v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => degIn_insert_eq hv)
    have hind : ∑ w ∈ U, (if G.Adj w v then 1 else 0) = degIn G U v := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
      unfold degIn; congr 1; ext w
      simp only [mem_filter, G.adj_comm]
    rw [hsum, hind, ih, h1]; omega

private lemma two_mul_numEdges_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * numEdges G U ≤ U.card * (U.card - 1) := by
  rw [← sum_degIn_eq_two_mul_numEdges]
  calc ∑ v ∈ U, degIn G U v
      ≤ ∑ _v ∈ U, (U.card - 1) := Finset.sum_le_sum (fun v hv => degIn_le_card_sub_one hv)
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma numEdges_mono {G : SimpleGraph V} [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) : numEdges G U₁ ≤ numEdges G U₂ := by
  refine Finset.card_le_card (fun e he => ?_)
  rw [edgesIn, mem_filter] at he ⊢
  exact ⟨he.1, fun v hv => h (he.2 v hv)⟩

end CorePrimitives

/-! ## Section 2: Fact 1.1 and Lemma 2.2 (Appendix of Sauermann 2018) -/

section FactAndLemma22

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Fact 1.1 (Erdős–Faudree–Rousseau–Schelp 1990):**
If `k ≥ 2`, `k - 1 ≤ |U|`, and `2 * (k - 1) * |U| ≤ 2 * e(U) + (k - 2) * (k + 1)`,
then `U` contains a nonempty induced subgraph of minimum degree at least `k`. -/
private lemma fact_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (U : Finset V) (hU : k - 1 ≤ U.card)
    (he : 2 * (k - 1) * U.card ≤ 2 * numEdges G U + (k - 2) * (k + 1)) :
    ∃ S ⊆ U, HasMinDegSubgraph G S k := by
  suffices ∀ m (W : Finset V), W.card = m → k - 1 ≤ W.card →
      2 * (k - 1) * W.card ≤ 2 * numEdges G W + (k - 2) * (k + 1) →
      ∃ S ⊆ W, HasMinDegSubgraph G S k from this U.card U rfl hU he
  intro m
  induction m with
  | zero => intro W hW hge _; omega
  | succ m' ih =>
    intro W hW hge hWe
    by_cases hmin : ∀ v ∈ W, k ≤ degIn G W v
    · exact ⟨W, Subset.refl W, Finset.card_pos.mp (by omega), hmin⟩
    · push Not at hmin
      obtain ⟨v, hvW, hvdeg⟩ := hmin
      have hcard_gt : k - 1 < W.card := by
        by_contra hle
        have hEq : W.card = k - 1 := by omega
        have hmax := two_mul_numEdges_le G W
        rw [hEq] at hmax hWe
        have hquad : (k - 1) * (k - 1 - 1) + (k - 2) * (k + 1) < 2 * (k - 1) * (k - 1) := by
          have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          have hk11 : ((k - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          zify; rw [hk1, hk2, hk11]; nlinarith
        omega
      let W' := W.erase v
      have hW'c : W'.card = m' := by rw [Finset.card_erase_of_mem hvW, hW]; omega
      have hW'e : numEdges G W = numEdges G W' + degIn G W v := by
        have h := numEdges_eq_sdiff_add_eBar G W {v}
        rw [Finset.sdiff_singleton_eq_erase, eBar_singleton G hvW] at h
        exact h
      have hW'ineq : 2 * (k - 1) * W'.card ≤ 2 * numEdges G W' + (k - 2) * (k + 1) := by
        have h1 : W.card = W'.card + 1 := by rw [Finset.card_erase_of_mem hvW]; omega
        have h2 : degIn G W v ≤ k - 1 := by omega
        nlinarith
      obtain ⟨S, hSW', hS⟩ := ih W' hW'c (by omega) hW'ineq
      exact ⟨S, hSW'.trans (Finset.erase_subset v W), hS⟩

/-- Greedy red/blue coloring step for Lemma 2.2 (Appendix of Sauermann 2018). -/
private lemma lemma_2_2_greedy (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k)
    (T : Finset V) (hT_ne : T.Nonempty)
    (hT_pos : ∀ w ∈ T, 1 ≤ degIn H Finset.univ w)
    (hT_deg : ∀ w ∈ T, degIn H Finset.univ w < 9 * k)
    (hT_nadj : ∀ w ∈ T, ∀ v : V, H.Adj w v → k + 1 ≤ degIn H Finset.univ v) :
    ∃ R B : Finset V, Disjoint R B ∧ T ⊆ R ∪ B ∧ B.Nonempty ∧
      (R ∪ B).card ≤ 9 * k ^ 2 * R.card ∧
      ∀ v : V, v ∉ R → AdjToSet H v R → k ≤ (B.filter (H.Adj v)).card := by
  suffices ∀ rem (R B : Finset V), (T \ (R ∪ B)).card = rem →
      Disjoint R B → (R ∪ B).card ≤ 9 * k ^ 2 * R.card →
      (R.Nonempty → B.Nonempty) →
      (∀ v : V, v ∉ R → AdjToSet H v R → k ≤ (B.filter (H.Adj v)).card) →
      ∃ R' B' : Finset V, Disjoint R' B' ∧ T ⊆ R' ∪ B' ∧ (R ⊆ R') ∧
        (R'.Nonempty → B'.Nonempty) ∧ (R' ∪ B').card ≤ 9 * k ^ 2 * R'.card ∧
        ∀ v : V, v ∉ R' → AdjToSet H v R' → k ≤ (B'.filter (H.Adj v)).card by
    obtain ⟨R', B', hdisj, hTsub, _, hBne, hcard, hblue⟩ :=
      this (T \ (∅ ∪ ∅)).card ∅ ∅ rfl (Finset.disjoint_empty_left ∅) (by simp) (by simp)
        (fun _ _ ⟨x, hx, _⟩ => absurd hx (Finset.notMem_empty x))
    have hRne : R'.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.card_empty, mul_zero, Finset.empty_union, Nat.le_zero, Finset.card_eq_zero] at hcard
      rw [hem, hcard, Finset.union_empty] at hTsub
      obtain ⟨w, hw⟩ := hT_ne
      exact Finset.notMem_empty w (hTsub hw)
    exact ⟨R', B', hdisj, hTsub, hBne hRne, hcard, hblue⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro R B hrem hdisj hcard hBne hblue
    by_cases hsub : T ⊆ R ∪ B
    · exact ⟨R, B, hdisj, hsub, Subset.refl R, hBne, hcard, hblue⟩
    · rw [Finset.not_subset] at hsub
      obtain ⟨w, hwT, hwRB⟩ := hsub
      have hwR : w ∉ R := fun h => hwRB (Finset.mem_union_left B h)
      have hwB : w ∉ B := fun h => hwRB (Finset.mem_union_right R h)
      let R1 := insert w R
      classical
      let freshNbrs := (Finset.univ.filter (H.Adj w)).filter (fun v => ¬ AdjToSet H v R)
      have hpick : ∀ v ∈ freshNbrs, ∃ Sv : Finset V,
          Sv ⊆ (Finset.univ.filter (H.Adj v)) \ R1 ∧ Sv.card = k := by
        intro v hv
        rw [mem_filter, mem_filter] at hv
        have hdegv : k + 1 ≤ (Finset.univ.filter (H.Adj v)).card := hT_nadj w hwT v hv.1.2
        have hinter : (Finset.univ.filter (H.Adj v)) \ R1 =
            (Finset.univ.filter (H.Adj v)).erase w := by
          ext u; simp only [R1, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          constructor
          · rintro ⟨hadj, hnu⟩
            exact ⟨fun h => hnu (Or.inl h), hadj⟩
          · rintro ⟨hne, hadj⟩
            refine ⟨hadj, ?_⟩
            rintro (rfl | huR)
            · exact hne rfl
            · exact hv.2 ⟨u, huR, hadj⟩
        have hcard_ge : k ≤ ((Finset.univ.filter (H.Adj v)) \ R1).card := by
          rw [hinter, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hv.1.2.symm⟩)]
          omega
        exact Finset.exists_subset_card_eq hcard_ge
      choose Sfun hSsub hScard using hpick
      let Badd := freshNbrs.attach.biUnion (fun x => Sfun x.1 x.2)
      let B1 := B ∪ Badd
      have hdisj1 : Disjoint R1 B1 := by
        rw [Finset.disjoint_left]
        intro u huR1 huB1
        rw [mem_union] at huB1
        rcases huB1 with huB | huAdd
        · rw [mem_insert] at huR1
          rcases huR1 with rfl | huR
          · exact hwB huB
          · exact Finset.disjoint_left.mp hdisj huR huB
        · rw [mem_biUnion] at huAdd
          obtain ⟨x, _, hux⟩ := huAdd
          exact (Finset.mem_sdiff.mp (hSsub x.1 x.2 hux)).2 huR1
      have hBadd_card : Badd.card ≤ (9 * k - 1) * k := by
        have h1 : Badd.card ≤ ∑ x ∈ freshNbrs.attach, (Sfun x.1 x.2).card := Finset.card_biUnion_le
        have h2 : ∑ x ∈ freshNbrs.attach, (Sfun x.1 x.2).card = freshNbrs.card * k := by
          trans ∑ _x ∈ freshNbrs.attach, k
          · exact Finset.sum_congr rfl (fun x _ => hScard x.1 x.2)
          · rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
        have h3 : freshNbrs.card ≤ 9 * k - 1 := by
          have hle : freshNbrs.card ≤ (Finset.univ.filter (H.Adj w)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hwlt := hT_deg w hwT
          unfold degIn at hwlt
          omega
        nlinarith
      have hcard1 : (R1 ∪ B1).card ≤ 9 * k ^ 2 * R1.card := by
        have hun : R1 ∪ B1 = insert w ((R ∪ B) ∪ Badd) := by
          ext u; simp only [R1, B1, mem_union, mem_insert]; tauto
        rw [hun]
        have hle1 : (insert w ((R ∪ B) ∪ Badd)).card ≤ (R ∪ B).card + Badd.card + 1 := by
          have := Finset.card_insert_le w ((R ∪ B) ∪ Badd)
          have := Finset.card_union_le (R ∪ B) Badd
          omega
        have hR1c : R1.card = R.card + 1 := Finset.card_insert_of_notMem hwR
        rw [hR1c]
        have h9 : (9 * k - 1) * k + 1 ≤ 9 * k ^ 2 := by
          zify [show 1 ≤ 9 * k by omega]; nlinarith
        nlinarith
      have hBne1 : R1.Nonempty → B1.Nonempty := by
        intro _
        by_cases hRne : R.Nonempty
        · obtain ⟨b, hb⟩ := hBne hRne
          exact ⟨b, Finset.mem_union_left Badd hb⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hRne
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (hT_pos w hwT)
          have hvf : v ∈ freshNbrs := by
            rw [mem_filter]
            exact ⟨hv, fun ⟨x, hxR, _⟩ => Finset.notMem_empty x (hRne ▸ hxR)⟩
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hScard v hvf]; omega)
          exact ⟨b, Finset.mem_union_right B (Finset.mem_biUnion.mpr ⟨⟨v, hvf⟩, Finset.mem_attach _ _, hb⟩)⟩
      have hblue1 : ∀ v : V, v ∉ R1 → AdjToSet H v R1 → k ≤ (B1.filter (H.Adj v)).card := by
        intro v hvR1 ⟨x, hxR1, hvx⟩
        rw [mem_insert] at hxR1
        rcases hxR1 with rfl | hxR
        · by_cases hadjR : AdjToSet H v R
          · exact (hblue v (fun h => hvR1 (Finset.mem_insert_of_mem h)) hadjR).trans
              (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
          · have hvf : v ∈ freshNbrs := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvx.symm⟩, hadjR⟩
            have hSsubB1 : Sfun v hvf ⊆ B1.filter (H.Adj v) := by
              intro u hu
              rw [mem_filter]
              refine ⟨Finset.mem_union_right B ?_, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hSsub v hvf hu)).1).2⟩
              exact Finset.mem_biUnion.mpr ⟨⟨v, hvf⟩, Finset.mem_attach _ _, hu⟩
            rw [← hScard v hvf]
            exact Finset.card_le_card hSsubB1
        · exact (hblue v (fun h => hvR1 (Finset.mem_insert_of_mem h)) ⟨x, hxR, hvx⟩).trans
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
      have hrem1 : (T \ (R1 ∪ B1)).card < rem := by
        rw [← hrem]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
        · intro u hu
          rw [mem_sdiff] at hu ⊢
          exact ⟨hu.1, fun h => hu.2 (by
            rw [mem_union] at h ⊢
            rcases h with huR | huB
            · exact Or.inl (Finset.mem_insert_of_mem huR)
            · exact Or.inr (Finset.mem_union_left Badd huB))⟩
        · have hwmem : w ∈ T \ (R ∪ B) := Finset.mem_sdiff.mpr ⟨hwT, hwRB⟩
          rw [← heq, mem_sdiff] at hwmem
          exact hwmem.2 (Finset.mem_union_left B1 (Finset.mem_insert_self w R))
      obtain ⟨R', B', hd', ht', hRR', hBn', hc', hbl'⟩ :=
        ih (T \ (R1 ∪ B1)).card hrem1 R1 B1 rfl hdisj1 hcard1 hBne1 hblue1
      exact ⟨R', B', hd', ht', (Finset.subset_insert w R).trans hRR', hBn', hc', hbl'⟩

/-- **Lemma 2.2 (Sauermann 2018, Appendix):**
If `H` on `V` (`n = |V|`) has minimum degree `≥ k` (`k ≥ 2`) and at most `n / (3k)` vertices of
degree `k`, then `H` has a nonempty induced subgraph on at most `(1 - 1 / (27 k^2)) n` vertices
with minimum degree at least `k`. -/
private lemma lemma_2_2 {k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmin : HasMinDegSubgraph H Finset.univ k)
    (hvk : 3 * k * (eqDeg H Finset.univ k).card ≤ Fintype.card V) :
    ∃ S : Finset V, HasMinDegSubgraph H S k ∧
      27 * k ^ 2 * S.card ≤ (27 * k ^ 2 - 1) * Fintype.card V := by
  suffices ∀ m (H : SimpleGraph V) [DecidableRel H.Adj], H.edgeFinset.card = m →
      HasMinDegSubgraph H Finset.univ k →
      3 * k * (eqDeg H Finset.univ k).card ≤ Fintype.card V →
      ∃ S : Finset V, HasMinDegSubgraph H S k ∧
        27 * k ^ 2 * S.card ≤ (27 * k ^ 2 - 1) * Fintype.card V from
    this H.edgeFinset.card H rfl hmin hvk
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro H _ hm hmin hvk
    by_cases hhigh : ∃ u v : V, H.Adj u v ∧ k + 2 ≤ degIn H Finset.univ u ∧ k + 2 ≤ degIn H Finset.univ v
    · obtain ⟨u, v, huv, hdu, hdv⟩ := hhigh
      let H' : SimpleGraph V :=
        { Adj := fun a b => H.Adj a b ∧ s(a, b) ≠ s(u, v)
          symm := ⟨fun _ _ ⟨hab, hne⟩ => ⟨hab.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun a ⟨ha, _⟩ => H.loopless.irrefl a ha⟩ }
      have : DecidableRel H'.Adj := fun a b =>
        inferInstanceAs (Decidable (H.Adj a b ∧ s(a, b) ≠ s(u, v)))
      have hH'le : ∀ a b : V, H'.Adj a b → H.Adj a b := fun _ _ h => h.1
      have hdeg_ge : ∀ w : V, degIn H Finset.univ w ≤ degIn H' Finset.univ w + 1 := by
        intro w
        have hsub : Finset.univ.filter (H.Adj w) ⊆ insert (if w = u then v else u) (Finset.univ.filter (H'.Adj w)) := by
          intro x hx
          rw [mem_filter] at hx
          by_cases heq : s(w, x) = s(u, v)
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hwu, hxv⟩ | ⟨hwv, hxu⟩
            · subst hwu; subst hxv; simp
            · have hne : w ≠ u := by rw [hwv]; exact fun h => H.loopless.irrefl u (h ▸ huv)
              rw [hxu, Finset.mem_insert]; left; simp [hne]
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2, heq⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hdeg_unch : ∀ w : V, w ≠ u → w ≠ v → degIn H' Finset.univ w = degIn H Finset.univ w := by
        intro w hwu hwv
        unfold degIn; congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, H']
        constructor
        · exact fun h => h.1
        · intro hadj
          refine ⟨hadj, fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwu rfl
          · exact hwv rfl
      have hmin' : HasMinDegSubgraph H' Finset.univ k := by
        refine ⟨hmin.1, fun w _ => ?_⟩
        by_cases hwu : w = u
        · subst hwu; have := hdeg_ge w; omega
        · by_cases hwv : w = v
          · subst hwv; have := hdeg_ge w; omega
          · rw [hdeg_unch w hwu hwv]; exact hmin.2 w (Finset.mem_univ w)
      have heq_sub : eqDeg H' Finset.univ k ⊆ eqDeg H Finset.univ k := by
        intro w hw
        rw [eqDeg, mem_filter] at hw ⊢
        refine ⟨Finset.mem_univ w, ?_⟩
        by_cases hwu : w = u
        · subst hwu; have := hdeg_ge w; omega
        · by_cases hwv : w = v
          · subst hwv; have := hdeg_ge w; omega
          · rw [← hdeg_unch w hwu hwv]; exact hw.2
      have hvk' : 3 * k * (eqDeg H' Finset.univ k).card ≤ Fintype.card V :=
        (Nat.mul_le_mul_left _ (Finset.card_le_card heq_sub)).trans hvk
      have hm' : H'.edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact he.1
        · have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
          rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
          exact hmem.2 rfl
      obtain ⟨S, hSmin, hScard⟩ := ih H'.edgeFinset.card hm' H' rfl hmin' hvk'
      refine ⟨S, ⟨hSmin.1, fun w hw => (hSmin.2 w hw).trans ?_⟩, hScard⟩
      exact Finset.card_le_card (fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hx.1, hH'le w x hx.2⟩)
    · push Not at hhigh
      classical
      let n := Fintype.card V
      have hedge_le : numEdges H Finset.univ ≤ (k + 1) * n := by
        have hsub : edgesIn H Finset.univ ⊆
            (lowDeg H Finset.univ (k + 1)).biUnion (fun w => incEdges H Finset.univ {w}) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgesIn] at he
            by_cases ha : degIn H Finset.univ a ≤ k + 1
            · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
                mem_incEdges.mpr ⟨he.1, he.2.1, he.2.2, Or.inl (Finset.mem_singleton_self a)⟩⟩
            · have hb : degIn H Finset.univ b ≤ k + 1 := by
                have := hhigh a b he.1 (by omega); omega
              exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩,
                mem_incEdges.mpr ⟨he.1, he.2.1, he.2.2, Or.inr (Finset.mem_singleton_self b)⟩⟩
        calc numEdges H Finset.univ
            ≤ ∑ w ∈ lowDeg H Finset.univ (k + 1), eBar H Finset.univ {w} :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ lowDeg H Finset.univ (k + 1), (k + 1) := by
              refine Finset.sum_le_sum (fun w hw => ?_)
              rw [eBar_singleton H (Finset.mem_univ w)]
              exact (Finset.mem_filter.mp hw).2
          _ = (lowDeg H Finset.univ (k + 1)).card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ n * (k + 1) := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          _ = (k + 1) * n := mul_comm _ _
      let T1 := Finset.univ.filter (fun v => AdjToSet H v (eqDeg H Finset.univ k))
      let T2 := Finset.univ.filter (fun v => 9 * k ≤ degIn H Finset.univ v)
      let T := Finset.univ \ (T1 ∪ T2)
      have hT1 : 3 * T1.card ≤ n := by
        have hsub : T1 ⊆ (eqDeg H Finset.univ k).biUnion (fun w => Finset.univ.filter (H.Adj w)) := by
          intro v hv
          obtain ⟨w, hw, hvw⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvw.symm⟩⟩
        have hle : T1.card ≤ (eqDeg H Finset.univ k).card * k := by
          calc T1.card
              ≤ ∑ w ∈ eqDeg H Finset.univ k, (Finset.univ.filter (H.Adj w)).card :=
                (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ = ∑ _w ∈ eqDeg H Finset.univ k, k :=
                Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2)
            _ = (eqDeg H Finset.univ k).card * k := by rw [Finset.sum_const, smul_eq_mul]
        nlinarith
      have hT2 : 3 * T2.card ≤ n := by
        have hsum : 9 * k * T2.card ≤ ∑ v ∈ Finset.univ, degIn H Finset.univ v := by
          calc 9 * k * T2.card = ∑ _v ∈ T2, (9 * k) := by rw [Finset.sum_const, smul_eq_mul]; ring
            _ ≤ ∑ v ∈ T2, degIn H Finset.univ v :=
                Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
            _ ≤ ∑ v ∈ Finset.univ, degIn H Finset.univ v :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ T2)
        rw [sum_degIn_eq_two_mul_numEdges] at hsum
        have h2k : 2 * (k + 1) ≤ 3 * k := by omega
        have h3kn : 9 * k * T2.card ≤ 3 * k * n := by nlinarith
        have h3kpos : 0 < 3 * k := by omega
        exact Nat.le_of_mul_le_mul_left (by nlinarith : 3 * k * (3 * T2.card) ≤ 3 * k * n) h3kpos
      have hTcard : n ≤ 3 * T.card := by
        have hs1 : T.card + (T1 ∪ T2).card = n := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (T1 ∪ T2))
          rwa [Finset.card_univ] at this
        have hs2 : (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le T1 T2
        omega
      have hn_pos : 0 < n := Finset.card_pos.mpr hmin.1
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_pos : ∀ w ∈ T, 1 ≤ degIn H Finset.univ w := fun w _ =>
        (show 1 ≤ k by omega).trans (hmin.2 w (Finset.mem_univ w))
      have hT_deg : ∀ w ∈ T, degIn H Finset.univ w < 9 * k := by
        intro w hw
        have hwn2 : w ∉ T2 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right T1 h)
        by_contra hge; push Not at hge
        exact hwn2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge⟩)
      have hT_nadj : ∀ w ∈ T, ∀ v : V, H.Adj w v → k + 1 ≤ degIn H Finset.univ v := by
        intro w hw v hwv
        have hv_ge : k ≤ degIn H Finset.univ v := hmin.2 v (Finset.mem_univ v)
        have hv_ne : degIn H Finset.univ v ≠ k := by
          intro heq
          have hwn1 : w ∉ T1 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left T2 h)
          exact hwn1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, v,
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩, hwv⟩)
        omega
      obtain ⟨R, B, hdisj, hTsub, hBne, hRBcard, hblue⟩ :=
        lemma_2_2_greedy H hk T hT_ne hT_pos hT_deg hT_nadj
      let S := Finset.univ \ R
      have hBsubS : B ⊆ S := fun b hb =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, Finset.disjoint_right.mp hdisj hb⟩
      have hSmin : HasMinDegSubgraph H S k := by
        refine ⟨hBne.mono hBsubS, fun v hvS => ?_⟩
        have hvR : v ∉ R := (Finset.mem_sdiff.mp hvS).2
        by_cases hadjR : AdjToSet H v R
        · exact (hblue v hvR hadjR).trans (degIn_mono hBsubS v)
        · have heq : degIn H S v = degIn H Finset.univ v := by
            refine degIn_eq_of_no_adj (Finset.subset_univ S) (fun w hw => ?_)
            have hwR : w ∈ R := by
              by_contra h
              exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
            exact fun hvw => hadjR ⟨w, hwR, hvw⟩
          rw [heq]; exact hmin.2 v (Finset.mem_univ v)
      have hRcard : n ≤ 27 * k ^ 2 * R.card := by
        have h1 : T.card ≤ (R ∪ B).card := Finset.card_le_card hTsub
        nlinarith
      have hScard : 27 * k ^ 2 * S.card ≤ (27 * k ^ 2 - 1) * n := by
        have hs : S.card + R.card = n := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
          rwa [Finset.card_univ] at this
        have hpos : 1 ≤ 27 * k ^ 2 := by nlinarith
        zify [hpos] at hRcard hs ⊢
        nlinarith
      exact ⟨S, hSmin, hScard⟩

end FactAndLemma22

/-! ## Section 3: The `k = 2` Case of Erdős #814 (`ε₂ = 1 / 5`) -/

section CaseK2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple cycle of length `L ≥ 3` in `G[U]`. -/
private structure SimpleCycle (G : SimpleGraph V) (U : Finset V) (L : ℕ) where
  hL : 3 ≤ L
  v : Fin L → V
  hinj : Function.Injective v
  hmem : ∀ i, v i ∈ U
  hadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

private def SimpleCycle.verts {G : SimpleGraph V} {U : Finset V} {L : ℕ}
    (C : SimpleCycle G U L) : Finset V :=
  Finset.univ.image C.v

omit [Fintype V] in
private lemma SimpleCycle.verts_card {G : SimpleGraph V} {U : Finset V} {L : ℕ}
    (C : SimpleCycle G U L) : C.verts.card = L := by
  rw [SimpleCycle.verts, Finset.card_image_of_injective _ C.hinj, Finset.card_fin]

omit [Fintype V] in
private lemma SimpleCycle.verts_subset {G : SimpleGraph V} {U : Finset V} {L : ℕ}
    (C : SimpleCycle G U L) : C.verts ⊆ U := by
  intro x hx; rw [SimpleCycle.verts, mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx; exact C.hmem i

omit [Fintype V] in
private lemma SimpleCycle.minDeg2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {L : ℕ} (C : SimpleCycle G U L) : HasMinDegSubgraph G C.verts 2 := by
  have hL := C.hL
  refine ⟨⟨C.v ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun x hx => ?_⟩
  rw [SimpleCycle.verts, mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prv : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hprv_nxt : (prv.val + 1) % L = i.val := by
    dsimp only [prv]
    by_cases hi0 : i.val = 0
    · rw [hi0]; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 + 1 = L by omega]
    · have : (i.val + L - 1) % L = i.val - 1 := by
        rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have h1 : G.Adj (C.v i) (C.v nxt) := C.hadj i
  have h2 : G.Adj (C.v i) (C.v prv) := by
    have h := C.hadj prv
    have heq : (⟨(prv.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext hprv_nxt
    rw [heq] at h; exact h.symm
  have hne : C.v nxt ≠ C.v prv := by
    intro h
    have heq := congrArg Fin.val (C.hinj h)
    dsimp only [nxt, prv] at heq
    have hmod1 : (i.val + 1) % L = if i.val + 1 < L then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.val + 1 = L by omega, Nat.mod_self]
    have hmod2 : (i.val + L - 1) % L = if i.val = 0 then L - 1 else i.val - 1 := by
      split_ifs with hz
      · rw [hz, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2] at heq
    have hiLt := i.isLt
    split_ifs at heq <;> omega
  have hpair : ({C.v nxt, C.v prv} : Finset V) ⊆ C.verts.filter (G.Adj (C.v i)) := by
    intro y hy
    rw [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h2⟩
  calc 2 = ({C.v nxt, C.v prv} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ degIn G C.verts (C.v i) := Finset.card_le_card hpair

/-- Consecutive elements of `p` are adjacent in `G`. -/
private def AdjChain (G : SimpleGraph V) (p : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj (p[i]'(by omega)) (p[i + 1]'hi)

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_singleton (G : SimpleGraph V) (v : V) : AdjChain G [v] := by
  intro i hi; simp at hi

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_take {G : SimpleGraph V} {p : List V} (h : AdjChain G p) (n : ℕ) :
    AdjChain G (p.take n) := by
  intro i hi
  have hi' : i + 1 < p.length := by simp only [List.length_take] at hi; omega
  simpa only [List.getElem_take] using h i hi'

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_reverse {G : SimpleGraph V} {p : List V} (h : AdjChain G p) :
    AdjChain G p.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
  have hlt : p.length - 1 - (i + 1) + 1 < p.length := by omega
  have h2 := h (p.length - 1 - (i + 1)) hlt
  simp only [h1] at h2
  exact h2.symm

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_append {G : SimpleGraph V} {p q : List V}
    (hp : AdjChain G p) (hq : AdjChain G q)
    (hlink : ∀ (hp0 : 0 < p.length) (hq0 : 0 < q.length),
      G.Adj (p[p.length - 1]'(by omega)) (q[0]'hq0)) :
    AdjChain G (p ++ q) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases h1 : i + 1 < p.length
  · simp only [List.getElem_append_left (by omega : i < p.length), List.getElem_append_left h1]
    exact hp i h1
  · by_cases h2 : i < p.length
    · have hi_eq : i = p.length - 1 := by omega
      simp only [List.getElem_append_left h2, List.getElem_append_right (by omega : p.length ≤ i + 1)]
      have h0 : p.length - 1 + 1 - p.length = 0 := by omega
      simp only [hi_eq, h0]
      exact hlink (by omega) (by omega)
    · simp only [List.getElem_append_right (by omega : p.length ≤ i),
        List.getElem_append_right (by omega : p.length ≤ i + 1)]
      have hidx : i + 1 - p.length = (i - p.length) + 1 := by omega
      simpa only [hidx] using hq (i - p.length) (by omega)

omit [Fintype V] in
/-- Every nonempty induced subgraph of minimum degree `≥ 2` contains a simple cycle. -/
private lemma exists_cycle_of_minDeg2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hmin : HasMinDegSubgraph G U 2) :
    ∃ L, ∃ _ : SimpleCycle G U L, L ≤ U.card := by
  classical
  let IsPath (p : List V) : Prop :=
    p ≠ [] ∧ p.Nodup ∧ (∀ x ∈ p, x ∈ U) ∧ AdjChain G p
  have hex_path : ∃ k ≤ U.card, ∃ p : List V, p.length = k ∧ IsPath p := by
    obtain ⟨u, hu⟩ := hmin.1
    refine ⟨1, Finset.card_pos.mpr ⟨u, hu⟩, [u], rfl, by simp, List.nodup_singleton u, ?_, adjChain_singleton G u⟩
    intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hu
  have hmax : ∃ m, (∃ p : List V, p.length = m ∧ IsPath p) ∧
      ∀ k, (∃ p : List V, p.length = k ∧ IsPath p) → k ≤ m := by
    let S := (Finset.range (U.card + 1)).filter (fun k => ∃ p : List V, p.length = k ∧ IsPath p)
    have hSne : S.Nonempty := by
      obtain ⟨k, hk, p, hp⟩ := hex_path
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p, hp⟩⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hSne
    refine ⟨m, (Finset.mem_filter.mp hmS).2, fun k ⟨p, hpk, hp⟩ => ?_⟩
    have hkle : k ≤ U.card := by
      rw [← hpk, ← List.toFinset_card_of_nodup hp.2.1]
      exact Finset.card_le_card (fun x hx => hp.2.2.1 x (List.mem_toFinset.mp hx))
    exact hmax k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p, hpk, hp⟩)
  obtain ⟨m, ⟨p, hpm, hne, hnd, hpU, hch⟩, hm_max⟩ := hmax
  have hm_pos : 0 < p.length := List.length_pos_iff.mpr hne
  let last : V := p[p.length - 1]'(by omega)
  have hlast_mem : last ∈ U := hpU last (List.getElem_mem _)
  have hnbr_in_p : ∀ w ∈ U, G.Adj last w → w ∈ p := by
    intro w hwU hadj
    by_contra hwnp
    let p' := p ++ [w]
    have hp' : IsPath p' := by
      refine ⟨by simp [p'], ?_, ?_, ?_⟩
      · rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton w, fun x hx y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact fun h => hwnp (h ▸ hx)⟩
      · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpU x hx; exact hwU
      · exact adjChain_append hch (adjChain_singleton G w) (fun _ _ => hadj)
    have hle := hm_max p'.length ⟨p', rfl, hp'⟩
    simp [p', hpm] at hle
  have hdeg2 : 2 ≤ (U.filter (G.Adj last)).card := hmin.2 last hlast_mem
  have hex_i : ∃ i : ℕ, ∃ hi : i < p.length, i + 2 ≤ p.length - 1 ∧ G.Adj last (p[i]'hi) := by
    by_contra hall; push Not at hall
    have hsub : U.filter (G.Adj last) ⊆
        if h : 1 < p.length then {p[p.length - 2]} else ∅ := by
      intro w hw
      rw [mem_filter] at hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hnbr_in_p w hw.1 hw.2)
      have hj_ne_last : j ≠ p.length - 1 := by
        intro heq; subst heq; exact G.loopless.irrefl last hw.2
      have hj_gt : p.length - 1 < j + 2 := by
        by_contra hle; exact hall j hj (by omega) hw.2
      have h1lt : 1 < p.length := by omega
      have hjeq : j = p.length - 2 := by omega
      simp only [h1lt, ↓reduceDIte, mem_singleton]
      congr 1
    have hc := Finset.card_le_card hsub
    split_ifs at hc <;> simp only [Finset.card_singleton, Finset.card_empty] at hc <;> omega
  obtain ⟨i, hi, hi2, hadj_back⟩ := hex_i
  let L := p.length - i
  have hL3 : 3 ≤ L := by omega
  have hLU : L ≤ U.card := by
    have hp_le : p.length ≤ U.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card (fun x hx => hpU x (List.mem_toFinset.mp hx))
    omega
  refine ⟨L, ⟨hL3, fun j => p[i + j.val]'(by omega), ?_, ?_, ?_⟩, hLU⟩
  · intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i + a.val, by omega⟩ : Fin p.length) = ⟨i + b.val, by omega⟩ := hinj hab
    exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
  · intro j; exact hpU _ (List.getElem_mem _)
  · intro j
    by_cases hlastj : j.val + 1 < L
    · have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt hlastj
      simp only [hmod]
      simpa [show i + j.val + 1 = i + (j.val + 1) by omega] using hch (i + j.val) (by omega)
    · have hj_eq : j.val = L - 1 := by omega
      have hmod : (j.val + 1) % L = 0 := by rw [show j.val + 1 = L by omega, Nat.mod_self]
      simp only [hmod, add_zero]
      have hidx : i + j.val = p.length - 1 := by omega
      simpa [last, hidx] using hadj_back

omit [Fintype V] in
/-- Turn a nodup cyclic list `p` (`p.length ≥ 3`, adjacent consecutive pairs and last-to-first)
into a nonempty subgraph of minimum degree `≥ 2` of size `p.length`. -/
private lemma minDeg2_of_cyclic_list (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (p : List V) (hlen : 3 ≤ p.length) (hnd : p.Nodup)
    (hpU : ∀ x ∈ p, x ∈ U) (hch : AdjChain G p)
    (hclose : G.Adj (p[p.length - 1]'(by omega)) (p[0]'(by omega))) :
    ∃ S ⊆ U, HasMinDegSubgraph G S 2 ∧ S.card = p.length := by
  let C : SimpleCycle G U p.length :=
    { hL := hlen
      v := fun i => p[i.val]
      hinj := fun a b hab => Fin.ext (by
        have := (List.nodup_iff_injective_getElem.mp hnd) hab
        exact congrArg Fin.val this)
      hmem := fun i => hpU _ (List.getElem_mem _)
      hadj := fun i => by
        by_cases h : i.val + 1 < p.length
        · have hm : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt h
          simp only [hm]
          exact hch i.val h
        · have hi : i.val = p.length - 1 := by omega
          have hm : (i.val + 1) % p.length = 0 := by
            rw [show i.val + 1 = p.length by omega, Nat.mod_self]
          have heq1 : p[i.val] = p[p.length - 1]'(by omega) := by congr 1
          have heq2 : p[(i.val + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
            congr 1
          rw [heq1, heq2]; exact hclose }
  exact ⟨C.verts, C.verts_subset, C.minDeg2, C.verts_card⟩

omit [Fintype V] in
/-- Given two vertices `a, b` on a cycle `C` of length `L`, construct a nodup path `Q` inside
`C.verts` from `C.v a` to `C.v b` of length `≤ L / 2 + 1`. -/
private lemma cycle_shorter_arc (G : SimpleGraph V) {U : Finset V} {L : ℕ}
    (C : SimpleCycle G U L) (a b : Fin L) :
    ∃ Q : List V, ∃ hQpos : 0 < Q.length, Q.Nodup ∧ (∀ x ∈ Q, x ∈ C.verts) ∧ AdjChain G Q ∧
      Q.length ≤ L / 2 + 1 ∧
      Q[0]'hQpos = C.v a ∧ Q[Q.length - 1]'(by omega) = C.v b ∧
      (a ≠ b → 2 ≤ Q.length) ∧
      (a ≠ b → (a.val + 1) % L ≠ b.val → (b.val + 1) % L ≠ a.val → 3 ≤ Q.length) := by
  have hL := C.hL
  let d := (b.val + L - a.val) % L
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have hfwd : ∀ (s : Fin L) (len : ℕ), len < L →
      let Q : List V := List.ofFn (fun i : Fin (len + 1) => C.v ⟨(s.val + i.val) % L, Nat.mod_lt _ (by omega)⟩)
      Q.Nodup ∧ (∀ x ∈ Q, x ∈ C.verts) ∧ AdjChain G Q ∧
      Q.length = len + 1 ∧
      Q[0]'(by simp [Q]) = C.v s ∧
      Q[len]'(by simp [Q]) = C.v ⟨(s.val + len) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro s len hlen
    dsimp only
    refine ⟨?_, ?_, ?_, by simp, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Fin.val (C.hinj hij)
      dsimp only at hval
      have hmod : ∀ x y, x ≤ y → y < L → (s.val + x) % L = (s.val + y) % L → x = y := by
        intro x y hxy hyL hmd
        have hdiv : L ∣ (s.val + y) - (s.val + x) :=
          (Nat.modEq_iff_dvd' (by omega : s.val + x ≤ s.val + y)).mp hmd
        have hdiff : (s.val + y) - (s.val + x) = y - x := by omega
        rw [hdiff] at hdiv
        rcases hdiv with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hq'
          have hq1 : 1 ≤ q := by omega
          have hsub : y - x ≤ y := Nat.sub_le y x
          nlinarith
        rw [hq0, mul_zero] at hq; omega
      rcases le_total i.val j.val with hij' | hji'
      · exact Fin.ext (hmod i.val j.val hij' (by omega) hval)
      · exact Fin.ext (hmod j.val i.val hji' (by omega) hval.symm).symm
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      have hstep := C.hadj ⟨(s.val + i) % L, Nat.mod_lt _ (by omega)⟩
      have hmod_eq : ((s.val + i) % L + 1) % L = (s.val + (i + 1)) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      simpa [hmod_eq] using hstep
    · simp only [List.getElem_ofFn, add_zero, Nat.mod_eq_of_lt s.isLt, Fin.eta]
    · simp only [List.getElem_ofFn]
  have hd_val : d = if a.val ≤ b.val then b.val - a.val else b.val + L - a.val := by
    dsimp only [d]
    split_ifs with hab'
    · rw [show b.val + L - a.val = (b.val - a.val) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hd_eq : (a.val + d) % L = b.val := by
    rw [hd_val]
    split_ifs with hab'
    · rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
    · rw [show a.val + (b.val + L - a.val) = b.val + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
  by_cases hle : d ≤ L / 2
  · obtain ⟨hnd, hmem, hch, hlen, h0, hlast⟩ := hfwd a d (by omega)
    refine ⟨_, by omega, hnd, hmem, hch, by omega, ?_, ?_, ?_, ?_⟩
    · exact h0
    · simpa [hlen, hd_eq] using hlast
    · intro hab
      have hd0 : d ≠ 0 := by
        intro h0'; rw [h0', add_zero, Nat.mod_eq_of_lt a.isLt] at hd_eq
        exact hab (Fin.ext hd_eq)
      omega
    · intro hab hne1 _
      have hd0 : d ≠ 0 := by
        intro h0'; rw [h0', add_zero, Nat.mod_eq_of_lt a.isLt] at hd_eq
        exact hab (Fin.ext hd_eq)
      have hd1 : d ≠ 1 := by
        intro h1; rw [h1] at hd_eq; exact hne1 hd_eq
      omega
  · let r := L - d
    have hr_lt : r < L := by omega
    have hr_eq : (b.val + r) % L = a.val := by
      dsimp only [r]; rw [hd_val]
      split_ifs with hab'
      · rw [show b.val + (L - (b.val - a.val)) = a.val + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.isLt]
      · rw [show b.val + (L - (b.val + L - a.val)) = a.val by omega, Nat.mod_eq_of_lt a.isLt]
    obtain ⟨hnd, hmem, hch, hlen, h0, hlast⟩ := hfwd b r hr_lt
    let Q := (List.ofFn (fun i : Fin (r + 1) => C.v ⟨(b.val + i.val) % L, Nat.mod_lt _ (by omega)⟩)).reverse
    have hQlen : Q.length = r + 1 := by simp [Q]
    refine ⟨Q, by omega, List.nodup_reverse.mpr hnd, fun x hx => hmem x (List.mem_reverse.mp hx),
      adjChain_reverse hch, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [Q, List.getElem_reverse, List.length_ofFn, show r + 1 - 1 - 0 = r by omega]
      simpa [hr_eq] using hlast
    · simp only [Q, hQlen, List.getElem_reverse, List.length_ofFn, show r + 1 - 1 - (r + 1 - 1) = 0 by omega]
      exact h0
    · intro hab; omega
    · intro hab _ hne2
      have hr1 : r ≠ 1 := by intro h1; rw [h1] at hr_eq; exact hne2 hr_eq
      omega

/-- Every nonempty graph `W` without a subgraph of min degree `≥ 2` has `e(W) ≤ |W| - 1`. -/
private lemma numEdges_le_sub_one_of_no_minDeg2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} (hW : W.Nonempty) (hno : ∀ S ⊆ W, ¬ HasMinDegSubgraph G S 2) :
    numEdges G W + 1 ≤ W.card := by
  suffices ∀ m (T : Finset V), T.card = m → T.Nonempty → T ⊆ W → numEdges G T + 1 ≤ T.card from
    this W.card W rfl hW (Subset.refl W)
  intro m
  induction m with
  | zero => intro T hT hne; have := Finset.card_pos.mpr hne; omega
  | succ m' ih =>
    intro T hT hne hTW
    by_cases hm0 : m' = 0
    · subst hm0
      have hle := two_mul_numEdges_le G T
      rw [hT] at hle; omega
    · have hnot : ¬ HasMinDegSubgraph G T 2 := hno T hTW
      unfold HasMinDegSubgraph at hnot
      push Not at hnot
      obtain ⟨v, hvT, hvdeg⟩ := hnot hne
      let T' := T.erase v
      have hT'c : T'.card = m' := by rw [Finset.card_erase_of_mem hvT, hT]; omega
      have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih T' hT'c hT'ne ((Finset.erase_subset v T).trans hTW)
      have hdrop : numEdges G T = numEdges G T' + degIn G T v := by
        have h := numEdges_eq_sdiff_add_eBar G T {v}
        rw [Finset.sdiff_singleton_eq_erase, eBar_singleton G hvT] at h
        exact h
      omega

/-- Reachability inside `W` via a simple nodup path. -/
private def ReachIn (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ p : List V, ∃ hpos : 0 < p.length, p.Nodup ∧ (∀ x ∈ p, x ∈ W) ∧ AdjChain G p ∧
    p[0]'hpos = u ∧ p[p.length - 1]'(by omega) = v

omit [Fintype V] [DecidableEq V] in
private lemma reachIn_self (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W) :
    ReachIn G W u u :=
  ⟨[u], by simp, List.nodup_singleton u, fun x hx => by rw [List.mem_singleton] at hx; exact hx ▸ hu,
    adjChain_singleton G u, rfl, rfl⟩

omit [Fintype V] in
private lemma reachIn_step (G : SimpleGraph V) {W : Finset V} {u v w : V}
    (huv : ReachIn G W u v) (hw : w ∈ W) (hvw : G.Adj v w) : ReachIn G W u w := by
  obtain ⟨p, hpos, hnd, hpW, hch, h0, hlast⟩ := huv
  by_cases hwp : w ∈ p
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwp
    let q := p.take (i + 1)
    have hqlen : q.length = i + 1 := List.length_take_of_le (by omega)
    refine ⟨q, by omega, hnd.sublist (List.take_sublist _ _),
      fun x hx => hpW x (List.mem_of_mem_take hx),
      adjChain_take hch (i + 1), ?_, ?_⟩
    · simp only [q, List.getElem_take]; exact h0
    · simp only [q, hqlen, show i + 1 - 1 = i by omega, List.getElem_take]
  · let q := p ++ [w]
    have hqlen : q.length = p.length + 1 := by simp [q]
    refine ⟨q, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton w, fun x hx y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact fun h => hwp (h ▸ hx)⟩
    · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hpW x hx; exact hw
    · exact adjChain_append hch (adjChain_singleton G w) (fun _ _ => by simpa [hlast] using hvw)
    · simp only [q, List.getElem_append_left hpos]; exact h0
    · simp only [q, hqlen, show p.length + 1 - 1 = p.length by omega, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton]

omit [Fintype V] [DecidableEq V] in
private lemma reachIn_symm (G : SimpleGraph V) {W : Finset V} {u v : V}
    (huv : ReachIn G W u v) : ReachIn G W v u := by
  obtain ⟨p, hpos, hnd, hpW, hch, h0, hlast⟩ := huv
  refine ⟨p.reverse, by simp [hpos], List.nodup_reverse.mpr hnd, fun x hx => hpW x (List.mem_reverse.mp hx),
    adjChain_reverse hch, ?_, ?_⟩
  · simp [List.getElem_reverse, hlast]
  · simp [List.getElem_reverse, h0]

omit [Fintype V] in
private lemma reachIn_trans (G : SimpleGraph V) {W : Finset V} {u v w : V}
    (huv : ReachIn G W u v) (hvw : ReachIn G W v w) : ReachIn G W u w := by
  obtain ⟨q, hpos, _, hqW, hch, h0, hlast⟩ := hvw
  suffices ∀ i (hi : i < q.length), ReachIn G W u (q[i]'hi) by
    simpa [hlast] using this (q.length - 1) (by omega)
  intro i
  induction i with
  | zero => intro hi; simpa [h0] using huv
  | succ i' ih =>
    intro hi
    exact reachIn_step G (ih (by omega)) (hqW _ (List.getElem_mem hi)) (hch i' hi)

/-- **Erdős Problem #814 for `k = 2` (`ε₂ = 1 / 5`):**
Every graph on `n ≥ 1` vertices with at least `n + 1` edges contains a nonempty induced
subgraph on at most `(4 / 5) * n` vertices with minimum degree at least `2`. -/
private lemma erdos_814_k2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : Fintype.card V + 1 ≤ G.edgeFinset.card) :
    ∃ S : Finset V, HasMinDegSubgraph G S 2 ∧ 5 * S.card ≤ 4 * Fintype.card V := by
  classical
  have hpeel : ∀ m (U : Finset V), U.card = m → U.card + 1 ≤ numEdges G U →
      ∃ U' ⊆ U, HasMinDegSubgraph G U' 2 ∧ U'.card + 1 ≤ numEdges G U' := by
    intro m
    induction m with
    | zero =>
      intro U hU heU
      rw [Finset.card_eq_zero.mp hU, numEdges_empty] at heU; omega
    | succ m' ih =>
      intro U hU heU
      by_cases hmin : ∀ v ∈ U, 2 ≤ degIn G U v
      · exact ⟨U, Subset.refl U, ⟨Finset.card_pos.mp (by omega), hmin⟩, heU⟩
      · push Not at hmin
        obtain ⟨v, hvU, hvdeg⟩ := hmin
        let U' := U.erase v
        have hU'c : U'.card = m' := by rw [Finset.card_erase_of_mem hvU, hU]; omega
        have hdrop : numEdges G U = numEdges G U' + degIn G U v := by
          have h := numEdges_eq_sdiff_add_eBar G U {v}
          rw [Finset.sdiff_singleton_eq_erase, eBar_singleton G hvU] at h
          exact h
        obtain ⟨U'', hU''sub, hmin'', he''⟩ := ih U' hU'c (by omega)
        exact ⟨U'', hU''sub.trans (Finset.erase_subset v U), hmin'', he''⟩
  have he_univ : (Finset.univ : Finset V).card + 1 ≤ numEdges G Finset.univ := by
    rw [Finset.card_univ, numEdges_univ]; exact he
  obtain ⟨U, _, hUmin, hUe⟩ := hpeel Finset.univ.card Finset.univ rfl he_univ
  suffices ∃ S ⊆ U, HasMinDegSubgraph G S 2 ∧ 5 * S.card ≤ 4 * U.card by
    obtain ⟨S, _, hSmin, hSc⟩ := this
    have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    exact ⟨S, hSmin, hSc.trans (Nat.mul_le_mul_left 4 hUle)⟩
  have hU4 : 4 ≤ U.card := by
    have hmax := two_mul_numEdges_le G U
    by_contra hlt; interval_cases hUc : U.card <;> omega
  obtain ⟨L, C, hLU⟩ := exists_cycle_of_minDeg2 G hUmin
  by_cases hCsmall : 5 * L ≤ 4 * U.card
  · exact ⟨C.verts, C.verts_subset, C.minDeg2, by rw [C.verts_card]; exact hCsmall⟩
  · push Not at hCsmall
    have hL4 : 4 ≤ L := by omega
    by_cases hfull : L = U.card
    · have hCU : C.verts = U := Finset.eq_of_subset_of_card_le C.verts_subset (by rw [C.verts_card]; omega)
      let cycEdges : Finset (Sym2 V) :=
        Finset.univ.image (fun i : Fin L => s(C.v i, C.v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
      have hcyc_card : cycEdges.card ≤ L := (Finset.card_image_le).trans (by simp)
      have hex_chord : ∃ e ∈ edgesIn G C.verts, e ∉ cycEdges := by
        by_contra hsub
        push Not at hsub
        have hle := Finset.card_le_card hsub
        change numEdges G C.verts ≤ cycEdges.card at hle
        rw [hCU] at hle; omega
      obtain ⟨e, heIn, heNot⟩ := hex_chord
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgesIn] at heIn
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp heIn.2.1
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp heIn.2.2
        have hab : a ≠ b := fun h => G.loopless.irrefl (C.v a) (h ▸ heIn.1)
        have hne1 : (a.val + 1) % L ≠ b.val := by
          intro h; apply heNot
          refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
          have : (⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = b := Fin.ext h
          rw [this]
        have hne2 : (b.val + 1) % L ≠ a.val := by
          intro h; apply heNot
          refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
          have : (⟨(b.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := Fin.ext h
          rw [this, Sym2.eq_swap]
        obtain ⟨Q, _, hQnd, hQmem, hQch, hQle, hQ0, hQlast, _, hQ3⟩ := cycle_shorter_arc G C a b
        have h3 : 3 ≤ Q.length := hQ3 hab hne1 hne2
        have hclose : G.Adj (Q[Q.length - 1]'(by omega)) (Q[0]'(by omega)) := by
          rw [hQ0, hQlast]; exact heIn.1.symm
        obtain ⟨S, hSC, hSmin, hSc⟩ :=
          minDeg2_of_cyclic_list G Q h3 hQnd hQmem hQch hclose
        exact ⟨S, hSC.trans C.verts_subset, hSmin, by omega⟩
    · have hL_lt : L < U.card := by omega
      have hU5 : 5 ≤ U.card := by omega
      let W := U \ C.verts
      have hWcard : W.card = U.card - L := by
        rw [Finset.card_sdiff_of_subset C.verts_subset, C.verts_card]
      have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hWmin : ∃ S ⊆ W, HasMinDegSubgraph G S 2
      · obtain ⟨S, hSW, hSmin⟩ := hWmin
        have hSle : S.card ≤ W.card := Finset.card_le_card hSW
        exact ⟨S, hSW.trans Finset.sdiff_subset, hSmin, by omega⟩
      · push Not at hWmin
        obtain ⟨x0, hx0⟩ := hWne
        let T := W.filter (fun y => ReachIn G W x0 y)
        have hTW : T ⊆ W := Finset.filter_subset _ W
        have hTne : T.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, reachIn_self G hx0⟩⟩
        have hT_no_out : ∀ x ∈ T, ∀ y ∈ W \ T, ¬ G.Adj x y := by
          intro x hxT y hyWT hxy
          have hxR := (Finset.mem_filter.mp hxT).2
          have hyW := (Finset.mem_sdiff.mp hyWT).1
          exact (Finset.mem_sdiff.mp hyWT).2
            (Finset.mem_filter.mpr ⟨hyW, reachIn_step G hxR hyW hxy⟩)
        have hTe : numEdges G T + 1 ≤ T.card :=
          numEdges_le_sub_one_of_no_minDeg2 G hTne (fun S hST => hWmin S (hST.trans hTW))
        have hdeg_split : ∀ x ∈ T, degIn G U x = degIn G T x + degIn G C.verts x := by
          intro x hxT
          unfold degIn
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
              (Finset.disjoint_of_subset_left hTW disjoint_sdiff_self_left)))]
          congr 1; ext y
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨hyU, hxy⟩
            by_cases hyC : y ∈ C.verts
            · exact Or.inr ⟨hyC, hxy⟩
            · have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hyU, hyC⟩
              by_cases hyT : y ∈ T
              · exact Or.inl ⟨hyT, hxy⟩
              · exact absurd hxy (hT_no_out x hxT y (Finset.mem_sdiff.mpr ⟨hyW, hyT⟩))
          · rintro (⟨hyT, hxy⟩ | ⟨hyC, hxy⟩)
            · exact ⟨(Finset.mem_sdiff.mp (hTW hyT)).1, hxy⟩
            · exact ⟨C.verts_subset hyC, hxy⟩
        have hsum_C : 2 ≤ ∑ x ∈ T, degIn G C.verts x := by
          have h1 : 2 * T.card ≤ ∑ x ∈ T, degIn G U x := by
            calc 2 * T.card = ∑ _x ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
              _ ≤ ∑ x ∈ T, degIn G U x :=
                  Finset.sum_le_sum (fun x hx => hUmin.2 x (Finset.mem_sdiff.mp (hTW hx)).1)
          have h2 : ∑ x ∈ T, degIn G U x = (∑ x ∈ T, degIn G T x) + ∑ x ∈ T, degIn G C.verts x := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hdeg_split
          rw [sum_degIn_eq_two_mul_numEdges] at h2
          omega
        let crossPairs := (T ×ˢ C.verts).filter (fun p => G.Adj p.1 p.2)
        have hcross_card : crossPairs.card = ∑ x ∈ T, degIn G C.verts x := by
          unfold crossPairs degIn
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.card_filter]
        obtain ⟨p1, hp1, p2, hp2, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < crossPairs.card)
        rw [mem_filter, mem_product] at hp1 hp2
        have hp1T : p1.1 ∈ T := hp1.1.1
        have hp2T : p2.1 ∈ T := hp2.1.1
        have hreach : ReachIn G W p1.1 p2.1 :=
          reachIn_trans G (reachIn_symm G (Finset.mem_filter.mp hp1T).2) (Finset.mem_filter.mp hp2T).2
        obtain ⟨P, hPpos, hPnd, hPW, hPch, hP0, hPlast⟩ := hreach
        have hP_sub_T : ∀ z ∈ P, z ∈ T := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
          have hsub : ReachIn G W p1.1 P[i] := by
            have htklen : (P.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
            refine ⟨P.take (i + 1), by omega,
              hPnd.sublist (List.take_sublist _ _),
              fun y hy => hPW y (List.mem_of_mem_take hy), adjChain_take hPch (i + 1), ?_, ?_⟩
            · simp only [List.getElem_take]; exact hP0
            · have hidx : (P.take (i + 1)).length - 1 = i := by omega
              simp only [List.getElem_take, hidx]
          exact Finset.mem_filter.mpr ⟨hPW _ hz,
            reachIn_trans G (Finset.mem_filter.mp hp1T).2 hsub⟩
        have hPle_T : P.length ≤ T.card := by
          rw [← List.toFinset_card_of_nodup hPnd]
          exact Finset.card_le_card (fun z hz => hP_sub_T z (List.mem_toFinset.mp hz))
        have hTle_W : T.card ≤ W.card := Finset.card_le_card hTW
        by_cases hsameC : p1.2 = p2.2
        · have hxne : p1.1 ≠ p2.1 := fun h => hpne (Prod.ext h hsameC)
          have hP2 : 2 ≤ P.length := by
            by_contra hlt
            have h1 : P.length = 1 := by omega
            have heq : p1.1 = p2.1 := by rw [← hP0, ← hPlast]; simp [h1]
            exact hxne heq
          let cyc := [p1.2] ++ P
          have hp1_not_P : p1.2 ∉ P := fun hm =>
            (Finset.mem_sdiff.mp (hPW p1.2 hm)).2 hp1.1.2
          have hch_cyc : AdjChain G cyc :=
            adjChain_append (adjChain_singleton G p1.2) hPch (fun _ _ => by simpa [hP0] using hp1.2.symm)
          have hclose_cyc : G.Adj (cyc[cyc.length - 1]'(by simp [cyc])) (cyc[0]'(by simp [cyc])) := by
            have hidx : cyc[cyc.length - 1]'(by simp [cyc]) = p2.1 := by
              simp only [cyc, List.length_append, List.length_singleton]
              rw [List.getElem_append_right (by omega : 1 ≤ 1 + P.length - 1)]
              simp only [List.length_singleton]
              have heq_idx : 1 + P.length - 1 - 1 = P.length - 1 := by omega
              have : P[1 + P.length - 1 - 1]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
              rw [this]; exact hPlast
            rw [hidx]; simp only [cyc, List.getElem_append_left (by simp : 0 < [p1.2].length),
              List.getElem_singleton]
            exact hsameC ▸ hp2.2
          obtain ⟨S, hSU, hSmin, hSc⟩ :=
            minDeg2_of_cyclic_list G cyc (by simp [cyc]; omega)
              (List.nodup_cons.mpr ⟨hp1_not_P, hPnd⟩)
              (fun z hz => by
                dsimp only [cyc, List.singleton_append] at hz
                rw [List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact C.verts_subset hp1.1.2
                · exact (Finset.mem_sdiff.mp (hPW z hz)).1)
              hch_cyc hclose_cyc
          have hclen : cyc.length = P.length + 1 := by simp [cyc]
          exact ⟨S, hSU, hSmin, by omega⟩
        · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hp1.1.2
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2.1.2
          have hba : b ≠ a := fun h => hsameC (by rw [← ha, ← hb, h])
          obtain ⟨Q, hQpos, hQnd, hQmem, hQch, hQle, hQ0, hQlast, hQ2, _⟩ := cycle_shorter_arc G C b a
          let cyc := Q ++ P
          have hdisjQP : ∀ z ∈ Q, z ∉ P := fun z hzQ hzP =>
            (Finset.mem_sdiff.mp (hPW z hzP)).2 (hQmem z hzQ)
          have hnd_cyc : cyc.Nodup :=
            List.nodup_append.mpr ⟨hQnd, hPnd, fun x hx y hy hxy => hdisjQP x hx (hxy ▸ hy)⟩
          have hch_cyc : AdjChain G cyc :=
            adjChain_append hQch hPch (fun _ _ => by rw [hQlast, hP0, ha]; exact hp1.2.symm)
          have hclose_cyc : G.Adj (cyc[cyc.length - 1]'(by simp [cyc]; omega)) (cyc[0]'(by simp [cyc]; omega)) := by
            have h0c : cyc[0]'(by simp [cyc]; omega) = C.v b := by
              simp only [cyc, List.getElem_append_left hQpos]; exact hQ0
            have hlc : cyc[cyc.length - 1]'(by simp [cyc]; omega) = p2.1 := by
              simp only [cyc, List.length_append]
              rw [List.getElem_append_right (by omega : Q.length ≤ Q.length + P.length - 1)]
              have hidx : Q.length + P.length - 1 - Q.length = P.length - 1 := by omega
              simp only [hidx]; exact hPlast
            rw [h0c, hlc, hb]; exact hp2.2
          have hlen_cyc : cyc.length = Q.length + P.length := List.length_append
          have hQ2' : 2 ≤ Q.length := hQ2 hba
          obtain ⟨S, hSU, hSmin, hSc⟩ :=
            minDeg2_of_cyclic_list G cyc (by omega) hnd_cyc
              (fun z hz => by
                rw [List.mem_append] at hz
                rcases hz with hz | hz
                · exact C.verts_subset (hQmem z hz)
                · exact (Finset.mem_sdiff.mp (hPW z hz)).1)
              hch_cyc hclose_cyc
          exact ⟨S, hSU, hSmin, by omega⟩

end CaseK2

/-! ## Section 4: Shadows `sh_H(w)` and Procedure 4.2 (Sauermann Section 4) -/

section Shadow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Assumptions of Section 4 / Lemma 3.1 on a collection `CH` of subsets of `H`. -/
private structure ValidCollection (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) : Prop where
  sub : ∀ D ∈ CH, D ⊆ H
  nonempty : ∀ D ∈ CH, D.Nonempty
  disj : ∀ D₁ ∈ CH, ∀ D₂ ∈ CH, D₁ ≠ D₂ → Disjoint D₁ D₂
  eBar_le : ∀ D ∈ CH, eBar G H D ≤ (k - 1) * D.card + 1
  deg_ge : ∀ D ∈ CH, ∀ v ∈ D, k ≤ degIn G H v

/-- Properties (I)–(IV) of Definition 4.1 for a subset `Y ⊆ H`. -/
private structure IsShadowClosed (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) (w : V) (Y : Finset V) : Prop where
  sub : Y ⊆ H
  mem_w : w ∈ Y
  split : ∀ D ∈ CH, D ⊆ Y ∨ Disjoint D Y
  nbr_deg : ∀ v ∈ H \ Y, AdjToSet G v Y → k ≤ degIn G (H \ Y) v
  nbr_D : ∀ D ∈ CH, HasEdgeBetween G D Y → D ⊆ Y

private lemma isShadowClosed_self (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) : IsShadowClosed G k H CH w H where
  sub := Subset.refl H
  mem_w := hw
  split := fun D hD => Or.inl (hCH.sub D hD)
  nbr_deg := fun v hv => absurd hv (by simp)
  nbr_D := fun D hD _ => hCH.sub D hD

omit [Fintype V] in
private lemma isShadowClosed_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {H : Finset V} {CH : Finset (Finset V)} {w : V} {Y₁ Y₂ : Finset V}
    (h₁ : IsShadowClosed G k H CH w Y₁) (h₂ : IsShadowClosed G k H CH w Y₂) :
    IsShadowClosed G k H CH w (Y₁ ∩ Y₂) where
  sub := Finset.inter_subset_left.trans h₁.sub
  mem_w := Finset.mem_inter.mpr ⟨h₁.mem_w, h₂.mem_w⟩
  split := fun D hD => by
    rcases h₁.split D hD with h1 | h1
    · rcases h₂.split D hD with h2 | h2
      · exact Or.inl (Finset.subset_inter h1 h2)
      · exact Or.inr (Finset.disjoint_of_subset_right Finset.inter_subset_right h2)
    · exact Or.inr (Finset.disjoint_of_subset_right Finset.inter_subset_left h1)
  nbr_deg := fun v hv ⟨y, hy, hvy⟩ => by
    rw [mem_sdiff] at hv
    rw [mem_inter] at hy
    by_cases hv1 : v ∈ Y₁
    · have hv2 : v ∉ Y₂ := fun h => hv.2 (Finset.mem_inter.mpr ⟨hv1, h⟩)
      have hsub : H \ Y₂ ⊆ H \ (Y₁ ∩ Y₂) := Finset.sdiff_subset_sdiff (Subset.refl H) Finset.inter_subset_right
      exact (h₂.nbr_deg v (Finset.mem_sdiff.mpr ⟨hv.1, hv2⟩) ⟨y, hy.2, hvy⟩).trans (degIn_mono hsub v)
    · have hsub : H \ Y₁ ⊆ H \ (Y₁ ∩ Y₂) := Finset.sdiff_subset_sdiff (Subset.refl H) Finset.inter_subset_left
      exact (h₁.nbr_deg v (Finset.mem_sdiff.mpr ⟨hv.1, hv1⟩) ⟨y, hy.1, hvy⟩).trans (degIn_mono hsub v)
  nbr_D := fun D hD ⟨d, hd, y, hy, hdy⟩ => by
    rw [mem_inter] at hy
    exact Finset.subset_inter (h₁.nbr_D D hD ⟨d, hd, y, hy.1, hdy⟩) (h₂.nbr_D D hD ⟨d, hd, y, hy.2, hdy⟩)

/-- The unique minimal shadow-closed set `sh_H(w)` (Definition 4.1). -/
private noncomputable def shadow (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) (w : V) : Finset V :=
  by
    classical
    exact ((H.powerset.filter (fun Y => IsShadowClosed G k H CH w Y)).inf id)

private lemma shadow_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {H : Finset V} {CH : Finset (Finset V)} {w : V} {Y : Finset V}
    (hY : IsShadowClosed G k H CH w Y) : shadow G k H CH w ⊆ Y := by
  classical
  unfold shadow
  have hmem : Y ∈ H.powerset.filter (fun Z => IsShadowClosed G k H CH w Z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY.sub, hY⟩
  exact Finset.inf_le (f := id) hmem

private lemma shadow_closed {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) : IsShadowClosed G k H CH w (shadow G k H CH w) := by
  classical
  unfold shadow
  let F := H.powerset.filter (fun Z => IsShadowClosed G k H CH w Z)
  have hFne : F.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl H),
    isShadowClosed_self G hCH hw⟩⟩
  suffices ∀ (A : Finset (Finset V)), A.Nonempty → (∀ Z ∈ A, IsShadowClosed G k H CH w Z) →
      IsShadowClosed G k H CH w (A.inf id) from
    this F hFne (fun Z hZ => (Finset.mem_filter.mp hZ).2)
  intro A
  induction A using Finset.induction_on with
  | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
  | insert Z A hZA ih =>
    intro _ hall
    rw [Finset.inf_insert]
    by_cases hAne : A.Nonempty
    · exact isShadowClosed_inter G (hall Z (Finset.mem_insert_self Z A))
        (ih hAne (fun X hX => hall X (Finset.mem_insert_of_mem hX)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      simpa using hall Z (Finset.mem_insert_self Z ∅)

/-- One step of Procedure 4.2 (`Y → Y'`). -/
private inductive ShadowStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) : Finset V → Finset V → Prop
  | addVertex {Y : Finset V} {v : V}
      (hvH : v ∈ H) (hvY : v ∉ Y) (hvD : ∀ D ∈ CH, v ∉ D)
      (hadj : AdjToSet G v Y) (hdeg : degIn G (H \ Y) v ≤ k - 1) :
      ShadowStep G k H CH Y (insert v Y)
  | addSet {Y D : Finset V}
      (hD : D ∈ CH) (hdisj : Disjoint D Y) (hadj : HasEdgeBetween G D Y) :
      ShadowStep G k H CH Y (Y ∪ D)

/-- Multi-step Procedure 4.2 reachability (`Y₁ →* Y₂`). -/
private inductive ShadowReach (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) : Finset V → Finset V → Prop
  | refl (Y : Finset V) : ShadowReach G k H CH Y Y
  | step {Y₁ Y₂ Y₃ : Finset V} :
      ShadowReach G k H CH Y₁ Y₂ → ShadowStep G k H CH Y₂ Y₃ → ShadowReach G k H CH Y₁ Y₃

private lemma shadowStep_subset_shadow {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) {Y Y' : Finset V}
    (hY : Y ⊆ shadow G k H CH w) (hstep : ShadowStep G k H CH Y Y') :
    Y' ⊆ shadow G k H CH w := by
  have hcl := shadow_closed hCH hw
  cases hstep with
  | @addVertex v hvH _ _ hadj hdeg =>
    refine Finset.insert_subset ?_ hY
    by_contra hvns
    obtain ⟨y, hyY, hvy⟩ := hadj
    have hge := hcl.nbr_deg v (Finset.mem_sdiff.mpr ⟨hvH, hvns⟩) ⟨y, hY hyY, hvy⟩
    have hle := degIn_mono (G := G) (Finset.sdiff_subset_sdiff (Subset.refl H) hY) v
    omega
  | @addSet D hD _ hadj =>
    refine Finset.union_subset hY ?_
    obtain ⟨d, hd, y, hyY, hdy⟩ := hadj
    exact hcl.nbr_D D hD ⟨d, hd, y, hY hyY, hdy⟩

private lemma shadowReach_subset_shadow {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) {Y₁ Y₂ : Finset V}
    (hY₁ : Y₁ ⊆ shadow G k H CH w) (hr : ShadowReach G k H CH Y₁ Y₂) :
    Y₂ ⊆ shadow G k H CH w := by
  induction hr with
  | refl => exact hY₁
  | step _ hst ih => exact shadowStep_subset_shadow hk hCH hw ih hst

/-- Any valid set `Y ⊆ sh_H(w)` satisfying (I) and (II) can be extended via Procedure 4.2 to `sh_H(w)`. -/
private lemma shadowReach_to_shadow {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) {Y : Finset V}
    (hYsub : Y ⊆ shadow G k H CH w) (hwY : w ∈ Y)
    (hsplit : ∀ D ∈ CH, D ⊆ Y ∨ Disjoint D Y) :
    ShadowReach G k H CH Y (shadow G k H CH w) := by
  suffices ∀ rem (Z : Finset V), (shadow G k H CH w \ Z).card = rem →
      Z ⊆ shadow G k H CH w → w ∈ Z → (∀ D ∈ CH, D ⊆ Z ∨ Disjoint D Z) →
      ShadowReach G k H CH Z (shadow G k H CH w) from
    this (shadow G k H CH w \ Y).card Y rfl hYsub hwY hsplit
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro Z hrem hZsub hwZ hZsplit
    by_cases hstep : ∃ Z', ShadowStep G k H CH Z Z'
    · obtain ⟨Z', hst⟩ := hstep
      have hZ'sub : Z' ⊆ shadow G k H CH w := shadowStep_subset_shadow hk hCH hw hZsub hst
      have hZlt : Z ⊂ Z' := by
        cases hst with
        | @addVertex v _ hvZ _ _ _ => exact Finset.ssubset_insert hvZ
        | @addSet D0 hD hdisj _ =>
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_left, fun heq => ?_⟩
          obtain ⟨d, hd⟩ := hCH.nonempty D0 hD
          have hdZ : d ∈ Z := by rw [heq]; exact Finset.mem_union_right Z hd
          exact Finset.disjoint_left.mp hdisj hd hdZ
      have hwZ' : w ∈ Z' := hZlt.1 hwZ
      have hZ'split : ∀ D ∈ CH, D ⊆ Z' ∨ Disjoint D Z' := by
        intro D hD
        cases hst with
        | @addVertex v _ _ hvD _ _ =>
          rcases hZsplit D hD with h1 | h1
          · exact Or.inl (h1.trans (Finset.subset_insert v Z))
          · exact Or.inr (Finset.disjoint_insert_right.mpr ⟨hvD D hD, h1⟩)
        | @addSet D0 hD0 hdisj0 _ =>
          by_cases heqD : D = D0
          · subst heqD; exact Or.inl Finset.subset_union_right
          · rcases hZsplit D hD with h1 | h1
            · exact Or.inl (h1.trans Finset.subset_union_left)
            · exact Or.inr (Finset.disjoint_union_right.mpr ⟨h1, hCH.disj D hD D0 hD0 heqD⟩)
      have hrem' : (shadow G k H CH w \ Z').card < rem := by
        rw [← hrem]
        have h1 := Finset.card_sdiff_add_card_eq_card hZsub
        have h2 := Finset.card_sdiff_add_card_eq_card hZ'sub
        have h3 := Finset.card_lt_card hZlt
        omega
      have htail := ih (shadow G k H CH w \ Z').card hrem' Z' rfl hZ'sub hwZ' hZ'split
      have hcons : ∀ {A B C : Finset V}, ShadowStep G k H CH A B → ShadowReach G k H CH B C →
          ShadowReach G k H CH A C := by
        intro A B C hab hbc
        induction hbc with
        | refl => exact ShadowReach.step (ShadowReach.refl A) hab
        | step _ hst2 ih2 => exact ShadowReach.step ih2 hst2
      exact hcons hst htail
    · have hcl_Z : IsShadowClosed G k H CH w Z := by
        have hcl_sh := shadow_closed hCH hw
        have hIV : ∀ D ∈ CH, HasEdgeBetween G D Z → D ⊆ Z := by
          intro D hD hadj
          rcases hZsplit D hD with h1 | h1
          · exact h1
          · exact absurd ⟨Z ∪ D, ShadowStep.addSet hD h1 hadj⟩ hstep
        refine ⟨hZsub.trans hcl_sh.sub, hwZ, hZsplit, ?_, hIV⟩
        intro v hv hadj
        rw [mem_sdiff] at hv
        by_contra hlt; push Not at hlt
        have hvD : ∀ D ∈ CH, v ∉ D := by
          intro D hD hvD'
          obtain ⟨y, hyZ, hvy⟩ := hadj
          exact hv.2 (hIV D hD ⟨v, hvD', y, hyZ, hvy⟩ hvD')
        exact hstep ⟨insert v Z, ShadowStep.addVertex hv.1 hv.2 hvD hadj (by omega)⟩
      have heq : Z = shadow G k H CH w := Finset.Subset.antisymm hZsub (shadow_subset hcl_Z)
      rw [heq]; exact ShadowReach.refl _

/-- Every vertex `w ∈ V_{≤ k-1}(H)` is reached by `ShadowReach` from `{w}` to `sh_H(w)`. -/
private lemma shadowReach_singleton_to_shadow {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1)) :
    ShadowReach G k H CH {w} (shadow G k H CH w) := by
  have hwH : w ∈ H := (Finset.mem_filter.mp hw).1
  have hwdeg : degIn G H w ≤ k - 1 := (Finset.mem_filter.mp hw).2
  have hcl := shadow_closed hCH hwH
  refine shadowReach_to_shadow hk hCH hwH (Finset.singleton_subset_iff.mpr hcl.mem_w)
    (Finset.mem_singleton_self w) (fun D hD => Or.inr (Finset.disjoint_singleton_right.mpr (fun hwD => ?_)))
  have hge := hCH.deg_ge D hD w hwD
  omega

/-- **Lemma 4.7:** `(k - 1)|Y| - e_H(Y)` is monotone increasing along `ShadowStep`. -/
private lemma shadowStep_potential_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (_hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {Y Y' : Finset V} (hYsub : Y ⊆ H) (hstep : ShadowStep G k H CH Y Y') :
    ((k - 1 : ℕ) : ℤ) * (Y.card : ℤ) - (eBar G H Y : ℤ) ≤
    ((k - 1 : ℕ) : ℤ) * (Y'.card : ℤ) - (eBar G H Y' : ℤ) := by
  cases hstep with
  | @addVertex v hvH hvY _ _ hdeg =>
    have he : eBar G H (insert v Y) = eBar G H Y + degIn G (H \ Y) v := by
      rw [show insert v Y = Y ∪ {v} by ext x; simp, eBar_union_eq_add_sdiff,
        eBar_singleton G (Finset.mem_sdiff.mpr ⟨hvH, hvY⟩)]
    rw [Finset.card_insert_of_notMem hvY, he]
    push_cast; nlinarith
  | @addSet D hD hdisj hadj =>
    obtain ⟨d, hdD, y, hyY, hdy⟩ := hadj
    have hlt : eBar G (H \ Y) D + 1 ≤ eBar G H D :=
      eBar_sdiff_lt_of_edge G (hYsub hyY) (hCH.sub D hD hdD) hyY hdD hdy.symm
    have hDe := hCH.eBar_le D hD
    have he := eBar_union_eq_add_sdiff G H Y D
    have hc := Finset.card_union_of_disjoint hdisj.symm
    rw [hc, he]; push_cast; nlinarith

private lemma shadowReach_potential_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ H) {Y₁ Y₂ : Finset V}
    (hY₁ : Y₁ ⊆ shadow G k H CH w) (hr : ShadowReach G k H CH Y₁ Y₂) :
    ((k - 1 : ℕ) : ℤ) * (Y₁.card : ℤ) - (eBar G H Y₁ : ℤ) ≤
    ((k - 1 : ℕ) : ℤ) * (Y₂.card : ℤ) - (eBar G H Y₂ : ℤ) := by
  have hshH := (shadow_closed hCH hw).sub
  induction hr with
  | refl => exact le_refl _
  | step hr1 hst ih =>
    have hsub := (shadowReach_subset_shadow hk hCH hw hY₁ hr1).trans hshH
    exact ih.trans (shadowStep_potential_mono hk hCH hsub hst)

/-- **Corollary 4.8:** `e_H(sh_H(w)) ≤ (k - 1) * |sh_H(w)|`. -/
private lemma cor_4_8 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1)) :
    eBar G H (shadow G k H CH w) ≤ (k - 1) * (shadow G k H CH w).card := by
  have hwH : w ∈ H := (Finset.mem_filter.mp hw).1
  have hwdeg : degIn G H w ≤ k - 1 := (Finset.mem_filter.mp hw).2
  have hr := shadowReach_singleton_to_shadow hk hCH hw
  have hmono := shadowReach_potential_mono hk hCH hwH
    (Finset.singleton_subset_iff.mpr (shadow_closed hCH hwH).mem_w) hr
  rw [Finset.card_singleton, eBar_singleton G hwH] at hmono
  simp only [Nat.cast_one, mul_one] at hmono
  have hle : (eBar G H (shadow G k H CH w) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) := by
    have : (degIn G H w : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hwdeg
    linarith
  exact_mod_cast hle

/-- **Lemma 4.10:** `∑_{s ∈ sh_H(w), deg_H(s) ≤ k - 1} (k - deg_H(s)) ≤ (k - 1)|sh_H(w)| - e_H(sh_H(w)) + 1`. -/
private lemma lemma_4_10 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1)) :
    ((∑ s ∈ (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1), (k - degIn G H s) : ℕ) : ℤ) ≤
    ((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) - (eBar G H (shadow G k H CH w) : ℤ) + 1 := by
  have hwH : w ∈ H := (Finset.mem_filter.mp hw).1
  have hwdeg : degIn G H w ≤ k - 1 := (Finset.mem_filter.mp hw).2
  have hshH := (shadow_closed hCH hwH).sub
  suffices ∀ {Y : Finset V}, ShadowReach G k H CH {w} Y →
      ((∑ s ∈ Y.filter (fun s => degIn G H s ≤ k - 1), (k - degIn G H s) : ℕ) : ℤ) ≤
      ((k - 1 : ℕ) : ℤ) * (Y.card : ℤ) - (eBar G H Y : ℤ) + 1 from
    this (shadowReach_singleton_to_shadow hk hCH hw)
  intro Y hr
  induction hr with
  | refl =>
    rw [Finset.filter_singleton]; simp only [hwdeg, ↓reduceIte, Finset.sum_singleton,
      Finset.card_singleton, eBar_singleton G hwH]
    omega
  | @step Y0 _ hr1 hst ih =>
    have hYsub : Y0 ⊆ H := (shadowReach_subset_shadow hk hCH hwH
      (Finset.singleton_subset_iff.mpr (shadow_closed hCH hwH).mem_w) hr1).trans hshH
    cases hst with
    | @addVertex v hvH hvY _ hadj hdeg =>
      have he : eBar G H (insert v Y0) = eBar G H Y0 + degIn G (H \ Y0) v := by
        rw [show insert v Y0 = Y0 ∪ {v} by ext x; simp, eBar_union_eq_add_sdiff,
          eBar_singleton G (Finset.mem_sdiff.mpr ⟨hvH, hvY⟩)]
      rw [Finset.filter_insert]
      split_ifs with hdv
      · rw [Finset.sum_insert (fun hm => hvY (Finset.mem_filter.mp hm).1),
          Finset.card_insert_of_notMem hvY, he]
        obtain ⟨y, hyY, hvy⟩ := hadj
        have hlt := degIn_sdiff_lt (hYsub hyY) hyY hvy
        have hltZ : (degIn G (H \ Y0) v : ℤ) + 1 ≤ (degIn G H v : ℤ) := by exact_mod_cast hlt
        have hkv : ((k - degIn G H v : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 - (degIn G H v : ℤ) := by omega
        rw [Nat.cast_add, hkv]
        push_cast
        linarith
      · rw [Finset.card_insert_of_notMem hvY, he]; push_cast; nlinarith
    | @addSet D hD hdisj hadj =>
      have hfilt : (Y0 ∪ D).filter (fun s => degIn G H s ≤ k - 1) =
          Y0.filter (fun s => degIn G H s ≤ k - 1) := by
        ext s; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hsY | hsD, hds⟩
          · exact ⟨hsY, hds⟩
          · have := hCH.deg_ge D hD s hsD; omega
        · rintro ⟨hsY, hds⟩; exact ⟨Or.inl hsY, hds⟩
      rw [hfilt]
      exact ih.trans (by linarith [shadowStep_potential_mono hk hCH hYsub (ShadowStep.addSet hD hdisj hadj)])

/-- **Corollary 4.11:** If `e_H(sh_H(w)) = (k - 1)|sh_H(w)|`, then `w` is the unique vertex in
`sh_H(w)` with `deg_H ≤ k - 1`, and `deg_H(w) = k - 1`. -/
private lemma cor_4_11 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1))
    (heq : eBar G H (shadow G k H CH w) = (k - 1) * (shadow G k H CH w).card) :
    degIn G H w = k - 1 ∧
    (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1) = {w} := by
  have hwH : w ∈ H := (Finset.mem_filter.mp hw).1
  have hwdeg : degIn G H w ≤ k - 1 := (Finset.mem_filter.mp hw).2
  have h410 := lemma_4_10 hk hCH hw
  have hsum1Z : ((∑ s ∈ (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1), (k - degIn G H s) : ℕ) : ℤ) ≤ ((1 : ℕ) : ℤ) := by
    have heqZ : (eBar G H (shadow G k H CH w) : ℤ) = ((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) := by
      exact_mod_cast heq
    have h1 : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [h1]; linarith
  have hsum1 : ∑ s ∈ (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1), (k - degIn G H s) ≤ 1 :=
    Int.ofNat_le.mp hsum1Z
  have hwmem : w ∈ (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1) :=
    Finset.mem_filter.mpr ⟨(shadow_closed hCH hwH).mem_w, hwdeg⟩
  have hwterm := Finset.single_le_sum (f := fun s => k - degIn G H s)
    (fun _ _ => Nat.zero_le _) hwmem
  have hdw : degIn G H w = k - 1 := by omega
  refine ⟨hdw, ?_⟩
  ext s
  simp only [mem_singleton]
  constructor
  · intro hs
    by_contra hne
    have hpair : ({w, s} : Finset V) ⊆ (shadow G k H CH w).filter (fun x => degIn G H x ≤ k - 1) :=
      Finset.insert_subset_iff.mpr ⟨hwmem, Finset.singleton_subset_iff.mpr hs⟩
    have h2 := Finset.sum_le_sum_of_subset (f := fun x => k - degIn G H x) hpair
    rw [Finset.sum_pair (Ne.symm hne)] at h2
    have hds := (Finset.mem_filter.mp hs).2
    omega
  · rintro rfl; exact hwmem

/-- **Corollary 4.12:** If `e_H(sh_H(w)) < (k - 1)|sh_H(w)|`, then
`∑_{s ∈ sh_H(w), deg_H(s) ≤ k-1} (k - deg_H(s)) ≤ 2 * ((k - 1)|sh_H(w)| - e_H(sh_H(w)))`. -/
private lemma cor_4_12 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1))
    (hlt : eBar G H (shadow G k H CH w) < (k - 1) * (shadow G k H CH w).card) :
    ((∑ s ∈ (shadow G k H CH w).filter (fun s => degIn G H s ≤ k - 1), (k - degIn G H s) : ℕ) : ℤ) ≤
    2 * (((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) - (eBar G H (shadow G k H CH w) : ℤ)) := by
  have h410 := lemma_4_10 hk hCH hw
  have hltZ : (eBar G H (shadow G k H CH w) : ℤ) < ((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) := by
    exact_mod_cast hlt
  linarith

/-- **Claim 4.13:** `V_{≤ k-1}(H \ sh_H(w)) ⊆ V_{≤ k-1}(H) \ {w}`. -/
private lemma claim_4_13 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hw : w ∈ lowDeg G H (k - 1)) :
    lowDeg G (H \ shadow G k H CH w) (k - 1) ⊆ lowDeg G H (k - 1) \ {w} := by
  have hwH : w ∈ H := (Finset.mem_filter.mp hw).1
  have hcl := shadow_closed hCH hwH
  intro v hv
  rw [lowDeg, mem_filter] at hv
  rw [mem_sdiff, lowDeg, mem_filter, mem_singleton]
  have hvH : v ∈ H := (Finset.mem_sdiff.mp hv.1).1
  have hvns : v ∉ shadow G k H CH w := (Finset.mem_sdiff.mp hv.1).2
  have hv_no_adj : ¬ AdjToSet G v (shadow G k H CH w) := fun hadj => by
    have hge := hcl.nbr_deg v hv.1 hadj; omega
  have hdeq : degIn G (H \ shadow G k H CH w) v = degIn G H v := by
    refine degIn_eq_of_no_adj Finset.sdiff_subset (fun x hx hadj => ?_)
    have hxsh : x ∈ shadow G k H CH w := by
      by_contra h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
    exact hv_no_adj ⟨x, hxsh, hadj⟩
  exact ⟨⟨hvH, hdeq ▸ hv.2⟩, fun h => hvns (h ▸ hcl.mem_w)⟩

/-- **Corollary 4.14:** If `V_{≤ k-1}(H) = {w}` and `sh_H(w) ⊂ H`, then `H \ sh_H(w)` has min degree `≥ k`. -/
private lemma cor_4_14 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H : Finset V} {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    {w : V} (hlow : lowDeg G H (k - 1) = {w}) (hne : shadow G k H CH w ≠ H) :
    HasMinDegSubgraph G (H \ shadow G k H CH w) k := by
  have hw : w ∈ lowDeg G H (k - 1) := by rw [hlow]; exact Finset.mem_singleton_self w
  have hcl := shadow_closed hCH (Finset.mem_filter.mp hw).1
  have hne_sdiff : (H \ shadow G k H CH w).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.Subset.antisymm hcl.sub hsub)
  refine ⟨hne_sdiff, fun v hv => ?_⟩
  by_contra hlt; push Not at hlt
  have h1 := claim_4_13 hk hCH hw (Finset.mem_filter.mpr ⟨hv, by omega⟩)
  rw [hlow, Finset.sdiff_self] at h1
  exact Finset.notMem_empty v h1

/-- **Lemma 4.15:** If `H ⊂ Htilde`, no vertex of `Htilde \ H` is adjacent to any `D ∈ CH`,
`w ∈ V_{≤ k-1}(Htilde) ∩ H`, and `e_H(sh_H(w)) = (k - 1)|sh_H(w)|`, then
`sh_{Htilde}(w) ⊆ sh_H(w)` and there are no edges between `sh_{Htilde}(w)` and `Htilde \ H`. -/
private lemma lemma_4_15 {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {H Htilde : Finset V} (hsub : H ⊆ Htilde)
    {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    (hnoD : ∀ D ∈ CH, ¬ HasEdgeBetween G D (Htilde \ H))
    {w : V} (hwH : w ∈ H) (hw_deg_t : degIn G Htilde w ≤ k - 1)
    (heq : eBar G H (shadow G k H CH w) = (k - 1) * (shadow G k H CH w).card) :
    shadow G k Htilde CH w ⊆ shadow G k H CH w ∧
    ¬ HasEdgeBetween G (shadow G k Htilde CH w) (Htilde \ H) := by
  have hCH_t : ValidCollection G k Htilde CH :=
    { sub := fun D hD => (hCH.sub D hD).trans hsub
      nonempty := hCH.nonempty
      disj := hCH.disj
      eBar_le := fun D hD => by
        have heq_inc : incEdges G Htilde D = incEdges G H D := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [mem_incEdges]
            constructor
            · rintro ⟨hadj, ha, hb, haD | hbD⟩
              · have hbH : b ∈ H := by
                  by_contra h
                  exact hnoD D hD ⟨a, haD, b, Finset.mem_sdiff.mpr ⟨hb, h⟩, hadj⟩
                exact ⟨hadj, hCH.sub D hD haD, hbH, Or.inl haD⟩
              · have haH : a ∈ H := by
                  by_contra h
                  exact hnoD D hD ⟨b, hbD, a, Finset.mem_sdiff.mpr ⟨ha, h⟩, hadj.symm⟩
                exact ⟨hadj, haH, hCH.sub D hD hbD, Or.inr hbD⟩
            · rintro ⟨hadj, ha, hb, hDab⟩
              exact ⟨hadj, hsub ha, hsub hb, hDab⟩
        unfold eBar; rw [heq_inc]; exact hCH.eBar_le D hD
      deg_ge := fun D hD v hv => (hCH.deg_ge D hD v hv).trans (degIn_mono hsub v) }
  have hw_low_H : w ∈ lowDeg G H (k - 1) :=
    Finset.mem_filter.mpr ⟨hwH, (degIn_mono hsub w).trans hw_deg_t⟩
  have hdw_eq : degIn G H w = k - 1 := (cor_4_11 hk hCH hw_low_H heq).1
  have hw_no_out : ¬ HasEdgeBetween G {w} (Htilde \ H) := by
    rintro ⟨x, hx, u, hu, hxu⟩
    rw [mem_singleton] at hx; subst hx
    have hlt := degIn_sdiff_lt (Finset.mem_sdiff.mp hu).1 hu hxu
    have hEq : Htilde \ (Htilde \ H) = H := Finset.sdiff_sdiff_eq_self hsub
    rw [hEq] at hlt; omega
  have hinv : ∀ {Y : Finset V}, ShadowReach G k Htilde CH {w} Y →
      ¬ HasEdgeBetween G Y (Htilde \ H) ∧ ShadowReach G k H CH {w} Y ∧
      (∀ D ∈ CH, D ⊆ Y ∨ Disjoint D Y) ∧ w ∈ Y := by
    intro Y hr
    induction hr with
    | refl =>
      refine ⟨hw_no_out, ShadowReach.refl {w},
        fun D hD => Or.inr (Finset.disjoint_singleton_right.mpr (fun hwD => by
          have := hCH.deg_ge D hD w hwD; omega)), Finset.mem_singleton_self w⟩
    | @step Y0 _ hr1 hst ih =>
      obtain ⟨hα, hβr, hγ, hwY⟩ := ih
      have hβ : Y0 ⊆ shadow G k H CH w :=
        shadowReach_subset_shadow hk hCH hwH
          (Finset.singleton_subset_iff.mpr (shadow_closed hCH hwH).mem_w) hβr
      have hYH : Y0 ⊆ H := hβ.trans (shadow_closed hCH hwH).sub
      cases hst with
      | @addSet D hD hdisj hadj =>
        refine ⟨?_, ShadowReach.step hβr (ShadowStep.addSet hD hdisj hadj), ?_,
          Finset.mem_union_left D hwY⟩
        · rintro ⟨x, hx, u, hu, hxu⟩
          rw [mem_union] at hx
          rcases hx with hxY | hxD
          · exact hα ⟨x, hxY, u, hu, hxu⟩
          · exact hnoD D hD ⟨x, hxD, u, hu, hxu⟩
        · intro D' hD'
          by_cases heqD : D' = D
          · subst heqD; exact Or.inl Finset.subset_union_right
          · rcases hγ D' hD' with h1 | h1
            · exact Or.inl (h1.trans Finset.subset_union_left)
            · exact Or.inr (Finset.disjoint_union_right.mpr ⟨h1, hCH.disj D' hD' D hD heqD⟩)
      | @addVertex v hvHt hvY hvD hadj hdeg =>
        have hvH : v ∈ H := by
          by_contra hvnh
          obtain ⟨y, hyY, hvy⟩ := hadj
          exact hα ⟨y, hyY, v, Finset.mem_sdiff.mpr ⟨hvHt, hvnh⟩, hvy.symm⟩
        have hdegH : degIn G (H \ Y0) v ≤ k - 1 :=
          (degIn_mono (Finset.sdiff_subset_sdiff hsub (Subset.refl Y0)) v).trans hdeg
        have hstepH : ShadowStep G k H CH Y0 (insert v Y0) :=
          ShadowStep.addVertex hvH hvY hvD hadj hdegH
        have hβ' : insert v Y0 ⊆ shadow G k H CH w := shadowStep_subset_shadow hk hCH hwH hβ hstepH
        have hγ' : ∀ D ∈ CH, D ⊆ insert v Y0 ∨ Disjoint D (insert v Y0) := by
          intro D hD
          rcases hγ D hD with h1 | h1
          · exact Or.inl (h1.trans (Finset.subset_insert v Y0))
          · exact Or.inr (Finset.disjoint_insert_right.mpr ⟨hvD D hD, h1⟩)
        have hv_no_out : ∀ u ∈ Htilde \ H, ¬ G.Adj v u := by
          intro u hu hvu
          have hu_sdiff : u ∈ Htilde \ Y0 :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun huY => (Finset.mem_sdiff.mp hu).2 (hYH huY)⟩
          have hlt : degIn G (H \ Y0) v + 1 ≤ degIn G (Htilde \ Y0) v := by
            have hsub_f : (H \ Y0).filter (G.Adj v) ⊂ (Htilde \ Y0).filter (G.Adj v) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff hsub (Subset.refl Y0)), fun he => ?_⟩
              have hu1 : u ∈ (Htilde \ Y0).filter (G.Adj v) := Finset.mem_filter.mpr ⟨hu_sdiff, hvu⟩
              rw [← he, mem_filter, mem_sdiff] at hu1
              exact (Finset.mem_sdiff.mp hu).2 hu1.1.1
            exact Finset.card_lt_card hsub_f
          have hY0_ge0 : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * (Y0.card : ℤ) - (eBar G H Y0 : ℤ) := by
            have hm := shadowReach_potential_mono hk hCH hwH
              (Finset.singleton_subset_iff.mpr (shadow_closed hCH hwH).mem_w) hβr
            rw [Finset.card_singleton, eBar_singleton G hwH] at hm
            simp only [Nat.cast_one, mul_one] at hm
            omega
          have he_ins : eBar G H (insert v Y0) = eBar G H Y0 + degIn G (H \ Y0) v := by
            rw [show insert v Y0 = Y0 ∪ {v} by ext x; simp, eBar_union_eq_add_sdiff,
              eBar_singleton G (Finset.mem_sdiff.mpr ⟨hvH, hvY⟩)]
          have htail := shadowReach_to_shadow hk hCH hwH hβ' (Finset.mem_insert_of_mem hwY) hγ'
          have hmono := shadowReach_potential_mono hk hCH hwH hβ' htail
          rw [Finset.card_insert_of_notMem hvY, he_ins] at hmono
          have heqZ : (eBar G H (shadow G k H CH w) : ℤ) =
              ((k - 1 : ℕ) : ℤ) * ((shadow G k H CH w).card : ℤ) := by exact_mod_cast heq
          push_cast at hmono
          linarith
        refine ⟨?_, ShadowReach.step hβr hstepH, hγ', Finset.mem_insert_of_mem hwY⟩
        rintro ⟨x, hx, u, hu, hxu⟩
        rw [mem_insert] at hx
        rcases hx with rfl | hxY
        · exact hv_no_out u hu hxu
        · exact hα ⟨x, hxY, u, hu, hxu⟩
  have hr_t := shadowReach_singleton_to_shadow hk hCH_t (Finset.mem_filter.mpr ⟨hsub hwH, hw_deg_t⟩)
  obtain ⟨hα, hβr, _, _⟩ := hinv hr_t
  exact ⟨shadowReach_subset_shadow hk hCH hwH
    (Finset.singleton_subset_iff.mpr (shadow_closed hCH hwH).mem_w) hβr, hα⟩

end Shadow

/-! ## Section 5: Lemma 3.1 (Sauermann Section 5) -/

section Lemma31

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Package of outputs of Lemma 3.1 for `(H, CH)`. -/
private structure Lemma31Data (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (H : Finset V) (CH : Finset (Finset V)) where
  S : Finset V
  B : V → Finset V
  hS_sub : S ⊆ lowDeg G H (k - 1)
  hS_low : lowDeg G H (k - 2) ⊆ S
  hS_sum : ((∑ s ∈ S, (k - degIn G H s) : ℕ) : ℤ) ≤ 2 * phi G k H
  hB_sub : ∀ v ∈ lowDeg G H (k - 1) \ S, B v ⊆ H
  hB_disj : ∀ u ∈ lowDeg G H (k - 1) \ S, ∀ v ∈ lowDeg G H (k - 1) \ S,
    u ≠ v → Disjoint (B u) (B v)
  hMain : ∀ Htilde : Finset V, H ⊂ Htilde →
    lowDeg G Htilde (k - 1) ⊆ lowDeg G H (k - 1) \ S →
    (∀ D ∈ CH, ¬ HasEdgeBetween G D (Htilde \ H)) →
    ∃ Htilde' ⊆ Htilde,
      HasMinDegSubgraph G Htilde' k ∧
      phi G k Htilde' ≤ phi G k Htilde ∧
      Htilde \ Htilde' ⊆ (lowDeg G Htilde (k - 1)).biUnion B ∧
      ¬ HasEdgeBetween G (Htilde \ Htilde') (Htilde \ H) ∧
      (∀ D ∈ CH, D ⊆ Htilde' ∨ Disjoint D Htilde') ∧
      (∀ D ∈ CH, D ⊆ Htilde' → ¬ HasEdgeBetween G D (Htilde \ Htilde'))

/-- Trivial witness `Htilde' = Htilde` when `Htilde` already has minimum degree `≥ k`. -/
private lemma lemma31_trivial_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {H Htilde : Finset V} (hsub : H ⊆ Htilde)
    {CH : Finset (Finset V)} (hCH : ValidCollection G k H CH)
    (B : V → Finset V) (hmin : HasMinDegSubgraph G Htilde k) :
    ∃ Htilde' ⊆ Htilde,
      HasMinDegSubgraph G Htilde' k ∧
      phi G k Htilde' ≤ phi G k Htilde ∧
      Htilde \ Htilde' ⊆ (lowDeg G Htilde (k - 1)).biUnion B ∧
      ¬ HasEdgeBetween G (Htilde \ Htilde') (Htilde \ H) ∧
      (∀ D ∈ CH, D ⊆ Htilde' ∨ Disjoint D Htilde') ∧
      (∀ D ∈ CH, D ⊆ Htilde' → ¬ HasEdgeBetween G D (Htilde \ Htilde')) := by
  refine ⟨Htilde, Subset.refl Htilde, hmin, le_refl _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sdiff_self]; exact Finset.empty_subset _
  · rw [Finset.sdiff_self]; rintro ⟨x, hx, _⟩; exact Finset.notMem_empty x hx
  · intro D hD; exact Or.inl ((hCH.sub D hD).trans hsub)
  · intro D _ _; rw [Finset.sdiff_self]; rintro ⟨_, _, y, hy, _⟩; exact Finset.notMem_empty y hy

/-- Helper: lift a Lemma 3.1 witness `Htilde'` from `(F, CF)` to `(H, CH)` when `F = H \ sh_H(w)`
and `Htilde` itself satisfies the hypotheses for `F` (Covers Cases B.1 and B.2.a!). -/
private lemma lemma31_lift_same_Htilde (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {H Htilde sh : Finset V} {CH : Finset (Finset V)}
    (hsub : H ⊂ Htilde) (hshH : sh ⊆ H)
    (hsplit : ∀ D ∈ CH, D ⊆ sh ∨ Disjoint D sh)
    (B_F B_H : V → Finset V)
    (hBeq : ∀ v ∈ lowDeg G Htilde (k - 1), B_H v = B_F v)
    (Htilde' : Finset V) (hH'sub : Htilde' ⊆ Htilde)
    (haF : HasMinDegSubgraph G Htilde' k)
    (hbF : phi G k Htilde' ≤ phi G k Htilde)
    (hcF : Htilde \ Htilde' ⊆ (lowDeg G Htilde (k - 1)).biUnion B_F)
    (hcF_F : Htilde \ Htilde' ⊆ H \ sh)
    (hdF : ¬ HasEdgeBetween G (Htilde \ Htilde') (Htilde \ (H \ sh)))
    (heF : ∀ D ∈ CH.filter (fun D => Disjoint D sh), D ⊆ Htilde' ∨ Disjoint D Htilde')
    (hfF : ∀ D ∈ CH.filter (fun D => Disjoint D sh), D ⊆ Htilde' →
      ¬ HasEdgeBetween G D (Htilde \ Htilde')) :
    ∃ H' ⊆ Htilde,
      HasMinDegSubgraph G H' k ∧
      phi G k H' ≤ phi G k Htilde ∧
      Htilde \ H' ⊆ (lowDeg G Htilde (k - 1)).biUnion B_H ∧
      ¬ HasEdgeBetween G (Htilde \ H') (Htilde \ H) ∧
      (∀ D ∈ CH, D ⊆ H' ∨ Disjoint D H') ∧
      (∀ D ∈ CH, D ⊆ H' → ¬ HasEdgeBetween G D (Htilde \ H')) := by
  refine ⟨Htilde', hH'sub, haF, hbF, ?_, ?_, ?_, ?_⟩
  · refine hcF.trans (fun x hx => ?_)
    rw [mem_biUnion] at hx ⊢
    obtain ⟨v, hv, hxv⟩ := hx
    exact ⟨v, hv, by rw [hBeq v hv]; exact hxv⟩
  · rintro ⟨x, hx, u, hu, hxu⟩
    have huF : u ∈ Htilde \ (H \ sh) :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hm).1⟩
    exact hdF ⟨x, hx, u, huF, hxu⟩
  · intro D hD
    rcases hsplit D hD with hDsh | hDdisj
    · left; intro d hd
      have hdHt : d ∈ Htilde := hsub.1 (hshH (hDsh hd))
      by_contra hdn
      have h1 := hcF_F (Finset.mem_sdiff.mpr ⟨hdHt, hdn⟩)
      exact (Finset.mem_sdiff.mp h1).2 (hDsh hd)
    · exact heF D (Finset.mem_filter.mpr ⟨hD, hDdisj⟩)
  · intro D hD hDH'
    rcases hsplit D hD with hDsh | hDdisj
    · rintro ⟨d, hd, x, hx, hdx⟩
      have hdF' : d ∈ Htilde \ (H \ sh) :=
        Finset.mem_sdiff.mpr ⟨hsub.1 (hshH (hDsh hd)), fun hm => (Finset.mem_sdiff.mp hm).2 (hDsh hd)⟩
      exact hdF ⟨x, hx, d, hdF', hdx.symm⟩
    · exact hfF D (Finset.mem_filter.mpr ⟨hD, hDdisj⟩) hDH'

/-- **Lemma 3.1 (Sauermann 2018, Section 5):**
Main structural decomposition lemma for a nonempty induced subgraph `H` having no subgraph of
minimum degree `≥ k`. -/
private lemma lemma_3_1 (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (H : Finset V) (hHne : H.Nonempty) (CH : Finset (Finset V))
    (hCH : ValidCollection G k H CH)
    (hno : ∀ U ⊆ H, ¬ HasMinDegSubgraph G U k) :
    Nonempty (Lemma31Data G k H CH) := by
  suffices ∀ m (H : Finset V), H.card = m → H.Nonempty →
      ∀ (CH : Finset (Finset V)), ValidCollection G k H CH →
      (∀ U ⊆ H, ¬ HasMinDegSubgraph G U k) → Nonempty (Lemma31Data G k H CH) from
    this H.card H rfl hHne CH hCH hno
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro H hHm hHne CH hCH hno
    -- Since `H` has no min-deg `≥ k` subgraph, pick `w ∈ lowDeg G H (k - 1)`.
    have hex_w : ∃ w ∈ H, degIn G H w ≤ k - 1 := by
      have hnot := hno H (Subset.refl H)
      unfold HasMinDegSubgraph at hnot; push Not at hnot
      obtain ⟨w, hwH, hwdeg⟩ := hnot hHne
      exact ⟨w, hwH, by omega⟩
    by_cases hcard1 : H.card = 1
    · -- Base case: `|H| = 1`, `H = {w}`, `S = {w}`.
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hcard1
      have hwH : w ∈ H := by rw [hwEq]; exact Finset.mem_singleton_self w
      have hdw0 : degIn G H w = 0 := by have := degIn_le_card_sub_one (G := G) hwH; omega
      have hlow : lowDeg G H (k - 1) = {w} := by
        ext x; simp only [lowDeg, mem_filter, hwEq, mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, by rw [← hwEq, hdw0]; omega⟩
      have hnum0 : numEdges G H = 0 := by
        have := two_mul_numEdges_le G H; rw [hcard1] at this; omega
      refine ⟨{
        S := {w}
        B := fun _ => ∅
        hS_sub := by rw [hlow]
        hS_low := by
          intro x hx; rw [lowDeg, mem_filter, hwEq] at hx; exact hx.1
        hS_sum := by
          rw [Finset.sum_singleton, hdw0, Nat.sub_zero]
          unfold phi; rw [hcard1, hnum0]; push_cast; omega
        hB_sub := fun v hv => by rw [hlow, Finset.sdiff_self] at hv; exact absurd hv (Finset.notMem_empty v)
        hB_disj := fun u hu => by rw [hlow, Finset.sdiff_self] at hu; exact absurd hu (Finset.notMem_empty u)
        hMain := fun Htilde hsub hlow_t _ => by
          rw [hlow, Finset.sdiff_self] at hlow_t
          have hmin_t : HasMinDegSubgraph G Htilde k := by
            refine ⟨hHne.mono hsub.1, fun v hv => ?_⟩
            by_contra hlt; push Not at hlt
            exact Finset.notMem_empty v (hlow_t (Finset.mem_filter.mpr ⟨hv, by omega⟩))
          exact lemma31_trivial_witness G hsub.1 hCH _ hmin_t }⟩
    · -- `|H| ≥ 2`. Pick `w ∈ lowDeg G H (k - 1)` and consider `sh = shadow G k H CH w`.
      obtain ⟨w, hwH, hwdeg⟩ := hex_w
      have hw_low : w ∈ lowDeg G H (k - 1) := Finset.mem_filter.mpr ⟨hwH, hwdeg⟩
      let sh := shadow G k H CH w
      have hcl := shadow_closed hCH hwH
      have hsh_sub : sh ⊆ H := hcl.sub
      have h48 : eBar G H sh ≤ (k - 1) * sh.card := cor_4_8 hk hCH hw_low
      by_cases hsh_full : sh = H
      · -- Case A: `sh = H`!
        by_cases hlt_e : eBar G H sh < (k - 1) * sh.card
        · -- Case A.1: `sh = H` and `e_H(sh) < (k - 1)|sh|`. Take `S = lowDeg G H (k - 1)`.
          refine ⟨{
            S := lowDeg G H (k - 1)
            B := fun _ => ∅
            hS_sub := Subset.refl _
            hS_low := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by
              have := (Finset.mem_filter.mp hx).2; omega⟩
            hS_sum := by
              have h412 := cor_4_12 hk hCH hw_low hlt_e
              have heq_s : sh.filter (fun s => degIn G H s ≤ k - 1) = lowDeg G H (k - 1) := by
                simp only [lowDeg, hsh_full]
              rw [heq_s] at h412
              have hcard_sh : sh.card = H.card := congrArg Finset.card hsh_full
              have heq_e : eBar G H sh = numEdges G H := by rw [hsh_full, eBar_self]
              unfold phi; rw [← hcard_sh, ← heq_e]; exact h412
            hB_sub := fun v hv => by rw [Finset.sdiff_self] at hv; exact absurd hv (Finset.notMem_empty v)
            hB_disj := fun u hu => by rw [Finset.sdiff_self] at hu; exact absurd hu (Finset.notMem_empty u)
            hMain := fun Htilde hsub hlow_t _ => by
              rw [Finset.sdiff_self] at hlow_t
              have hmin_t : HasMinDegSubgraph G Htilde k := by
                refine ⟨hHne.mono hsub.1, fun v hv => ?_⟩
                by_contra hlt; push Not at hlt
                exact Finset.notMem_empty v (hlow_t (Finset.mem_filter.mpr ⟨hv, by omega⟩))
              exact lemma31_trivial_witness G hsub.1 hCH _ hmin_t }⟩
        · -- Case A.2: `sh = H` and `e_H(sh) = (k - 1)|sh|`. Take `S = ∅`, `B w = H`.
          have heq_e : eBar G H sh = (k - 1) * sh.card := by omega
          obtain ⟨hdw, huniq⟩ := cor_4_11 hk hCH hw_low heq_e
          have hlow_eq : lowDeg G H (k - 1) = {w} := by
            have : sh.filter (fun s => degIn G H s ≤ k - 1) = lowDeg G H (k - 1) := by
              simp only [lowDeg, hsh_full]
            rw [← this, huniq]
          have hlow2_empty : lowDeg G H (k - 2) = ∅ := by
            ext x; simp only [lowDeg, mem_filter, notMem_empty, iff_false, not_and]
            intro hxH hle
            have hxw : x = w := by
              have : x ∈ lowDeg G H (k - 1) := Finset.mem_filter.mpr ⟨hxH, by omega⟩
              rw [hlow_eq, mem_singleton] at this; exact this
            subst hxw; omega
          have hphi0 : phi G k H = 0 := by
            have hcard_sh : sh.card = H.card := congrArg Finset.card hsh_full
            have heq_e' : eBar G H sh = numEdges G H := by rw [hsh_full, eBar_self]
            unfold phi; rw [← hcard_sh, ← heq_e', heq_e]; push_cast; ring
          refine ⟨{
            S := ∅
            B := fun _ => H
            hS_sub := Finset.empty_subset _
            hS_low := by rw [hlow2_empty]
            hS_sum := by rw [Finset.sum_empty, hphi0]; norm_num
            hB_sub := fun _ _ => Subset.refl H
            hB_disj := fun u hu v hv huv => by
              rw [hlow_eq, Finset.sdiff_empty, mem_singleton] at hu hv
              exact absurd (hu.trans hv.symm) huv
            hMain := fun Htilde hsub hlow_t hnoD => by
              by_cases hmin_t : HasMinDegSubgraph G Htilde k
              · exact lemma31_trivial_witness G hsub.1 hCH _ hmin_t
              · have hlow_t_eq : lowDeg G Htilde (k - 1) = {w} := by
                  rw [hlow_eq, Finset.sdiff_empty] at hlow_t
                  apply Finset.Subset.antisymm hlow_t
                  rw [Finset.singleton_subset_iff]
                  unfold HasMinDegSubgraph at hmin_t; push Not at hmin_t
                  obtain ⟨u, huHt, hudeg⟩ := hmin_t (hHne.mono hsub.1)
                  have hu_in : u ∈ lowDeg G Htilde (k - 1) := Finset.mem_filter.mpr ⟨huHt, by omega⟩
                  have huw : u = w := Finset.mem_singleton.mp (hlow_t hu_in)
                  exact huw ▸ hu_in
                have hw_deg_t : degIn G Htilde w ≤ k - 1 := by
                  have : w ∈ lowDeg G Htilde (k - 1) := by rw [hlow_t_eq]; exact Finset.mem_singleton_self w
                  exact (Finset.mem_filter.mp this).2
                obtain ⟨hsh_t_sub, hsh_t_no_out⟩ :=
                  lemma_4_15 hk hsub.1 hCH hnoD hwH hw_deg_t heq_e
                let sh_t := shadow G k Htilde CH w
                have hCH_t : ValidCollection G k Htilde CH :=
                  { sub := fun D hD => (hCH.sub D hD).trans hsub.1
                    nonempty := hCH.nonempty
                    disj := hCH.disj
                    eBar_le := fun D hD => by
                      have heq_inc : incEdges G Htilde D = incEdges G H D := by
                        ext e; induction e using Sym2.ind with
                        | _ a b =>
                          simp only [mem_incEdges]
                          constructor
                          · rintro ⟨hadj, ha, hb, haD | hbD⟩
                            · have hbH : b ∈ H := by
                                by_contra h; exact hnoD D hD ⟨a, haD, b, Finset.mem_sdiff.mpr ⟨hb, h⟩, hadj⟩
                              exact ⟨hadj, hCH.sub D hD haD, hbH, Or.inl haD⟩
                            · have haH : a ∈ H := by
                                by_contra h; exact hnoD D hD ⟨b, hbD, a, Finset.mem_sdiff.mpr ⟨ha, h⟩, hadj.symm⟩
                              exact ⟨hadj, haH, hCH.sub D hD hbD, Or.inr hbD⟩
                          · rintro ⟨hadj, ha, hb, hDab⟩; exact ⟨hadj, hsub.1 ha, hsub.1 hb, hDab⟩
                      unfold eBar; rw [heq_inc]; exact hCH.eBar_le D hD
                    deg_ge := fun D hD v hv => (hCH.deg_ge D hD v hv).trans (degIn_mono hsub.1 v) }
                have hsh_t_sub_H : sh_t ⊆ H := hsh_t_sub.trans hsh_sub
                have hsh_t_ne : sh_t ≠ Htilde := fun heq => by
                  have := hsub.2 (heq ▸ hsh_t_sub_H); exact this
                have hcl_t := shadow_closed hCH_t (hsub.1 hwH)
                have hsdiff_eq : Htilde \ (Htilde \ sh_t) = sh_t :=
                  Finset.sdiff_sdiff_eq_self (hsh_t_sub_H.trans hsub.1)
                refine ⟨Htilde \ sh_t, Finset.sdiff_subset, cor_4_14 hk hCH_t hlow_t_eq hsh_t_ne, ?_, ?_, ?_, ?_, ?_⟩
                · rw [phi_sdiff G k (hsh_t_sub_H.trans hsub.1)]
                  have h48t := cor_4_8 hk hCH_t (by rw [hlow_t_eq]; exact Finset.mem_singleton_self w)
                  have h48tZ : (eBar G Htilde sh_t : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * (sh_t.card : ℤ) := by exact_mod_cast h48t
                  linarith
                · rw [hsdiff_eq, hlow_t_eq, Finset.singleton_biUnion]; exact hsh_t_sub_H
                · rw [hsdiff_eq]; exact hsh_t_no_out
                · intro D hD
                  rcases hcl_t.split D hD with h1 | h1
                  · exact Or.inr (Finset.disjoint_of_subset_left h1 disjoint_sdiff_self_right)
                  · exact Or.inl (Finset.subset_sdiff.mpr ⟨(hCH.sub D hD).trans hsub.1, h1⟩)
                · intro D hD hDsdiff
                  rw [hsdiff_eq]
                  intro hadj
                  have hDsub : D ⊆ sh_t := hcl_t.nbr_D D hD hadj
                  obtain ⟨d, hd⟩ := hCH.nonempty D hD
                  exact (Finset.mem_sdiff.mp (hDsdiff hd)).2 (hDsub hd) }⟩
      · -- Case B: `sh ⊂ H`! Let `F = H \ sh`, `CF = CH.filter (Disjoint · sh)`.
        let F := H \ sh
        have hFne : F.Nonempty := by
          rw [Finset.sdiff_nonempty]; intro h; exact hsh_full (Finset.Subset.antisymm hsh_sub h)
        have hFlt : F.card < m := by
          rw [← hHm]
          dsimp only [F]
          have h1 := Finset.card_sdiff_add_card_eq_card hsh_sub
          have h2 : 0 < sh.card := Finset.card_pos.mpr ⟨w, hcl.mem_w⟩
          omega
        let CF := CH.filter (fun D => Disjoint D sh)
        have hCF_no_sh : ∀ D ∈ CF, ¬ HasEdgeBetween G D sh := by
          intro D hD hadj
          have hDch := (Finset.mem_filter.mp hD).1
          have hDdisj := (Finset.mem_filter.mp hD).2
          obtain ⟨d, hd⟩ := hCH.nonempty D hDch
          exact Finset.disjoint_left.mp hDdisj hd (hcl.nbr_D D hDch hadj hd)
        have hCF : ValidCollection G k F CF :=
          { sub := fun D hD => Finset.subset_sdiff.mpr ⟨hCH.sub D (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2⟩
            nonempty := fun D hD => hCH.nonempty D (Finset.mem_filter.mp hD).1
            disj := fun D₁ h1 D₂ h2 hne => hCH.disj D₁ (Finset.mem_filter.mp h1).1 D₂ (Finset.mem_filter.mp h2).1 hne
            eBar_le := fun D hD => (eBar_mono_left Finset.sdiff_subset).trans (hCH.eBar_le D (Finset.mem_filter.mp hD).1)
            deg_ge := fun D hD v hv => by
              have hdeq : degIn G F v = degIn G H v := by
                refine degIn_eq_of_no_adj Finset.sdiff_subset (fun x hx hvx => ?_)
                have hxsh : x ∈ sh := by
                  have := Finset.sdiff_sdiff_eq_self hsh_sub
                  rwa [this] at hx
                exact hCF_no_sh D hD ⟨v, hv, x, hxsh, hvx⟩
              rw [hdeq]; exact hCH.deg_ge D (Finset.mem_filter.mp hD).1 v hv }
        obtain ⟨resF⟩ := ih F.card hFlt F rfl hFne CF hCF (fun U hUF => hno U (hUF.trans Finset.sdiff_subset))
        -- Claim 5.1: `lowDeg H (k - 1) = lowDeg F (k - 1) ∪ sh.filter (deg_H ≤ k - 1)`.
        have hclaim51 : lowDeg G H (k - 1) = lowDeg G F (k - 1) ∪ sh.filter (fun v => degIn G H v ≤ k - 1) := by
          ext v; simp only [lowDeg, mem_union, mem_filter]
          constructor
          · rintro ⟨hvH, hdv⟩
            by_cases hvsh : v ∈ sh
            · exact Or.inr ⟨hvsh, hdv⟩
            · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvH, hvsh⟩, (degIn_mono Finset.sdiff_subset v).trans hdv⟩
          · rintro (⟨hvF, hdvF⟩ | ⟨hvsh, hdv⟩)
            · have := claim_4_13 hk hCH hw_low (Finset.mem_filter.mpr ⟨hvF, hdvF⟩)
              exact Finset.mem_filter.mp (Finset.mem_sdiff.mp this).1
            · exact ⟨hsh_sub hvsh, hdv⟩
        have hdisj_low : Disjoint (lowDeg G F (k - 1)) (sh.filter (fun v => degIn G H v ≤ k - 1)) :=
          Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) disjoint_sdiff_self_left)
        have hphiF : phi G k F = phi G k H - (((k - 1 : ℕ) : ℤ) * (sh.card : ℤ) - (eBar G H sh : ℤ)) :=
          phi_sdiff G k hsh_sub
        by_cases hlt_e : eBar G H sh < (k - 1) * sh.card
        · -- Case B.1: `sh ⊂ H` and `e_H(sh) < (k - 1)|sh|`.
          let SH := resF.S ∪ sh.filter (fun v => degIn G H v ≤ k - 1)
          have hsdiff_eq : lowDeg G H (k - 1) \ SH = lowDeg G F (k - 1) \ resF.S := by
            ext v; simp only [SH, hclaim51, mem_sdiff, mem_union]
            constructor
            · rintro ⟨hvF | hvsh, hnot⟩
              · exact ⟨hvF, fun h => hnot (Or.inl h)⟩
              · exact absurd (Or.inr hvsh) hnot
            · rintro ⟨hvF, hvns⟩
              refine ⟨Or.inl hvF, ?_⟩
              rintro (h1 | h2)
              · exact hvns h1
              · exact Finset.disjoint_left.mp hdisj_low hvF h2
          refine ⟨{
            S := SH
            B := resF.B
            hS_sub := by
              rw [hclaim51]
              exact Finset.union_subset_union_left resF.hS_sub
            hS_low := fun v hv => by
              rw [lowDeg, mem_filter] at hv
              by_cases hvsh : v ∈ sh
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvsh, by omega⟩)
              · exact Finset.mem_union_left _ (resF.hS_low (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvsh⟩, (degIn_mono Finset.sdiff_subset v).trans hv.2⟩))
            hS_sum := by
              have hdisjS : Disjoint resF.S (sh.filter (fun v => degIn G H v ≤ k - 1)) :=
                Finset.disjoint_of_subset_left resF.hS_sub hdisj_low
              rw [Finset.sum_union hdisjS, Nat.cast_add]
              have h1 : ((∑ s ∈ resF.S, (k - degIn G H s) : ℕ) : ℤ) ≤ ((∑ s ∈ resF.S, (k - degIn G F s) : ℕ) : ℤ) := by
                exact_mod_cast Finset.sum_le_sum (fun s _ => Nat.sub_le_sub_left (degIn_mono Finset.sdiff_subset s) k)
              have h2 := resF.hS_sum
              have h3 := cor_4_12 hk hCH hw_low hlt_e
              linarith
            hB_sub := fun v hv => (resF.hB_sub v (hsdiff_eq ▸ hv)).trans Finset.sdiff_subset
            hB_disj := fun u hu v hv huv => resF.hB_disj u (hsdiff_eq ▸ hu) v (hsdiff_eq ▸ hv) huv
            hMain := fun Htilde hsub hlow_t hnoD => by
              have hFsub : F ⊂ Htilde := Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset hsub
              have hlow_tF : lowDeg G Htilde (k - 1) ⊆ lowDeg G F (k - 1) \ resF.S :=
                hsdiff_eq ▸ hlow_t
              have hnoDF : ∀ D ∈ CF, ¬ HasEdgeBetween G D (Htilde \ F) := by
                intro D hD ⟨d, hd, u, hu, hdu⟩
                have hDch := (Finset.mem_filter.mp hD).1
                rw [mem_sdiff] at hu
                by_cases huH : u ∈ H
                · have hush : u ∈ sh := by
                    by_contra h; exact hu.2 (Finset.mem_sdiff.mpr ⟨huH, h⟩)
                  exact hCF_no_sh D hD ⟨d, hd, u, hush, hdu⟩
                · exact hnoD D hDch ⟨d, hd, u, Finset.mem_sdiff.mpr ⟨hu.1, huH⟩, hdu⟩
              obtain ⟨Htilde', hH'sub, haF, hbF, hcF, hdF, heF, hfF⟩ :=
                resF.hMain Htilde hFsub hlow_tF hnoDF
              have hcF_F : Htilde \ Htilde' ⊆ F := hcF.trans (Finset.biUnion_subset.mpr
                (fun v hv => resF.hB_sub v (hlow_tF hv)))
              exact lemma31_lift_same_Htilde G hsub hsh_sub hcl.split resF.B resF.B
                (fun _ _ => rfl) Htilde' hH'sub haF hbF hcF hcF_F hdF heF hfF }⟩
        · -- Case B.2: `sh ⊂ H` and `e_H(sh) = (k - 1)|sh|`.
          have heq_e : eBar G H sh = (k - 1) * sh.card := by omega
          obtain ⟨hdw, huniq⟩ := cor_4_11 hk hCH hw_low heq_e
          have hlowH : lowDeg G H (k - 1) = lowDeg G F (k - 1) ∪ {w} := by rw [hclaim51, huniq]
          have hw_not_F : w ∉ lowDeg G F (k - 1) := fun hm =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hcl.mem_w
          have hsdiff_eq : lowDeg G H (k - 1) \ resF.S = (lowDeg G F (k - 1) \ resF.S) ∪ {w} := by
            ext v; simp only [hlowH, mem_sdiff, mem_union, mem_singleton]
            constructor
            · rintro ⟨hvF | rfl, hvns⟩
              · exact Or.inl ⟨hvF, hvns⟩
              · exact Or.inr rfl
            · rintro (⟨hvF, hvns⟩ | rfl)
              · exact ⟨Or.inl hvF, hvns⟩
              · exact ⟨Or.inr rfl, fun h => hw_not_F (resF.hS_sub h)⟩
          let BH : V → Finset V := fun v => if v = w then sh else resF.B v
          have hnoDF_base : ∀ (Htilde : Finset V), H ⊂ Htilde →
              (∀ D ∈ CH, ¬ HasEdgeBetween G D (Htilde \ H)) →
              ∀ D ∈ CF, ¬ HasEdgeBetween G D (Htilde \ F) := by
            intro Htilde _ hnoD D hD ⟨d, hd, u, hu, hdu⟩
            have hDch := (Finset.mem_filter.mp hD).1
            rw [mem_sdiff] at hu
            by_cases huH : u ∈ H
            · have hush : u ∈ sh := by by_contra h; exact hu.2 (Finset.mem_sdiff.mpr ⟨huH, h⟩)
              exact hCF_no_sh D hD ⟨d, hd, u, hush, hdu⟩
            · exact hnoD D hDch ⟨d, hd, u, Finset.mem_sdiff.mpr ⟨hu.1, huH⟩, hdu⟩
          refine ⟨{
            S := resF.S
            B := BH
            hS_sub := resF.hS_sub.trans (by rw [hlowH]; exact Finset.subset_union_left)
            hS_low := fun v hv => by
              rw [lowDeg, mem_filter] at hv
              have hv_ne_w : v ≠ w := by rintro rfl; omega
              have hvF : v ∈ lowDeg G F (k - 1) := by
                have hv_in : v ∈ lowDeg G H (k - 1) := Finset.mem_filter.mpr ⟨hv.1, by omega⟩
                rw [hlowH, mem_union, mem_singleton] at hv_in
                rcases hv_in with h1 | h2
                · exact h1
                · exact absurd h2 hv_ne_w
              exact resF.hS_low (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvF).1,
                (degIn_mono Finset.sdiff_subset v).trans hv.2⟩)
            hS_sum := by
              have h1 : ((∑ s ∈ resF.S, (k - degIn G H s) : ℕ) : ℤ) ≤ ((∑ s ∈ resF.S, (k - degIn G F s) : ℕ) : ℤ) := by
                exact_mod_cast Finset.sum_le_sum (fun s _ => Nat.sub_le_sub_left (degIn_mono Finset.sdiff_subset s) k)
              have h2 := resF.hS_sum
              have heqZ : (eBar G H sh : ℤ) = ((k - 1 : ℕ) : ℤ) * (sh.card : ℤ) := by exact_mod_cast heq_e
              linarith
            hB_sub := fun v hv => by
              rw [hsdiff_eq, mem_union, mem_singleton] at hv
              dsimp only [BH]
              split_ifs with hvw
              · exact hsh_sub
              · rcases hv with hvF | rfl
                · exact (resF.hB_sub v hvF).trans Finset.sdiff_subset
                · exact absurd rfl hvw
            hB_disj := fun u hu v hv huv => by
              rw [hsdiff_eq, mem_union, mem_singleton] at hu hv
              dsimp only [BH]
              by_cases huw : u = w <;> by_cases hvw : v = w <;> simp only [huw, hvw, ↓reduceIte]
              · exact absurd (huw.trans hvw.symm) huv
              · rcases hv with hvF | rfl
                · exact Finset.disjoint_of_subset_right (resF.hB_sub v hvF) disjoint_sdiff_self_right
                · exact absurd rfl hvw
              · rcases hu with huF | rfl
                · exact Finset.disjoint_of_subset_left (resF.hB_sub u huF) disjoint_sdiff_self_left
                · exact absurd rfl huw
              · rcases hu with huF | rfl
                · rcases hv with hvF | rfl
                  · exact resF.hB_disj u huF v hvF huv
                  · exact absurd rfl hvw
                · exact absurd rfl huw
            hMain := fun Htilde hsub hlow_t hnoD => by
              by_cases hw_in : w ∈ lowDeg G Htilde (k - 1)
              · -- Case B.2.b: `w ∈ lowDeg Htilde (k - 1)`!
                have hw_deg_t : degIn G Htilde w ≤ k - 1 := (Finset.mem_filter.mp hw_in).2
                obtain ⟨hsh_t_sub, hsh_t_no_out⟩ :=
                  lemma_4_15 hk hsub.1 hCH hnoD hwH hw_deg_t heq_e
                let sh_t := shadow G k Htilde CH w
                have hCH_t : ValidCollection G k Htilde CH :=
                  { sub := fun D hD => (hCH.sub D hD).trans hsub.1
                    nonempty := hCH.nonempty
                    disj := hCH.disj
                    eBar_le := fun D hD => by
                      have heq_inc : incEdges G Htilde D = incEdges G H D := by
                        ext e; induction e using Sym2.ind with
                        | _ a b =>
                          simp only [mem_incEdges]
                          constructor
                          · rintro ⟨hadj, ha, hb, haD | hbD⟩
                            · have hbH : b ∈ H := by
                                by_contra h; exact hnoD D hD ⟨a, haD, b, Finset.mem_sdiff.mpr ⟨hb, h⟩, hadj⟩
                              exact ⟨hadj, hCH.sub D hD haD, hbH, Or.inl haD⟩
                            · have haH : a ∈ H := by
                                by_contra h; exact hnoD D hD ⟨b, hbD, a, Finset.mem_sdiff.mpr ⟨ha, h⟩, hadj.symm⟩
                              exact ⟨hadj, haH, hCH.sub D hD hbD, Or.inr hbD⟩
                          · rintro ⟨hadj, ha, hb, hDab⟩; exact ⟨hadj, hsub.1 ha, hsub.1 hb, hDab⟩
                      unfold eBar; rw [heq_inc]; exact hCH.eBar_le D hD
                    deg_ge := fun D hD v hv => (hCH.deg_ge D hD v hv).trans (degIn_mono hsub.1 v) }
                let HtildeF := Htilde \ sh_t
                have hF_sub_HtF : F ⊆ HtildeF :=
                  Finset.sdiff_subset_sdiff hsub.1 hsh_t_sub
                have hHt_sdiff_sub : Htilde \ H ⊆ HtildeF \ F := by
                  intro u hu
                  rw [mem_sdiff] at hu ⊢
                  exact ⟨Finset.mem_sdiff.mpr ⟨hu.1, fun hm => hu.2 (hsh_sub (hsh_t_sub hm))⟩,
                    fun hm => hu.2 (Finset.mem_sdiff.mp hm).1⟩
                have hF_ssub_HtF : F ⊂ HtildeF := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨hF_sub_HtF, fun heq => ?_⟩
                  obtain ⟨u, huHt, huH⟩ := Finset.exists_of_ssubset hsub
                  have hu := hHt_sdiff_sub (Finset.mem_sdiff.mpr ⟨huHt, huH⟩)
                  rw [heq, Finset.sdiff_self] at hu; exact Finset.notMem_empty u hu
                have h59 : lowDeg G HtildeF (k - 1) ⊆ lowDeg G Htilde (k - 1) \ {w} :=
                  claim_4_13 hk hCH_t hw_in
                have hlow_HtF : lowDeg G HtildeF (k - 1) ⊆ lowDeg G F (k - 1) \ resF.S := by
                  intro v hv
                  have h1 := h59 hv
                  rw [mem_sdiff, mem_singleton] at h1
                  have h2 := hlow_t h1.1
                  rw [hsdiff_eq, mem_union, mem_singleton] at h2
                  rcases h2 with hF | hvw
                  · exact hF
                  · exact absurd hvw h1.2
                have hnoDF : ∀ D ∈ CF, ¬ HasEdgeBetween G D (HtildeF \ F) := fun D hD ⟨d, hd, u, hu, hdu⟩ =>
                  hnoDF_base Htilde hsub hnoD D hD ⟨d, hd, u,
                    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,
                      (Finset.mem_sdiff.mp hu).2⟩, hdu⟩
                obtain ⟨Htilde', hH'sub_F, haF, hbF, hcF, hdF, heF, hfF⟩ :=
                  resF.hMain HtildeF hF_ssub_HtF hlow_HtF hnoDF
                have hH'sub : Htilde' ⊆ Htilde := hH'sub_F.trans Finset.sdiff_subset
                have hsdiff_split : Htilde \ Htilde' = sh_t ∪ (HtildeF \ Htilde') := by
                  ext x; simp only [HtildeF, mem_sdiff, mem_union]
                  constructor
                  · rintro ⟨hxHt, hxn⟩
                    by_cases hxsh : x ∈ sh_t
                    · exact Or.inl hxsh
                    · exact Or.inr ⟨⟨hxHt, hxsh⟩, hxn⟩
                  · rintro (hxsh | ⟨⟨hxHt, _⟩, hxn⟩)
                    · exact ⟨hsub.1 (hsh_sub (hsh_t_sub hxsh)), fun hx' => (Finset.mem_sdiff.mp (hH'sub_F hx')).2 hxsh⟩
                    · exact ⟨hxHt, hxn⟩
                have hcl_t := shadow_closed hCH_t (hsub.1 hwH)
                have hcF_F : HtildeF \ Htilde' ⊆ F := hcF.trans (Finset.biUnion_subset.mpr
                  (fun v hv => resF.hB_sub v (hlow_HtF hv)))
                refine ⟨Htilde', hH'sub, haF, ?_, ?_, ?_, ?_, ?_⟩
                · have hphi_HtF : phi G k HtildeF ≤ phi G k Htilde := by
                    rw [phi_sdiff G k ((hsh_t_sub.trans hsh_sub).trans hsub.1)]
                    have h48t := cor_4_8 hk hCH_t hw_in
                    have h48tZ : (eBar G Htilde sh_t : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * (sh_t.card : ℤ) := by
                      exact_mod_cast h48t
                    linarith
                  exact hbF.trans hphi_HtF
                · rw [hsdiff_split]
                  refine Finset.union_subset ?_ ?_
                  · exact hsh_t_sub.trans (by
                      have hBw : BH w = sh := by simp [BH]
                      change sh ⊆ _
                      rw [← hBw]
                      exact Finset.subset_biUnion_of_mem BH hw_in)
                  · refine hcF.trans (fun x hx => ?_)
                    rw [mem_biUnion] at hx ⊢
                    obtain ⟨v, hv, hxv⟩ := hx
                    have hv1 := h59 hv
                    rw [mem_sdiff, mem_singleton] at hv1
                    refine ⟨v, hv1.1, ?_⟩
                    dsimp only [BH]; simp [hv1.2, hxv]
                · rw [hsdiff_split]
                  rintro ⟨x, hx, u, hu, hxu⟩
                  rw [mem_union] at hx
                  rcases hx with hxsh | hxF
                  · exact hsh_t_no_out ⟨x, hxsh, u, hu, hxu⟩
                  · exact hdF ⟨x, hxF, u, hHt_sdiff_sub hu, hxu⟩
                · intro D hD
                  rcases hcl.split D hD with hDsh | hDdisj
                  · rcases hcl_t.split D hD with h1 | h1
                    · exact Or.inr (Finset.disjoint_of_subset_right hH'sub_F
                        (Finset.disjoint_of_subset_left h1 disjoint_sdiff_self_right))
                    · left; intro d hd
                      have hdHtF : d ∈ HtildeF := Finset.mem_sdiff.mpr
                        ⟨hsub.1 (hsh_sub (hDsh hd)), Finset.disjoint_left.mp h1 hd⟩
                      by_contra hdn
                      have := hcF_F (Finset.mem_sdiff.mpr ⟨hdHtF, hdn⟩)
                      exact (Finset.mem_sdiff.mp this).2 (hDsh hd)
                  · exact heF D (Finset.mem_filter.mpr ⟨hD, hDdisj⟩)
                · intro D hD hDH'
                  rw [hsdiff_split]
                  rintro ⟨d, hd, x, hx, hdx⟩
                  rw [mem_union] at hx
                  rcases hx with hxsh | hxF
                  · have hDsub : D ⊆ sh_t := hcl_t.nbr_D D hD ⟨d, hd, x, hxsh, hdx⟩
                    exact (Finset.mem_sdiff.mp (hH'sub_F (hDH' hd))).2 (hDsub hd)
                  · rcases hcl.split D hD with hDsh | hDdisj
                    · have hdHtF_F : d ∈ HtildeF \ F := Finset.mem_sdiff.mpr
                        ⟨hH'sub_F (hDH' hd), fun hm => (Finset.mem_sdiff.mp hm).2 (hDsh hd)⟩
                      exact hdF ⟨x, hxF, d, hdHtF_F, hdx.symm⟩
                    · exact hfF D (Finset.mem_filter.mpr ⟨hD, hDdisj⟩) hDH' ⟨d, hd, x, hxF, hdx⟩
              · -- Case B.2.a: `w ∉ lowDeg Htilde (k - 1)`!
                have hFsub : F ⊂ Htilde := Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset hsub
                have hlow_tF : lowDeg G Htilde (k - 1) ⊆ lowDeg G F (k - 1) \ resF.S := by
                  intro v hv
                  have h1 := hlow_t hv
                  rw [hsdiff_eq, mem_union, mem_singleton] at h1
                  rcases h1 with hF | rfl
                  · exact hF
                  · exact absurd hv hw_in
                obtain ⟨Htilde', hH'sub, haF, hbF, hcF, hdF, heF, hfF⟩ :=
                  resF.hMain Htilde hFsub hlow_tF (hnoDF_base Htilde hsub hnoD)
                have hcF_F : Htilde \ Htilde' ⊆ F := hcF.trans (Finset.biUnion_subset.mpr
                  (fun v hv => resF.hB_sub v (hlow_tF hv)))
                exact lemma31_lift_same_Htilde G hsub hsh_sub hcl.split resF.B BH
                  (fun v hv => by
                    have hvw : v ≠ w := fun h => hw_in (h ▸ hv)
                    simp [BH, hvw])
                  Htilde' hH'sub haF hbF hcF hcF_F hdF heF hfF }⟩

end Lemma31

/-! ## Section 6: Good Sets and Dyadic Partition (Sauermann Section 2) -/

section GoodSetsAndDyadic

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma nat_mul_sum {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ) :
    c * ∑ x ∈ s, f x = ∑ x ∈ s, c * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

omit [Fintype V] in
/-- Subset wrapper for Lemma 2.2: applies `lemma_2_2` to the induced subgraph `G[U]`. -/
private lemma lemma_2_2_on_subset (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (U : Finset V) (hmin : HasMinDegSubgraph G U k)
    (hvk : 3 * k * (eqDeg G U k).card ≤ U.card) :
    ∃ S ⊆ U, HasMinDegSubgraph G S k ∧ 27 * k ^ 2 * S.card ≤ (27 * k ^ 2 - 1) * U.card := by
  let H : SimpleGraph {x : V // x ∈ U} :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩ }
  have : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hdeg_eq : ∀ (A : Finset {x : V // x ∈ U}) (a : {x : V // x ∈ U}),
      degIn H A a = degIn G (A.map (Function.Embedding.subtype _)) a.1 := by
    intro A a
    unfold degIn
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb ⊢
      exact ⟨Finset.mem_map.mpr ⟨b, hb.1, rfl⟩, hb.2⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro w hw
      rw [mem_filter, mem_map] at hw
      obtain ⟨⟨b, hbA, rfl⟩, hadj⟩ := hw
      exact ⟨b, Finset.mem_filter.mpr ⟨hbA, hadj⟩, rfl⟩
  have huniv_map : (Finset.univ : Finset {x : V // x ∈ U}).map (Function.Embedding.subtype _) = U := by
    ext x; simp
  have hdeg_univ : ∀ a : {x : V // x ∈ U}, degIn H Finset.univ a = degIn G U a.1 := by
    intro a; rw [hdeg_eq, huniv_map]
  have hminH : HasMinDegSubgraph H Finset.univ k := by
    obtain ⟨u, hu⟩ := hmin.1
    refine ⟨⟨⟨u, hu⟩, Finset.mem_univ _⟩, fun a _ => ?_⟩
    rw [hdeg_univ a]; exact hmin.2 a.1 a.2
  have heq_card : (eqDeg H Finset.univ k).card = (eqDeg G U k).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      rw [eqDeg, mem_filter] at ha ⊢
      exact ⟨a.2, by rw [← hdeg_univ a]; exact ha.2⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro w hw
      rw [eqDeg, mem_filter] at hw
      exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdeg_univ]; exact hw.2⟩, rfl⟩
  have hcardU : Fintype.card {x : V // x ∈ U} = U.card := Fintype.card_coe U
  obtain ⟨S0, hS0min, hS0card⟩ := lemma_2_2 hk H hminH (by rw [heq_card, hcardU]; exact hvk)
  let S := S0.map (Function.Embedding.subtype _)
  refine ⟨S, fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2, ?_, ?_⟩
  · refine ⟨?_, fun v hv => ?_⟩
    · obtain ⟨a, ha⟩ := hS0min.1
      exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      dsimp only [S]
      change k ≤ degIn G (S0.map (Function.Embedding.subtype _)) a.1
      rw [← hdeg_eq S0 a]; exact hS0min.2 a ha
  · rw [Finset.card_map, ← hcardU]; exact hS0card

/-- **Definition 2.3 (Good sets in `G[U]`):** inductive closure of degree-`k` singletons. -/
private inductive GoodSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (U : Finset V) :
    Finset V → Prop
  | single {v : V} (hv : v ∈ U) (hdeg : degIn G U v = k) : GoodSet G k U {v}
  | addVertex {A : Finset V} {v : V} (hA : GoodSet G k U A) (hvU : v ∈ U) (hvA : v ∉ A)
      (hdeg : degIn G (U \ A) v ≤ k - 1) : GoodSet G k U (insert v A)
  | unionInter {A B : Finset V} (hA : GoodSet G k U A) (hB : GoodSet G k U B)
      (hinter : (A ∩ B).Nonempty) : GoodSet G k U (A ∪ B)
  | unionEdge {A B : Finset V} (hA : GoodSet G k U A) (hB : GoodSet G k U B)
      (hedge : HasEdgeBetween G A B) : GoodSet G k U (A ∪ B)

omit [Fintype V] in
private lemma goodSet_subset {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {U D : Finset V}
    (hD : GoodSet G k U D) : D ⊆ U := by
  induction hD with
  | single hv _ => exact Finset.singleton_subset_iff.mpr hv
  | addVertex _ hvU _ _ ih => exact Finset.insert_subset hvU ih
  | unionInter _ _ _ ihA ihB => exact Finset.union_subset ihA ihB
  | unionEdge _ _ _ ihA ihB => exact Finset.union_subset ihA ihB

omit [Fintype V] in
private lemma goodSet_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {U D : Finset V}
    (hD : GoodSet G k U D) : D.Nonempty := by
  induction hD with
  | single _ _ => exact Finset.singleton_nonempty _
  | addVertex _ _ _ _ _ => exact Finset.insert_nonempty _ _
  | unionInter _ _ _ ihA _ => exact ihA.mono Finset.subset_union_left
  | unionEdge _ _ _ ihA _ => exact ihA.mono Finset.subset_union_left

/-- **Lemma 2.4:** If Claim 2.1 holds on `U` and `D` is a good set with `|D| ≤ |U| - k + 1`,
then `e_U(D) ≤ (k - 1)|D| + 1`. -/
private lemma lemma_2_4 {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    {U : Finset V}
    (hclaim21 : ∀ X ⊆ U, 1 ≤ X.card → X.card ≤ U.card - k + 1 → (k - 1) * X.card + 1 ≤ eBar G U X)
    {D : Finset V} (hD : GoodSet G k U D) (hDle : D.card ≤ U.card - k + 1) :
    eBar G U D ≤ (k - 1) * D.card + 1 := by
  induction hD with
  | @single v hv hdeg =>
    rw [Finset.card_singleton, eBar_singleton G hv, hdeg]; omega
  | @addVertex A v hA hvU hvA hdeg ih =>
    have hAle : A.card ≤ U.card - k + 1 := by
      have := Finset.card_insert_of_notMem hvA; omega
    have h1 := ih hAle
    have he : eBar G U (insert v A) = eBar G U A + degIn G (U \ A) v := by
      rw [show insert v A = A ∪ {v} by ext x; simp, eBar_union_eq_add_sdiff,
        eBar_singleton G (Finset.mem_sdiff.mpr ⟨hvU, hvA⟩)]
    rw [Finset.card_insert_of_notMem hvA, he, mul_add, mul_one]; omega
  | @unionInter A B hA hB hinter ihA ihB =>
    have hAle : A.card ≤ U.card - k + 1 := (Finset.card_le_card Finset.subset_union_left).trans hDle
    have hBle : B.card ≤ U.card - k + 1 := (Finset.card_le_card Finset.subset_union_right).trans hDle
    have h1 := ihA hAle
    have h2 := ihB hBle
    have hAB_sub : A ∩ B ⊆ U := Finset.inter_subset_left.trans (goodSet_subset hA)
    have hAB_pos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hinter
    have hAB_le : (A ∩ B).card ≤ U.card - k + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hAle
    have h3 := hclaim21 (A ∩ B) hAB_sub hAB_pos hAB_le
    have h4 := eBar_union_add_inter_le G U A B
    have h5 := Finset.card_union_add_card_inter A B
    have h6 : (k - 1) * (A ∪ B).card + (k - 1) * (A ∩ B).card = (k - 1) * A.card + (k - 1) * B.card := by
      rw [← mul_add, h5, mul_add]
    omega
  | @unionEdge A B hA hB hedge ihA ihB =>
    have hAle : A.card ≤ U.card - k + 1 := (Finset.card_le_card Finset.subset_union_left).trans hDle
    have hBle : B.card ≤ U.card - k + 1 := (Finset.card_le_card Finset.subset_union_right).trans hDle
    have h1 := ihA hAle
    have h2 := ihB hBle
    by_cases hinter : (A ∩ B).Nonempty
    · have hAB_sub : A ∩ B ⊆ U := Finset.inter_subset_left.trans (goodSet_subset hA)
      have hAB_pos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hinter
      have hAB_le : (A ∩ B).card ≤ U.card - k + 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hAle
      have h3 := hclaim21 (A ∩ B) hAB_sub hAB_pos hAB_le
      have h4 := eBar_union_add_inter_le G U A B
      have h5 := Finset.card_union_add_card_inter A B
      have h6 : (k - 1) * (A ∪ B).card + (k - 1) * (A ∩ B).card = (k - 1) * A.card + (k - 1) * B.card := by
        rw [← mul_add, h5, mul_add]
      omega
    · have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hinter)
      obtain ⟨a, haA, b, hbB, hab⟩ := hedge
      have h4 := eBar_union_le_of_edge G (goodSet_subset hA haA) (goodSet_subset hB hbB) haA hbB hab
      have h5 := Finset.card_union_of_disjoint hdisj
      rw [h5, mul_add]; omega

/-- **Claim 2.5 + Claim 2.6 + Corollary 2.7:** Under the counterexample setup on `U`,
every good set `D` satisfies `k * |D| ≤ |U|` and `e_U(D) ≤ (k - 1)|D| + 1`. -/
private lemma goodSet_size_and_eBar {G : SimpleGraph V} [DecidableRel G.Adj]
    {k t M : ℕ} (hk : 3 ≤ k) (ht_hi : 2 * (t + 1) ≤ (k - 2) * (k + 1)) (hM : 2 * k < M)
    {U : Finset V} (hU_ge : k + 1 ≤ U.card)
    (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (hno : ∀ S ⊆ U, HasMinDegSubgraph G S k → (M - 1) * U.card < M * S.card)
    (hclaim21 : ∀ X ⊆ U, 1 ≤ X.card → X.card ≤ U.card - k + 1 → (k - 1) * X.card + 1 ≤ eBar G U X)
    {D : Finset V} (hD : GoodSet G k U D) :
    k * D.card ≤ U.card ∧ eBar G U D ≤ (k - 1) * D.card + 1 := by
  -- Helper: Claim 2.5: any good set `A` with `|A| ≤ |U| - k + 1` leaves a min-deg `≥ k` subgraph in `U \ A`.
  have hclaim25 : ∀ {A : Finset V}, GoodSet G k U A → A.card ≤ U.card - k + 1 →
      ∃ S ⊆ U \ A, HasMinDegSubgraph G S k := by
    intro A hA hAle
    have hAe := lemma_2_4 (by omega) hclaim21 hA hAle
    have hcard : (U \ A).card + A.card = U.card := Finset.card_sdiff_add_card_eq_card (goodSet_subset hA)
    have hne : numEdges G U = numEdges G (U \ A) + eBar G U A := numEdges_eq_sdiff_add_eBar G U A
    refine fact_1_1 G (by omega) (U \ A) (by omega) ?_
    have h1 : (k - 1) * (U \ A).card + (k - 1) * A.card = (k - 1) * U.card := by
      rw [← mul_add, hcard]
    rw [mul_assoc]; omega
  -- Helper: if `A` is good and `k * |A| ≤ |U|` and `|U| < 2 * k * |A|`, then contradiction!
  have hno_mid : ∀ {A : Finset V}, GoodSet G k U A → k * A.card ≤ U.card → U.card < 2 * k * A.card → False := by
    intro A hA hle hgt
    have hkU : k ≤ U.card := by omega
    have hAle : A.card ≤ U.card - k + 1 := by
      zify [hkU] at hle hU_ge hk ⊢; nlinarith
    obtain ⟨S, hSUA, hSmin⟩ := hclaim25 hA hAle
    have hSU : S ⊆ U := hSUA.trans Finset.sdiff_subset
    have hScard : S.card + A.card ≤ U.card := by
      have := Finset.card_le_card hSUA
      have := Finset.card_sdiff_add_card_eq_card (goodSet_subset hA)
      omega
    have hbad := hno S hSU hSmin
    have hpos : 1 ≤ M := by omega
    zify [hpos] at hbad hScard hM hgt; nlinarith
  have hsize : k * D.card ≤ U.card := by
    induction hD with
    | single _ _ => rw [Finset.card_singleton]; omega
    | @addVertex A v hA _ hvA _ ih =>
      by_contra hgt; push Not at hgt
      rw [Finset.card_insert_of_notMem hvA] at hgt
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr (goodSet_nonempty hA)
      exact hno_mid hA ih (by nlinarith)
    | @unionInter A B hA hB _ ihA ihB =>
      by_contra hgt; push Not at hgt
      have hun : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      by_cases hAB : B.card ≤ A.card
      · exact hno_mid hA ihA (by nlinarith)
      · exact hno_mid hB ihB (by nlinarith)
    | @unionEdge A B hA hB _ ihA ihB =>
      by_contra hgt; push Not at hgt
      have hun : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      by_cases hAB : B.card ≤ A.card
      · exact hno_mid hA ihA (by nlinarith)
      · exact hno_mid hB ihB (by nlinarith)
  have hkU : k ≤ U.card := by omega
  have hDle : D.card ≤ U.card - k + 1 := by zify [hkU] at hsize hU_ge hk ⊢; nlinarith
  exact ⟨hsize, lemma_2_4 (by omega) hclaim21 hD hDle⟩

/-- Total vertex count `‖X‖ = ∑_{D ∈ X} |D|` of a collection `X` of subsets. -/
private def collWeight {V : Type*} (X : Finset (Finset V)) : ℕ :=
  ∑ D ∈ X, D.card

/-- Dyadic bucket structure `C_1, ..., C_J` and threshold `J'` (Sauermann Section 2, pp. 5–7). -/
private structure DyadicSetup (G : SimpleGraph V) [DecidableRel G.Adj]
    (k t M : ℕ) (U : Finset V) where
  J : ℕ
  J' : ℕ
  hJ'_ge2 : 2 ≤ J'
  hJ'_le : J' ≤ J
  C : ℕ → Finset (Finset V) -- 1-indexed buckets `C 1, ..., C J`
  hC_card : ∀ j, 1 ≤ j → j ≤ J → (C j).card = 2 ^ (j - 1)
  hC_sub : ∀ j, 1 ≤ j → j ≤ J → ∀ D ∈ C j, D ⊆ U
  hC_ne : ∀ j, 1 ≤ j → j ≤ J → ∀ D ∈ C j, D.Nonempty
  hC_eBar : ∀ j, 1 ≤ j → j ≤ J → ∀ D ∈ C j, eBar G U D ≤ (k - 1) * D.card + 1
  hC_comp_minDeg : ∀ j, 1 ≤ j → j ≤ J → ∀ D ∈ C j, HasMinDegSubgraph G (U \ D) k
  hC_disj_sets : ∀ j₁, 1 ≤ j₁ → j₁ ≤ J → ∀ j₂, 1 ≤ j₂ → j₂ ≤ J →
    ∀ D₁ ∈ C j₁, ∀ D₂ ∈ C j₂, (j₁ ≠ j₂ ∨ D₁ ≠ D₂) → Disjoint D₁ D₂ ∧ ¬ HasEdgeBetween G D₁ D₂
  hC_mono_size : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ J →
    ∀ D₁ ∈ C j₁, ∀ D₂ ∈ C j₂, D₂.card ≤ D₁.card
  h_J'_sum_ge : U.card ≤ 100 * k * ∑ j ∈ Finset.Icc 1 J', collWeight (C j)
  h_J'_weight_lt : 100 * k * collWeight (C J') < 2 * U.card
  h_tail_weight_gt : U.card < 8 * k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j)
  h_claim29 : t < 2 ^ J'

/-- Maximal good sets `C*` on a minimal counterexample `U` (Sauermann Section 2, pp. 4–6). -/
private lemma build_maximal_good_sets (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t : ℕ} (hk : 3 ≤ k) (ht_hi : 2 * (t + 1) ≤ (k - 2) * (k + 1))
    (U : Finset V) (hU_ge : k - 1 ≤ U.card) (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (hIH : ∀ W ⊆ U, W.card < U.card → k - 1 ≤ W.card → (k - 1) * W.card ≤ numEdges G W + t →
      ∃ S ⊆ W, HasMinDegSubgraph G S k ∧
        max (10000 * k ^ 2) (100 * k * t) * S.card ≤ (max (10000 * k ^ 2) (100 * k * t) - 1) * W.card)
    (hno : ∀ S ⊆ U, HasMinDegSubgraph G S k →
      (max (10000 * k ^ 2) (100 * k * t) - 1) * U.card < max (10000 * k ^ 2) (100 * k * t) * S.card) :
    ∃ Cstar : Finset (Finset V),
      (∀ D ∈ Cstar, D ⊆ U ∧ D.Nonempty ∧ eBar G U D ≤ (k - 1) * D.card + 1 ∧ HasMinDegSubgraph G (U \ D) k) ∧
      (∀ D₁ ∈ Cstar, ∀ D₂ ∈ Cstar, D₁ ≠ D₂ → Disjoint D₁ D₂ ∧ ¬ HasEdgeBetween G D₁ D₂) ∧
      U.card < 3 * k * collWeight Cstar := by
  classical
  let M := max (10000 * k ^ 2) (100 * k * t)
  have hM_ge1 : 10000 * k ^ 2 ≤ M := le_max_left _ _
  have hU_gt : k - 1 < U.card := by
    by_contra hle
    have hEq : U.card = k - 1 := by omega
    have hmax := two_mul_numEdges_le G U
    rw [hEq] at hmax hUe
    have hquad : (k - 1) * (k - 1 - 1) + (k - 2) * (k + 1) < 2 * (k - 1) * (k - 1) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have hk11 : ((k - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      zify; rw [hk1, hk2, hk11]; nlinarith
    nlinarith
  have hclaim21 : ∀ X ⊆ U, 1 ≤ X.card → X.card ≤ U.card - k + 1 → (k - 1) * X.card + 1 ≤ eBar G U X := by
    intro X hXU hX1 hXle
    by_contra hlt; push Not at hlt
    have hcard : (U \ X).card + X.card = U.card := Finset.card_sdiff_add_card_eq_card hXU
    have hne := numEdges_eq_sdiff_add_eBar G U X
    have h1 : (k - 1) * (U \ X).card + (k - 1) * X.card = (k - 1) * U.card := by
      rw [← mul_add, hcard]
    obtain ⟨S, hSUX, hSmin, hSc⟩ := hIH (U \ X) Finset.sdiff_subset (by omega) (by omega) (by omega)
    have hbad := hno S (hSUX.trans Finset.sdiff_subset) hSmin
    change (M - 1) * U.card < M * S.card at hbad
    change M * S.card ≤ (M - 1) * (U \ X).card at hSc
    have hstep : (M - 1) * (U \ X).card ≤ (M - 1) * U.card := Nat.mul_le_mul_left _ (by omega)
    omega
  have hU_minDeg : HasMinDegSubgraph G U k := by
    refine ⟨Finset.card_pos.mp (by omega), fun v hv => ?_⟩
    have h := hclaim21 {v} (Finset.singleton_subset_iff.mpr hv) (by simp) (by simp)
    rw [Finset.card_singleton, eBar_singleton G hv] at h; omega
  have hU_ge_k1 : k + 1 ≤ U.card := by
    obtain ⟨v, hv⟩ := hU_minDeg.1
    have h1 := hU_minDeg.2 v hv
    have h2 := degIn_le_card_sub_one (G := G) hv
    omega
  have hvk_gt : U.card < 3 * k * (eqDeg G U k).card := by
    by_contra hle; push Not at hle
    obtain ⟨S, hSU, hSmin, hSc⟩ := lemma_2_2_on_subset G (by omega) U hU_minDeg hle
    have hbad := hno S hSU hSmin
    change (M - 1) * U.card < M * S.card at hbad
    have h27 : 27 * k ^ 2 ≤ M := by nlinarith
    have h1 : (27 * k ^ 2 - 1) * M ≤ 27 * k ^ 2 * (M - 1) := by
      have hp1 : 1 ≤ 27 * k ^ 2 := by nlinarith
      have hp2 : 1 ≤ M := by nlinarith
      zify [hp1, hp2]; nlinarith
    nlinarith
  let allGood := U.powerset.filter (fun D => GoodSet G k U D)
  let Cstar := allGood.filter (fun D => ∀ D' ∈ allGood, D ⊆ D' → D' = D)
  have hCstar_good : ∀ D ∈ Cstar, GoodSet G k U D := fun D hD =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
  have hCstar_max : ∀ D ∈ Cstar, ∀ D', GoodSet G k U D' → D ⊆ D' → D' = D := fun D hD D' hD' hsub =>
    (Finset.mem_filter.mp hD).2 D' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (goodSet_subset hD'), hD'⟩) hsub
  have hCstar_disj_noedge : ∀ D₁ ∈ Cstar, ∀ D₂ ∈ Cstar, D₁ ≠ D₂ →
      Disjoint D₁ D₂ ∧ ¬ HasEdgeBetween G D₁ D₂ := by
    intro D₁ h1 D₂ h2 hne
    constructor
    · rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hinter : (D₁ ∩ D₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
      have hun : GoodSet G k U (D₁ ∪ D₂) := GoodSet.unionInter (hCstar_good D₁ h1) (hCstar_good D₂ h2) hinter
      have heq1 := hCstar_max D₁ h1 (D₁ ∪ D₂) hun Finset.subset_union_left
      have heq2 := hCstar_max D₂ h2 (D₁ ∪ D₂) hun Finset.subset_union_right
      exact hne (heq1.symm.trans heq2)
    · intro hedge
      have hun : GoodSet G k U (D₁ ∪ D₂) := GoodSet.unionEdge (hCstar_good D₁ h1) (hCstar_good D₂ h2) hedge
      have heq1 := hCstar_max D₁ h1 (D₁ ∪ D₂) hun Finset.subset_union_left
      have heq2 := hCstar_max D₂ h2 (D₁ ∪ D₂) hun Finset.subset_union_right
      exact hne (heq1.symm.trans heq2)
  have hM_gt2k : 2 * k < M := by nlinarith
  have hCstar_props : ∀ D ∈ Cstar, k * D.card ≤ U.card ∧ eBar G U D ≤ (k - 1) * D.card + 1 :=
    fun D hD => goodSet_size_and_eBar hk ht_hi hM_gt2k hU_ge_k1 hUe hno hclaim21 (hCstar_good D hD)
  have hCstar_comp : ∀ D ∈ Cstar, HasMinDegSubgraph G (U \ D) k := by
    intro D hD
    have hDgood := hCstar_good D hD
    have hDsub := goodSet_subset hDgood
    have hDsz := (hCstar_props D hD).1
    have hne : (U \ D).Nonempty := by
      have := Finset.card_sdiff_add_card_eq_card hDsub
      exact Finset.card_pos.mp (by nlinarith)
    refine ⟨hne, fun v hv => ?_⟩
    by_contra hlt; push Not at hlt
    rw [mem_sdiff] at hv
    have hins : GoodSet G k U (insert v D) := GoodSet.addVertex hDgood hv.1 hv.2 (by omega)
    have heq := hCstar_max D hD (insert v D) hins (Finset.subset_insert v D)
    exact hv.2 (heq ▸ Finset.mem_insert_self v D)
  have hvk_cover : eqDeg G U k ⊆ Cstar.biUnion id := by
    intro v hv
    rw [eqDeg, mem_filter] at hv
    let containing := allGood.filter (fun D => v ∈ D)
    have hne : containing.Nonempty := ⟨{v}, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv.1),
        GoodSet.single hv.1 hv.2⟩, Finset.mem_singleton_self v⟩⟩
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image containing Finset.card hne
    have hDall : D ∈ allGood := (Finset.mem_filter.mp hDmem).1
    have hvD : v ∈ D := (Finset.mem_filter.mp hDmem).2
    have hDCstar : D ∈ Cstar := by
      refine Finset.mem_filter.mpr ⟨hDall, fun D' hD' hsub => ?_⟩
      have hD'c : D' ∈ containing := Finset.mem_filter.mpr ⟨hD', hsub hvD⟩
      exact (Finset.eq_of_subset_of_card_le hsub (hDmax D' hD'c)).symm
    exact Finset.mem_biUnion.mpr ⟨D, hDCstar, hvD⟩
  have hCstar_weight : U.card < 3 * k * collWeight Cstar := by
    have hle : (eqDeg G U k).card ≤ collWeight Cstar :=
      (Finset.card_le_card hvk_cover).trans Finset.card_biUnion_le
    nlinarith
  exact ⟨Cstar, fun D hD => ⟨goodSet_subset (hCstar_good D hD), goodSet_nonempty (hCstar_good D hD),
    (hCstar_props D hD).2, hCstar_comp D hD⟩, hCstar_disj_noedge, hCstar_weight⟩

omit [Fintype V] in
/-- Pure list helper: for a non-increasing list `L` of length `≥ 2^J - 1` and `< 2^(J+1) - 1`,
the dyadic buckets `C j = {L[2^(j-1)-1 + idx] | idx < 2^(j-1)}` satisfy
`∑_{j=1}^J ‖C j‖ = ((L.take (2^J - 1)).map card).sum` and `‖L‖ ≤ 2 * ∑_{j=1}^J ‖C j‖`. -/
private lemma sorted_list_dyadic_weight (L : List (Finset V)) (hLnd : L.Nodup)
    (hLmono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j →
      (L[j]'hj).card ≤ (L[i]'hi).card)
    {J : ℕ} (hJ_le : 2 ^ J - 1 ≤ L.length) (hJ_gt : L.length < 2 ^ (J + 1) - 1)
    (C : ℕ → Finset (Finset V))
    (hC_def : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ J), C j = Finset.univ.image (fun idx : Fin (2 ^ (j - 1)) =>
      L[2 ^ (j - 1) - 1 + idx.val]'(by
        have hpow : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
          rw [← two_mul, ← pow_succ', show j - 1 + 1 = j by omega]
        have hpow2 : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hj2
        have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
        omega))) :
    (L.map Finset.card).sum ≤ 2 * ∑ j ∈ Finset.Icc 1 J, collWeight (C j) := by
  have hgetD : ∀ i (hi : i < L.length), L.getD i ∅ = L[i]'hi := fun i hi => by
    simp [List.getD, hi]
  have htake_sum : ∀ n, n ≤ L.length →
      ((L.take n).map Finset.card).sum = ∑ i ∈ Finset.range n, (L.getD i ∅).card := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n' ih =>
      intro hn
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih (by omega),
        hgetD n' (by omega)]
  have hC_sum_eq_take : ∑ j ∈ Finset.Icc 1 J, collWeight (C j) =
      ((L.take (2 ^ J - 1)).map Finset.card).sum := by
    have haux : ∀ r, r ≤ J → ∑ j ∈ Finset.Icc 1 r, collWeight (C j) =
        ((L.take (2 ^ r - 1)).map Finset.card).sum := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r' ih =>
        intro hrJ
        have hIcc : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
        have h2r : 2 ^ r' + 2 ^ r' = 2 ^ (r' + 1) := by rw [pow_succ]; omega
        have hle_pow : 2 ^ (r' + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hrJ
        have h1pos : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
        have hCw : collWeight (C (r' + 1)) =
            ∑ k ∈ Finset.range (2 ^ r'), (L.getD (2 ^ r' - 1 + k) ∅).card := by
          unfold collWeight
          rw [hC_def (r' + 1) (by omega) hrJ]
          rw [Finset.sum_image (fun a _ b _ hab => by
            have hval := (List.Nodup.getElem_inj_iff hLnd).mp hab
            exact Fin.ext (by omega))]
          refine Finset.sum_bij (fun idx _ => idx.val)
            (fun idx _ => Finset.mem_range.mpr (by have := idx.isLt; simp only [Nat.add_sub_cancel] at this; exact this))
            (fun a _ b _ hab => Fin.ext hab)
            (fun k hk => ⟨⟨k, by simp only [Nat.add_sub_cancel]; exact Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
            (fun idx _ => by
              have hlt : 2 ^ r' - 1 + idx.val < L.length := by
                have := idx.isLt; simp only [Nat.add_sub_cancel] at this; omega
              simp only [Nat.add_sub_cancel]
              rw [hgetD _ hlt])
        have h1le : 2 ^ r' - 1 ≤ L.length := by
          have : 2 ^ r' ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega); omega
        have h2le : 2 ^ (r' + 1) - 1 ≤ L.length := by omega
        rw [hCw, htake_sum (2 ^ r' - 1) h1le, htake_sum (2 ^ (r' + 1) - 1) h2le]
        have heq_len : 2 ^ (r' + 1) - 1 = (2 ^ r' - 1) + 2 ^ r' := by omega
        rw [heq_len, Finset.sum_range_add, add_comm]
    exact haux J (le_refl J)
  have hsplit : ((L.take (2 ^ J - 1)).map Finset.card).sum +
      ((L.drop (2 ^ J - 1)).map Finset.card).sum = (L.map Finset.card).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hdrop_sum : ((L.drop (2 ^ J - 1)).map Finset.card).sum =
      ∑ k ∈ Finset.range (L.length - (2 ^ J - 1)), (L.getD ((2 ^ J - 1) + k) ∅).card := by
    have hfull := htake_sum L.length (le_refl _)
    rw [List.take_length] at hfull
    have h1 := htake_sum (2 ^ J - 1) hJ_le
    have hlen_eq : L.length = (2 ^ J - 1) + (L.length - (2 ^ J - 1)) := by omega
    rw [hlen_eq, Finset.sum_range_add] at hfull
    omega
  have hdrop_le : ((L.drop (2 ^ J - 1)).map Finset.card).sum ≤
      ((L.take (2 ^ J - 1)).map Finset.card).sum := by
    rw [hdrop_sum, htake_sum (2 ^ J - 1) hJ_le]
    have hsub_le : L.length - (2 ^ J - 1) ≤ 2 ^ J - 1 := by
      have : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; ring
      omega
    calc ∑ k ∈ Finset.range (L.length - (2 ^ J - 1)), (L.getD (2 ^ J - 1 + k) ∅).card
        ≤ ∑ k ∈ Finset.range (L.length - (2 ^ J - 1)), (L.getD k ∅).card := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk' := Finset.mem_range.mp hk
          rw [hgetD _ (by omega), hgetD _ (by omega)]
          exact hLmono k (2 ^ J - 1 + k) (by omega) (by omega) (by omega)
      _ ≤ ∑ k ∈ Finset.range (2 ^ J - 1), (L.getD k ∅).card :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hsub_le)
  rw [hC_sum_eq_take]; omega

/-- Construct the full `DyadicSetup` from a minimal counterexample `U` (Sauermann Section 2). -/
private lemma build_dyadic_setup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (ht_hi : 2 * (t + 1) ≤ (k - 2) * (k + 1))
    (U : Finset V) (hU_ge : k - 1 ≤ U.card) (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (hIH : ∀ W ⊆ U, W.card < U.card → k - 1 ≤ W.card → (k - 1) * W.card ≤ numEdges G W + t →
      ∃ S ⊆ W, HasMinDegSubgraph G S k ∧
        max (10000 * k ^ 2) (100 * k * t) * S.card ≤ (max (10000 * k ^ 2) (100 * k * t) - 1) * W.card)
    (hno : ∀ S ⊆ U, HasMinDegSubgraph G S k →
      (max (10000 * k ^ 2) (100 * k * t) - 1) * U.card < max (10000 * k ^ 2) (100 * k * t) * S.card) :
    Nonempty (DyadicSetup G k t (max (10000 * k ^ 2) (100 * k * t)) U) := by
  classical
  let M := max (10000 * k ^ 2) (100 * k * t)
  have hM_ge1 : 10000 * k ^ 2 ≤ M := le_max_left _ _
  have hM_ge2 : 100 * k * t ≤ M := le_max_right _ _
  obtain ⟨Cstar, hCstar_info, hCstar_disj_noedge, hCstar_weight⟩ :=
    build_maximal_good_sets G hk ht_hi U hU_ge hUe hIH hno
  -- Sort `Cstar` in non-increasing order of cardinality!
  let L : List (Finset V) := Cstar.toList.mergeSort (fun A B => decide (B.card ≤ A.card))
  have hLperm : L.Perm Cstar.toList := List.mergeSort_perm _ _
  have hLnd : L.Nodup := hLperm.nodup_iff.mpr (Finset.nodup_toList Cstar)
  have hLmem : ∀ D, D ∈ L ↔ D ∈ Cstar := fun D => by
    rw [hLperm.mem_iff, Finset.mem_toList]
  have hLsorted : L.Pairwise (fun A B => B.card ≤ A.card) := by
    have hpw := List.pairwise_mergeSort (le := fun A B : Finset V => decide (B.card ≤ A.card))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_iff] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_iff]; exact le_total b.card a.card)
      Cstar.toList
    exact hpw.imp (fun h => of_decide_eq_true h)
  have hLmono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j →
      (L[j]'hj).card ≤ (L[i]'hi).card := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact (List.pairwise_iff_getElem.mp hLsorted) i j hi hj hlt
  have hLsum : (L.map Finset.card).sum = collWeight Cstar := by
    unfold collWeight
    rw [(hLperm.map Finset.card).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hm_pos : 1 ≤ L.length := by
    by_contra h0
    have he : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he] at hLsum; simp at hLsum; nlinarith
  -- Choose maximal `J ≥ 1` with `2^J - 1 ≤ L.length`.
  have hex_J : ∃ J ≥ 1, 2 ^ J - 1 ≤ L.length ∧ L.length < 2 ^ (J + 1) - 1 := by
    have hbound : ∃ K, L.length < 2 ^ K - 1 := ⟨L.length + 2, by
      have h1 : L.length + 2 < 2 ^ (L.length + 2) := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ (L.length + 2) := Nat.one_le_two_pow
      omega⟩
    let K := Nat.find hbound
    have hK_spec : L.length < 2 ^ K - 1 := Nat.find_spec hbound
    have hK_ge2 : 2 ≤ K := by
      by_contra hlt
      have hpow : 2 ^ K ≤ 2 := (Nat.pow_le_pow_right (by omega) (by omega : K ≤ 1)).trans (by norm_num)
      omega
    have hprev : ¬ L.length < 2 ^ (K - 1) - 1 := Nat.find_min hbound (by omega)
    refine ⟨K - 1, by omega, by omega, ?_⟩
    rwa [show K - 1 + 1 = K by omega]
  obtain ⟨J, hJ1, hJ_le, hJ_gt⟩ := hex_J
  -- Define 1-indexed buckets `C j` for `1 ≤ j ≤ J`!
  let C : ℕ → Finset (Finset V) := fun j =>
    if hj : 1 ≤ j ∧ j ≤ J then
      Finset.univ.image (fun idx : Fin (2 ^ (j - 1)) =>
        L[2 ^ (j - 1) - 1 + idx.val]'(by
          have hpow : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
            rw [← two_mul, ← pow_succ', show j - 1 + 1 = j by omega]
          have hpow2 : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hj.2
          have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
          omega))
    else ∅
  have hC_card : ∀ j, 1 ≤ j → j ≤ J → (C j).card = 2 ^ (j - 1) := by
    intro j hj1 hj2
    simp only [C, hj1, hj2, and_self, ↓reduceDIte]
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro a b hab
    have hval := (List.Nodup.getElem_inj_iff hLnd).mp hab
    exact Fin.ext (by omega)
  have hC_mem_idx : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ J) (D : Finset V),
      D ∈ C j ↔ ∃ idx : Fin (2 ^ (j - 1)),
        ∃ hlt : 2 ^ (j - 1) - 1 + idx.val < L.length, L[2 ^ (j - 1) - 1 + idx.val]'hlt = D := by
    intro j hj1 hj2 D
    simp only [C, hj1, hj2, and_self, ↓reduceDIte, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨idx, rfl⟩; exact ⟨idx, _, rfl⟩
    · rintro ⟨idx, _, rfl⟩; exact ⟨idx, rfl⟩
  have hC_sub_Cstar : ∀ j, 1 ≤ j → j ≤ J → ∀ D ∈ C j, D ∈ Cstar := by
    intro j hj1 hj2 D hD
    obtain ⟨idx, hlt, rfl⟩ := (hC_mem_idx j hj1 hj2 D).mp hD
    exact (hLmem _).mp (List.getElem_mem hlt)
  have hC_disj_sets : ∀ j₁, 1 ≤ j₁ → j₁ ≤ J → ∀ j₂, 1 ≤ j₂ → j₂ ≤ J →
      ∀ D₁ ∈ C j₁, ∀ D₂ ∈ C j₂, (j₁ ≠ j₂ ∨ D₁ ≠ D₂) → Disjoint D₁ D₂ ∧ ¬ HasEdgeBetween G D₁ D₂ := by
    intro j₁ hj1a hj1b j₂ hj2a hj2b D₁ hD₁ D₂ hD₂ hne
    have hDne : D₁ ≠ D₂ := by
      rcases hne with hjne | hdne
      · intro heq
        obtain ⟨i₁, hlt₁, rfl⟩ := (hC_mem_idx j₁ hj1a hj1b D₁).mp hD₁
        obtain ⟨i₂, hlt₂, hD₂eq⟩ := (hC_mem_idx j₂ hj2a hj2b D₂).mp hD₂
        have hinj := List.nodup_iff_injective_getElem.mp hLnd
        have hval : 2 ^ (j₁ - 1) - 1 + i₁.val = 2 ^ (j₂ - 1) - 1 + i₂.val :=
          congrArg Fin.val (@hinj ⟨2 ^ (j₁ - 1) - 1 + i₁.val, hlt₁⟩ ⟨2 ^ (j₂ - 1) - 1 + i₂.val, hlt₂⟩ (heq.trans hD₂eq.symm))
        have hlt_pow : ∀ a b, 1 ≤ a → a < b → 2 ^ a ≤ 2 ^ (b - 1) := fun a b ha hab =>
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2a : ∀ a, 1 ≤ a → 2 ^ (a - 1) + 2 ^ (a - 1) = 2 ^ a := fun a ha => by
          rw [← two_mul, ← pow_succ', show a - 1 + 1 = a by omega]
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have := hlt_pow j₁ j₂ hj1a hlt; have := h2a j₁ hj1a; have := i₁.isLt
          have : 1 ≤ 2 ^ (j₁ - 1) := Nat.one_le_two_pow; omega
        · have := hlt_pow j₂ j₁ hj2a hgt; have := h2a j₂ hj2a; have := i₂.isLt
          have : 1 ≤ 2 ^ (j₂ - 1) := Nat.one_le_two_pow; omega
      · exact hdne
    exact hCstar_disj_noedge D₁ (hC_sub_Cstar j₁ hj1a hj1b D₁ hD₁) D₂ (hC_sub_Cstar j₂ hj2a hj2b D₂ hD₂) hDne
  have hC_mono_size : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ J →
      ∀ D₁ ∈ C j₁, ∀ D₂ ∈ C j₂, D₂.card ≤ D₁.card := by
    intro j₁ j₂ hj1 hlt hj2 D₁ hD₁ D₂ hD₂
    obtain ⟨i₁, hlt₁, rfl⟩ := (hC_mem_idx j₁ hj1 (by omega) D₁).mp hD₁
    obtain ⟨i₂, hlt₂, rfl⟩ := (hC_mem_idx j₂ (by omega) hj2 D₂).mp hD₂
    refine hLmono _ _ hlt₁ hlt₂ ?_
    have h1 : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (j₁ - 1) + 2 ^ (j₁ - 1) = 2 ^ j₁ := by
      rw [← two_mul, ← pow_succ', show j₁ - 1 + 1 = j₁ by omega]
    have h3 := i₁.isLt
    have h4 : 1 ≤ 2 ^ (j₁ - 1) := Nat.one_le_two_pow
    omega
  -- Weight of `C_1 ∪ ... ∪ C_J` is `≥ (1/2) * collWeight Cstar`, so `6 * k * ∑_{j=1}^J ‖C j‖ > |U|`!
  have hC_total_ge : U.card < 6 * k * ∑ j ∈ Finset.Icc 1 J, collWeight (C j) := by
    have h2w := sorted_list_dyadic_weight L hLnd hLmono hJ_le hJ_gt C (fun j hj1 hj2 => by
      simp only [C, hj1, hj2, and_self, ↓reduceDIte])
    rw [hLsum] at h2w
    nlinarith
  -- `collWeight (C (j + 1)) ≤ 2 * collWeight (C j)` for `1 ≤ j < J`.
  have hC_step_le : ∀ j, 1 ≤ j → j < J → collWeight (C (j + 1)) ≤ 2 * collWeight (C j) := by
    intro j hj1 hjJ
    have hne_j : (C j).Nonempty := Finset.card_pos.mp (by rw [hC_card j hj1 (by omega)]; exact Nat.pos_of_ne_zero (by positivity))
    obtain ⟨Dmin, hDmin_in, hDmin_le⟩ := Finset.exists_min_image (C j) Finset.card hne_j
    have h1 : collWeight (C (j + 1)) ≤ (C (j + 1)).card * Dmin.card := by
      unfold collWeight
      calc ∑ D ∈ C (j + 1), D.card ≤ ∑ _D ∈ C (j + 1), Dmin.card :=
            Finset.sum_le_sum (fun D hD => hC_mono_size j (j + 1) hj1 (by omega) (by omega) Dmin hDmin_in D hD)
        _ = (C (j + 1)).card * Dmin.card := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (C j).card * Dmin.card ≤ collWeight (C j) := by
      unfold collWeight
      calc (C j).card * Dmin.card = ∑ _D ∈ C j, Dmin.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ D ∈ C j, D.card := Finset.sum_le_sum (fun D hD => hDmin_le D hD)
    rw [hC_card (j + 1) (by omega) (by omega)] at h1
    rw [hC_card j hj1 (by omega)] at h2
    have hpow : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring
    rw [hpow] at h1; nlinarith
  -- Pick minimal `J' ∈ [1, J]` with `U.card ≤ 100 * k * ∑ j ∈ Icc 1 J', collWeight (C j)`.
  have hex_J' : ∃ r, 1 ≤ r ∧ r ≤ J ∧ U.card ≤ 100 * k * ∑ j ∈ Finset.Icc 1 r, collWeight (C j) :=
    ⟨J, hJ1, le_refl J, by nlinarith⟩
  let J' := Nat.find hex_J'
  have hJ'_spec := Nat.find_spec hex_J'
  have hJ'_ge1 : 1 ≤ J' := hJ'_spec.1
  have hJ'_le : J' ≤ J := hJ'_spec.2.1
  have hJ'_sum_ge : U.card ≤ 100 * k * ∑ j ∈ Finset.Icc 1 J', collWeight (C j) := hJ'_spec.2.2
  have hJ'_ge2 : 2 ≤ J' := by
    by_contra hlt
    have hEq1 : J' = 1 := by omega
    rw [hEq1, Finset.Icc_self, Finset.sum_singleton] at hJ'_sum_ge
    have hc1 : (C 1).card = 1 := by rw [hC_card 1 (by omega) (by omega)]; simp
    obtain ⟨D1, hD1eq⟩ := Finset.card_eq_one.mp hc1
    have hD1in : D1 ∈ C 1 := by rw [hD1eq]; exact Finset.mem_singleton_self D1
    have hD1w : collWeight (C 1) = D1.card := by unfold collWeight; rw [hD1eq, Finset.sum_singleton]
    rw [hD1w] at hJ'_sum_ge
    have hD1info := hCstar_info D1 (hC_sub_Cstar 1 (by omega) (by omega) D1 hD1in)
    have hbad := hno (U \ D1) Finset.sdiff_subset hD1info.2.2.2
    change (M - 1) * U.card < M * (U \ D1).card at hbad
    have hsd := Finset.card_sdiff_add_card_eq_card hD1info.1
    have hM100 : 100 * k ≤ M :=
      (Nat.mul_le_mul (by omega : 100 ≤ 10000) (Nat.le_self_pow (by omega : 2 ≠ 0) k)).trans hM_ge1
    have hM1 : 1 ≤ M := by omega
    have hMD : U.card ≤ M * D1.card := hJ'_sum_ge.trans (Nat.mul_le_mul_right D1.card hM100)
    have hMsd : M * (U \ D1).card + M * D1.card = M * U.card := by rw [← mul_add, hsd]
    have hMU : (M - 1) * U.card + U.card = M * U.card := by
      rw [← add_one_mul, Nat.sub_add_cancel hM1]
    omega
  have hJ'_prev_lt : 100 * k * ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j) < U.card := by
    by_contra hge; push Not at hge
    exact Nat.find_min hex_J' (by omega : J' - 1 < J') ⟨by omega, by omega, hge⟩
  have hJ'_weight_lt : 100 * k * collWeight (C J') < 2 * U.card := by
    have h1 : collWeight (C (J' - 1)) ≤ ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j) :=
      Finset.single_le_sum (f := fun j => collWeight (C j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    have h2 := hC_step_le (J' - 1) (by omega) (by omega)
    rw [show J' - 1 + 1 = J' by omega] at h2
    have h3 : 100 * k * collWeight (C J') ≤ 2 * (100 * k * ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j)) := by
      calc 100 * k * collWeight (C J') ≤ 100 * k * (2 * collWeight (C (J' - 1))) := Nat.mul_le_mul_left _ h2
        _ = 2 * (100 * k * collWeight (C (J' - 1))) := by ring
        _ ≤ 2 * (100 * k * ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    omega
  have h_tail_weight_gt : U.card < 8 * k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j) := by
    have hsplit_Icc : ∑ j ∈ Finset.Icc 1 J, collWeight (C j) =
        (∑ j ∈ Finset.Icc 1 J', collWeight (C j)) + ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j) := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [mem_Icc, mem_union]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_Icc] at hx1 hx2; omega
    have hsplit_J' : ∑ j ∈ Finset.Icc 1 J', collWeight (C j) =
        (∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j)) + collWeight (C J') := by
      have hIcc : Finset.Icc 1 J' = insert J' (Finset.Icc 1 (J' - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
    have h100 : 100 * U.card < 6 * (100 * k * ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j)) +
        6 * (100 * k * collWeight (C J')) + 600 * (k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j)) := by
      have hA : 100 * (6 * k * ∑ j ∈ Finset.Icc 1 J, collWeight (C j)) =
          6 * (100 * k * ∑ j ∈ Finset.Icc 1 (J' - 1), collWeight (C j)) +
          6 * (100 * k * collWeight (C J')) + 600 * (k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j)) := by
        rw [hsplit_Icc, hsplit_J']; ring
      have hB : 100 * U.card < 100 * (6 * k * ∑ j ∈ Finset.Icc 1 J, collWeight (C j)) := by omega
      omega
    have h8 : 8 * k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j) =
        8 * (k * ∑ j ∈ Finset.Icc (J' + 1) J, collWeight (C j)) := by ring
    omega
  -- Claim 2.9: `t < 2 ^ J'`.
  have h_claim29 : t < 2 ^ J' := by
    by_contra hge; push Not at hge
    -- Sum of `|D|` over `C_1 ∪ ... ∪ C_{J'}` has `2^J' - 1 ≤ t - 1` summands and total `≥ |U| / (100k)`!
    let P := (Finset.Icc 1 J').biUnion C
    have hPdisj : ∀ j₁ ∈ Finset.Icc 1 J', ∀ j₂ ∈ Finset.Icc 1 J', j₁ ≠ j₂ → Disjoint (C j₁) (C j₂) := by
      intro j₁ h1 j₂ h2 hne
      rw [Finset.disjoint_left]; intro D hD1 hD2
      have := (hC_disj_sets j₁ (Finset.mem_Icc.mp h1).1 (by have := (Finset.mem_Icc.mp h1).2; omega)
        j₂ (Finset.mem_Icc.mp h2).1 (by have := (Finset.mem_Icc.mp h2).2; omega) D hD1 D hD2 (Or.inl hne)).1
      obtain ⟨x, hx⟩ := (hCstar_info D (hC_sub_Cstar j₁ (Finset.mem_Icc.mp h1).1
        (by have := (Finset.mem_Icc.mp h1).2; omega) D hD1)).2.1
      exact Finset.disjoint_left.mp this hx hx
    have hPcard : P.card = 2 ^ J' - 1 := by
      rw [Finset.card_biUnion hPdisj]
      have hsum_pow : ∀ r, r ≤ J → ∑ j ∈ Finset.Icc 1 r, (C j).card = 2 ^ r - 1 := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r' ihr =>
          intro hr
          have hIcc : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihr (by omega), hC_card (r' + 1) (by omega) hr]
          have h1 : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
          rw [Nat.add_sub_cancel, pow_succ]; omega
      exact hsum_pow J' hJ'_le
    have hPweight : collWeight P = ∑ j ∈ Finset.Icc 1 J', collWeight (C j) := by
      unfold collWeight; exact Finset.sum_biUnion hPdisj
    have hPne : P.Nonempty := Finset.card_pos.mp (by
      rw [hPcard]; have : 4 ≤ 2 ^ J' := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ J' := Nat.pow_le_pow_right (by omega) hJ'_ge2
      omega)
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image P Finset.card hPne
    have hD_big : U.card ≤ 100 * k * t * D.card := by
      have hle : collWeight P ≤ P.card * D.card := by
        unfold collWeight
        calc ∑ D' ∈ P, D'.card ≤ ∑ _D' ∈ P, D.card := Finset.sum_le_sum (fun D' hD' => hDmax D' hD')
          _ = P.card * D.card := by rw [Finset.sum_const, smul_eq_mul]
      have hPt : P.card ≤ t := by omega
      calc U.card ≤ 100 * k * collWeight P := by rw [hPweight]; exact hJ'_sum_ge
        _ ≤ 100 * k * (P.card * D.card) := Nat.mul_le_mul_left _ hle
        _ ≤ 100 * k * (t * D.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPt)
        _ = 100 * k * t * D.card := by ring
    obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hDP
    have hDinfo := hCstar_info D (hC_sub_Cstar j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega) D hDj)
    have hbad := hno (U \ D) Finset.sdiff_subset hDinfo.2.2.2
    change (M - 1) * U.card < M * (U \ D).card at hbad
    have hsd := Finset.card_sdiff_add_card_eq_card hDinfo.1
    have hM1 : 1 ≤ M :=
      (Nat.mul_pos (by omega : 0 < 10000) (Nat.pow_pos (by omega : 0 < k))).trans_le hM_ge1
    have hMD : U.card ≤ M * D.card := hD_big.trans (Nat.mul_le_mul_right D.card hM_ge2)
    have hMsd : M * (U \ D).card + M * D.card = M * U.card := by rw [← mul_add, hsd]
    have hMU : (M - 1) * U.card + U.card = M * U.card := by
      rw [← add_one_mul, Nat.sub_add_cancel hM1]
    omega
  exact ⟨{
    J := J
    J' := J'
    hJ'_ge2 := hJ'_ge2
    hJ'_le := hJ'_le
    C := C
    hC_card := hC_card
    hC_sub := fun j h1 h2 D hD => (hCstar_info D (hC_sub_Cstar j h1 h2 D hD)).1
    hC_ne := fun j h1 h2 D hD => (hCstar_info D (hC_sub_Cstar j h1 h2 D hD)).2.1
    hC_eBar := fun j h1 h2 D hD => (hCstar_info D (hC_sub_Cstar j h1 h2 D hD)).2.2.1
    hC_comp_minDeg := fun j h1 h2 D hD => (hCstar_info D (hC_sub_Cstar j h1 h2 D hD)).2.2.2
    hC_disj_sets := hC_disj_sets
    hC_mono_size := hC_mono_size
    h_J'_sum_ge := hJ'_sum_ge
    h_J'_weight_lt := hJ'_weight_lt
    h_tail_weight_gt := h_tail_weight_gt
    h_claim29 := h_claim29 }⟩

end GoodSetsAndDyadic

/-! ## Section 7: `ℓ`-Appropriate `401k`-Colorings and Lemma 2.11 (Sauermann Section 3) -/

section AppropriateColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Greedy `401k`-coloring of non-popular sets avoiding `L(s)` and duplicates inside `C(s)`. -/
private lemma greedy_color_nonpopular {k : ℕ} (hk : 1 ≤ k)
    (nonpop : Finset (Finset V)) (S' : Finset V)
    (Cfun : V → Finset (Finset V)) (Lfun : V → Finset (Fin (401 * k)))
    (hCsz : ∀ s ∈ S', (Cfun s).card ≤ k + 1)
    (hLsz : ∀ s ∈ S', (Lfun s).card ≤ k)
    (hdeg : ∀ D ∈ nonpop, (S'.filter (fun s => D ∈ Cfun s)).card ≤ 200) :
    ∃ ψ : Finset V → Option (Fin (401 * k)),
      (∀ D ∈ nonpop, (ψ D).isSome) ∧
      (∀ D, D ∉ nonpop → ψ D = none) ∧
      (∀ s ∈ S', ∀ D ∈ Cfun s, ∀ i, ψ D = some i → i ∉ Lfun s) ∧
      (∀ s ∈ S', ∀ D₁ ∈ Cfun s, ∀ D₂ ∈ Cfun s, ∀ i, ψ D₁ = some i → ψ D₂ = some i → D₁ = D₂) := by
  classical
  induction nonpop using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => none, fun D hD => absurd hD (Finset.notMem_empty D), fun _ _ => rfl,
      fun _ _ _ _ _ h => by simp at h,
      fun _ _ _ _ _ _ _ h _ => by simp at h⟩
  | @insert D A hDA ih =>
    obtain ⟨ψ', hsome', hnone', hnoL', hinj'⟩ :=
      ih (fun D' hD' => hdeg D' (Finset.mem_insert_of_mem hD'))
    let hitS := S'.filter (fun s => D ∈ Cfun s)
    let forbFor : V → Finset (Fin (401 * k)) := fun s =>
      Lfun s ∪ ((Cfun s).erase D).biUnion (fun D' => (ψ' D').toFinset)
    let forb := hitS.biUnion forbFor
    have hforb_card : forb.card ≤ 400 * k := by
      have h1 : forb.card ≤ ∑ s ∈ hitS, (forbFor s).card := Finset.card_biUnion_le
      have h2 : ∀ s ∈ hitS, (forbFor s).card ≤ 2 * k := by
        intro s hs
        have hsS' : s ∈ S' := (Finset.mem_filter.mp hs).1
        have hDs : D ∈ Cfun s := (Finset.mem_filter.mp hs).2
        have hle1 : (forbFor s).card ≤ (Lfun s).card + (((Cfun s).erase D).biUnion (fun D' => (ψ' D').toFinset)).card :=
          Finset.card_union_le _ _
        have hle2 : (((Cfun s).erase D).biUnion (fun D' => (ψ' D').toFinset)).card ≤
            ∑ D' ∈ (Cfun s).erase D, ((ψ' D').toFinset).card := Finset.card_biUnion_le
        have hle3 : ∑ D' ∈ (Cfun s).erase D, ((ψ' D').toFinset).card ≤ ((Cfun s).erase D).card := by
          calc ∑ D' ∈ (Cfun s).erase D, ((ψ' D').toFinset).card
              ≤ ∑ _D' ∈ (Cfun s).erase D, 1 := Finset.sum_le_sum (fun D' _ => by
                  cases ψ' D' <;> simp)
            _ = ((Cfun s).erase D).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hle4 : ((Cfun s).erase D).card ≤ k := by
          rw [Finset.card_erase_of_mem hDs]; have := hCsz s hsS'; omega
        have hle5 := hLsz s hsS'
        omega
      have h3 : ∑ s ∈ hitS, (forbFor s).card ≤ hitS.card * (2 * k) := by
        calc ∑ s ∈ hitS, (forbFor s).card ≤ ∑ _s ∈ hitS, (2 * k) := Finset.sum_le_sum h2
          _ = hitS.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
      have h4 : hitS.card ≤ 200 := hdeg D (Finset.mem_insert_self D A)
      nlinarith
    have hne_avail : (Finset.univ \ forb).Nonempty := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forb)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hne_avail
    have hc0_nf : c0 ∉ forb := (Finset.mem_sdiff.mp hc0).2
    let ψ : Finset V → Option (Fin (401 * k)) := fun X => if X = D then some c0 else ψ' X
    refine ⟨ψ, ?_, ?_, ?_, ?_⟩
    · intro X hX
      rw [mem_insert] at hX
      dsimp only [ψ]
      rcases hX with rfl | hXA
      · simp
      · split_ifs
        · simp
        · exact hsome' X hXA
    · intro X hXn
      have hne : X ≠ D := fun h => hXn (h ▸ Finset.mem_insert_self D A)
      have hXnA : X ∉ A := fun h => hXn (Finset.mem_insert_of_mem h)
      simp [ψ, hne, hnone' X hXnA]
    · intro s hs D' hD' i hψi
      dsimp only [ψ] at hψi
      by_cases hEq : D' = D
      · subst hEq; simp only [↓reduceIte, Option.some.injEq] at hψi; subst hψi
        intro hiL
        exact hc0_nf (Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hD'⟩,
          Finset.mem_union_left _ hiL⟩)
      · simp only [hEq, ↓reduceIte] at hψi
        exact hnoL' s hs D' hD' i hψi
    · intro s hs D₁ hD₁ D₂ hD₂ i h1 h2
      dsimp only [ψ] at h1 h2
      by_cases h1D : D₁ = D <;> by_cases h2D : D₂ = D
      · exact h1D.trans h2D.symm
      · subst h1D; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
        simp only [h2D, ↓reduceIte] at h2
        exfalso
        exact hc0_nf (Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hD₁⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D₂, Finset.mem_erase.mpr ⟨h2D, hD₂⟩,
            by simp [h2]⟩)⟩)
      · subst h2D; simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
        simp only [h1D, ↓reduceIte] at h1
        exfalso
        exact hc0_nf (Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hD₂⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D₁, Finset.mem_erase.mpr ⟨h1D, hD₁⟩,
            by simp [h1]⟩)⟩)
      · simp only [h1D, h2D, ↓reduceIte] at h1 h2
        exact hinj' s hs D₁ hD₁ D₂ hD₂ i h1 h2

/-- **Definition 2.10:** An `ℓ`-appropriate `401k`-coloring of `U` with respect to `setup`. -/
private structure AppropriateColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t M : ℕ} {U : Finset V} (setup : DyadicSetup G k t M U) (ℓ : ℕ) where
  X : Fin (401 * k) → Finset V
  hsub : ∀ i, X i ⊆ U
  hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  hmono : ∀ j, 1 ≤ j → j ≤ setup.J → ∀ D ∈ setup.C j,
    (∃ i, D ⊆ X i) ∨ Disjoint D (Finset.univ.biUnion X)
  heBar : ∀ i, eBar G U (X i) ≤ (k - 1) * (X i).card +
    ((Finset.Icc 1 ℓ).biUnion setup.C |>.filter (fun D => D ⊆ X i)).card
  hminDeg : ∀ i, HasMinDegSubgraph G (U \ X i) k
  hJ'_uncol : ∀ j, 1 ≤ j → j ≤ setup.J' → ∀ D ∈ setup.C j, Disjoint D (Finset.univ.biUnion X)
  hbound : ∀ j, setup.J' + 1 ≤ j → j ≤ ℓ →
    4 * ((setup.C j).filter (fun D => Disjoint D (Finset.univ.biUnion X))).card ≤ (setup.C j).card
  hno_nbr : ∀ j, ℓ + 1 ≤ j → j ≤ setup.J → ∀ D ∈ setup.C j,
    Disjoint D (Finset.univ.biUnion X) → ¬ HasEdgeBetween G D (Finset.univ.biUnion X)

/-- **Lemma 3.4 (Sauermann p. 9):** For `H = (U \ (C_1 ∪ ... ∪ C_{ℓ+1})) \ Xtot` when
`|C_{ℓ+1}| < 4 * |C'|`, the edge-deficit potential satisfies `phi G k H ≤ 12 * |C'|`. -/
private lemma lemma_3_4_phi_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t M : ℕ} {U : Finset V} (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (setup : DyadicSetup G k t M U)
    {ℓ : ℕ} (hℓ_lo : setup.J' ≤ ℓ) (hℓ_hi : ℓ < setup.J)
    (φ : AppropriateColoring G setup ℓ)
    (hC_bucket_disj : ∀ j₁ ∈ Finset.Icc 1 setup.J, ∀ j₂ ∈ Finset.Icc 1 setup.J,
      j₁ ≠ j₂ → Disjoint (setup.C j₁) (setup.C j₂))
    (hsmallC' : (setup.C (ℓ + 1)).card < 4 * ((setup.C (ℓ + 1)).filter (fun D => Disjoint D (Finset.univ.biUnion φ.X))).card) :
    let Xtot := Finset.univ.biUnion φ.X
    let C' := (setup.C (ℓ + 1)).filter (fun D => Disjoint D Xtot)
    let C_upto := (Finset.Icc 1 (ℓ + 1)).biUnion setup.C
    let H := (U \ C_upto.biUnion id) \ Xtot
    phi G k H ≤ (12 * C'.card : ℤ) := by
  classical
  dsimp only
  let Xtot := Finset.univ.biUnion φ.X
  let C' := (setup.C (ℓ + 1)).filter (fun D => Disjoint D Xtot)
  change (setup.C (ℓ + 1)).card < 4 * C'.card at hsmallC'
  let C_upto := (Finset.Icc 1 (ℓ + 1)).biUnion setup.C
  let H := (U \ C_upto.biUnion id) \ Xtot
  change phi G k H ≤ (12 * C'.card : ℤ)
  have hHU : H ⊆ U := Finset.sdiff_subset.trans Finset.sdiff_subset
  let C_init := (Finset.Icc 1 setup.J').biUnion setup.C
  let C_mid_all := (Finset.Icc (setup.J' + 1) ℓ).biUnion setup.C
  let C_mid_uncol := C_mid_all.filter (fun D => Disjoint D Xtot)
  let D_uncol := C_init ∪ C' ∪ C_mid_uncol
  have hU_split : U \ H = Xtot ∪ D_uncol.biUnion id := by
    ext v; simp only [H, D_uncol, C_init, C_mid_uncol, C_mid_all, C', C_upto,
      mem_sdiff, mem_union, mem_biUnion, mem_filter, mem_Icc, id_eq]
    constructor
    · rintro ⟨hvU, hvnot⟩
      by_cases hvX : v ∈ Xtot
      · exact Or.inl hvX
      · right
        have hvC : ∃ D, (∃ j, (1 ≤ j ∧ j ≤ ℓ + 1) ∧ D ∈ setup.C j) ∧ v ∈ D := by
          by_contra h; exact hvnot ⟨⟨hvU, h⟩, hvX⟩
        obtain ⟨D, ⟨j, ⟨hj1, hj2⟩, hDj⟩, hvD⟩ := hvC
        have hDdisj : Disjoint D Xtot := by
          rcases φ.hmono j hj1 (by omega) D hDj with ⟨i, hDi⟩ | hdisj
          · exact absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hDi hvD⟩) hvX
          · exact hdisj
        refine ⟨D, ?_, hvD⟩
        by_cases hj' : j ≤ setup.J'
        · exact Or.inl (Or.inl ⟨j, ⟨hj1, hj'⟩, hDj⟩)
        · by_cases hje : j = ℓ + 1
          · subst hje; exact Or.inl (Or.inr ⟨hDj, hDdisj⟩)
          · exact Or.inr ⟨⟨j, ⟨by omega, by omega⟩, hDj⟩, hDdisj⟩
    · rintro (hvX | ⟨D, hD, hvD⟩)
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
        exact ⟨φ.hsub i hvi, fun h => h.2 hvX⟩
      · rcases hD with (⟨j, ⟨hj1, hj2⟩, hDj⟩ | ⟨hDC, _⟩) | ⟨⟨j, ⟨hj1, hj2⟩, hDj⟩, _⟩
        · exact ⟨setup.hC_sub j hj1 (by omega) D hDj hvD,
            fun h => h.1.2 ⟨D, ⟨j, ⟨hj1, by omega⟩, hDj⟩, hvD⟩⟩
        · exact ⟨setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC hvD,
            fun h => h.1.2 ⟨D, ⟨ℓ + 1, ⟨by omega, le_refl _⟩, hDC⟩, hvD⟩⟩
        · exact ⟨setup.hC_sub j (by omega) (by omega) D hDj hvD,
            fun h => h.1.2 ⟨D, ⟨j, ⟨by omega, by omega⟩, hDj⟩, hvD⟩⟩
  have hD_uncol_disj_X : Disjoint Xtot (D_uncol.biUnion id) := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp hD with h1 | hmid
    · rcases Finset.mem_union.mp h1 with hinit | hC'
      · obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hinit
        exact Finset.disjoint_left.mp (φ.hJ'_uncol j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 D hDj) hvD
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hC').2 hvD
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hmid).2 hvD
  have hD_uncol_mem_C : ∀ D ∈ D_uncol, ∃ j, 1 ≤ j ∧ j ≤ setup.J ∧ D ∈ setup.C j := by
    intro D hD
    rcases Finset.mem_union.mp hD with h1 | hmid
    · rcases Finset.mem_union.mp h1 with hinit | hC'
      · obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hinit
        exact ⟨j, (Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega, hDj⟩
      · exact ⟨ℓ + 1, by omega, by omega, (Finset.mem_filter.mp hC').1⟩
    · obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmid).1
      exact ⟨j, by have := (Finset.mem_Icc.mp hj).1; omega, by have := (Finset.mem_Icc.mp hj).2; omega, hDj⟩
  have hD_uncol_pair_disj : ∀ D₁ ∈ D_uncol, ∀ D₂ ∈ D_uncol, D₁ ≠ D₂ → Disjoint D₁ D₂ := by
    intro D₁ h1 D₂ h2 hne
    obtain ⟨j₁, h1a, h1b, hD1⟩ := hD_uncol_mem_C D₁ h1
    obtain ⟨j₂, h2a, h2b, hD2⟩ := hD_uncol_mem_C D₂ h2
    exact (setup.hC_disj_sets j₁ h1a h1b j₂ h2a h2b D₁ hD1 D₂ hD2 (Or.inr hne)).1
  have hXtot_card : Xtot.card = ∑ i : Fin (401 * k), (φ.X i).card :=
    Finset.card_biUnion (fun i _ j _ hij => φ.hdisj i j hij)
  have hD_card : (D_uncol.biUnion id).card = ∑ D ∈ D_uncol, D.card :=
    Finset.card_biUnion hD_uncol_pair_disj
  have hcard_H : H.card + (∑ i : Fin (401 * k), (φ.X i).card) + ∑ D ∈ D_uncol, D.card = U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hHU
    rw [hU_split, Finset.card_union_of_disjoint hD_uncol_disj_X, hXtot_card, hD_card] at h1
    omega
  have heBar_UH : eBar G U (U \ H) ≤ (∑ i : Fin (401 * k), eBar G U (φ.X i)) + ∑ D ∈ D_uncol, eBar G U D := by
    rw [hU_split]
    exact (eBar_union_le G U Xtot (D_uncol.biUnion id)).trans
      (Nat.add_le_add (eBar_biUnion_le G U Finset.univ φ.X) (eBar_biUnion_le G U D_uncol id))
  have he_H : numEdges G U = numEdges G H + eBar G U (U \ H) := by
    have h := numEdges_eq_sdiff_add_eBar G U (U \ H)
    rwa [Finset.sdiff_sdiff_eq_self hHU] at h
  let yCount : Fin (401 * k) → ℕ := fun i =>
    ((Finset.Icc 1 ℓ).biUnion setup.C |>.filter (fun D => D ⊆ φ.X i)).card
  have hy_sum : (∑ i : Fin (401 * k), yCount i) + C_mid_uncol.card = C_mid_all.card := by
    have hfilt_eq : ∀ i, ((Finset.Icc 1 ℓ).biUnion setup.C).filter (fun D => D ⊆ φ.X i) =
        C_mid_all.filter (fun D => D ⊆ φ.X i) := by
      intro i; ext D; simp only [C_mid_all, mem_filter, mem_biUnion, mem_Icc]
      constructor
      · rintro ⟨⟨j, ⟨hj1, hj2⟩, hDj⟩, hDi⟩
        refine ⟨⟨j, ⟨?_, hj2⟩, hDj⟩, hDi⟩
        by_contra hle; push Not at hle
        have hdisj := φ.hJ'_uncol j hj1 (by omega) D hDj
        obtain ⟨x, hx⟩ := setup.hC_ne j hj1 (by omega) D hDj
        exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hDi hx⟩)
      · rintro ⟨⟨j, ⟨hj1, hj2⟩, hDj⟩, hDi⟩
        exact ⟨⟨j, ⟨by omega, hj2⟩, hDj⟩, hDi⟩
    have hdisj_y : ∀ i ∈ (Finset.univ : Finset (Fin (401 * k))), ∀ j ∈ (Finset.univ : Finset (Fin (401 * k))),
        i ≠ j → Disjoint (C_mid_all.filter (fun D => D ⊆ φ.X i)) (C_mid_all.filter (fun D => D ⊆ φ.X j)) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]; intro D h1 h2
      obtain ⟨r, hr, hDr⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
      obtain ⟨x, hx⟩ := setup.hC_ne r (by have := (Finset.mem_Icc.mp hr).1; omega)
        (by have := (Finset.mem_Icc.mp hr).2; omega) D hDr
      exact Finset.disjoint_left.mp (φ.hdisj i j hij) ((Finset.mem_filter.mp h1).2 hx)
        ((Finset.mem_filter.mp h2).2 hx)
    have hpart : C_mid_all = Finset.univ.biUnion (fun i => C_mid_all.filter (fun D => D ⊆ φ.X i)) ∪ C_mid_uncol := by
      ext D; simp only [C_mid_uncol, mem_union, mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · intro hD
        obtain ⟨r, hr, hDr⟩ := Finset.mem_biUnion.mp hD
        rcases φ.hmono r (by have := (Finset.mem_Icc.mp hr).1; omega)
          (by have := (Finset.mem_Icc.mp hr).2; omega) D hDr with ⟨i, hDi⟩ | hdisj
        · exact Or.inl ⟨i, hD, hDi⟩
        · exact Or.inr ⟨hD, hdisj⟩
      · rintro (⟨_, hD, _⟩ | ⟨hD, _⟩) <;> exact hD
    have hdisj_uncol : Disjoint (Finset.univ.biUnion (fun i => C_mid_all.filter (fun D => D ⊆ φ.X i))) C_mid_uncol := by
      rw [Finset.disjoint_left]; intro D h1 h2
      obtain ⟨i, _, hDi⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨r, hr, hDr⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hDi).1
      obtain ⟨x, hx⟩ := setup.hC_ne r (by have := (Finset.mem_Icc.mp hr).1; omega)
        (by have := (Finset.mem_Icc.mp hr).2; omega) D hDr
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp h2).2 hx
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hDi).2 hx⟩)
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_uncol, Finset.card_biUnion hdisj_y] at hc
    rw [hc]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => congrArg Finset.card (hfilt_eq i))
  have hD_uncol_card_le : D_uncol.card ≤ C_init.card + C'.card + C_mid_uncol.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hsum_eX : ∑ i : Fin (401 * k), eBar G U (φ.X i) ≤
      (k - 1) * (∑ i : Fin (401 * k), (φ.X i).card) + ∑ i : Fin (401 * k), yCount i := by
    rw [nat_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => φ.heBar i)
  have hsum_eD : ∑ D ∈ D_uncol, eBar G U D ≤ (k - 1) * (∑ D ∈ D_uncol, D.card) + D_uncol.card := by
    rw [nat_mul_sum, show D_uncol.card = ∑ _D ∈ D_uncol, 1 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun D hD => ?_)
    obtain ⟨j, h1, h2, hDj⟩ := hD_uncol_mem_C D hD
    exact setup.hC_eBar j h1 h2 D hDj
  have hC_sum_pow : ∀ r, r ≤ setup.J → ((Finset.Icc 1 r).biUnion setup.C).card = 2 ^ r - 1 := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r' ihr =>
      intro hr
      have hIcc : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, Finset.card_union_of_disjoint]
      · rw [ihr (by omega), setup.hC_card (r' + 1) (by omega) hr, Nat.add_sub_cancel]
        have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; rw [pow_succ]; omega
      · rw [Finset.disjoint_right]; intro D hD hDr
        obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hD
        exact Finset.disjoint_left.mp (hC_bucket_disj (r' + 1) (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
          j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (by have := (Finset.mem_Icc.mp hj).2; omega)) hDr hDj
  have hinit_mid_card : C_init.card + C_mid_all.card = 2 ^ ℓ - 1 := by
    have hdisj_im : Disjoint C_init C_mid_all := by
      rw [Finset.disjoint_left]; intro D h1 h2
      obtain ⟨j₁, hj₁, hD₁⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j₂, hj₂, hD₂⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hC_bucket_disj j₁
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₁).1, by have := (Finset.mem_Icc.mp hj₁).2; omega⟩)
        j₂ (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj₂).1; omega, by have := (Finset.mem_Icc.mp hj₂).2; omega⟩)
        (by have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).1; omega)) hD₁ hD₂
    rw [← Finset.card_union_of_disjoint hdisj_im]
    have hun : C_init ∪ C_mid_all = (Finset.Icc 1 ℓ).biUnion setup.C := by
      ext D; simp only [C_init, C_mid_all, mem_union, mem_biUnion, mem_Icc]
      constructor
      · rintro (⟨j, ⟨h1, h2⟩, hD⟩ | ⟨j, ⟨h1, h2⟩, hD⟩) <;> exact ⟨j, ⟨by omega, by omega⟩, hD⟩
      · rintro ⟨j, ⟨h1, h2⟩, hD⟩
        by_cases hj' : j ≤ setup.J'
        · exact Or.inl ⟨j, ⟨h1, hj'⟩, hD⟩
        · exact Or.inr ⟨j, ⟨by omega, h2⟩, hD⟩
    rw [hun, hC_sum_pow ℓ (by omega)]
  have hC'le : C'.card ≤ 2 ^ ℓ := by
    calc C'.card ≤ (setup.C (ℓ + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ ℓ := by rw [setup.hC_card (ℓ + 1) (by omega) (by omega), Nat.add_sub_cancel]
  have h2J'_le : 2 ^ setup.J' ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ_lo
  have ht_lt : t < 2 ^ ℓ := lt_of_lt_of_le setup.h_claim29 h2J'_le
  have hC_l1_eq : (setup.C (ℓ + 1)).card = 2 ^ ℓ := by
    rw [setup.hC_card (ℓ + 1) (by omega) (by omega), Nat.add_sub_cancel]
  have hphi_nat : (k - 1) * H.card ≤ numEdges G H + 12 * C'.card := by
    have h1 : (k - 1) * H.card + (k - 1) * (∑ i : Fin (401 * k), (φ.X i).card) +
        (k - 1) * (∑ D ∈ D_uncol, D.card) = (k - 1) * U.card := by
      rw [← mul_add, ← mul_add, hcard_H]
    omega
  unfold phi; omega

/-- Induction step of **Lemma 2.11** (`ℓ → ℓ + 1`, Sauermann Section 3, pp. 8–18). -/
private lemma lemma_2_11_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t M : ℕ} (hk : 3 ≤ k) (hM : 100 * k < M)
    {U : Finset V} (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (hno : ∀ S ⊆ U, HasMinDegSubgraph G S k → (M - 1) * U.card < M * S.card)
    (setup : DyadicSetup G k t M U)
    {ℓ : ℕ} (hℓ_lo : setup.J' ≤ ℓ) (hℓ_hi : ℓ < setup.J)
    (φ : AppropriateColoring G setup ℓ) :
    Nonempty (AppropriateColoring G setup (ℓ + 1)) := by
  classical
  let Xtot := Finset.univ.biUnion φ.X
  let C' := (setup.C (ℓ + 1)).filter (fun D => Disjoint D Xtot)
  -- Helper: buckets `C j` are pairwise disjoint for `1 ≤ j ≤ J`.
  have hC_bucket_disj : ∀ j₁ ∈ Finset.Icc 1 setup.J, ∀ j₂ ∈ Finset.Icc 1 setup.J,
      j₁ ≠ j₂ → Disjoint (setup.C j₁) (setup.C j₂) := by
    intro j₁ h1 j₂ h2 hne
    rw [Finset.disjoint_left]; intro D hD1 hD2
    have hdisj := (setup.hC_disj_sets j₁ (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h1).2
      j₂ (Finset.mem_Icc.mp h2).1 (Finset.mem_Icc.mp h2).2 D hD1 D hD2 (Or.inl hne)).1
    obtain ⟨x, hx⟩ := setup.hC_ne j₁ (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h1).2 D hD1
    exact Finset.disjoint_left.mp hdisj hx hx
  -- Claim 3.2: if `4 * |C'| ≤ |C_{ℓ+1}|`, then `φ` itself is already `(ℓ+1)`-appropriate!
  by_cases hsmallC' : 4 * C'.card ≤ (setup.C (ℓ + 1)).card
  · refine ⟨{
      X := φ.X
      hsub := φ.hsub
      hdisj := φ.hdisj
      hmono := φ.hmono
      heBar := fun i => (φ.heBar i).trans (Nat.add_le_add_left (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.Icc_subset_Icc_right (Nat.le_succ ℓ))))) _)
      hminDeg := φ.hminDeg
      hJ'_uncol := φ.hJ'_uncol
      hbound := fun j hj1 hj2 => by
        by_cases heq : j = ℓ + 1
        · subst heq; exact hsmallC'
        · exact φ.hbound j hj1 (by omega)
      hno_nbr := fun j hj1 hj2 => φ.hno_nbr j (by omega) hj2 }⟩
  · -- Main case: `|C_{ℓ+1}| < 4 * |C'|`!
    push Not at hsmallC'
    let C_upto := (Finset.Icc 1 (ℓ + 1)).biUnion setup.C
    let H := (U \ C_upto.biUnion id) \ Xtot
    have hHU : H ⊆ U := Finset.sdiff_subset.trans Finset.sdiff_subset
    -- Claim 3.3: `H` is nonempty!
    have hHne : H.Nonempty := by
      have hC'ne : C'.Nonempty := Finset.card_pos.mp (by
        have hpos : 0 < (setup.C (ℓ + 1)).card := by
          rw [setup.hC_card (ℓ + 1) (by omega) (by omega)]; exact Nat.pos_of_ne_zero (by positivity)
        omega)
      obtain ⟨D, hDC'⟩ := hC'ne
      have hDC : D ∈ setup.C (ℓ + 1) := (Finset.mem_filter.mp hDC').1
      have hDdisj : Disjoint D Xtot := (Finset.mem_filter.mp hDC').2
      -- `D` must have an edge to `U \ D` (otherwise `D` itself has min degree `≥ k` and size `≤ |U|/k`, contradicting `hno`!).
      have hex_edge : HasEdgeBetween G D (U \ D) := by
        by_contra hno_e
        have hDmin : HasMinDegSubgraph G D k := by
          refine ⟨setup.hC_ne (ℓ + 1) (by omega) (by omega) D hDC, fun v hv => ?_⟩
          have hdeq : degIn G D v = degIn G U v := degIn_eq_of_no_adj
            (setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC) (fun w hw hvw => hno_e ⟨v, hv, w, hw, hvw⟩)
          rw [hdeq]
          have hcomp := φ.hminDeg ⟨0, by omega⟩
          -- `v ∈ D`, `D` is disjoint from `Xtot`, so `v ∈ U \ X 0`, hence `deg_{U \ X 0}(v) ≥ k`!
          have hvUX0 : v ∈ U \ φ.X ⟨0, by omega⟩ := Finset.mem_sdiff.mpr
            ⟨setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC hv,
             fun hvX => Finset.disjoint_left.mp hDdisj hv (Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hvX⟩)⟩
          exact (hcomp.2 v hvUX0).trans (degIn_mono Finset.sdiff_subset v)
        have hbad := hno D (setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC) hDmin
        -- Also `D.card ≤ U.card / 2` because `U \ D` is nonempty and `|U \ D| ≥ k + 1`?
        -- Even simpler: `U \ D` has min degree `≥ k` so `|U \ D| ≥ (M-1)/M * |U|` ⇒ `|D| ≤ |U| / M`!
        have hbad2 := hno (U \ D) Finset.sdiff_subset (setup.hC_comp_minDeg (ℓ + 1) (by omega) (by omega) D hDC)
        have hsd := Finset.card_sdiff_add_card_eq_card (setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC)
        have hM1 : 1 ≤ M := by omega
        have hM2 : 2 < M := by omega
        zify [hM1] at hbad hbad2 hsd hM2
        nlinarith
      obtain ⟨d, hdD, v, hvUD, hdv⟩ := hex_edge
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hvUD).1
      have hvD : v ∉ D := (Finset.mem_sdiff.mp hvUD).2
      have hv_not_C : v ∉ C_upto.biUnion id := by
        intro hmem
        obtain ⟨D', hD'u, hvD'⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨j, hj, hD'j⟩ := Finset.mem_biUnion.mp hD'u
        have hne : ℓ + 1 ≠ j ∨ D ≠ D' := by
          by_cases he : D = D'
          · exact absurd (he ▸ hvD') hvD
          · exact Or.inr he
        exact (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega) j (Finset.mem_Icc.mp hj).1
          (by have := (Finset.mem_Icc.mp hj).2; omega) D hDC D' hD'j hne).2 ⟨d, hdD, v, hvD', hdv⟩
      have hv_not_X : v ∉ Xtot := fun hvX =>
        φ.hno_nbr (ℓ + 1) (le_refl _) (by omega) D hDC hDdisj ⟨d, hdD, v, hvX, hdv⟩
      exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hv_not_C⟩, hv_not_X⟩⟩
    -- Lemma 3.4: `phi G k H ≤ 12 * C'.card`!
    have hlemma34 : phi G k H ≤ (12 * C'.card : ℤ) :=
      lemma_3_4_phi_bound G hUe setup hℓ_lo hℓ_hi φ hC_bucket_disj hsmallC'
    -- Build `CH = {D ∈ C_{ℓ+2} ∪ ... ∪ C_J | D ⊆ H}` and verify `ValidCollection G k H CH`!
    let C_hi := (Finset.Icc (ℓ + 2) setup.J).biUnion setup.C
    let CH := C_hi.filter (fun D => D ⊆ H)
    have hCH_mem_j : ∀ D ∈ CH, ∃ j, ℓ + 2 ≤ j ∧ j ≤ setup.J ∧ D ∈ setup.C j ∧ Disjoint D Xtot := by
      intro D hD
      obtain ⟨hDhi, hDH⟩ := Finset.mem_filter.mp hD
      obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hDhi
      refine ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hDj, ?_⟩
      exact Finset.disjoint_of_subset_left hDH disjoint_sdiff_self_left
    have hCH_all_nbrs_in_H : ∀ D ∈ CH, ∀ d ∈ D, ∀ w ∈ U, G.Adj d w → w ∈ H := by
      intro D hD d hd w hwU hdw
      obtain ⟨j, hj1, hj2, hDj, hDdisj⟩ := hCH_mem_j D hD
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwU, ?_⟩, ?_⟩
      · intro hwC
        obtain ⟨D', hD'u, hwD'⟩ := Finset.mem_biUnion.mp hwC
        obtain ⟨j', hj', hD'j'⟩ := Finset.mem_biUnion.mp hD'u
        exact (setup.hC_disj_sets j (by omega) hj2 j' (Finset.mem_Icc.mp hj').1
          (by have := (Finset.mem_Icc.mp hj').2; omega) D hDj D' hD'j'
          (Or.inl (by have := (Finset.mem_Icc.mp hj').2; omega))).2 ⟨d, hd, w, hwD', hdw⟩
      · intro hwX
        exact φ.hno_nbr j (by omega) hj2 D hDj hDdisj ⟨d, hd, w, hwX, hdw⟩
    have hCH_valid : ValidCollection G k H CH :=
      { sub := fun D hD => (Finset.mem_filter.mp hD).2
        nonempty := fun D hD => by
          obtain ⟨j, hj1, hj2, hDj, _⟩ := hCH_mem_j D hD
          exact setup.hC_ne j (by omega) hj2 D hDj
        disj := fun D₁ h1 D₂ h2 hne => by
          obtain ⟨j₁, h1a, h1b, hD1, _⟩ := hCH_mem_j D₁ h1
          obtain ⟨j₂, h2a, h2b, hD2, _⟩ := hCH_mem_j D₂ h2
          exact (setup.hC_disj_sets j₁ (by omega) h1b j₂ (by omega) h2b D₁ hD1 D₂ hD2 (Or.inr hne)).1
        eBar_le := fun D hD => by
          obtain ⟨j, hj1, hj2, hDj, _⟩ := hCH_mem_j D hD
          exact (eBar_mono_left hHU).trans (setup.hC_eBar j (by omega) hj2 D hDj)
        deg_ge := fun D hD v hv => by
          have hdeq : degIn G H v = degIn G U v :=
            degIn_eq_of_no_adj hHU (fun w hw hvw => (Finset.mem_sdiff.mp hw).2
              (hCH_all_nbrs_in_H D hD v hv w (Finset.mem_sdiff.mp hw).1 hvw))
          rw [hdeq]
          obtain ⟨j, hj1, hj2, hDj, hDdisj⟩ := hCH_mem_j D hD
          have hvUX0 : v ∈ U \ φ.X ⟨0, by omega⟩ := Finset.mem_sdiff.mpr
            ⟨setup.hC_sub j (by omega) hj2 D hDj hv,
             fun hvX => Finset.disjoint_left.mp hDdisj hv (Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hvX⟩)⟩
          exact ((φ.hminDeg ⟨0, by omega⟩).2 v hvUX0).trans (degIn_mono Finset.sdiff_subset v) }
    -- `H` has no subgraph of minimum degree `≥ k` (since `|H| ≤ |U| - ‖C_1..C_{J'}‖ ≤ (1 - 1/(100k))|U| < (1 - 1/M)|U|`).
    have hH_no_minDeg : ∀ W ⊆ H, ¬ HasMinDegSubgraph G W k := by
      intro W hWH hWmin
      let C_init := (Finset.Icc 1 setup.J').biUnion setup.C
      have hdisj_init : Disjoint H (C_init.biUnion id) := by
        rw [Finset.disjoint_right]; intro v hv hvH
        obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hD
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvH).1).2
          (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩, hDj⟩, hvD⟩)
      have hinit_subU : C_init.biUnion id ⊆ U := Finset.biUnion_subset.mpr (fun D hD => by
        obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hD
        exact setup.hC_sub j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega) D hDj)
      have hinit_card : (C_init.biUnion id).card = ∑ j ∈ Finset.Icc 1 setup.J', collWeight (setup.C j) := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_biUnion]
          · rfl
          · intro j₁ h1 j₂ h2 hne
            exact hC_bucket_disj j₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩)
              j₂ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2).1, by have := (Finset.mem_Icc.mp h2).2; omega⟩) hne
        · intro D₁ h1 D₂ h2 hne
          obtain ⟨j₁, hj₁, hD₁⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨j₂, hj₂, hD₂⟩ := Finset.mem_biUnion.mp h2
          exact (setup.hC_disj_sets j₁ (Finset.mem_Icc.mp hj₁).1 (by have := (Finset.mem_Icc.mp hj₁).2; omega)
            j₂ (Finset.mem_Icc.mp hj₂).1 (by have := (Finset.mem_Icc.mp hj₂).2; omega) D₁ hD₁ D₂ hD₂ (Or.inr hne)).1
      have hHle : H.card + ∑ j ∈ Finset.Icc 1 setup.J', collWeight (setup.C j) ≤ U.card := by
        rw [← hinit_card, ← Finset.card_union_of_disjoint hdisj_init]
        exact Finset.card_le_card (Finset.union_subset hHU hinit_subU)
      have hWle : W.card ≤ H.card := Finset.card_le_card hWH
      have hbad := hno W (hWH.trans hHU) hWmin
      have hsum_ge := setup.h_J'_sum_ge
      have hM1 : 1 ≤ M := by omega
      zify [hM1] at hbad hHle hWle hsum_ge hM; nlinarith
    -- Apply Lemma 3.1 to `(H, CH)`!
    obtain ⟨res⟩ := lemma_3_1 G (by omega) H hHne CH hCH_valid hH_no_minDeg
    -- Bound `∑_{s ∈ S} (k + 1 - deg_H(s)) ≤ 48 * |C'|`.
    have hS_sum1 : ∑ s ∈ res.S, (k - degIn G H s) ≤ 24 * C'.card := by
      have h1 := res.hS_sum
      have h2 := hlemma34
      have hZ : ((∑ s ∈ res.S, (k - degIn G H s) : ℕ) : ℤ) ≤ ((24 * C'.card : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat_le.mp hZ
    have hS_card : res.S.card ≤ 24 * C'.card := by
      calc res.S.card = ∑ _s ∈ res.S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ s ∈ res.S, (k - degIn G H s) := Finset.sum_le_sum (fun s hs => by
            have := (Finset.mem_filter.mp (res.hS_sub hs)).2; omega)
        _ ≤ 24 * C'.card := hS_sum1
    -- Define `S'`, `C(s)`, and `L(s)`!
    let S' := res.S.filter (fun s => ∃ D ∈ C', AdjToSet G s D)
    have hex_Cfun : ∀ s : V, ∃ Cs : Finset (Finset V),
        Cs ⊆ C'.filter (fun D => AdjToSet G s D) ∧
        Cs.card = min (k + 1 - degIn G H s) (C'.filter (fun D => AdjToSet G s D)).card := by
      intro s
      let allNbr := C'.filter (fun D => AdjToSet G s D)
      by_cases hle : k + 1 - degIn G H s ≤ allNbr.card
      · obtain ⟨Cs, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨Cs, hsub, by rw [hcard, Nat.min_eq_left hle]⟩
      · exact ⟨allNbr, Subset.refl allNbr, by rw [Nat.min_eq_right (Nat.le_of_not_le hle)]⟩
    choose Cfun hCfun_sub hCfun_card using hex_Cfun
    have hex_Lfun : ∀ s : V, ∃ Ls : Finset (Fin (401 * k)),
        Ls ⊆ Finset.univ.filter (fun i => AdjToSet G s (φ.X i)) ∧
        Ls.card = min k (Finset.univ.filter (fun i => AdjToSet G s (φ.X i))).card := by
      intro s
      let allCol := Finset.univ.filter (fun i => AdjToSet G s (φ.X i))
      by_cases hle : k ≤ allCol.card
      · obtain ⟨Ls, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨Ls, hsub, by rw [hcard, Nat.min_eq_left hle]⟩
      · exact ⟨allCol, Subset.refl allCol, by rw [Nat.min_eq_right (Nat.le_of_not_le hle)]⟩
    choose Lfun hLfun_sub hLfun_card using hex_Lfun
    -- Double-count popular sets: `4 * popular.card ≤ |C_{ℓ+1}|`!
    let popular := C'.filter (fun D => 200 < (S'.filter (fun s => D ∈ Cfun s)).card)
    let nonpop := C' \ popular
    have hsum_Cfun : ∑ s ∈ S', (Cfun s).card ≤ 48 * C'.card := by
      calc ∑ s ∈ S', (Cfun s).card
          ≤ ∑ s ∈ S', (k + 1 - degIn G H s) := Finset.sum_le_sum (fun s _ => by rw [hCfun_card s]; exact Nat.min_le_left _ _)
        _ ≤ ∑ s ∈ res.S, (k + 1 - degIn G H s) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = res.S.card + ∑ s ∈ res.S, (k - degIn G H s) := by
            rw [show res.S.card = ∑ _s ∈ res.S, 1 by simp, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s hs => ?_)
            have := (Finset.mem_filter.mp (res.hS_sub hs)).2; omega
        _ ≤ 48 * C'.card := by omega
    have hpop_bound : 4 * popular.card ≤ (setup.C (ℓ + 1)).card := by
      have hdouble : ∑ D ∈ popular, (S'.filter (fun s => D ∈ Cfun s)).card ≤ ∑ s ∈ S', (Cfun s).card := by
        calc ∑ D ∈ popular, (S'.filter (fun s => D ∈ Cfun s)).card
            ≤ ∑ D ∈ C', (S'.filter (fun s => D ∈ Cfun s)).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = ∑ s ∈ S', (C'.filter (fun D => D ∈ Cfun s)).card := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ s ∈ S', (Cfun s).card := Finset.sum_le_sum (fun s _ => Finset.card_le_card (fun D hD => (Finset.mem_filter.mp hD).2))
      have h200 : 200 * popular.card ≤ ∑ D ∈ popular, (S'.filter (fun s => D ∈ Cfun s)).card := by
        calc 200 * popular.card = ∑ _D ∈ popular, 200 := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ D ∈ popular, (S'.filter (fun s => D ∈ Cfun s)).card :=
              Finset.sum_le_sum (fun D hD => by have := (Finset.mem_filter.mp hD).2; omega)
      have hC'le : C'.card ≤ (setup.C (ℓ + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    -- Greedy `401k`-coloring `ψ` of `nonpop`!
    obtain ⟨ψ, hψ_some, hψ_none, hψ_noL, hψ_inj⟩ :=
      greedy_color_nonpopular (by omega : 1 ≤ k) nonpop S' Cfun Lfun
        (fun s _ => by rw [hCfun_card s]; exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _))
        (fun s _ => by rw [hLfun_card s]; exact Nat.min_le_left _ _)
        (fun D hD => by
          by_contra hgt; push Not at hgt
          exact (Finset.mem_sdiff.mp hD).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hD).1, hgt⟩))
    let Z : Fin (401 * k) → Finset (Finset V) := fun i => C'.filter (fun D => ψ D = some i)
    -- For each color `i`, verify Claims 3.6–3.10 for `Htilde i = (U \ φ.X i) \ (Z i).biUnion id` and apply `res.hMain`!
    have hstep_color : ∀ i : Fin (401 * k),
        let Htilde := (U \ φ.X i) \ (Z i).biUnion id
        ∃ X' : Finset V,
          X' ⊆ H ∧
          HasMinDegSubgraph G (Htilde \ X') k ∧
          eBar G Htilde X' ≤ (k - 1) * X'.card ∧
          (∀ D ∈ CH, D ⊆ X' ∨ Disjoint D X') ∧
          (∀ D ∈ CH, Disjoint D X' → ¬ HasEdgeBetween G D X') ∧
          X' ⊆ ((lowDeg G H (k - 1) \ res.S).filter (fun v =>
            (∃ D ∈ C', AdjToSet G v D) ∧ ∀ D ∈ C', AdjToSet G v D → D ∈ Z i)).biUnion res.B := by
      intro i
      dsimp only
      let Htilde := (U \ φ.X i) \ (Z i).biUnion id
      -- Claim 3.6: `H ⊂ Htilde`!
      have hH_sub_Ht : H ⊆ Htilde := by
        intro v hv
        rw [mem_sdiff] at hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv.1).1,
          fun hvX => hv.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvX⟩)⟩, ?_⟩
        intro hvZ
        obtain ⟨D, hDZ, hvD⟩ := Finset.mem_biUnion.mp hvZ
        have hDC := (Finset.mem_filter.mp (Finset.mem_filter.mp hDZ).1).1
        exact (Finset.mem_sdiff.mp hv.1).2 (Finset.mem_biUnion.mpr
          ⟨D, Finset.mem_biUnion.mpr ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, hDC⟩, hvD⟩)
      have hH_ssub_Ht : H ⊂ Htilde := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hH_sub_Ht, fun heq => ?_⟩
        have hc1 : (setup.C 1).Nonempty := Finset.card_pos.mp
          (by rw [setup.hC_card 1 (by omega) (by have := setup.hJ'_ge2; omega)]; simp)
        obtain ⟨D1, hD1⟩ := hc1
        obtain ⟨v, hvD1⟩ := setup.hC_ne 1 (by omega) (by have := setup.hJ'_ge2; omega) D1 hD1
        have hvHt : v ∈ Htilde := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨setup.hC_sub 1 (by omega) (by have := setup.hJ'_ge2; omega) D1 hD1 hvD1,
             fun hvX => Finset.disjoint_left.mp (φ.hJ'_uncol 1 (by omega) (by have := setup.hJ'_ge2; omega) D1 hD1)
               hvD1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvX⟩)⟩, ?_⟩
          intro hvZ
          obtain ⟨D, hDZ, hvD⟩ := Finset.mem_biUnion.mp hvZ
          have hDC := (Finset.mem_filter.mp (Finset.mem_filter.mp hDZ).1).1
          have hdisj := (setup.hC_disj_sets 1 (by omega) (by have := setup.hJ'_ge2; omega)
            (ℓ + 1) (by omega) (by omega) D1 hD1 D hDC (Or.inl (by have := setup.hJ'_ge2; omega))).1
          exact Finset.disjoint_left.mp hdisj hvD1 hvD
        rw [← heq] at hvHt
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvHt).1).2
          (Finset.mem_biUnion.mpr ⟨D1, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hD1⟩, hvD1⟩)
      -- Claim 3.7: `lowDeg G Htilde (k - 1) ⊆ H`!
      have hlow_sub_H : lowDeg G Htilde (k - 1) ⊆ H := by
        intro v hv
        rw [lowDeg, mem_filter] at hv
        have hvUX : v ∈ U \ φ.X i := (Finset.mem_sdiff.mp hv.1).1
        have hv_deg_UX : k ≤ degIn G (U \ φ.X i) v := (φ.hminDeg i).2 v hvUX
        -- Since `deg_{Htilde}(v) ≤ k - 1 < k ≤ deg_{U \ X i}(v)`, `v` has a neighbor `w ∈ (Z i).biUnion id`!
        have hex_nbr : ∃ D ∈ Z i, AdjToSet G v D := by
          by_contra hno_z; push Not at hno_z
          have hdeq : degIn G Htilde v = degIn G (U \ φ.X i) v :=
            degIn_eq_of_no_adj Finset.sdiff_subset (fun w hw hvw => by
              have hwZ : w ∈ (Z i).biUnion id := by
                by_contra h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
              obtain ⟨D, hDZ, hwD⟩ := Finset.mem_biUnion.mp hwZ
              exact hno_z D hDZ ⟨w, hwD, hvw⟩)
          omega
        obtain ⟨D, hDZ, w, hwD, hvw⟩ := hex_nbr
        have hDC' : D ∈ C' := (Finset.mem_filter.mp hDZ).1
        have hDC : D ∈ setup.C (ℓ + 1) := (Finset.mem_filter.mp hDC').1
        have hDdisj : Disjoint D Xtot := (Finset.mem_filter.mp hDC').2
        have hv_not_D : v ∉ D := fun hvD =>
          (Finset.mem_sdiff.mp hv.1).2 (Finset.mem_biUnion.mpr ⟨D, hDZ, hvD⟩)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvUX).1, ?_⟩, ?_⟩
        · intro hvC
          obtain ⟨D', hD'u, hvD'⟩ := Finset.mem_biUnion.mp hvC
          obtain ⟨j, hj, hD'j⟩ := Finset.mem_biUnion.mp hD'u
          have hne : ℓ + 1 ≠ j ∨ D ≠ D' := if he : D = D' then absurd (he ▸ hvD') hv_not_D else Or.inr he
          exact (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega) j (Finset.mem_Icc.mp hj).1
            (by have := (Finset.mem_Icc.mp hj).2; omega) D hDC D' hD'j hne).2 ⟨w, hwD, v, hvD', hvw.symm⟩
        · intro hvX
          exact φ.hno_nbr (ℓ + 1) (le_refl _) (by omega) D hDC hDdisj ⟨w, hwD, v, hvX, hvw.symm⟩
      -- Claim 3.8: `lowDeg G Htilde (k - 1) ⊆ lowDeg G H (k - 1) \ res.S`!
      have hlow_sub : lowDeg G Htilde (k - 1) ⊆ lowDeg G H (k - 1) \ res.S := by
        intro s hs
        have hsH : s ∈ H := hlow_sub_H hs
        have hds_t : degIn G Htilde s ≤ k - 1 := (Finset.mem_filter.mp hs).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hsH, (degIn_mono hH_sub_Ht s).trans hds_t⟩, ?_⟩
        intro hsS
        -- Show `k ≤ degIn G Htilde s` (contradicting `hds_t`)!
        have hsUX : s ∈ U \ φ.X i := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1
        by_cases hadjZ : ∃ D ∈ Z i, AdjToSet G s D
        · obtain ⟨D0, hD0Z, hadjD0⟩ := hadjZ
          have hD0C' : D0 ∈ C' := (Finset.mem_filter.mp hD0Z).1
          have hD0ψ : ψ D0 = some i := (Finset.mem_filter.mp hD0Z).2
          have hsS' : s ∈ S' := Finset.mem_filter.mpr ⟨hsS, D0, hD0C', hadjD0⟩
          by_cases hCfull : (Cfun s).card = k + 1 - degIn G H s
          · -- At most one `D ∈ Cfun s` is in `Z i`, so `≥ k - deg_H(s)` disjoint sets in `Cfun s \ Z i`
            -- are subsets of `Htilde \ H` and adjacent to `s`!
            let nonRed := (Cfun s).filter (fun D => D ∉ Z i)
            have hnr_card : k - degIn G H s ≤ nonRed.card := by
              have hred_le1 : ((Cfun s).filter (fun D => D ∈ Z i)).card ≤ 1 := by
                refine Finset.card_le_one.mpr (fun D₁ h1 D₂ h2 => ?_)
                exact hψ_inj s hsS' D₁ (Finset.mem_filter.mp h1).1 D₂ (Finset.mem_filter.mp h2).1 i
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
              have hsum := Finset.card_filter_add_card_filter_not (s := Cfun s) (p := fun D => D ∈ Z i)
              have hdsH : degIn G H s ≤ k - 1 := (Finset.mem_filter.mp (res.hS_sub hsS)).2
              dsimp only [nonRed] at *
              omega
            have hpick_w : ∀ D ∈ nonRed, ∃ w ∈ D, G.Adj s w := fun D hD =>
              (Finset.mem_filter.mp (hCfun_sub s (Finset.mem_filter.mp hD).1)).2
            choose wfun hwD hwadj using hpick_w
            let Wout := nonRed.attach.image (fun x => wfun x.1 x.2)
            have hWout_card : Wout.card = nonRed.card := by
              rw [Finset.card_image_of_injective, Finset.card_attach]
              intro a b hab
              dsimp only at hab
              by_contra hne
              have hneD : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
              have h1 := (Finset.mem_filter.mp (hCfun_sub s (Finset.mem_filter.mp a.2).1)).1
              have h2 := (Finset.mem_filter.mp (hCfun_sub s (Finset.mem_filter.mp b.2).1)).1
              have hdisj := (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega) (ℓ + 1) (by omega) (by omega)
                a.1 (Finset.mem_filter.mp h1).1 b.1 (Finset.mem_filter.mp h2).1 (Or.inr hneD)).1
              exact Finset.disjoint_left.mp hdisj (hwD a.1 a.2) (by rw [hab]; exact hwD b.1 b.2)
            have hWout_sub : Wout ⊆ (Htilde \ H).filter (G.Adj s) := by
              intro w hw
              obtain ⟨⟨D, hD⟩, _, rfl⟩ := Finset.mem_image.mp hw
              have hDC' := (Finset.mem_filter.mp (hCfun_sub s (Finset.mem_filter.mp hD).1)).1
              have hDC := (Finset.mem_filter.mp hDC').1
              have hDdisj := (Finset.mem_filter.mp hDC').2
              have hDnZ := (Finset.mem_filter.mp hD).2
              have hwHt : wfun D hD ∈ Htilde := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨setup.hC_sub (ℓ + 1) (by omega) (by omega) D hDC (hwD D hD),
                   fun hX => Finset.disjoint_left.mp hDdisj (hwD D hD)
                     (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hX⟩)⟩, ?_⟩
                intro hZ
                obtain ⟨D', hD'Z, hwD'⟩ := Finset.mem_biUnion.mp hZ
                have hne : D ≠ D' := fun h => hDnZ (h ▸ hD'Z)
                have hD'C := (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1
                exact Finset.disjoint_left.mp (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega)
                  (ℓ + 1) (by omega) (by omega) D hDC D' hD'C (Or.inr hne)).1 (hwD D hD) hwD'
              have hw_notH : wfun D hD ∉ H := fun hH =>
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hH).1).2
                  (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr
                    ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, hDC⟩, hwD D hD⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwHt, hw_notH⟩, hwadj D hD⟩
            have hdisj_f : Disjoint (H.filter (G.Adj s)) ((Htilde \ H).filter (G.Adj s)) :=
              Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
                (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) disjoint_sdiff_self_right)
            have hun_sub : H.filter (G.Adj s) ∪ (Htilde \ H).filter (G.Adj s) ⊆ Htilde.filter (G.Adj s) :=
              Finset.union_subset (Finset.filter_subset_filter _ hH_sub_Ht)
                (Finset.filter_subset_filter _ Finset.sdiff_subset)
            have hdeg_ge : degIn G H s + Wout.card ≤ degIn G Htilde s := by
              have h1 := Finset.card_le_card hun_sub
              rw [Finset.card_union_of_disjoint hdisj_f] at h1
              have h2 := Finset.card_le_card hWout_sub
              unfold degIn at *; omega
            omega
          · -- `|C(s)| < k + 1 - deg_H(s)` ⇒ `C(s)` contains ALL neighbors of `s` in `C'`!
            have hC_all : Cfun s = C'.filter (fun D => AdjToSet G s D) := by
              have hc := hCfun_card s
              have hlt : (C'.filter (fun D => AdjToSet G s D)).card < k + 1 - degIn G H s := by
                by_contra hge; push Not at hge
                rw [Nat.min_eq_left hge] at hc; exact hCfull hc
              exact Finset.eq_of_subset_of_card_le (hCfun_sub s) (by rw [hc, Nat.min_eq_right (by omega)])
            have hD0_in_C : D0 ∈ Cfun s := by rw [hC_all]; exact Finset.mem_filter.mpr ⟨hD0C', hadjD0⟩
            have hi_not_L : i ∉ Lfun s := hψ_noL s hsS' D0 hD0_in_C i hD0ψ
            by_cases hLfull : (Lfun s).card = k
            · -- `s` has neighbors in `k` different non-`i` color classes (all inside `Htilde`)!
              have hpick_c : ∀ c ∈ Lfun s, ∃ w ∈ φ.X c, G.Adj s w := fun c hc =>
                (Finset.mem_filter.mp (hLfun_sub s hc)).2
              choose wcol hwX hwadj using hpick_c
              let Wcol := (Lfun s).attach.image (fun x => wcol x.1 x.2)
              have hWcol_card : Wcol.card = k := by
                rw [Finset.card_image_of_injective, Finset.card_attach, hLfull]
                intro a b hab
                dsimp only at hab
                by_contra hne
                have hnec : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
                exact Finset.disjoint_left.mp (φ.hdisj a.1 b.1 hnec) (hwX a.1 a.2) (by rw [hab]; exact hwX b.1 b.2)
              have hWcol_sub : Wcol ⊆ Htilde.filter (G.Adj s) := by
                intro w hw
                obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hw
                have hci : c ≠ i := fun h => hi_not_L (h ▸ hc)
                have hwHt : wcol c hc ∈ Htilde := by
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨φ.hsub c (hwX c hc),
                    Finset.disjoint_left.mp (φ.hdisj c i hci) (hwX c hc)⟩, ?_⟩
                  intro hwZ
                  obtain ⟨D, hDZ, hwD⟩ := Finset.mem_biUnion.mp hwZ
                  exact Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hDZ).1).2 hwD
                    (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hwX c hc⟩)
                exact Finset.mem_filter.mpr ⟨hwHt, hwadj c hc⟩
              have := Finset.card_le_card hWcol_sub
              unfold degIn at hds_t; omega
            · -- `|L(s)| < k` ⇒ `s` has NO neighbor in `φ.X i`, and `D0` is the ONLY neighbor of `s` in `Z i`!
              -- Hence `deg_{Htilde}(s) = deg_{U \ D0}(s) ≥ k` (by Claim 2.8)!
              have hL_all : Lfun s = Finset.univ.filter (fun c => AdjToSet G s (φ.X c)) := by
                have hc := hLfun_card s
                have hlt : (Finset.univ.filter (fun c => AdjToSet G s (φ.X c))).card < k := by
                  by_contra hge; push Not at hge
                  rw [Nat.min_eq_left hge] at hc; exact hLfull hc
                exact Finset.eq_of_subset_of_card_le (hLfun_sub s) (by rw [hc, Nat.min_eq_right (by omega)])
              have hs_no_Xi : ¬ AdjToSet G s (φ.X i) := fun hadj => by
                apply hi_not_L; rw [hL_all]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩
              have hD0_unique : ∀ D ∈ Z i, AdjToSet G s D → D = D0 := by
                intro D hDZ hadjD
                have hDinC : D ∈ Cfun s := by rw [hC_all]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hDZ).1, hadjD⟩
                exact hψ_inj s hsS' D hDinC D0 hD0_in_C i (Finset.mem_filter.mp hDZ).2 hD0ψ
              have hdeg_eq : degIn G Htilde s = degIn G (U \ D0) s := by
                unfold degIn; congr 1; ext w
                simp only [Htilde, mem_filter, mem_sdiff, mem_biUnion, id_eq]
                constructor
                · rintro ⟨⟨⟨hwU, _⟩, hwnZ⟩, hsw⟩
                  exact ⟨⟨hwU, fun hwD0 => hwnZ ⟨D0, hD0Z, hwD0⟩⟩, hsw⟩
                · rintro ⟨⟨hwU, hwnD0⟩, hsw⟩
                  refine ⟨⟨⟨hwU, fun hwXi => hs_no_Xi ⟨w, hwXi, hsw⟩⟩, ?_⟩, hsw⟩
                  rintro ⟨D, hDZ, hwD⟩
                  exact hwnD0 ((hD0_unique D hDZ ⟨w, hwD, hsw⟩) ▸ hwD)
              have hs_not_D0 : s ∉ D0 := fun hsD0 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).2 (Finset.mem_biUnion.mpr ⟨D0, hD0Z, hsD0⟩)
              have hcomp := (setup.hC_comp_minDeg (ℓ + 1) (by omega) (by omega) D0
                (Finset.mem_filter.mp hD0C').1).2 s (Finset.mem_sdiff.mpr ⟨hHU hsH, hs_not_D0⟩)
              omega
        · -- `s` is not adjacent to any `D ∈ Z i` ⇒ `deg_{Htilde}(s) = deg_{U \ X i}(s) ≥ k`!
          push Not at hadjZ
          have hdeq : degIn G Htilde s = degIn G (U \ φ.X i) s :=
            degIn_eq_of_no_adj Finset.sdiff_subset (fun w hw hsw => by
              have hwZ : w ∈ (Z i).biUnion id := by
                by_contra h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
              obtain ⟨D, hDZ, hwD⟩ := Finset.mem_biUnion.mp hwZ
              exact hadjZ D hDZ ⟨w, hwD, hsw⟩)
          have := (φ.hminDeg i).2 s hsUX
          omega
      -- Claim 3.10: no vertex in `Htilde \ H` is adjacent to any `D ∈ CH`!
      have hnoD_Ht : ∀ D ∈ CH, ¬ HasEdgeBetween G D (Htilde \ H) := by
        intro D hD ⟨d, hd, w, hw, hdw⟩
        have hwU : w ∈ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1).1
        exact (Finset.mem_sdiff.mp hw).2 (hCH_all_nbrs_in_H D hD d hd w hwU hdw)
      -- Apply `res.hMain` to `Htilde`!
      obtain ⟨Htilde', hHt'sub, ha, hb, hc, _, he, hf⟩ :=
        res.hMain Htilde hH_ssub_Ht hlow_sub hnoD_Ht
      let X' := Htilde \ Htilde'
      have hX'_sub_H : X' ⊆ H := hc.trans (Finset.biUnion_subset.mpr (fun v hv => res.hB_sub v (hlow_sub hv)))
      have hHt'_eq : Htilde \ X' = Htilde' := Finset.sdiff_sdiff_eq_self hHt'sub
      -- Claim 3.9: every `v ∈ lowDeg G Htilde (k - 1)` has `≥ 1` neighbor in `C'` and ALL neighbors in `C'` belong to `Z i`!
      have hclaim39 : lowDeg G Htilde (k - 1) ⊆
          (lowDeg G H (k - 1) \ res.S).filter (fun v =>
            (∃ D ∈ C', AdjToSet G v D) ∧ ∀ D ∈ C', AdjToSet G v D → D ∈ Z i) := by
        intro v hv
        have hv_in := hlow_sub hv
        have hv_deg_H : degIn G H v = k - 1 := by
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv_in).1).2
          have h2 : ¬ degIn G H v ≤ k - 2 := fun hle =>
            (Finset.mem_sdiff.mp hv_in).2 (res.hS_low (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv_in).1).1, hle⟩))
          omega
        have hv_deg_t : degIn G Htilde v ≤ k - 1 := (Finset.mem_filter.mp hv).2
        have hv_no_out : ∀ w ∈ Htilde \ H, ¬ G.Adj v w := by
          intro w hw hvw
          have hlt : degIn G H v + 1 ≤ degIn G Htilde v := by
            have h1 := degIn_sdiff_lt (Finset.mem_sdiff.mp hw).1 hw hvw
            rwa [Finset.sdiff_sdiff_eq_self hH_sub_Ht] at h1
          omega
        refine Finset.mem_filter.mpr ⟨hv_in, ?_, ?_⟩
        · have hvUX : v ∈ U \ φ.X i := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
          have hUX := (φ.hminDeg i).2 v hvUX
          by_contra hno_c; push Not at hno_c
          have hdeq : degIn G Htilde v = degIn G (U \ φ.X i) v :=
            degIn_eq_of_no_adj Finset.sdiff_subset (fun w hw hvw => by
              have hwZ : w ∈ (Z i).biUnion id := by
                by_contra h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
              obtain ⟨D, hDZ, hwD⟩ := Finset.mem_biUnion.mp hwZ
              exact hno_c D (Finset.mem_filter.mp hDZ).1 ⟨w, hwD, hvw⟩)
          omega
        · intro D hDC' ⟨w, hwD, hvw⟩
          by_contra hDnZ
          have hwHt : w ∈ Htilde := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨setup.hC_sub (ℓ + 1) (by omega) (by omega) D (Finset.mem_filter.mp hDC').1 hwD,
               fun hX => Finset.disjoint_left.mp (Finset.mem_filter.mp hDC').2 hwD
                 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hX⟩)⟩, ?_⟩
            intro hwZ
            obtain ⟨D', hD'Z, hwD'⟩ := Finset.mem_biUnion.mp hwZ
            have hne : D ≠ D' := fun h => hDnZ (h ▸ hD'Z)
            exact Finset.disjoint_left.mp (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega)
              (ℓ + 1) (by omega) (by omega) D (Finset.mem_filter.mp hDC').1
              D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inr hne)).1 hwD hwD'
          have hwnH : w ∉ H := fun hwH =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwH).1).2
              (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr
                ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, (Finset.mem_filter.mp hDC').1⟩, hwD⟩)
          exact hv_no_out w (Finset.mem_sdiff.mpr ⟨hwHt, hwnH⟩) hvw
      refine ⟨X', hX'_sub_H, hHt'_eq.symm ▸ ha, ?_, ?_, ?_,
        hc.trans (Finset.biUnion_subset_biUnion_of_subset_left res.B hclaim39)⟩
      · -- Claim 3.12: `eBar G Htilde X' ≤ (k - 1) * X'.card`!
        have hps := phi_sdiff G k (Finset.sdiff_subset : X' ⊆ Htilde)
        rw [hHt'_eq] at hps
        have hZ : (eBar G Htilde X' : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * (X'.card : ℤ) := by linarith
        exact_mod_cast hZ
      · intro D hD
        rcases he D hD with h1 | h1
        · exact Or.inr (Finset.disjoint_of_subset_left h1 disjoint_sdiff_self_right)
        · exact Or.inl (Finset.subset_sdiff.mpr ⟨(hCH_valid.sub D hD).trans hH_sub_Ht, h1⟩)
      · intro D hD hdisj
        have hDHt' : D ⊆ Htilde' := by
          intro d hd
          by_contra hdn
          exact Finset.disjoint_left.mp hdisj hd (Finset.mem_sdiff.mpr ⟨hH_sub_Ht (hCH_valid.sub D hD hd), hdn⟩)
        exact hf D hD hDHt'
    choose X' hX'_subH hX'_minDeg hX'_eBar hX'_split hX'_noEdge hX'_inB using hstep_color
    -- Define the new `(ℓ + 1)`-appropriate coloring `Xnew i = φ.X i ∪ (Z i).biUnion id ∪ X' i`!
    let Xnew : Fin (401 * k) → Finset V := fun i => φ.X i ∪ (Z i).biUnion id ∪ X' i
    have hZ_subU : ∀ i, (Z i).biUnion id ⊆ U := fun i => Finset.biUnion_subset.mpr (fun D hD =>
      setup.hC_sub (ℓ + 1) (by omega) (by omega) D (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1)
    have hZ_disj_Xtot : ∀ i, Disjoint ((Z i).biUnion id) Xtot := fun i =>
      Finset.disjoint_left.mpr (fun v hv hvX => by
        obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2 hvD hvX)
    have hZ_disj_H : ∀ i, Disjoint ((Z i).biUnion id) H := fun i =>
      Finset.disjoint_left.mpr (fun v hv hvH => by
        obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvH).1).2
          (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr
            ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1⟩, hvD⟩))
    have hH_disj_Xtot : Disjoint H Xtot := disjoint_sdiff_self_left
    have hZ_pair_disj : ∀ i j, i ≠ j → Disjoint ((Z i).biUnion id) ((Z j).biUnion id) := by
      intro i j hij
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨D₁, hD₁, hv1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨D₂, hD₂, hv2⟩ := Finset.mem_biUnion.mp h2
      have hne : D₁ ≠ D₂ := by
        rintro rfl
        have e1 := (Finset.mem_filter.mp hD₁).2
        have e2 := (Finset.mem_filter.mp hD₂).2
        exact hij (Option.some.inj (e1.symm.trans e2))
      exact Finset.disjoint_left.mp (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega)
        (ℓ + 1) (by omega) (by omega) D₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hD₁).1).1
        D₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hD₂).1).1 (Or.inr hne)).1 hv1 hv2
    have hX'_pair_disj : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := by
      intro i j hij
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨v₁, hv₁, hxv₁⟩ := Finset.mem_biUnion.mp (hX'_inB i hx1)
      obtain ⟨v₂, hv₂, hxv₂⟩ := Finset.mem_biUnion.mp (hX'_inB j hx2)
      have hv1eq2 : v₁ = v₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (res.hB_disj v₁ (Finset.mem_filter.mp hv₁).1
          v₂ (Finset.mem_filter.mp hv₂).1 hne) hxv₁ hxv₂
      subst hv1eq2
      obtain ⟨D, hDC', hadjD⟩ := (Finset.mem_filter.mp hv₁).2.1
      have h1 := (Finset.mem_filter.mp ((Finset.mem_filter.mp hv₁).2.2 D hDC' hadjD)).2
      have h2 := (Finset.mem_filter.mp ((Finset.mem_filter.mp hv₂).2.2 D hDC' hadjD)).2
      exact hij (Option.some.inj (h1.symm.trans h2))
    have hXnew_disj : ∀ i j, i ≠ j → Disjoint (Xnew i) (Xnew j) := by
      intro i j hij
      have hXi_Xtot : ∀ c, φ.X c ⊆ Xtot := fun c => Finset.subset_biUnion_of_mem φ.X (Finset.mem_univ c)
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨φ.hdisj i j hij, ?_⟩, ?_⟩
        · exact (Finset.disjoint_of_subset_right (hXi_Xtot i) (hZ_disj_Xtot j)).symm
        · exact (Finset.disjoint_of_subset_left (hX'_subH j) (Finset.disjoint_of_subset_right (hXi_Xtot i) hH_disj_Xtot)).symm
      · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, hZ_pair_disj i j hij⟩, ?_⟩
        · exact Finset.disjoint_of_subset_right (hXi_Xtot j) (hZ_disj_Xtot i)
        · exact Finset.disjoint_of_subset_right (hX'_subH j) (hZ_disj_H i)
      · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, hX'_pair_disj i j hij⟩
        · exact Finset.disjoint_of_subset_left (hX'_subH i) (Finset.disjoint_of_subset_right (hXi_Xtot j) hH_disj_Xtot)
        · exact (Finset.disjoint_of_subset_right (hX'_subH i) (hZ_disj_H j)).symm
    have hXnew_tot_eq : Finset.univ.biUnion Xnew =
        Xtot ∪ Finset.univ.biUnion (fun i => (Z i).biUnion id) ∪ Finset.univ.biUnion X' := by
      ext v; simp only [Xnew, Xtot, mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨i, (h1 | h2) | h3⟩
        · exact Or.inl (Or.inl ⟨i, h1⟩)
        · exact Or.inl (Or.inr ⟨i, h2⟩)
        · exact Or.inr ⟨i, h3⟩
      · rintro ((⟨i, h1⟩ | ⟨i, h2⟩) | ⟨i, h3⟩)
        · exact ⟨i, Or.inl (Or.inl h1)⟩
        · exact ⟨i, Or.inl (Or.inr h2)⟩
        · exact ⟨i, Or.inr h3⟩
    refine ⟨{
      X := Xnew
      hsub := fun i => Finset.union_subset (Finset.union_subset (φ.hsub i) (hZ_subU i)) ((hX'_subH i).trans hHU)
      hdisj := hXnew_disj
      hmono := fun j hj1 hj2 D hDj => by
        -- Case split on `j ≤ ℓ`, `j = ℓ + 1`, `j ≥ ℓ + 2`!
        by_cases hj_lo : j ≤ ℓ + 1
        · rcases φ.hmono j hj1 hj2 D hDj with ⟨i, hDi⟩ | hdisj
          · exact Or.inl ⟨i, hDi.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          · by_cases hj_eq : j = ℓ + 1
            · subst hj_eq
              have hDC' : D ∈ C' := Finset.mem_filter.mpr ⟨hDj, hdisj⟩
              cases hψD : ψ D with
              | some i =>
                refine Or.inl ⟨i, ?_⟩
                have hDZ : D ∈ Z i := Finset.mem_filter.mpr ⟨hDC', hψD⟩
                exact (Finset.subset_biUnion_of_mem id hDZ).trans
                  (Finset.subset_union_right.trans Finset.subset_union_left)
              | none =>
                right; rw [hXnew_tot_eq]
                refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj, ?_⟩, ?_⟩
                · rw [Finset.disjoint_right]; intro v hv hvD
                  obtain ⟨i, _, hvZ⟩ := Finset.mem_biUnion.mp hv
                  obtain ⟨D', hD'Z, hvD'⟩ := Finset.mem_biUnion.mp hvZ
                  have hne : D ≠ D' := fun h => by
                    have h2 := (Finset.mem_filter.mp hD'Z).2
                    rw [← h, hψD] at h2; simp at h2
                  exact Finset.disjoint_left.mp (setup.hC_disj_sets (ℓ + 1) (by omega) hj2 (ℓ + 1) (by omega) hj2 D hDj
                    D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inr hne)).1 hvD hvD'
                · rw [Finset.disjoint_right]; intro v hv hvD
                  obtain ⟨i, _, hvX'⟩ := Finset.mem_biUnion.mp hv
                  have hvH := hX'_subH i hvX'
                  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvH).1).2
                    (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, hDj⟩, hvD⟩)
            · right; rw [hXnew_tot_eq]
              refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj, ?_⟩, ?_⟩
              · rw [Finset.disjoint_right]; intro v hv hvD
                obtain ⟨i, _, hvZ⟩ := Finset.mem_biUnion.mp hv
                obtain ⟨D', hD'Z, hvD'⟩ := Finset.mem_biUnion.mp hvZ
                exact Finset.disjoint_left.mp (setup.hC_disj_sets j hj1 hj2 (ℓ + 1) (by omega) (by omega) D hDj
                  D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inl hj_eq)).1 hvD hvD'
              · rw [Finset.disjoint_right]; intro v hv hvD
                obtain ⟨i, _, hvX'⟩ := Finset.mem_biUnion.mp hv
                have hvH := hX'_subH i hvX'
                exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvH).1).2
                  (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_lo⟩, hDj⟩, hvD⟩)
        · -- `j ≥ ℓ + 2`!
          rcases φ.hmono j hj1 hj2 D hDj with ⟨i, hDi⟩ | hdisj
          · exact Or.inl ⟨i, hDi.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          · have hDH : D ⊆ H := by
              intro v hvD
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨setup.hC_sub j hj1 hj2 D hDj hvD, ?_⟩,
                Finset.disjoint_left.mp hdisj hvD⟩
              intro hvC
              obtain ⟨D', hD'u, hvD'⟩ := Finset.mem_biUnion.mp hvC
              obtain ⟨j', hj', hD'j'⟩ := Finset.mem_biUnion.mp hD'u
              exact Finset.disjoint_left.mp (setup.hC_disj_sets j hj1 hj2 j' (Finset.mem_Icc.mp hj').1
                (by have := (Finset.mem_Icc.mp hj').2; omega) D hDj D' hD'j'
                (Or.inl (by have := (Finset.mem_Icc.mp hj').2; omega))).1 hvD hvD'
            have hDCH : D ∈ CH := Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj2⟩, hDj⟩, hDH⟩
            by_cases hex : ∃ i, D ⊆ X' i
            · obtain ⟨i, hDi⟩ := hex
              exact Or.inl ⟨i, hDi.trans Finset.subset_union_right⟩
            · push Not at hex
              right; rw [hXnew_tot_eq]
              refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj, ?_⟩, ?_⟩
              · rw [Finset.disjoint_right]; intro v hv hvD
                obtain ⟨i, _, hvZ⟩ := Finset.mem_biUnion.mp hv
                obtain ⟨D', hD'Z, hvD'⟩ := Finset.mem_biUnion.mp hvZ
                exact Finset.disjoint_left.mp (setup.hC_disj_sets j hj1 hj2 (ℓ + 1) (by omega) (by omega) D hDj
                  D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inl (by omega))).1 hvD hvD'
              · rw [Finset.disjoint_right]; intro v hv hvD
                obtain ⟨i, _, hvX'⟩ := Finset.mem_biUnion.mp hv
                rcases hX'_split i D hDCH with h1 | h1
                · exact absurd h1 (hex i)
                · exact Finset.disjoint_left.mp h1 hvD hvX'
      heBar := fun i => by
        -- Condition (iii)!
        have hXi_sub_Xtot : φ.X i ⊆ Xtot := Finset.subset_biUnion_of_mem φ.X (Finset.mem_univ i)
        have hd1 : Disjoint (φ.X i) ((Z i).biUnion id) :=
          (Finset.disjoint_of_subset_right hXi_sub_Xtot (hZ_disj_Xtot i)).symm
        have hd2 : Disjoint (φ.X i ∪ (Z i).biUnion id) (X' i) :=
          Finset.disjoint_union_left.mpr
            ⟨(Finset.disjoint_of_subset_left (hX'_subH i) (Finset.disjoint_of_subset_right hXi_sub_Xtot hH_disj_Xtot)).symm,
             Finset.disjoint_of_subset_right (hX'_subH i) (hZ_disj_H i)⟩
        have hZ_pair : ∀ D₁ ∈ Z i, ∀ D₂ ∈ Z i, D₁ ≠ D₂ → Disjoint D₁ D₂ := fun D₁ h1 D₂ h2 hne =>
          (setup.hC_disj_sets (ℓ + 1) (by omega) (by omega) (ℓ + 1) (by omega) (by omega)
            D₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            D₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 (Or.inr hne)).1
        have hZ_card : ((Z i).biUnion id).card = ∑ D ∈ Z i, D.card := Finset.card_biUnion hZ_pair
        have hcard_new : (Xnew i).card = (φ.X i).card + (∑ D ∈ Z i, D.card) + (X' i).card := by
          dsimp only [Xnew]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hZ_card]
        have he1 : eBar G U (Xnew i) = eBar G U (φ.X i ∪ (Z i).biUnion id) +
            eBar G ((U \ φ.X i) \ (Z i).biUnion id) (X' i) := by
          dsimp only [Xnew]
          rw [eBar_union_eq_add_sdiff]
          congr 2
          ext v; simp only [mem_sdiff, mem_union]; tauto
        have he2 : eBar G U (φ.X i ∪ (Z i).biUnion id) ≤ eBar G U (φ.X i) + ∑ D ∈ Z i, eBar G U D :=
          (eBar_union_le G U _ _).trans (Nat.add_le_add_left (eBar_biUnion_le G U (Z i) id) _)
        have heZ : ∑ D ∈ Z i, eBar G U D ≤ (k - 1) * (∑ D ∈ Z i, D.card) + (Z i).card := by
          rw [nat_mul_sum, show (Z i).card = ∑ _D ∈ Z i, 1 by simp, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun D hD => setup.hC_eBar (ℓ + 1) (by omega) (by omega) D
            (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1)
        have hy_le : ((Finset.Icc 1 ℓ).biUnion setup.C |>.filter (fun D => D ⊆ φ.X i)).card + (Z i).card ≤
            ((Finset.Icc 1 (ℓ + 1)).biUnion setup.C |>.filter (fun D => D ⊆ Xnew i)).card := by
          let A1 := ((Finset.Icc 1 ℓ).biUnion setup.C).filter (fun D => D ⊆ φ.X i)
          have hdisj_AZ : Disjoint A1 (Z i) := by
            rw [Finset.disjoint_left]; intro D h1 h2
            obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
            exact Finset.disjoint_left.mp (hC_bucket_disj j
              (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
              (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (by have := (Finset.mem_Icc.mp hj).2; omega)) hDj (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          rw [← Finset.card_union_of_disjoint hdisj_AZ]
          refine Finset.card_le_card (Finset.union_subset ?_ ?_)
          · intro D hD
            rw [mem_filter] at hD ⊢
            exact ⟨Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_right (Nat.le_succ ℓ)) hD.1,
              hD.2.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          · intro D hD
            rw [mem_filter]
            exact ⟨Finset.mem_biUnion.mpr ⟨ℓ + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1⟩,
              (Finset.subset_biUnion_of_mem id hD).trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
        have heX := φ.heBar i
        have heX' := hX'_eBar i
        rw [hcard_new, mul_add, mul_add]; omega
      hminDeg := fun i => by
        have heq : U \ Xnew i = ((U \ φ.X i) \ (Z i).biUnion id) \ X' i := by
          ext v; simp only [Xnew, mem_sdiff, mem_union]; tauto
        rw [heq]; exact hX'_minDeg i
      hJ'_uncol := fun j hj1 hj2 D hDj => by
        rw [hXnew_tot_eq]
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨φ.hJ'_uncol j hj1 hj2 D hDj, ?_⟩, ?_⟩
        · rw [Finset.disjoint_right]; intro v hv hvD
          obtain ⟨i, _, hvZ⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨D', hD'Z, hvD'⟩ := Finset.mem_biUnion.mp hvZ
          exact Finset.disjoint_left.mp (setup.hC_disj_sets j hj1 (by omega) (ℓ + 1) (by omega) (by omega) D hDj
            D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inl (by omega))).1 hvD hvD'
        · rw [Finset.disjoint_right]; intro v hv hvD
          obtain ⟨i, _, hvX'⟩ := Finset.mem_biUnion.mp hv
          have hvH := hX'_subH i hvX'
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvH).1).2
            (Finset.mem_biUnion.mpr ⟨D, Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hDj⟩, hvD⟩)
      hbound := fun j hj1 hj2 => by
        by_cases hjeq : j = ℓ + 1
        · subst hjeq
          -- Every uncoloured `D ∈ C_{ℓ+1}` in `Xnew` must be in `popular`!
          have hsub_pop : (setup.C (ℓ + 1)).filter (fun D => Disjoint D (Finset.univ.biUnion Xnew)) ⊆ popular := by
            intro D hD
            obtain ⟨hDC, hDdisj⟩ := Finset.mem_filter.mp hD
            rw [hXnew_tot_eq] at hDdisj
            have hDdisj_old : Disjoint D Xtot :=
              Finset.disjoint_of_subset_right (Finset.subset_union_left.trans Finset.subset_union_left) hDdisj
            have hDC' : D ∈ C' := Finset.mem_filter.mpr ⟨hDC, hDdisj_old⟩
            by_contra hnp
            have hDnp : D ∈ nonpop := Finset.mem_sdiff.mpr ⟨hDC', hnp⟩
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hψ_some D hDnp)
            have hDZ : D ∈ Z i := Finset.mem_filter.mpr ⟨hDC', hi⟩
            obtain ⟨x, hx⟩ := setup.hC_ne (ℓ + 1) (by omega) (by omega) D hDC
            exact Finset.disjoint_left.mp hDdisj hx
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨D, hDZ, hx⟩⟩)))
          exact (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_pop)).trans hpop_bound
        · have hsub_old : (setup.C j).filter (fun D => Disjoint D (Finset.univ.biUnion Xnew)) ⊆
              (setup.C j).filter (fun D => Disjoint D Xtot) := by
            intro D hD
            rw [mem_filter] at hD ⊢
            rw [hXnew_tot_eq] at hD
            exact ⟨hD.1, Finset.disjoint_of_subset_right (Finset.subset_union_left.trans Finset.subset_union_left) hD.2⟩
          exact (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_old)).trans (φ.hbound j hj1 (by omega))
      hno_nbr := fun j hj1 hj2 D hDj hDdisj => by
        rw [hXnew_tot_eq] at hDdisj ⊢
        have hDdisj_old : Disjoint D Xtot :=
          Finset.disjoint_of_subset_right (Finset.subset_union_left.trans Finset.subset_union_left) hDdisj
        have hDH : D ⊆ H := by
          intro v hvD
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨setup.hC_sub j (by omega) hj2 D hDj hvD, ?_⟩,
            Finset.disjoint_left.mp hDdisj_old hvD⟩
          intro hvC
          obtain ⟨D', hD'u, hvD'⟩ := Finset.mem_biUnion.mp hvC
          obtain ⟨j', hj', hD'j'⟩ := Finset.mem_biUnion.mp hD'u
          exact Finset.disjoint_left.mp (setup.hC_disj_sets j (by omega) hj2 j' (Finset.mem_Icc.mp hj').1
            (by have := (Finset.mem_Icc.mp hj').2; omega) D hDj D' hD'j'
            (Or.inl (by have := (Finset.mem_Icc.mp hj').2; omega))).1 hvD hvD'
        have hDCH : D ∈ CH := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hDj⟩, hDH⟩
        rintro ⟨d, hd, w, hw, hdw⟩
        rcases Finset.mem_union.mp hw with hw1 | hwX'
        · rcases Finset.mem_union.mp hw1 with hwOld | hwZ
          · exact φ.hno_nbr j (by omega) hj2 D hDj hDdisj_old ⟨d, hd, w, hwOld, hdw⟩
          · obtain ⟨i, _, hwZi⟩ := Finset.mem_biUnion.mp hwZ
            obtain ⟨D', hD'Z, hwD'⟩ := Finset.mem_biUnion.mp hwZi
            exact (setup.hC_disj_sets j (by omega) hj2 (ℓ + 1) (by omega) (by omega) D hDj
              D' (Finset.mem_filter.mp (Finset.mem_filter.mp hD'Z).1).1 (Or.inl (by omega))).2 ⟨d, hd, w, hwD', hdw⟩
        · obtain ⟨i, _, hwX'i⟩ := Finset.mem_biUnion.mp hwX'
          have hDdisj_X'i : Disjoint D (X' i) :=
            Finset.disjoint_of_subset_right ((Finset.subset_biUnion_of_mem X' (Finset.mem_univ i)).trans
              Finset.subset_union_right) hDdisj
          exact hX'_noEdge i D hDCH hDdisj_X'i ⟨d, hd, w, hwX'i, hdw⟩ }⟩

/-- **Lemma 2.11:** There exists a `J`-appropriate `401k`-coloring of `U`. -/
private lemma lemma_2_11 (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t M : ℕ} (hk : 3 ≤ k) (hM : 100 * k < M)
    {U : Finset V} (hUe : (k - 1) * U.card ≤ numEdges G U + t)
    (hno : ∀ S ⊆ U, HasMinDegSubgraph G S k → (M - 1) * U.card < M * S.card)
    (hU_minDeg : HasMinDegSubgraph G U k)
    (setup : DyadicSetup G k t M U) :
    Nonempty (AppropriateColoring G setup setup.J) := by
  suffices ∀ ℓ, setup.J' ≤ ℓ → ℓ ≤ setup.J → Nonempty (AppropriateColoring G setup ℓ) from
    this setup.J setup.hJ'_le (le_refl _)
  intro ℓ hlo
  induction ℓ, hlo using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{
      X := fun _ => ∅
      hsub := fun _ => Finset.empty_subset U
      hdisj := fun _ _ _ => Finset.disjoint_empty_left ∅
      hmono := fun _ _ _ D _ => Or.inr (Finset.disjoint_right.mpr (fun _ h => by simp at h))
      heBar := fun _ => by simp [eBar_empty]
      hminDeg := fun _ => by simpa using hU_minDeg
      hJ'_uncol := fun _ _ _ _ _ => Finset.disjoint_right.mpr (fun _ h => by simp at h)
      hbound := fun j hj1 hj2 => by omega
      hno_nbr := fun _ _ _ _ _ _ ⟨_, _, w, hw, _⟩ => by simp at hw }⟩
  | succ ℓ' hℓ' ih =>
    intro hle
    obtain ⟨φ⟩ := ih (by omega)
    exact lemma_2_11_step G hk hM hUe hno setup hℓ' (by omega) φ

end AppropriateColoring

/-! ## Section 8: Main Theorems (`sauermann_theorem_1_3` and `erdos_814`) -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pure `ℕ` form of Sauermann Theorem 1.3 for induced subgraphs `U ⊆ univ`. -/
private lemma sauermann_theorem_1_3_nat (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (ht_hi : 2 * (t + 1) ≤ (k - 2) * (k + 1)) :
    let M := max (10000 * k ^ 2) (100 * k * t)
    ∀ (U : Finset V), k - 1 ≤ U.card → (k - 1) * U.card ≤ numEdges G U + t →
      ∃ S ⊆ U, HasMinDegSubgraph G S k ∧ M * S.card ≤ (M - 1) * U.card := by
  classical
  intro M
  suffices ∀ m (U : Finset V), U.card = m → k - 1 ≤ U.card → (k - 1) * U.card ≤ numEdges G U + t →
      ∃ S ⊆ U, HasMinDegSubgraph G S k ∧ M * S.card ≤ (M - 1) * U.card from
    fun U h1 h2 => this U.card U rfl h1 h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U hUm hUge hUe
    by_contra hno
    push Not at hno
    have hIH : ∀ W ⊆ U, W.card < U.card → k - 1 ≤ W.card → (k - 1) * W.card ≤ numEdges G W + t →
        ∃ S ⊆ W, HasMinDegSubgraph G S k ∧ M * S.card ≤ (M - 1) * W.card :=
      fun W _ hlt h1 h2 => ih W.card (hUm ▸ hlt) W rfl h1 h2
    obtain ⟨setup⟩ := build_dyadic_setup G hk ht1 ht_hi U hUge hUe hIH hno
    have hU_minDeg : HasMinDegSubgraph G U k := by
      -- Since `U \ D_1` is nonempty and `|U| ≥ k + 1`... actually get directly from `setup`:
      -- any `v ∈ U` with `deg_U(v) ≤ k - 1` contradicts `hIH (U.erase v)`!
      have hUpos : 0 < U.card := by
        have hJ1 : 1 ≤ setup.J := by have := setup.hJ'_ge2; have := setup.hJ'_le; omega
        have hC1ne : (setup.C 1).Nonempty := Finset.card_pos.mp
          (by rw [setup.hC_card 1 (by omega) hJ1]; simp)
        obtain ⟨D1, hD1⟩ := hC1ne
        obtain ⟨x, hx⟩ := setup.hC_ne 1 (by omega) hJ1 D1 hD1
        exact Finset.card_pos.mpr ⟨x, setup.hC_sub 1 (by omega) hJ1 D1 hD1 hx⟩
      refine ⟨Finset.card_pos.mp hUpos, fun v hv => ?_⟩
      by_contra hlt; push Not at hlt
      have hUgt : k - 1 < U.card := by
        by_contra hle; have hEq : U.card = k - 1 := by omega
        have hmax := two_mul_numEdges_le G U; rw [hEq] at hmax hUe
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        have hk11 : ((k - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        zify at hmax hUe ht_hi; rw [hk1, hk2, hk11] at *; nlinarith
      have hdrop : numEdges G U = numEdges G (U.erase v) + degIn G U v := by
        have h := numEdges_eq_sdiff_add_eBar G U {v}
        rwa [Finset.sdiff_singleton_eq_erase, eBar_singleton G hv] at h
      have hcard_e : (U.erase v).card + 1 = U.card := by rw [Finset.card_erase_of_mem hv]; omega
      have hUe_e : (k - 1) * (U.erase v).card ≤ numEdges G (U.erase v) + t := by
        have h1 : (k - 1) * (U.erase v).card + (k - 1) = (k - 1) * U.card := by
          rw [← mul_add_one, hcard_e]
        omega
      obtain ⟨S, hSe, hSmin, hSc⟩ := hIH (U.erase v) (Finset.erase_subset v U) (by omega) (by omega) hUe_e
      have hbad := hno S (hSe.trans (Finset.erase_subset v U)) hSmin
      have hle : (M - 1) * (U.erase v).card ≤ (M - 1) * U.card := Nat.mul_le_mul_left _ (by omega)
      omega
    have hM_gt : 100 * k < M := lt_of_lt_of_le (by nlinarith : 100 * k < 10000 * k ^ 2) (le_max_left _ _)
    obtain ⟨φ⟩ := lemma_2_11 G hk hM_gt hUe hno hU_minDeg setup
    -- Finish proof (Sauermann p. 8): total coloured vertices `|Xtot| ≥ |U| / (20 k)`!
    let Xtot := Finset.univ.biUnion φ.X
    -- For every `j ∈ [J' + 1, J]`, `2 * ∑_{D ∈ C_j uncoloured} |D| ≤ collWeight (C (j - 1))`!
    have huncol_bound : ∀ j ∈ Finset.Icc (setup.J' + 1) setup.J,
        2 * collWeight ((setup.C j).filter (fun D => Disjoint D Xtot)) ≤ collWeight (setup.C (j - 1)) := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj2 := (Finset.mem_Icc.mp hj).2
      have hprev_ne : (setup.C (j - 1)).Nonempty := Finset.card_pos.mp (by
        rw [setup.hC_card (j - 1) (by have := setup.hJ'_ge2; omega) (by omega)]
        exact Nat.pos_of_ne_zero (by positivity))
      obtain ⟨Dmin, hDmin_in, hDmin_le⟩ := Finset.exists_min_image (setup.C (j - 1)) Finset.card hprev_ne
      have hcard_uncol : 2 * ((setup.C j).filter (fun D => Disjoint D Xtot)).card ≤ (setup.C (j - 1)).card := by
        have h4 : 4 * ((setup.C j).filter (fun D => Disjoint D Xtot)).card ≤ (setup.C j).card :=
          φ.hbound j hj1 hj2
        rw [setup.hC_card j (by have := setup.hJ'_ge2; omega) hj2] at h4
        rw [setup.hC_card (j - 1) (by have := setup.hJ'_ge2; omega) (by omega)]
        have hj21 : j - 1 - 1 = j - 2 := by omega
        have hpow : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
          rw [show j - 1 = (j - 2) + 1 by have := setup.hJ'_ge2; omega, pow_succ]; ring
        rw [hj21]; omega
      have h1 : collWeight ((setup.C j).filter (fun D => Disjoint D Xtot)) ≤
          ((setup.C j).filter (fun D => Disjoint D Xtot)).card * Dmin.card := by
        unfold collWeight
        calc ∑ D ∈ (setup.C j).filter (fun D => Disjoint D Xtot), D.card
            ≤ ∑ _D ∈ (setup.C j).filter (fun D => Disjoint D Xtot), Dmin.card :=
              Finset.sum_le_sum (fun D hD => setup.hC_mono_size (j - 1) j
                (by have := setup.hJ'_ge2; omega) (by omega) hj2 Dmin hDmin_in D (Finset.mem_filter.mp hD).1)
          _ = ((setup.C j).filter (fun D => Disjoint D Xtot)).card * Dmin.card := by rw [Finset.sum_const, smul_eq_mul]
      have h2 : (setup.C (j - 1)).card * Dmin.card ≤ collWeight (setup.C (j - 1)) := by
        unfold collWeight
        calc (setup.C (j - 1)).card * Dmin.card = ∑ _D ∈ setup.C (j - 1), Dmin.card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ D ∈ setup.C (j - 1), D.card := Finset.sum_le_sum (fun D hD => hDmin_le D hD)
      nlinarith
    -- Every coloured `D ∈ C_j` (`J' + 1 ≤ j ≤ J`) is contained in `Xtot`, and they are pairwise disjoint!
    let C_tail := (Finset.Icc (setup.J' + 1) setup.J).biUnion setup.C
    let C_tail_col := C_tail.filter (fun D => ¬ Disjoint D Xtot)
    have hcol_sub : C_tail_col.biUnion id ⊆ Xtot := by
      refine Finset.biUnion_subset.mpr (fun D hD => ?_)
      obtain ⟨hDt, hnotd⟩ := Finset.mem_filter.mp hD
      obtain ⟨j, hj, hDj⟩ := Finset.mem_biUnion.mp hDt
      rcases φ.hmono j (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2 D hDj with ⟨i, hDi⟩ | hdisj
      · exact hDi.trans (Finset.subset_biUnion_of_mem φ.X (Finset.mem_univ i))
      · exact absurd hdisj hnotd
    have hXtot_ge_col : collWeight C_tail_col ≤ Xtot.card := by
      have hcard_bi : (C_tail_col.biUnion id).card = collWeight C_tail_col := by
        unfold collWeight
        refine Finset.card_biUnion (fun D₁ h1 D₂ h2 hne => ?_)
        obtain ⟨j₁, hj₁, hD₁⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
        obtain ⟨j₂, hj₂, hD₂⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
        exact (setup.hC_disj_sets j₁ (by have := (Finset.mem_Icc.mp hj₁).1; omega) (Finset.mem_Icc.mp hj₁).2
          j₂ (by have := (Finset.mem_Icc.mp hj₂).1; omega) (Finset.mem_Icc.mp hj₂).2 D₁ hD₁ D₂ hD₂ (Or.inr hne)).1
      rw [← hcard_bi]; exact Finset.card_le_card hcol_sub
    -- Split `collWeight C_tail = collWeight C_tail_col + collWeight C_tail_uncol`:
    have htail_disj : ∀ j₁ ∈ Finset.Icc (setup.J' + 1) setup.J, ∀ j₂ ∈ Finset.Icc (setup.J' + 1) setup.J,
        j₁ ≠ j₂ → Disjoint (setup.C j₁) (setup.C j₂) := by
      intro j₁ h1 j₂ h2 hne
      rw [Finset.disjoint_left]; intro D hD1 hD2
      have hdisj := (setup.hC_disj_sets j₁ (by have := (Finset.mem_Icc.mp h1).1; omega) (Finset.mem_Icc.mp h1).2
        j₂ (by have := (Finset.mem_Icc.mp h2).1; omega) (Finset.mem_Icc.mp h2).2 D hD1 D hD2 (Or.inl hne)).1
      obtain ⟨x, hx⟩ := setup.hC_ne j₁ (by have := (Finset.mem_Icc.mp h1).1; omega) (Finset.mem_Icc.mp h1).2 D hD1
      exact Finset.disjoint_left.mp hdisj hx hx
    have htail_split : collWeight C_tail_col +
        ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight ((setup.C j).filter (fun D => Disjoint D Xtot)) =
        ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C j) := by
      have h1 : collWeight C_tail = ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C j) :=
        Finset.sum_biUnion htail_disj
      have h2 : collWeight (C_tail.filter (fun D => Disjoint D Xtot)) =
          ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight ((setup.C j).filter (fun D => Disjoint D Xtot)) := by
        rw [Finset.filter_biUnion]
        refine Finset.sum_biUnion (fun j₁ h1 j₂ h2 hne =>
          Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (htail_disj j₁ h1 j₂ h2 hne)))
      rw [← h1, ← h2]
      unfold collWeight
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not C_tail (fun D => Disjoint D Xtot) Finset.card
    -- Telescope `∑_{j = J'+1}^J collWeight (C (j - 1)) ≤ collWeight (C J') + ∑_{j = J'+1}^J collWeight (C j)`!
    have htelescope : ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C (j - 1)) ≤
        collWeight (setup.C setup.J') + ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C j) := by
      have hshift : ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C (j - 1)) =
          ∑ r ∈ Finset.Icc setup.J' (setup.J - 1), collWeight (setup.C r) := by
        refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => ?_) (fun a ha b hb hab => ?_)
          (fun r hr => ⟨r + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
            by have := (Finset.mem_Icc.mp hr).2; have := setup.hJ'_ge2; have := setup.hJ'_le; omega⟩, Nat.add_sub_cancel r 1⟩)
          (fun _ _ => rfl)
        · rw [mem_Icc] at hj ⊢; omega
        · rw [mem_Icc] at ha hb; omega
      rw [hshift]
      have hsub : Finset.Icc setup.J' (setup.J - 1) ⊆ insert setup.J' (Finset.Icc (setup.J' + 1) setup.J) := by
        intro r hr; rw [mem_Icc] at hr; rw [mem_insert, mem_Icc]; omega
      calc ∑ r ∈ Finset.Icc setup.J' (setup.J - 1), collWeight (setup.C r)
          ≤ ∑ r ∈ insert setup.J' (Finset.Icc (setup.J' + 1) setup.J), collWeight (setup.C r) :=
            Finset.sum_le_sum_of_subset hsub
        _ = collWeight (setup.C setup.J') + ∑ r ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C r) :=
            Finset.sum_insert (by simp)
    have h2_uncol : 2 * (∑ j ∈ Finset.Icc (setup.J' + 1) setup.J,
        collWeight ((setup.C j).filter (fun D => Disjoint D Xtot))) ≤
        collWeight (setup.C setup.J') + ∑ j ∈ Finset.Icc (setup.J' + 1) setup.J, collWeight (setup.C j) := by
      rw [nat_mul_sum]
      exact (Finset.sum_le_sum huncol_bound).trans htelescope
    -- Hence `2 * |Xtot| + collWeight (C J') ≥ ∑_{j=J'+1}^J collWeight (C j)`, so `20 * k * |Xtot| ≥ |U|`!
    have hXtot_big : U.card ≤ 20 * k * Xtot.card := by
      have h1 := setup.h_tail_weight_gt
      have h2 := setup.h_J'_weight_lt
      nlinarith
    -- Pigeonhole over the `401 * k` colors: some color `i` has `10000 * k^2 * |φ.X i| ≥ |U|`!
    have hXtot_sum : Xtot.card = ∑ i : Fin (401 * k), (φ.X i).card :=
      Finset.card_biUnion (fun i _ j _ hij => φ.hdisj i j hij)
    have hne_col : (Finset.univ : Finset (Fin (401 * k))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (401 * k)))
      (fun i => (φ.X i).card) hne_col
    have hsum_le_max : Xtot.card ≤ (401 * k) * (φ.X i0).card := by
      rw [hXtot_sum]
      calc ∑ i : Fin (401 * k), (φ.X i).card
          ≤ ∑ _i : Fin (401 * k), (φ.X i0).card := Finset.sum_le_sum (fun i _ => hi0_max i (Finset.mem_univ i))
        _ = (401 * k) * (φ.X i0).card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hXi0_big : U.card ≤ 10000 * k ^ 2 * (φ.X i0).card := by nlinarith
    have hbad := hno (U \ φ.X i0) Finset.sdiff_subset (φ.hminDeg i0)
    have hsd := Finset.card_sdiff_add_card_eq_card (φ.hsub i0)
    have hM_ge1 : 10000 * k ^ 2 ≤ M := le_max_left _ _
    have hM1 : 1 ≤ M := by nlinarith
    zify [hM1] at hbad hsd hXi0_big hM_ge1; nlinarith

/-- **Sauermann's Theorem 1.3 (2018/2019, `arXiv:1705.09979`):**
For every `k ≥ 3` and every integer `1 ≤ t ≤ (k - 2) * (k + 1) / 2 - 1`, every finite graph
on `n ≥ k - 1` vertices with at least `(k - 1) * n - t` edges contains a nonempty induced
subgraph on at most `(1 - 1 / max (10^4 * k^2) (100 * k * t)) * n` vertices with minimum
degree at least `k`. -/
theorem sauermann_theorem_1_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (ht_hi : t ≤ (k - 2) * (k + 1) / 2 - 1)
    (hn : k - 1 ≤ Fintype.card V)
    (he : (k - 1) * Fintype.card V ≤ G.edgeFinset.card + t) :
    HasSmallMinDegSubgraph G k (1 / (max (10000 * k ^ 2) (100 * k * t) : ℝ)) := by
  have ht_hi2 : 2 * (t + 1) ≤ (k - 2) * (k + 1) := by
    have hk2 : 1 ≤ k - 2 := by omega
    have h2 : 2 ≤ (k - 2) * (k + 1) := by nlinarith
    omega
  have he_univ : (k - 1) * (Finset.univ : Finset V).card ≤ numEdges G Finset.univ + t := by
    rw [Finset.card_univ, numEdges_univ]; exact he
  obtain ⟨S, _, hSmin, hScard⟩ :=
    sauermann_theorem_1_3_nat G hk ht1 ht_hi2 Finset.univ (by rw [Finset.card_univ]; exact hn) he_univ
  refine ⟨S, hSmin, ?_⟩
  let M : ℕ := max (10000 * k ^ 2) (100 * k * t)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_lt_of_le (by nlinarith : 0 < 10000 * k ^ 2) (le_max_left _ _)
    exact_mod_cast this
  have hM1 : 1 ≤ M := lt_of_lt_of_le (by nlinarith : 0 < 10000 * k ^ 2) (le_max_left _ _)
  have hMR : (M : ℝ) * (S.card : ℝ) ≤ ((M : ℝ) - 1) * (Fintype.card V : ℝ) := by
    have h1 : (M : ℝ) * (S.card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
      rw [Finset.card_univ] at hScard; exact_mod_cast hScard
    rwa [Nat.cast_sub hM1, Nat.cast_one] at h1
  have hcast : (max (10000 * k ^ 2) (100 * k * t) : ℝ) = (M : ℝ) := by
    dsimp only [M]; push_cast; rfl
  rw [hcast]
  have hmul : (M : ℝ) * (S.card : ℝ) ≤ (M : ℝ) * ((1 - 1 / (M : ℝ)) * (Fintype.card V : ℝ)) := by
    have hEq : (M : ℝ) * ((1 - 1 / (M : ℝ)) * (Fintype.card V : ℝ)) = ((M : ℝ) - 1) * (Fintype.card V : ℝ) := by
      have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      field_simp
    linarith
  exact le_of_mul_le_mul_left hmul hM_pos

/-- **Erdős Problem #814 (JSP-000671) — Conjecture 1.2 of Erdős–Faudree–Rousseau–Schelp (1990):**
For every integer `k ≥ 2`, there exists `ε > 0` (depending only on `k`) such that every finite
graph on `n ≥ k - 1` vertices with at least `(k - 1) * (n - k + 2) + (k - 2).choose 2 + 1` edges
contains a nonempty induced subgraph on at most `(1 - ε) * n` vertices with minimum degree at
least `k`. -/
theorem erdos_814 (k : ℕ) (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        k - 1 ≤ Fintype.card V →
        (k - 1) * (Fintype.card V + 2 - k) + (k - 2).choose 2 + 1 ≤ G.edgeFinset.card →
        HasSmallMinDegSubgraph G k ε := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨1 / 5, by norm_num, fun {V} _ _ G _ hn he => ?_⟩
    have he2 : Fintype.card V + 1 ≤ G.edgeFinset.card := by
      simp only [Nat.sub_self] at he
      omega
    obtain ⟨S, hSmin, hScard⟩ := erdos_814_k2 G he2
    refine ⟨S, hSmin, ?_⟩
    have hR : (5 : ℝ) * (S.card : ℝ) ≤ (4 : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hScard
    linarith
  · have hk3 : 3 ≤ k := by omega
    let t := (k - 2) * (k + 1) / 2 - 1
    let M : ℕ := max (10000 * k ^ 2) (100 * k * t)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 0 < M := lt_of_lt_of_le (by nlinarith : 0 < 10000 * k ^ 2) (le_max_left _ _)
      exact_mod_cast this
    refine ⟨1 / (max (10000 * k ^ 2) (100 * k * t) : ℝ), ?_, fun {V} _ _ G _ hn he => ?_⟩
    · have hcast : (max (10000 * k ^ 2) (100 * k * t) : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
      rw [hcast]; exact one_div_pos.mpr hM_pos
    · have ht1 : 1 ≤ t := by
        dsimp only [t]
        have hk2' : 1 ≤ k - 2 := by omega
        have h4 : 4 ≤ (k - 2) * (k + 1) := by nlinarith
        omega
      have he_conv : (k - 1) * Fintype.card V ≤ G.edgeFinset.card + t := by
        have hchoose : 2 * (k - 2).choose 2 = (k - 2) * (k - 3) := by
          have hk23 : k - 2 - 1 = k - 3 := by omega
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k - 2)).two_dvd, hk23]
        have heven : 2 ∣ (k - 2) * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨(r - 1) * (r + r + 1), by
              have h1 : r + r - 2 = 2 * (r - 1) := by omega
              rw [h1]; ring⟩
          · exact ⟨(2 * r - 1) * (r + 1), by
              have h1 : 2 * r + 1 - 2 = 2 * r - 1 := by omega
              have h2 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
              rw [h1, h2]; ring⟩
        have h2t : 2 * (t + 1) = (k - 2) * (k + 1) := by
          dsimp only [t]
          have hk2' : 1 ≤ k - 2 := by omega
          have h4 : 4 ≤ (k - 2) * (k + 1) := by nlinarith
          have hdiv := Nat.mul_div_cancel' heven
          omega
        -- Exact algebraic identity: `(k-1)n - t = (k-1)(n+2-k) + C(k-2, 2) + 1`!
        have hid : 2 * ((k - 1) * (Fintype.card V + 2 - k) + (k - 2).choose 2 + 1) + 2 * t =
            2 * ((k - 1) * Fintype.card V) := by
          have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have hk2' : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          have hk3' : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
          have hnk : ((Fintype.card V + 2 - k : ℕ) : ℤ) = (Fintype.card V : ℤ) + 2 - (k : ℤ) := by omega
          zify at hchoose h2t ⊢
          rw [hk2', hk3'] at hchoose
          rw [hk2'] at h2t
          rw [hk1, hnk]
          nlinarith
        omega
      exact sauermann_theorem_1_3 G hk3 ht1 (le_refl t) hn he_conv

end MainTheorems

end JSP000671


