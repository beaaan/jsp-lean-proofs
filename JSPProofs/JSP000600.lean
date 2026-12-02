import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# JSP-000600 (Erdős Problem #732) — Block-Compatible Sequences for Pairwise Balanced Designs

## Original Problem
([Er81, p. 35], https://www.erdosproblems.com/732):
Call a non-increasing sequence `n ≥ x₁ ≥ x₂ ≥ ⋯ ≥ xₘ ≥ 2` **block-compatible** for `n` if
there exists a pairwise balanced block design `A₁, …, Aₘ ⊆ {1, …, n}` (every pair of distinct
elements of `{1, …, n}` is contained in a unique block `Aᵢ`) with `|Aᵢ| = xᵢ` for `1 ≤ i ≤ m`.
Is there an absolute constant `c > 0` such that for all sufficiently large `n`, there are at
least `exp (c * √n * log n)` block-compatible sequences for `n`?

## Result Formalized
Clean-room formalization of:
1. **Noga Alon's Lower Bound (`erdos_732_lower_bound`)**: For all `n ≥ 10000`, the finite set of
   block-compatible sequences for `n` has cardinality at least `exp ((1 / 24) * √n * log n)`,
   constructed via truncated lines of the finite projective plane `PG(2, 𝔽_p)` for a Bertrand
   prime `p ∈ (⌊√n⌋ / 4, 2 * (⌊√n⌋ / 4)]` together with singleton uncovered pairs of size `2`.
2. **Finiteness & Erdős's Upper Bound (`blockCompatibleSet_finite`, `erdos_732_upper_bound`)**:
   The set of block-compatible sequences for `n` is finite and has cardinality at most
   `exp (8 * √n * log n)` for all sufficiently large `n` (following Erdős [Er81] / Alon's
   Bonferroni argument on large blocks of size `> 2√n`).
-/

namespace JSP000600

/-! ### 1. Pairwise Balanced Designs and Block-Compatible Sequences -/

/-- A pairwise balanced block design (PBD) on `Fin n` with blocks of size at least `2`:
    every pair of distinct vertices lies in a unique block. -/
structure PairwiseBalancedDesign (n : ℕ) where
  m : ℕ
  blocks : Fin m → Finset (Fin n)
  card_ge_two : ∀ i, 2 ≤ (blocks i).card
  unique_block : ∀ ⦃u v : Fin n⦄, u ≠ v → ∃! i : Fin m, u ∈ blocks i ∧ v ∈ blocks i

/-- A non-increasing list `xs` of integers in `[2, n]` is **block-compatible** for `n`
    if it is the sorted list of block sizes of some pairwise balanced block design on `Fin n`. -/
def IsBlockCompatible (n : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (· ≥ ·) ∧
  (∀ x ∈ xs, 2 ≤ x ∧ x ≤ n) ∧
  ∃ D : PairwiseBalancedDesign n,
    Multiset.ofList xs = Multiset.ofList (List.ofFn fun i => (D.blocks i).card)

/-- The set of all block-compatible sequences for `n`. -/
def blockCompatibleSet (n : ℕ) : Set (List ℕ) :=
  {xs | IsBlockCompatible n xs}

/-! ### 2. Explicit Finite Projective Plane `PG(2, 𝔽_p)` -/

/-- Points of `PG(2, 𝔽_p)`: affine points `(x, y)`, slope points at infinity `m`, and `∞`. -/
abbrev PGPoint (p : ℕ) := (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit)

/-- Lines of `PG(2, 𝔽_p)`: non-vertical lines `y = mx + b`, vertical lines `x = c`, and `ℓ_∞`. -/
abbrev PGLine (p : ℕ) := (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit)

/-- Point-line incidence relation in `PG(2, 𝔽_p)`. -/
def pgInc (p : ℕ) : PGPoint p → PGLine p → Prop
  | Sum.inl (x, y), Sum.inl (m, b) => y = m * x + b
  | Sum.inl (x, _), Sum.inr (Sum.inl c) => x = c
  | Sum.inl _, Sum.inr (Sum.inr ()) => False
  | Sum.inr (Sum.inl s), Sum.inl (m, _) => s = m
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
  | Sum.inr (Sum.inr ()), Sum.inl _ => False
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => True

/-- The `Finset` of points lying on a line `ℓ` of `PG(2, 𝔽_p)`. -/
def pgLineFinset (p : ℕ) [NeZero p] : PGLine p → Finset (PGPoint p)
  | Sum.inl (m, b) =>
      (Finset.univ.image fun x : ZMod p => Sum.inl (x, m * x + b)) ∪ {Sum.inr (Sum.inl m)}
  | Sum.inr (Sum.inl c) =>
      (Finset.univ.image fun y : ZMod p => Sum.inl (c, y)) ∪ {Sum.inr (Sum.inr ())}
  | Sum.inr (Sum.inr ()) =>
      (Finset.univ.image fun s : ZMod p => Sum.inr (Sum.inl s)) ∪ {Sum.inr (Sum.inr ())}

lemma mem_pgLineFinset (p : ℕ) [NeZero p] (u : PGPoint p) (ℓ : PGLine p) :
    u ∈ pgLineFinset p ℓ ↔ pgInc p u ℓ := by
  cases u with
  | inl xy =>
    rcases xy with ⟨x, y⟩
    cases ℓ with
    | inl mb =>
      rcases mb with ⟨m, b⟩
      simp only [pgLineFinset, pgInc, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
      constructor
      · rintro ⟨x', rfl, rfl⟩; rfl
      · intro h; exact ⟨x, rfl, h.symm⟩
    | inr lc =>
      cases lc with
      | inl c =>
        simp only [pgLineFinset, pgInc, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
        constructor
        · rintro ⟨y', h, _⟩; exact h.symm
        · intro h; exact ⟨y, h.symm, rfl⟩
      | inr u0 =>
        cases u0
        simp [pgLineFinset, pgInc]
  | inr su =>
    cases su with
    | inl s =>
      cases ℓ with
      | inl mb =>
        rcases mb with ⟨m, b⟩
        simp [pgLineFinset, pgInc]
      | inr lc =>
        cases lc with
        | inl c => simp [pgLineFinset, pgInc]
        | inr u0 =>
          cases u0
          simp [pgLineFinset, pgInc]
    | inr u0 =>
      cases u0
      cases ℓ with
      | inl mb =>
        rcases mb with ⟨m, b⟩
        simp [pgLineFinset, pgInc]
      | inr lc =>
        cases lc with
        | inl c => simp [pgLineFinset, pgInc]
        | inr u1 =>
          cases u1
          simp [pgLineFinset, pgInc]

lemma card_pgLineFinset (p : ℕ) [NeZero p] (ℓ : PGLine p) :
    (pgLineFinset p ℓ).card = p + 1 := by
  cases ℓ with
  | inl mb =>
    rcases mb with ⟨m, b⟩
    unfold pgLineFinset
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective]
      · simp [ZMod.card]
      · intro x₁ x₂ h
        exact (by simpa using h : x₁ = x₂ ∧ _).1
    · rw [Finset.disjoint_singleton_right]
      simp
  | inr lc =>
    cases lc with
    | inl c =>
      unfold pgLineFinset
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro y₁ y₂ h
          simpa using h
      · rw [Finset.disjoint_singleton_right]
        simp
    | inr u0 =>
      cases u0
      unfold pgLineFinset
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro s₁ s₂ h
          simpa using h
      · rw [Finset.disjoint_singleton_right]
        simp

lemma card_PGPoint (p : ℕ) [NeZero p] : Fintype.card (PGPoint p) = p ^ 2 + p + 1 := by
  simp [PGPoint, ZMod.card]
  ring

lemma card_PGLine (p : ℕ) [NeZero p] : Fintype.card (PGLine p) = p ^ 2 + p + 1 := by
  simp [PGLine, ZMod.card]
  ring

/-- Any two distinct points of `PG(2, 𝔽_p)` determine a unique line. -/
lemma pg_unique_line (p : ℕ) [Fact p.Prime] {u v : PGPoint p} (huv : u ≠ v) :
    ∃! ℓ : PGLine p, u ∈ pgLineFinset p ℓ ∧ v ∈ pgLineFinset p ℓ := by
  simp_rw [mem_pgLineFinset]
  cases u with
  | inl p1 =>
    rcases p1 with ⟨x₁, y₁⟩
    cases v with
    | inl p2 =>
      rcases p2 with ⟨x₂, y₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h => huv (by rw [h])
        refine ⟨Sum.inr (Sum.inl x₁), ⟨rfl, rfl⟩, ?_⟩
        rintro (⟨m, b⟩ | c | ⟨⟩) ⟨h1, h2⟩
        · simp only [pgInc] at h1 h2
          exact (hy (h1.trans h2.symm)).elim
        · simp only [pgInc] at h1
          rw [h1]
        · simp only [pgInc] at h1
      · have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        let m : ZMod p := (y₂ - y₁) / (x₂ - x₁)
        let b : ZMod p := y₁ - m * x₁
        refine ⟨Sum.inl (m, b), ?_, ?_⟩
        · constructor
          · simp only [pgInc, b]; ring
          · simp only [pgInc, b, m]
            field_simp [hdx]
            ring
        · rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
          · simp only [pgInc] at h1 h2
            have hm : m' = m := by
              have hsub : y₂ - y₁ = m' * (x₂ - x₁) := by rw [h1, h2]; ring
              dsimp only [m]
              rw [hsub, mul_div_cancel_right₀ _ hdx]
            have hb : b' = b := by
              dsimp only [b]; rw [← hm, h1]; ring
            rw [hm, hb]
          · simp only [pgInc] at h1 h2
            exact (hx (h1.trans h2.symm)).elim
          · simp only [pgInc] at h1
    | inr vinf =>
      cases vinf with
      | inl s =>
        refine ⟨Sum.inl (s, y₁ - s * x₁), ⟨by simp only [pgInc]; ring, rfl⟩, ?_⟩
        rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
        · simp only [pgInc] at h1 h2
          subst h2
          congr 1; ext
          · rfl
          · rw [h1]; ring
        · simp only [pgInc] at h2
        · simp only [pgInc] at h1
      | inr u0 =>
        cases u0
        refine ⟨Sum.inr (Sum.inl x₁), ⟨rfl, trivial⟩, ?_⟩
        rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
        · simp only [pgInc] at h2
        · simp only [pgInc] at h1; rw [h1]
        · simp only [pgInc] at h1
  | inr uinf =>
    cases uinf with
    | inl s₁ =>
      cases v with
      | inl p2 =>
        rcases p2 with ⟨x₂, y₂⟩
        refine ⟨Sum.inl (s₁, y₂ - s₁ * x₂), ⟨rfl, by simp only [pgInc]; ring⟩, ?_⟩
        rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
        · simp only [pgInc] at h1 h2
          subst h1
          congr 1; ext
          · rfl
          · rw [h2]; ring
        · simp only [pgInc] at h1
        · simp only [pgInc] at h2
      | inr vinf =>
        cases vinf with
        | inl s₂ =>
          have hs : s₁ ≠ s₂ := fun h => huv (by rw [h])
          refine ⟨Sum.inr (Sum.inr ()), ⟨trivial, trivial⟩, ?_⟩
          rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
          · simp only [pgInc] at h1 h2
            exact (hs (h1.trans h2.symm)).elim
          · simp only [pgInc] at h1
          · rfl
        | inr u0 =>
          cases u0
          refine ⟨Sum.inr (Sum.inr ()), ⟨trivial, trivial⟩, ?_⟩
          rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
          · simp only [pgInc] at h2
          · simp only [pgInc] at h1
          · rfl
    | inr u0 =>
      cases u0
      cases v with
      | inl p2 =>
        rcases p2 with ⟨x₂, y₂⟩
        refine ⟨Sum.inr (Sum.inl x₂), ⟨trivial, rfl⟩, ?_⟩
        rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
        · simp only [pgInc] at h1
        · simp only [pgInc] at h2; rw [h2]
        · simp only [pgInc] at h2
      | inr vinf =>
        cases vinf with
        | inl s₂ =>
          refine ⟨Sum.inr (Sum.inr ()), ⟨trivial, trivial⟩, ?_⟩
          rintro (⟨m', b'⟩ | c | ⟨⟩) ⟨h1, h2⟩
          · simp only [pgInc] at h1
          · simp only [pgInc] at h2
          · rfl
        | inr u1 =>
          cases u1
          exact (huv rfl).elim

/-! ### 3. Alon's Truncated-Lines Pairwise Balanced Design -/

/-- Given any prime `p`, any `n ≥ p^2 + p + 1`, and any size assignment `sz : PGLine p → ℕ`
    with `3 ≤ sz ℓ ≤ p + 1` for every line `ℓ`, there exists a block-compatible sequence `xs`
    for `n` whose multiset of entries `≥ 3` equals `Finset.univ.val.map sz`. -/
lemma exists_blockCompatible_of_line_sizes (p n : ℕ) [Fact p.Prime]
    (hn : p ^ 2 + p + 1 ≤ n)
    (sz : PGLine p → ℕ) (hsz : ∀ ℓ, 3 ≤ sz ℓ ∧ sz ℓ ≤ p + 1) :
    ∃ xs : List ℕ, IsBlockCompatible n xs ∧
      Multiset.ofList (xs.filter (fun x => decide (3 ≤ x))) =
        Finset.univ.val.map sz := by
  classical
  -- Embed `PGPoint p` into `Fin n`.
  have hcard_le : Fintype.card (PGPoint p) ≤ Fintype.card (Fin n) := by
    rw [card_PGPoint, Fintype.card_fin]
    exact hn
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  -- Choose a subset `X ℓ ⊆ (pgLineFinset p ℓ).map emb` of size `sz ℓ`.
  have hX_ex : ∀ ℓ : PGLine p, ∃ s : Finset (Fin n),
      s ⊆ (pgLineFinset p ℓ).map emb ∧ s.card = sz ℓ := by
    intro ℓ
    apply Finset.exists_subset_card_eq
    rw [Finset.card_map, card_pgLineFinset]
    exact (hsz ℓ).2
  choose X hX_sub hX_card using hX_ex
  -- Collect all uncovered ordered pairs `(u, v)` with `u < v`.
  let E_rem : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun uv => uv.1 < uv.2 ∧ ∀ ℓ : PGLine p, ¬ (uv.1 ∈ X ℓ ∧ uv.2 ∈ X ℓ)
  -- Index type of all blocks: lines plus uncovered pairs.
  let BIdx := PGLine p ⊕ {uv : Fin n × Fin n // uv ∈ E_rem}
  let eIdx : BIdx ≃ Fin (Fintype.card BIdx) := Fintype.equivFin BIdx
  let blockOf : BIdx → Finset (Fin n)
    | Sum.inl ℓ => X ℓ
    | Sum.inr ⟨uv, _⟩ => {uv.1, uv.2}
  have hcard_ge2 : ∀ b : BIdx, 2 ≤ (blockOf b).card := by
    rintro (ℓ | ⟨⟨u, v⟩, huv⟩)
    · dsimp only [blockOf]; rw [hX_card ℓ]; have := (hsz ℓ).1; omega
    · dsimp only [blockOf]
      have hlt : u < v := (Finset.mem_filter.mp huv).2.1
      rw [Finset.card_pair (ne_of_lt hlt)]
  -- Uniqueness of the covering block for every distinct pair `u ≠ v`.
  have huniq : ∀ ⦃u v : Fin n⦄, u ≠ v → ∃! b : BIdx, u ∈ blockOf b ∧ v ∈ blockOf b := by
    intro u v huv
    -- Helper: two lines cannot both contain `u` and `v`.
    have hline_uniq : ∀ ℓ₁ ℓ₂ : PGLine p,
        (u ∈ X ℓ₁ ∧ v ∈ X ℓ₁) → (u ∈ X ℓ₂ ∧ v ∈ X ℓ₂) → ℓ₁ = ℓ₂ := by
      intro ℓ₁ ℓ₂ ⟨hu1, hv1⟩ ⟨hu2, hv2⟩
      obtain ⟨pu, hpu1, hpu_eq⟩ := Finset.mem_map.mp (hX_sub ℓ₁ hu1)
      obtain ⟨pv, hpv1, hpv_eq⟩ := Finset.mem_map.mp (hX_sub ℓ₁ hv1)
      have hpuv : pu ≠ pv := fun h => huv (by rw [← hpu_eq, ← hpv_eq, h])
      obtain ⟨pu', hpu2, hpu'_eq⟩ := Finset.mem_map.mp (hX_sub ℓ₂ hu2)
      obtain ⟨pv', hpv2, hpv'_eq⟩ := Finset.mem_map.mp (hX_sub ℓ₂ hv2)
      have hpu_eq' : pu' = pu := emb.injective (hpu'_eq.trans hpu_eq.symm)
      have hpv_eq' : pv' = pv := emb.injective (hpv'_eq.trans hpv_eq.symm)
      subst hpu_eq'; subst hpv_eq'
      obtain ⟨ℓ₀, _, hℓ₀_uniq⟩ := pg_unique_line p hpuv
      exact (hℓ₀_uniq ℓ₁ ⟨hpu1, hpv1⟩).trans (hℓ₀_uniq ℓ₂ ⟨hpu2, hpv2⟩).symm
    by_cases hcov : ∃ ℓ : PGLine p, u ∈ X ℓ ∧ v ∈ X ℓ
    · obtain ⟨ℓ, hℓu, hℓv⟩ := hcov
      refine ⟨Sum.inl ℓ, ⟨hℓu, hℓv⟩, ?_⟩
      rintro (ℓ' | ⟨⟨a, b⟩, hab⟩) ⟨hu', hv'⟩
      · exact congrArg Sum.inl (hline_uniq ℓ' ℓ ⟨hu', hv'⟩ ⟨hℓu, hℓv⟩)
      · dsimp only [blockOf] at hu' hv'
        have hab_uncov := (Finset.mem_filter.mp hab).2.2 ℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact (huv rfl).elim
        · exact (hab_uncov ⟨hℓu, hℓv⟩).elim
        · exact (hab_uncov ⟨hℓv, hℓu⟩).elim
        · exact (huv rfl).elim
    · push Not at hcov
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hmem : (u, v) ∈ E_rem := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hlt, fun ℓ ⟨h1, h2⟩ => hcov ℓ h1 h2⟩
        refine ⟨Sum.inr ⟨(u, v), hmem⟩, ⟨by simp [blockOf], by simp [blockOf]⟩, ?_⟩
        rintro (ℓ' | ⟨⟨a, b⟩, hab⟩) ⟨hu', hv'⟩
        · exact (hcov ℓ' hu' hv').elim
        · dsimp only [blockOf] at hu' hv'
          have hab_lt : a < b := (Finset.mem_filter.mp hab).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
          have heq : (a, b) = (u, v) := by
            rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact (huv rfl).elim
            · rfl
            · exact (lt_asymm hlt hab_lt).elim
            · exact (huv rfl).elim
          congr 1
          exact Subtype.ext heq
      · have hmem : (v, u) ∈ E_rem := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hgt, fun ℓ ⟨h1, h2⟩ => hcov ℓ h2 h1⟩
        refine ⟨Sum.inr ⟨(v, u), hmem⟩, ⟨by simp [blockOf], by simp [blockOf]⟩, ?_⟩
        rintro (ℓ' | ⟨⟨a, b⟩, hab⟩) ⟨hu', hv'⟩
        · exact (hcov ℓ' hu' hv').elim
        · dsimp only [blockOf] at hu' hv'
          have hab_lt : a < b := (Finset.mem_filter.mp hab).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
          have heq : (a, b) = (v, u) := by
            rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact (huv rfl).elim
            · exact (lt_asymm hgt hab_lt).elim
            · rfl
            · exact (huv rfl).elim
          congr 1
          exact Subtype.ext heq
  -- Package as a `PairwiseBalancedDesign n`.
  let D : PairwiseBalancedDesign n := {
    m := Fintype.card BIdx
    blocks := fun i => blockOf (eIdx.symm i)
    card_ge_two := fun i => hcard_ge2 (eIdx.symm i)
    unique_block := fun u v huv => by
      obtain ⟨b, hb, hb_uniq⟩ := huniq huv
      refine ⟨eIdx b, by simpa using hb, fun i hi => ?_⟩
      have hbi : eIdx.symm i = b := hb_uniq (eIdx.symm i) hi
      simpa [hbi] using (eIdx.apply_symm_apply i).symm
  }
  -- Sort the block sizes in non-increasing order.
  let rawSizes : List ℕ := List.ofFn fun i => (D.blocks i).card
  let xs : List ℕ := rawSizes.mergeSort (fun a b => decide (a ≥ b))
  have hperm : xs.Perm rawSizes := List.mergeSort_perm rawSizes (fun a b => decide (a ≥ b))
  have hsorted : xs.Pairwise (· ≥ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)
      rawSizes
    exact hp.imp (by intro a b h; simpa using h)
  have hxs_compat : IsBlockCompatible n xs := by
    refine ⟨hsorted, ?_, D, ?_⟩
    · intro x hx
      rw [hperm.mem_iff] at hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨D.card_ge_two i, by simpa using Finset.card_le_univ (D.blocks i)⟩
    · exact Quotient.sound hperm
  refine ⟨xs, hxs_compat, ?_⟩
  -- Compare the `≥ 3` filtered multisets.
  have hms_raw : Multiset.ofList rawSizes = Finset.univ.val.map (fun b : BIdx => (blockOf b).card) := by
    dsimp only [rawSizes, D]
    have h1 : Multiset.ofList (List.ofFn fun i : Fin (Fintype.card BIdx) => (blockOf (eIdx.symm i)).card) =
        Finset.univ.val.map (fun i : Fin (Fintype.card BIdx) => (blockOf (eIdx.symm i)).card) := by
      rw [← Fin.univ_val_map]
    rw [h1]
    have h2 : Finset.univ.val.map eIdx.symm = (Finset.univ : Finset BIdx).val := by
      have heq : Finset.univ.map eIdx.symm.toEmbedding = (Finset.univ : Finset BIdx) := by
        ext b
        simp
      have hval := congrArg Finset.val heq
      rw [← hval]
      simp
    rw [← h2, Multiset.map_map]
    rfl
  have hms_xs : Multiset.ofList xs = Finset.univ.val.map (fun b : BIdx => (blockOf b).card) :=
    (Quotient.sound hperm).trans hms_raw
  have hfilt : Multiset.ofList (xs.filter (fun x => decide (3 ≤ x))) =
      (Multiset.ofList xs).filter (fun x => 3 ≤ x) := by
    simp [Multiset.filter_coe]
  rw [hfilt, hms_xs]
  -- Split `Finset.univ : Finset BIdx` into `Sum.inl` (lines, sizes `≥ 3`) and `Sum.inr` (size `2`).
  have huniv_sum : (Finset.univ : Finset BIdx).val =
      (Finset.univ : Finset (PGLine p)).val.map Sum.inl +
      (Finset.univ : Finset {uv : Fin n × Fin n // uv ∈ E_rem}).val.map Sum.inr := by
    have hdisj : Disjoint
        ((Finset.univ : Finset (PGLine p)).map Function.Embedding.inl)
        ((Finset.univ : Finset {uv : Fin n × Fin n // uv ∈ E_rem}).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      simp
    have hu : (Finset.univ : Finset BIdx) =
        ((Finset.univ : Finset (PGLine p)).map Function.Embedding.inl).disjUnion
          ((Finset.univ : Finset {uv : Fin n × Fin n // uv ∈ E_rem}).map Function.Embedding.inr)
          hdisj := by
      ext x
      rw [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
      cases x with
      | inl ℓ =>
        simp only [Finset.mem_univ, true_iff, true_and]
        exact Or.inl ⟨ℓ, rfl⟩
      | inr uv =>
        simp only [Finset.mem_univ, true_iff, true_and]
        exact Or.inr ⟨uv, rfl⟩
    rw [hu]
    rfl
  rw [huniv_sum, Multiset.map_add, Multiset.filter_add, Multiset.map_map, Multiset.map_map]
  have hleft : (Multiset.map ((fun b : BIdx => (blockOf b).card) ∘ Sum.inl)
      (Finset.univ : Finset (PGLine p)).val).filter (fun x => 3 ≤ x) =
      Finset.univ.val.map sz := by
    have heq_fn : ((fun b : BIdx => (blockOf b).card) ∘ Sum.inl) = sz := by
      funext ℓ; exact hX_card ℓ
    rw [heq_fn, Multiset.filter_eq_self.mpr]
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨ℓ, _, rfl⟩
    exact (hsz ℓ).1
  have hright : (Multiset.map ((fun b : BIdx => (blockOf b).card) ∘ Sum.inr)
      (Finset.univ : Finset {uv : Fin n × Fin n // uv ∈ E_rem}).val).filter (fun x => 3 ≤ x) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rcases Multiset.mem_filter.mp hx with ⟨hx', h3⟩
    rcases Multiset.mem_map.mp hx' with ⟨⟨⟨u, v⟩, huv⟩, _, rfl⟩
    have hlt : u < v := (Finset.mem_filter.mp huv).2.1
    have hc : (blockOf (Sum.inr ⟨(u, v), huv⟩)).card = 2 := by
      dsimp only [blockOf]
      exact Finset.card_pair (ne_of_lt hlt)
    dsimp only [Function.comp_apply] at h3
    omega
  rw [hleft, hright, add_zero]

/-! ### 4. Finiteness of `blockCompatibleSet n` -/

/-- In any PBD on `Fin n`, every block of size `≥ 2` is non-empty and the sum of `choose |Aᵢ| 2`
    is at most `n^2` (in fact equals `choose n 2`), hence `m ≤ n.choose 2`. -/
lemma pbd_block_count_le (n : ℕ) (D : PairwiseBalancedDesign n) : D.m ≤ n * n := by
  classical
  -- Each block `i` has `|blocks i| ≥ 2`, so we can pick a distinct pair `(u i, v i)` in `blocks i`.
  have hpair : ∀ i : Fin D.m, ∃ uv : Fin n × Fin n,
      uv.1 ≠ uv.2 ∧ uv.1 ∈ D.blocks i ∧ uv.2 ∈ D.blocks i := by
    intro i
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) (D.card_ge_two i))
    exact ⟨(u, v), huv, hu, hv⟩
  choose f hf_ne hf1 hf2 using hpair
  have hinj : Function.Injective f := by
    intro i j hij
    have hu : (f i).1 ∈ D.blocks j := by rw [hij]; exact hf1 j
    have hv : (f i).2 ∈ D.blocks j := by rw [hij]; exact hf2 j
    obtain ⟨k, _, hk⟩ := D.unique_block (hf_ne i)
    exact (hk i ⟨hf1 i, hf2 i⟩).trans (hk j ⟨hu, hv⟩).symm
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, Fintype.card_fin] using hcard

lemma blockCompatibleSet_finite (n : ℕ) : (blockCompatibleSet n).Finite := by
  -- Every block-compatible list has length `≤ n * n` and entries `≤ n`.
  have hsub : blockCompatibleSet n ⊆
      (Finset.range (n * n + 1)).biUnion (fun len =>
        (Fintype.piFinset fun _ : Fin len => Finset.range (n + 1)).image
          (fun g => List.ofFn g)) := by
    intro xs hxs
    rcases hxs with ⟨_, hbounds, D, hms⟩
    have hlen : xs.length ≤ n * n := by
      have hcard_ms := congrArg Multiset.card hms
      simp only [Multiset.coe_card, List.length_ofFn] at hcard_ms
      rw [hcard_ms]
      exact pbd_block_count_le n D
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨xs.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i => xs.get i, ?_, List.ofFn_get xs⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hmem : xs.get i ∈ xs := List.get_mem xs i
    have := (hbounds _ hmem).2
    omega
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-! ### 5. Stars-and-Bars Lower Bound via `PG(2, 𝔽_p)` -/

/-- Elementary binomial lower bound: `p ^ r ≤ Nat.choose (n₀ + r) r` whenever `p * r ≤ n₀`. -/
lemma pow_le_choose_add (p n₀ r : ℕ) (h : p * r ≤ n₀) :
    p ^ r ≤ Nat.choose (n₀ + r) r := by
  have hprod : p ^ r * r.factorial ≤ (n₀ + r).descFactorial r := by
    have h1 : (n₀ + r).descFactorial r = ∏ j ∈ Finset.range r, (n₀ + r - j) :=
      Nat.descFactorial_eq_prod_range (n₀ + r) r
    have h2 : r.factorial = ∏ j ∈ Finset.range r, (r - j) := by
      clear h h1
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [← ih, mul_comm]
    have h3 : p ^ r = ∏ _j ∈ Finset.range r, p := by simp
    rw [h1, h2, h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj => ?_
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hpr : p * (r - j) ≤ p * r := Nat.mul_le_mul_left p (Nat.sub_le r j)
    omega
  have hch := Nat.descFactorial_eq_factorial_mul_choose (n₀ + r) r
  have hpos : 0 < r.factorial := Nat.factorial_pos r
  have hle : p ^ r * r.factorial ≤ Nat.choose (n₀ + r) r * r.factorial := by
    rw [mul_comm (Nat.choose _ _), ← hch]
    exact hprod
  exact Nat.le_of_mul_le_mul_right hle hpos

/-- For any prime `p ≥ 3` and any `n ≥ p^2 + p + 1`, there are at least
    `Nat.choose ((p^2 + p + 1) + (p - 2)) (p - 2)` block-compatible sequences for `n`. -/
lemma choose_le_ncard_blockCompatible (p n : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hn : p ^ 2 + p + 1 ≤ n) :
    Nat.choose ((p ^ 2 + p + 1) + (p - 2)) (p - 2) ≤ (blockCompatibleSet n).ncard := by
  classical
  set n₀ := p ^ 2 + p + 1
  set r := p - 2
  let eLine : PGLine p ≃ Fin n₀ := Fintype.equivFinOfCardEq (card_PGLine p)
  -- Stars-and-bars domain: subsets `T ⊆ range (n₀ + r)` of cardinality `r`.
  let Dom : Finset (Finset ℕ) := Finset.powersetCard r (Finset.range (n₀ + r))
  -- For each `T ∈ Dom`, construct a monotone tuple `val T : Fin n₀ → ℕ` in `[3, p + 1]`.
  let stars (T : Finset ℕ) : Finset ℕ := Finset.range (n₀ + r) \ T
  have hstars_card : ∀ T ∈ Dom, (stars T).card = n₀ := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hT_sub, hT_card⟩
    dsimp only [stars]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Finset.card_range, hT_card]
    omega
  -- Map `T : {T // T ∈ Dom}` to a block-compatible list `seq T`.
  have hseq_ex : ∀ T : {T // T ∈ Dom},
      ∃ xs : List ℕ, IsBlockCompatible n xs ∧
        Multiset.ofList (xs.filter (fun x => decide (3 ≤ x))) =
          Finset.univ.val.map (fun ℓ : PGLine p =>
            3 + (T.1.filter (· < (stars T.1).orderEmbOfFin (hstars_card T.1 T.2) (eLine ℓ))).card) := by
    intro T
    apply exists_blockCompatible_of_line_sizes p n hn
    intro ℓ
    constructor
    · omega
    · have hle : (T.1.filter (· < (stars T.1).orderEmbOfFin (hstars_card T.1 T.2) (eLine ℓ))).card ≤
          T.1.card := Finset.card_filter_le _ _
      have hTc : T.1.card = r := (Finset.mem_powersetCard.mp T.2).2
      omega
  choose seq hseq_compat hseq_filt using hseq_ex
  -- Key helper: `emb j = j + (T.filter (< emb j)).card`.
  have hemb_eq : ∀ (T : {T // T ∈ Dom}) (j : Fin n₀),
      ((stars T.1).orderEmbOfFin (hstars_card T.1 T.2) j : ℕ) =
        j.val + (T.1.filter (· < (stars T.1).orderEmbOfFin (hstars_card T.1 T.2) j)).card := by
    intro T j
    set emb := (stars T.1).orderEmbOfFin (hstars_card T.1 T.2)
    have hj_mem : emb j ∈ stars T.1 := Finset.orderEmbOfFin_mem (stars T.1) (hstars_card T.1 T.2) j
    have hj_lt : emb j < n₀ + r :=
      Finset.mem_range.mp (Finset.sdiff_subset hj_mem)
    -- Partition `range (emb j)` into `stars.filter (< emb j)` and `T.filter (< emb j)`.
    have hunion : Finset.range (emb j) =
        (stars T.1).filter (· < emb j) ∪ T.1.filter (· < emb j) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter, stars, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hxT : x ∈ T.1
        · exact Or.inr ⟨hxT, hx⟩
        · exact Or.inl ⟨⟨by omega, hxT⟩, hx⟩
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    have hdisj : Disjoint ((stars T.1).filter (· < emb j)) (T.1.filter (· < emb j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).1
      have h2 := (Finset.mem_filter.mp hx2).1
      exact (Finset.mem_sdiff.mp h1).2 h2
    -- Show `((stars T.1).filter (< emb j)).card = j.val`.
    have hcard_stars_lt : ((stars T.1).filter (· < emb j)).card = j.val := by
      have himg : (stars T.1).filter (· < emb j) =
          (Finset.univ.filter (fun i : Fin n₀ => i < j)).image (fun i => emb i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hx_s, hx_lt⟩
          have hx_ran : x ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]
            exact hx_s
          rcases hx_ran with ⟨i, rfl⟩
          exact ⟨i, emb.lt_iff_lt.mp hx_lt, rfl⟩
        · rintro ⟨i, hi_lt, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem (stars T.1) (hstars_card T.1 T.2) i,
            emb.lt_iff_lt.mpr hi_lt⟩
      rw [himg, Finset.card_image_of_injective _ emb.injective]
      have hfilt_fin : (Finset.univ.filter (fun i : Fin n₀ => i < j)).card = j.val := by
        have hbij : (Finset.univ.filter (fun i : Fin n₀ => i < j)).image Fin.val =
            Finset.range j.val := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, lt_trans hk j.isLt⟩, hk, rfl⟩
        rw [← Finset.card_range j.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
      exact hfilt_fin
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_range, Finset.card_union_of_disjoint hdisj, hcard_stars_lt] at hcard
    exact hcard
  -- Injectivity of `seq`.
  have hseq_inj : Function.Injective seq := by
    intro T₁ T₂ hEq
    -- Their `≥ 3` filtered multisets are equal.
    have hms_eq :
        Finset.univ.val.map (fun j : Fin n₀ =>
          3 + (T₁.1.filter (· < (stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) j)).card) =
        Finset.univ.val.map (fun j : Fin n₀ =>
          3 + (T₂.1.filter (· < (stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) j)).card) := by
      have h1 := hseq_filt T₁
      have h2 := hseq_filt T₂
      rw [hEq] at h1
      have hL : Finset.univ.val.map (fun ℓ : PGLine p =>
          3 + (T₁.1.filter (· < (stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) (eLine ℓ))).card) =
        Finset.univ.val.map (fun ℓ : PGLine p =>
          3 + (T₂.1.filter (· < (stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) (eLine ℓ))).card) :=
        h1.symm.trans h2
      have hmap_e : (Finset.univ : Finset (PGLine p)).val.map eLine = (Finset.univ : Finset (Fin n₀)).val := by
        have : Finset.univ.map eLine.toEmbedding = (Finset.univ : Finset (Fin n₀)) := by
          ext j; simp
        rw [← congrArg Finset.val this]
        simp
      rw [← hmap_e, Multiset.map_map, Multiset.map_map]
      exact hL
    -- Two monotone functions `Fin n₀ → ℕ` with equal multisets are equal.
    let f₁ : Fin n₀ → ℕ := fun j =>
      3 + (T₁.1.filter (· < (stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) j)).card
    let f₂ : Fin n₀ → ℕ := fun j =>
      3 + (T₂.1.filter (· < (stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) j)).card
    have hf₁_mono : Monotone f₁ := by
      intro i j hij
      apply Nat.add_le_add_left
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 ((stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) |>.monotone hij)⟩
    have hf₂_mono : Monotone f₂ := by
      intro i j hij
      apply Nat.add_le_add_left
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 ((stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) |>.monotone hij)⟩
    have hperm_fn : (List.ofFn f₁).Perm (List.ofFn f₂) := by
      apply Multiset.coe_eq_coe.mp
      have hl1 : Multiset.ofList (List.ofFn f₁) = Finset.univ.val.map f₁ := by
        rw [← Fin.univ_val_map]
      have hl2 : Multiset.ofList (List.ofFn f₂) = Finset.univ.val.map f₂ := by
        rw [← Fin.univ_val_map]
      exact hl1.trans (hms_eq.trans hl2.symm)
    have hpw₁ : (List.ofFn f₁).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hf₁_mono (Fin.mk_le_mk.mpr (le_of_lt hij))
    have hpw₂ : (List.ofFn f₂).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hf₂_mono (Fin.mk_le_mk.mpr (le_of_lt hij))
    have hlist_eq : List.ofFn f₁ = List.ofFn f₂ :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw₁ hpw₂ hperm_fn
    have hf_eq : ∀ j : Fin n₀, f₁ j = f₂ j :=
      congrFun (List.ofFn_inj.mp hlist_eq)
    -- Hence their star embeddings agree everywhere.
    have hstars_eq : stars T₁.1 = stars T₂.1 := by
      have hemb : ∀ j : Fin n₀,
          (stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) j =
          (stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) j := by
        intro j
        rw [hemb_eq T₁ j, hemb_eq T₂ j]
        have hfj := hf_eq j
        dsimp only [f₁, f₂] at hfj
        omega
      have hfn_eq : (stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2) =
          (stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2) :=
        DFunLike.ext _ _ hemb
      ext x
      have h1 : x ∈ stars T₁.1 ↔ x ∈ Set.range ((stars T₁.1).orderEmbOfFin (hstars_card T₁.1 T₁.2)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      have h2 : x ∈ stars T₂.1 ↔ x ∈ Set.range ((stars T₂.1).orderEmbOfFin (hstars_card T₂.1 T₂.2)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [h1, h2, hfn_eq]
    -- Recover `T₁ = T₂` from `range \ T₁ = range \ T₂`.
    apply Subtype.ext
    have hsub1 : T₁.1 ⊆ Finset.range (n₀ + r) := (Finset.mem_powersetCard.mp T₁.2).1
    have hsub2 : T₂.1 ⊆ Finset.range (n₀ + r) := (Finset.mem_powersetCard.mp T₂.2).1
    have h1 : T₁.1 = Finset.range (n₀ + r) \ stars T₁.1 := by
      dsimp only [stars]; rw [Finset.sdiff_sdiff_eq_self hsub1]
    have h2 : T₂.1 = Finset.range (n₀ + r) \ stars T₂.1 := by
      dsimp only [stars]; rw [Finset.sdiff_sdiff_eq_self hsub2]
    rw [h1, h2, hstars_eq]
  -- Transfer cardinality via `Set.ncard`.
  let img : Finset (List ℕ) := Finset.univ.image seq
  have himg_sub : (img : Set (List ℕ)) ⊆ blockCompatibleSet n := by
    intro xs hxs
    rw [Finset.mem_coe, Finset.mem_image] at hxs
    rcases hxs with ⟨T, _, rfl⟩
    exact hseq_compat T
  have hncard_le : img.card ≤ (blockCompatibleSet n).ncard := by
    rw [← Set.ncard_coe_finset img]
    exact Set.ncard_le_ncard himg_sub (blockCompatibleSet_finite n)
  have hcard_img : img.card = Nat.choose (n₀ + r) r := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_univ, Fintype.card_coe]
    dsimp only [Dom]
    rw [Finset.card_powersetCard, Finset.card_range]
  omega

/-! ### 6. Main Asymptotic Lower Bound (Noga Alon's Theorem / Erdős Problem #732) -/

/-- **Main Theorem (JSP-000600 / Erdős Problem #732, Noga Alon's Lower Bound):**
    There exists an absolute constant `c > 0` (explicitly `c = 1 / 24`) such that for all
    `n ≥ 10000`, the number of block-compatible sequences for `n` is at least
    `exp (c * √n * log n)`. -/
theorem erdos_732_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
        ((blockCompatibleSet n).ncard : ℝ) := by
  refine ⟨1 / 24, by norm_num, 10000, ?_⟩
  intro n hn
  set s := Nat.sqrt n
  have hs_ge : 100 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hs_sq_le : s * s ≤ n := Nat.sqrt_le n
  have hn_lt_succ_sq : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  set k := s / 4
  have hk_ge : 25 ≤ k := by omega
  -- Bertrand's postulate gives a prime `p` with `k < p ≤ 2 * k`.
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_ge26 : 26 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  -- Check `p^2 + p + 1 ≤ n`.
  have hpg_le_n : p ^ 2 + p + 1 ≤ n := by
    have h2k : 2 * k ≤ s / 2 := by omega
    have h1 : p ≤ s / 2 := le_trans hp_le h2k
    have h2 : p * p ≤ (s / 2) * (s / 2) := Nat.mul_le_mul h1 h1
    have h3 : 4 * ((s / 2) * (s / 2)) ≤ s * s := by
      have : 2 * (s / 2) ≤ s := by omega
      calc 4 * ((s / 2) * (s / 2)) = (2 * (s / 2)) * (2 * (s / 2)) := by ring
        _ ≤ s * s := Nat.mul_le_mul this this
    have h4 : p ^ 2 = p * p := sq p
    nlinarith
  -- Combinatorial lower bound `p ^ (p - 2) ≤ (blockCompatibleSet n).ncard`.
  have hcomb : p ^ (p - 2) ≤ (blockCompatibleSet n).ncard := by
    have h1 : p * (p - 2) ≤ p ^ 2 + p + 1 := by
      have hle : p * (p - 2) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 2)
      rw [sq]
      omega
    exact le_trans (pow_le_choose_add p (p ^ 2 + p + 1) (p - 2) h1)
      (choose_le_ncard_blockCompatible p n hp3 hpg_le_n)
  -- Analytic step: `exp ((1/24) * √n * log n) ≤ p ^ (p - 2)`.
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by positivity
  -- First, `√n < 4 * p` (since `s + 1 ≤ 4 * (k + 1) ≤ 4 * p`).
  have hsqrt_lt_4p : Real.sqrt (n : ℝ) < 4 * (p : ℝ) := by
    have h4p_nat : s + 1 ≤ 4 * p := by omega
    have hsq_lt : (n : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hn_lt_succ_sq
    have hsqrt_lt_s1 : Real.sqrt (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hsq_lt
    have hs1_le_4p : ((s + 1 : ℕ) : ℝ) ≤ 4 * (p : ℝ) := by
      exact_mod_cast h4p_nat
    linarith
  -- Second, `(n : ℝ) < (p : ℝ) ^ 4` (since `√n < 4p` and `n ≥ 10000 > 256`).
  have hn_lt_p4 : (n : ℝ) < (p : ℝ) ^ 4 := by
    have hsq_le : (n : ℝ) ≤ (4 * (p : ℝ)) ^ 2 := by
      have h1 := le_of_lt hsqrt_lt_4p
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity)] at h2
      linarith
    have hp_real_ge : (26 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge26
    nlinarith [sq_nonneg ((p : ℝ) - 26)]
  -- Hence `log n ≤ 4 * log p`.
  have hlog_bound : Real.log (n : ℝ) ≤ 4 * Real.log (p : ℝ) := by
    have h := Real.log_le_log hn_pos_real (le_of_lt hn_lt_p4)
    rw [Real.log_pow] at h
    simpa using h
  -- Also `√n / 6 ≤ (p - 2 : ℝ)`.
  have hpm2_bound : Real.sqrt (n : ℝ) / 6 ≤ ((p - 2 : ℕ) : ℝ) := by
    have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]
      norm_num
    rw [hcast]
    have hp_real_ge : (26 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge26
    linarith
  -- Combine exponents.
  have hlog_p_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hexp_le : (1 / 24 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      ((p - 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    calc (1 / 24 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        = (Real.sqrt (n : ℝ) / 6) * (Real.log (n : ℝ) / 4) := by ring
      _ ≤ ((p - 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by
          apply mul_le_mul hpm2_bound (by linarith)
          · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have := Real.log_nonneg h1
            linarith
          · positivity
  have hpow_eq : Real.exp (((p - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) = ((p ^ (p - 2) : ℕ) : ℝ) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    push_cast
    rfl
  calc Real.exp ((1 / 24 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
      ≤ Real.exp (((p - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = ((p ^ (p - 2) : ℕ) : ℝ) := hpow_eq
    _ ≤ ((blockCompatibleSet n).ncard : ℝ) := by exact_mod_cast hcomb

/-! ### 7. Erdős's Matching Upper Bound (`≤ exp (8 * √n * log n)`) -/

/-- Any two distinct blocks of a PBD intersect in at most one point. -/
lemma pbd_card_inter_le_one (n : ℕ) (D : PairwiseBalancedDesign n)
    {i j : Fin D.m} (hij : i ≠ j) : (D.blocks i ∩ D.blocks j).card ≤ 1 := by
  by_contra h
  have hgt : 1 < (D.blocks i ∩ D.blocks j).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at hu hv
  obtain ⟨k, _, hk⟩ := D.unique_block huv
  exact hij ((hk i ⟨hu.1, hv.1⟩).trans (hk j ⟨hu.2, hv.2⟩).symm)

/-- Bonferroni union bound for pairwise-at-most-1-intersecting families of finite sets. -/
lemma sum_card_le_card_biUnion_add_choose {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (J : Finset ι) (A : ι → Finset α)
    (hinter : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (A i ∩ A j).card ≤ 1) :
    ∑ i ∈ J, (A i).card ≤ (J.biUnion A).card + J.card.choose 2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hinter_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ 1 :=
      fun i hi j hj hij => hinter i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ih' := ih hinter_s
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha,
      Nat.choose_succ_succ, Nat.choose_one_right]
    have hunion := Finset.card_union_add_card_inter (A a) (s.biUnion A)
    have hcap : (A a ∩ s.biUnion A).card ≤ s.card := by
      have hsub : A a ∩ s.biUnion A ⊆ s.biUnion (fun b => A a ∩ A b) := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_biUnion] at hx
        rcases hx with ⟨hxa, ⟨b, hbs, hxb⟩⟩
        rw [Finset.mem_biUnion]
        exact ⟨b, hbs, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
      calc (A a ∩ s.biUnion A).card
          ≤ (s.biUnion (fun b => A a ∩ A b)).card := Finset.card_le_card hsub
        _ ≤ ∑ b ∈ s, (A a ∩ A b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ s, 1 := Finset.sum_le_sum fun b hb =>
            hinter a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
              (fun h => ha (h ▸ hb))
        _ = s.card := by simp
    have hch2 : s.card.choose (Nat.succ 1) = s.card.choose 2 := rfl
    rw [hch2]
    omega

/-- In any PBD on `Fin n`, at most `Nat.sqrt n` blocks have size strictly greater than
    `2 * Nat.sqrt n`. -/
lemma pbd_large_blocks_le_sqrt (n : ℕ) (D : PairwiseBalancedDesign n) :
    (Finset.univ.filter fun i : Fin D.m => 2 * Nat.sqrt n < (D.blocks i).card).card ≤
      Nat.sqrt n := by
  classical
  set s := Nat.sqrt n
  set big := Finset.univ.filter fun i : Fin D.m => 2 * s < (D.blocks i).card
  by_contra hlt
  have hge : s + 1 ≤ big.card := by omega
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hge
  have hbonf := sum_card_le_card_biUnion_add_choose J D.blocks
    (fun i _ j _ hij => pbd_card_inter_le_one n D hij)
  have hsum_ge : (s + 1) * (2 * s + 1) ≤ ∑ i ∈ J, (D.blocks i).card := by
    calc (s + 1) * (2 * s + 1)
        = ∑ _i ∈ J, (2 * s + 1) := by simp [hJ_card]
      _ ≤ ∑ i ∈ J, (D.blocks i).card := by
          apply Finset.sum_le_sum
          intro i hi
          have hmem := (Finset.mem_filter.mp (hJ_sub hi)).2
          omega
  have hunion_le : (J.biUnion D.blocks).card ≤ n := by
    simpa using Finset.card_le_univ (J.biUnion D.blocks)
  have hch_eq : 2 * J.card.choose 2 = (s + 1) * s := by
    rw [hJ_card, Nat.choose_two_right]
    have heven : 2 ∣ (s + 1) * s := Nat.even_mul_pred_self (s + 1) |>.two_dvd
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
  have hn_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  nlinarith

/-- Helper: a non-increasing list splits as `filter (· > t) ++ filter (· ≤ t)`. -/
lemma pairwise_ge_split (xs : List ℕ) (hxs : xs.Pairwise (· ≥ ·)) (t : ℕ) :
    xs = xs.filter (fun x => decide (t < x)) ++ xs.filter (fun x => decide (x ≤ t)) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hxs with ⟨ha, htl⟩
    have ih' := ih htl
    by_cases h : t < a
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (by omega : ¬ a ≤ t)]
      simpa using congrArg (a :: ·) ih'
    · have hle : a ≤ t := by omega
      have htl_nil : tl.filter (fun x => decide (t < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hxa : a ≥ x := ha x hx
        simp only [decide_eq_true_eq]
        omega
      have htl_all : tl.filter (fun x => decide (x ≤ t)) = tl := by
        rw [List.filter_eq_self]
        intro x hx
        have hxa : a ≥ x := ha x hx
        simp only [decide_eq_true_eq]
        omega
      simp [h, hle, htl_nil, htl_all]

/-- Helper: two non-increasing lists with equal counts for every value are equal. -/
lemma pairwise_ge_eq_of_count_eq {xs ys : List ℕ}
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·))
    (hcnt : ∀ v, xs.count v = ys.count v) : xs = ys := by
  have hperm : xs.Perm ys := List.perm_iff_count.mpr hcnt
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hx hy hperm

/-- **Erdős's Matching Upper Bound (JSP-000600 / Erdős Problem #732):**
    There exists an absolute constant `C > 0` (explicitly `C = 8`) such that for all `n ≥ 16`,
    the number of block-compatible sequences for `n` is at most `exp (C * √n * log n)`. -/
theorem erdos_732_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((blockCompatibleSet n).ncard : ℝ) ≤
        Real.exp (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  classical
  refine ⟨8, by norm_num, 16, ?_⟩
  intro n hn
  set s := Nat.sqrt n
  have hs_ge4 : 4 ≤ s := by
    rw [Nat.le_sqrt]; omega
  -- Define the encoding of any `xs ∈ blockCompatibleSet n` into `(smallCounts, largeList)`:
  -- `smallCounts : Fin (2 * s + 1) → Fin (n * n + 1)` counts occurrences of each size `≤ 2s`,
  -- `largeList : Σ k : Fin (s + 1), Fin k.val → Fin (n + 1)` records the `≤ s` sizes `> 2s`.
  let SmallType := Fin (2 * s + 1) → Fin (n * n + 1)
  let LargeType := Σ k : Fin (s + 1), Fin k.val → Fin (n + 1)
  have henc_ex : ∀ xs : {xs : List ℕ // xs ∈ blockCompatibleSet n},
      ∃ p : SmallType × LargeType,
        (∀ v : Fin (2 * s + 1), (p.1 v).val = (xs.1.filter (fun x => decide (x ≤ 2 * s))).count v.val) ∧
        List.ofFn (fun i => (p.2.2 i).val) = xs.1.filter (fun x => decide (2 * s < x)) := by
    intro xs
    rcases xs.2 with ⟨_, hbounds, D, hms⟩
    have hlen : xs.1.length ≤ n * n := by
      have hc := congrArg Multiset.card hms
      simp only [Multiset.coe_card, List.length_ofFn] at hc
      rw [hc]
      exact pbd_block_count_le n D
    let sm := xs.1.filter (fun x => decide (x ≤ 2 * s))
    let lg := xs.1.filter (fun x => decide (2 * s < x))
    have hlg_len : lg.length ≤ s := by
      have hfilt_ms : Multiset.ofList lg =
          (Multiset.ofList (List.ofFn fun i : Fin D.m => (D.blocks i).card)).filter (2 * s < ·) := by
        dsimp only [lg]
        rw [← hms]
        simp [Multiset.filter_coe]
      have hcard_lg : lg.length =
          ((Finset.univ : Finset (Fin D.m)).filter fun i => 2 * s < (D.blocks i).card).card := by
        have h1 := congrArg Multiset.card hfilt_ms
        simp only [Multiset.coe_card] at h1
        rw [h1]
        have h2 : Multiset.ofList (List.ofFn fun i : Fin D.m => (D.blocks i).card) =
            (Finset.univ : Finset (Fin D.m)).val.map (fun i => (D.blocks i).card) := by
          rw [← Fin.univ_val_map]
        rw [h2, Multiset.filter_map, Multiset.card_map]
        rfl
      rw [hcard_lg]
      exact pbd_large_blocks_le_sqrt n D
    refine ⟨(fun v => ⟨sm.count v.val, by
      have h1 : sm.count v.val ≤ sm.length := List.count_le_length
      have h2 : sm.length ≤ xs.1.length := List.length_filter_le _ _
      omega⟩,
      ⟨⟨lg.length, by omega⟩, fun i => ⟨lg.get i, by
        have hmem : lg.get i ∈ xs.1 := (List.mem_filter.mp (List.get_mem lg i)).1
        have := (hbounds _ hmem).2
        omega⟩⟩), ?_, ?_⟩
    · intro v; rfl
    · simp only [List.ofFn_get]; rfl
  choose enc henc_sm henc_lg using henc_ex
  have henc_inj : Function.Injective enc := by
    intro xs₁ xs₂ hEq
    apply Subtype.ext
    have hpw₁ := xs₁.2.1
    have hpw₂ := xs₂.2.1
    rw [pairwise_ge_split xs₁.1 hpw₁ (2 * s), pairwise_ge_split xs₂.1 hpw₂ (2 * s)]
    have hlg_eq : xs₁.1.filter (fun x => decide (2 * s < x)) =
        xs₂.1.filter (fun x => decide (2 * s < x)) := by
      rw [← henc_lg xs₁, ← henc_lg xs₂, hEq]
    have hsm_eq : xs₁.1.filter (fun x => decide (x ≤ 2 * s)) =
        xs₂.1.filter (fun x => decide (x ≤ 2 * s)) := by
      apply pairwise_ge_eq_of_count_eq (hpw₁.filter _) (hpw₂.filter _)
      intro v
      by_cases hv : v ≤ 2 * s
      · have h1 := henc_sm xs₁ ⟨v, by omega⟩
        have h2 := henc_sm xs₂ ⟨v, by omega⟩
        rw [hEq] at h1
        exact h1.symm.trans h2
      · have hc1 : (xs₁.1.filter (fun x => decide (x ≤ 2 * s))).count v = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have := (List.mem_filter.mp hmem).2
          simp only [decide_eq_true_eq] at this
          omega
        have hc2 : (xs₂.1.filter (fun x => decide (x ≤ 2 * s))).count v = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have := (List.mem_filter.mp hmem).2
          simp only [decide_eq_true_eq] at this
          omega
        rw [hc1, hc2]
    rw [hlg_eq, hsm_eq]
  -- Bound `ncard` by `Fintype.card (SmallType × LargeType)`.
  have hfin := blockCompatibleSet_finite n
  let : Fintype {xs : List ℕ // xs ∈ blockCompatibleSet n} := hfin.fintype
  have hncard_le_card : (blockCompatibleSet n).ncard ≤ Fintype.card (SmallType × LargeType) := by
    rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
    have h2 : hfin.toFinset.card = Fintype.card {xs : List ℕ // xs ∈ blockCompatibleSet n} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => hfin.mem_toFinset)
    rw [h2]
    exact Fintype.card_le_of_injective enc henc_inj
  -- Explicit numeric bound on `Fintype.card (SmallType × LargeType)`.
  have hsmall_card : Fintype.card SmallType = (n * n + 1) ^ (2 * s + 1) := by
    simp [SmallType]
  have hlarge_card : Fintype.card LargeType ≤ (s + 1) * (n + 1) ^ s := by
    simp only [LargeType, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
    calc ∑ k : Fin (s + 1), (n + 1) ^ k.val
        ≤ ∑ _k : Fin (s + 1), (n + 1) ^ s := by
          apply Finset.sum_le_sum
          intro k _
          exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ k.isLt)
      _ = (s + 1) * (n + 1) ^ s := by simp
  have htot_nat : (blockCompatibleSet n).ncard ≤ (n * n) ^ (4 * s) := by
    have h1 : Fintype.card (SmallType × LargeType) ≤
        (n * n + 1) ^ (2 * s + 1) * ((s + 1) * (n + 1) ^ s) := by
      rw [Fintype.card_prod, hsmall_card]
      exact Nat.mul_le_mul_left _ hlarge_card
    have h2 : n * n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have h3 : (n * n + 1) ^ (2 * s + 1) ≤ (n + 1) ^ (4 * s + 2) := by
      calc (n * n + 1) ^ (2 * s + 1)
          ≤ ((n + 1) ^ 2) ^ (2 * s + 1) := Nat.pow_le_pow_left h2 _
        _ = (n + 1) ^ (2 * (2 * s + 1)) := by rw [← pow_mul]
        _ = (n + 1) ^ (4 * s + 2) := by ring_nf
    have hs_le_n : s + 1 ≤ n + 1 := by
      have : s ≤ n := Nat.sqrt_le_self n
      omega
    have h4 : (s + 1) * (n + 1) ^ s ≤ (n + 1) ^ (s + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hs_le_n
    have h5 : (n + 1) ^ (4 * s + 2) * (n + 1) ^ (s + 1) = (n + 1) ^ (5 * s + 3) := by
      rw [← pow_add]; ring_nf
    have h6 : (n + 1) ^ (5 * s + 3) ≤ (n * n) ^ (4 * s) := by
      -- Since `n ≥ 16`, `(n + 1)^3 ≤ n^4 = (n*n)^2`, and `5s + 3 ≤ 6s`, so `(n+1)^(6s) ≤ (n*n)^(4s)`!
      have hexp : 5 * s + 3 ≤ 6 * s := by omega
      have hbase : (n + 1) ^ 3 ≤ (n * n) ^ 2 := by nlinarith
      calc (n + 1) ^ (5 * s + 3)
          ≤ (n + 1) ^ (6 * s) := Nat.pow_le_pow_right (by omega) hexp
        _ = ((n + 1) ^ 3) ^ (2 * s) := by rw [← pow_mul]; ring_nf
        _ ≤ ((n * n) ^ 2) ^ (2 * s) := Nat.pow_le_pow_left hbase _
        _ = (n * n) ^ (4 * s) := by rw [← pow_mul]; ring_nf
    exact le_trans hncard_le_card (le_trans h1 (le_trans (Nat.mul_le_mul h3 h4) (by rw [h5]; exact h6)))
  -- Convert `(n * n) ^ (4 * s) = n ^ (8 * s) ≤ exp (8 * √n * log n)`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : s * s ≤ n := Nat.sqrt_le n
    rw [sq]
    exact_mod_cast hsq
  have hpow_eq : (((n * n) ^ (4 * s) : ℕ) : ℝ) = Real.exp ((8 * (s : ℝ)) * Real.log (n : ℝ)) := by
    have hnat : (n * n) ^ (4 * s) = n ^ (8 * s) := by
      calc (n * n) ^ (4 * s) = (n ^ 2) ^ (4 * s) := by rw [sq]
        _ = n ^ (2 * (4 * s)) := by rw [← pow_mul]
        _ = n ^ (8 * s) := by ring_nf
    rw [hnat]
    have hcast : (8 * (s : ℝ)) = ((8 * s : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ← Real.log_pow, Real.exp_log (by positivity)]
    push_cast
    rfl
  calc ((blockCompatibleSet n).ncard : ℝ)
      ≤ (((n * n) ^ (4 * s) : ℕ) : ℝ) := by exact_mod_cast htot_nat
    _ = Real.exp ((8 * (s : ℝ)) * Real.log (n : ℝ)) := hpow_eq
    _ ≤ Real.exp (8 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith

end JSP000600
