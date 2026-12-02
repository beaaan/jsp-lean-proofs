import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# JSP-000614 (Erdős Problem #746): Hamilton Cycles in Random Graphs `G(n, m)`

**Original Problem ([ErRe66], [Er71, p. 98], Erdős Problem #746):**
Is it true that, almost surely, a random graph on `n` vertices with at least
`(1/2 + ε) * n * log n` edges is Hamiltonian?

**Resolution (Pósa [Po76], Korshunov [Ko77], Komlós–Szemerédi [KoSz83]):**
Yes. For every `ε > 0`, as `n → ∞`, a uniformly random graph `G ~ G(n, m)` on `n` vertices
with `m ≥ (1/2 + ε) * n * log n` edges is Hamiltonian with probability tending to `1`.

## Self-Contained Proof Overview
1. **Exact Finite `G(n, m)` Model & Monotonicity (`uniformGnmProb_mono_m`):**
   - Graphs on `Fin n` with `m` edges are identified with `m`-element subsets of
     `EdgeSet n := {e : Sym2 (Fin n) // ¬ e.IsDiag}` (cardinality `N = n.choose 2`).
   - Exact double counting of pairs `(E₁, E₂)` with `E₁ ⊆ E₂` proves that for any
     edge-monotone property (such as Hamiltonicity), `uniformGnmProb n m₁ P ≤ uniformGnmProb n m₂ P`
     whenever `m₁ ≤ m₂ ≤ N`. Thus it suffices to treat `m₀ = ⌈(1/2 + ε') n log n⌉`.
2. **Deterministic Pósa Rotation-Extension & Boosters (`posa_booster_bound`):**
   - For any connected non-Hamiltonian Pósa expander `G` on `Fin n` (meaning `|N_ext(S)| ≥ 2|S|`
     for all `1 ≤ |S| ≤ n/4`), repeated Pósa rotations of a maximum-length path preserve all
     edges of `P` whose endpoints lie outside the reachable endpoint set `EndSet`.
   - Hence every external neighbor of `EndSet` is a `P`-neighbor of `EndSet`, giving
     `|N_ext(EndSet)| ≤ 2 |EndSet| - 1`, forcing `|EndSet| > n / 4`.
   - Reversing each reachable path and applying Pósa's inequality a second time produces at least
     `n² / 32` distinct booster non-edges whose addition either strictly increases `maxPathLen G`
     or creates a Hamilton cycle.
3. **Exact Hypergeometric Expansion & Connectivity in `G(n, m₁)` (`prob_not_expander_le`):**
   - Split `m₀ = m₁ + m₂` with `m₁ = ⌈(1/2 + ε'/2) n log n⌉` and `m₂ = m₀ - m₁`.
   - Falling-factorial bounds in `G(n, m₁)` prove:
     (i) `Pr[δ(G₁) < 20] → 0`,
     (ii) `Pr[∃ U, 20 ≤ |U| ≤ 3 n / (log n)², e(U) ≥ 3 |U|] → 0`,
     (iii) `Pr[∃ S, n / (log n)² ≤ |S| ≤ n / 4, |N(S)| < 2 |S|] → 0`,
     (iv) `Pr[∃ C, n / 4 < |C| ≤ n / 2, e(C, V \ C) = 0] → 0`.
   - Together these imply `Pr[¬ IsPosaExpander G₁] → 0`.
4. **Exact Finite Sprinkling (`sprinkling_non_hamiltonian_bound` & `erdos_746`):**
   - Conditioning on any Pósa expander `E₁` of size `m₁`, count ordered sequences of `m₂`
     distinct edges from `E₁ᶜ`. Any non-Hamiltonian sequence hits at most `n - 1` boosters,
     and every non-hit step avoids at least `n² / 32` boosters out of `≤ N` available edges
     (shrinking available choices by at least `1 - 1/16 = 15/16`).
   - Summing over all hit sets of size `< n` yields failure probability
     `≤ ∑_{j < n} m₂.choose j * (15/16)^(m₂ - j) → 0`, completing the proof of `erdos_746`.
-/

namespace JSP000614

open Classical

/-! ### Part 1: Finite Graph Edge Model `G(n, m)` and Monotonicity -/

/-- The finite set of non-diagonal unordered pairs (potential edges) on `Fin n`. -/
abbrev EdgeSet (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Construct an element of `EdgeSet n` from two distinct vertices. -/
def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgeSet n :=
  ⟨s(u, v), by simp [Sym2.mk_isDiag_iff, h]⟩

lemma mkEdge_comm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    mkEdge h = mkEdge h.symm := by
  apply Subtype.ext
  exact Sym2.eq_swap

/-- Simple graph on `Fin n` determined by an edge subset `E : Finset (EdgeSet n)`. -/
def graphOfEdges (n : ℕ) (E : Finset (EdgeSet n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, mkEdge h ∈ E
  symm := ⟨fun _ _ ⟨h, hm⟩ => ⟨h.symm, mkEdge_comm h ▸ hm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The edge finset of a `SimpleGraph (Fin n)`: `e ∈ edgesOfG G ↔ e.1 ∈ G.edgeSet`. -/
noncomputable def edgesOfG {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (EdgeSet n) :=
  Finset.univ.filter (fun e => e.1 ∈ G.edgeSet)

lemma mem_edgesOfG_mkEdge {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : u ≠ v) :
    mkEdge h ∈ edgesOfG G ↔ G.Adj u v := by
  simp [edgesOfG, mkEdge]

lemma graphOfEdges_edgesOfG {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfEdges n (edgesOfG G) = G := by
  ext u v
  simp only [graphOfEdges, mem_edgesOfG_mkEdge]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩

lemma edgesOfG_graphOfEdges {n : ℕ} (E : Finset (EdgeSet n)) :
    edgesOfG (graphOfEdges n E) = E := by
  ext ⟨e, he⟩
  refine Sym2.ind (fun u v => ?_) e he
  intro huv
  have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using huv
  have hmk : (⟨s(u, v), huv⟩ : EdgeSet n) = mkEdge hne := Subtype.ext rfl
  rw [hmk, mem_edgesOfG_mkEdge]
  simp [graphOfEdges, hne]

/-- Cardinality of `EdgeSet n` equals `n.choose 2`. -/
lemma card_edgeSet (n : ℕ) : Fintype.card (EdgeSet n) = n.choose 2 := by
  have hbij : (Finset.univ : Finset (EdgeSet n)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro ⟨e, he⟩ _
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using huv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp [Sym2.toFinset_mk_eq, Finset.card_pair hne]⟩
    · intro ⟨x₁, hx₁⟩ hmem1 ⟨x₂, hx₂⟩ hmem2 hset
      clear hmem1 hmem2
      apply Subtype.ext
      dsimp only at hset ⊢
      revert hx₁ hx₂ hset
      refine Sym2.ind (fun a b => Sym2.ind (fun c d => ?_) x₂) x₁
      intro hab hcd hset
      have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab
      have hset' : ({a, b} : Finset (Fin n)) = {c, d} := by
        simpa [Sym2.toFinset_mk_eq] using hset
      have ha : a ∈ ({c, d} : Finset (Fin n)) := hset' ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin n)) := hset' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h1
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS.2
      exact ⟨mkEdge huv, Finset.mem_univ _, by simp [mkEdge, Sym2.toFinset_mk_eq]⟩
  rw [← Finset.card_univ, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A graph `G` on `Fin n` is Hamiltonian if `n ≥ 3` and there is a spanning cycle. -/
def IsHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ ∃ p : Fin n → Fin n, Function.Bijective p ∧
    ∀ i : Fin n, G.Adj (p i) (p ⟨(i.1 + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)

lemma isHamiltonian_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    (h : IsHamiltonian G₁) : IsHamiltonian G₂ :=
  ⟨h.1, let ⟨p, hbij, hadj⟩ := h.2; ⟨p, hbij, fun i => hle (hadj i)⟩⟩

/-- Exact uniform probability in `G(n, m)` over all `m`-edge graphs on `Fin n`. -/
noncomputable def uniformGnmProb (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
      (fun E => P (graphOfEdges n E))).card / ((Nat.choose (Nat.choose n 2) m : ℕ) : ℝ)

lemma uniformGnmProb_eq (n m : ℕ) (P : SimpleGraph (Fin n) → Prop)
    [DecidablePred (fun E : Finset (EdgeSet n) => P (graphOfEdges n E))] :
    uniformGnmProb n m P =
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => P (graphOfEdges n E))).card / ((Nat.choose (Nat.choose n 2) m : ℕ) : ℝ) := by
  unfold uniformGnmProb
  congr 3
  ext E
  simp

/-- Total number of `m`-edge subsets of `EdgeSet n`. -/
lemma card_powersetCard_edgeSet (n m : ℕ) :
    ((Finset.univ : Finset (EdgeSet n)).powersetCard m).card = (n.choose 2).choose m := by
  rw [Finset.card_powersetCard, Finset.card_univ, card_edgeSet]

/-- Complement rule in `G(n, m)`. -/
lemma uniformGnmProb_not (n m : ℕ) (hm : m ≤ n.choose 2) (P : SimpleGraph (Fin n) → Prop) :
    uniformGnmProb n m P + uniformGnmProb n m (fun G => ¬ P G) = 1 := by
  rw [uniformGnmProb_eq n m P, uniformGnmProb_eq n m (fun G => ¬ P G)]
  have hpos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have hsum :
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => P (graphOfEdges n E))).card +
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => ¬ P (graphOfEdges n E))).card = (n.choose 2).choose m := by
    rw [Finset.card_filter_add_card_filter_not, card_powersetCard_edgeSet]
  have hsumR :
      ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => P (graphOfEdges n E))).card : ℝ) +
      ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => ¬ P (graphOfEdges n E))).card : ℝ) = ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast hsum
  rw [← add_div, hsumR, div_self (ne_of_gt hpos)]

/-- Monotonicity of `uniformGnmProb` in the property `P`. -/
lemma uniformGnmProb_mono_prop (n m : ℕ) {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, P G → Q G) :
    uniformGnmProb n m P ≤ uniformGnmProb n m Q := by
  unfold uniformGnmProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun E hE => by
    rw [Finset.mem_filter] at hE ⊢
    exact ⟨hE.1, h _ hE.2⟩)

/-- Union bound in `G(n, m)`. -/
lemma uniformGnmProb_or_le (n m : ℕ) (P Q : SimpleGraph (Fin n) → Prop) :
    uniformGnmProb n m (fun G => P G ∨ Q G) ≤
    uniformGnmProb n m P + uniformGnmProb n m Q := by
  rw [uniformGnmProb_eq n m (fun G => P G ∨ Q G), uniformGnmProb_eq n m P, uniformGnmProb_eq n m Q]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hle :
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => P (graphOfEdges n E) ∨ Q (graphOfEdges n E))).card ≤
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => P (graphOfEdges n E))).card +
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => Q (graphOfEdges n E))).card := by
    calc
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => P (graphOfEdges n E) ∨ Q (graphOfEdges n E))).card
          ≤ ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
              (fun E => P (graphOfEdges n E))) ∪
             (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
              (fun E => Q (graphOfEdges n E)))).card := by
        apply Finset.card_le_card
        intro E hE
        rw [Finset.mem_filter] at hE
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hE.2 with hP | hQ
        · exact Or.inl ⟨hE.1, hP⟩
        · exact Or.inr ⟨hE.1, hQ⟩
      _ ≤ _ := Finset.card_union_le _ _
  exact_mod_cast hle

/-- Finite union bound in `G(n, m)`. -/
private lemma uniformGnmProb_exists_le {α : Type*} (n m : ℕ)
    (I : Finset α) (Q : α → SimpleGraph (Fin n) → Prop) :
    uniformGnmProb n m (fun G => ∃ a ∈ I, Q a G) ≤ ∑ a ∈ I, uniformGnmProb n m (Q a) := by
  induction I using Finset.induction_on with
  | empty =>
    unfold uniformGnmProb
    simp
  | @insert a s ha ih =>
    have heq : (fun G => ∃ x ∈ insert a s, Q x G) = (fun G => Q a G ∨ ∃ x ∈ s, Q x G) := by
      ext G; simp
    rw [heq, Finset.sum_insert ha]
    exact (uniformGnmProb_or_le n m (Q a) (fun G => ∃ x ∈ s, Q x G)).trans
      (add_le_add (le_refl _) ih)

/-- Monotonicity of `uniformGnmProb` in the edge count `m` for edge-increasing graph properties. -/
lemma uniformGnmProb_mono_m {n m₁ m₂ : ℕ} (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2)
    {P : SimpleGraph (Fin n) → Prop}
    (hmono : ∀ G₁ G₂, G₁ ≤ G₂ → P G₁ → P G₂) :
    uniformGnmProb n m₁ P ≤ uniformGnmProb n m₂ P := by
  set N := n.choose 2
  set U := (Finset.univ : Finset (EdgeSet n))
  have hUcard : U.card = N := by rw [Finset.card_univ, card_edgeSet]
  set A₁ := (U.powersetCard m₁).filter (fun E => P (graphOfEdges n E))
  set A₂ := (U.powersetCard m₂).filter (fun E => P (graphOfEdges n E))
  -- Double-count pairs `(E₁, E₂) ∈ A₁ × A₂` with `E₁ ⊆ E₂`.
  -- Every `E₁ ∈ A₁` has `(N - m₁).choose (m₂ - m₁)` supersets `E₂ ∈ A₂`.
  have hcount_from_1 :
      A₁.card * (N - m₁).choose (m₂ - m₁) =
      ∑ E₁ ∈ A₁, (A₂.filter (fun E₂ => E₁ ⊆ E₂)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun E₁ hE₁ => ?_)
    have hE1_card : E₁.card = m₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁).1).2
    have hE1_P : P (graphOfEdges n E₁) := (Finset.mem_filter.mp hE₁).2
    have hbij : (A₂.filter (fun E₂ => E₁ ⊆ E₂)).card =
        ((U \ E₁).powersetCard (m₂ - m₁)).card := by
      refine Finset.card_bij (fun E₂ _ => E₂ \ E₁) ?_ ?_ ?_
      · intro E₂ hE₂
        rw [Finset.mem_filter] at hE₂
        have hE2_card : E₂.card = m₂ :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₂.1).1).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE₂.2, hE2_card, hE1_card]
      · intro E₂ hE₂ E₂' hE₂' heq
        have h1 : E₁ ⊆ E₂ := (Finset.mem_filter.mp hE₂).2
        have h2 : E₁ ⊆ E₂' := (Finset.mem_filter.mp hE₂').2
        ext e
        by_cases he : e ∈ E₁
        · exact ⟨fun _ => h2 he, fun _ => h1 he⟩
        · have := Finset.ext_iff.mp heq e
          simpa [Finset.mem_sdiff, he] using this
      · intro D hD
        rw [Finset.mem_powersetCard] at hD
        refine ⟨E₁ ∪ D, ?_, ?_⟩
        · have hdisj : Disjoint E₁ D := by
            rw [Finset.disjoint_right]
            intro e heD
            exact (Finset.mem_sdiff.mp (hD.1 heD)).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
            Finset.subset_union_left⟩
          · rw [Finset.card_union_of_disjoint hdisj, hE1_card, hD.2]; omega
          · have hle : graphOfEdges n E₁ ≤ graphOfEdges n (E₁ ∪ D) :=
              fun _ _ ⟨h, hm⟩ => ⟨h, Finset.mem_union_left D hm⟩
            exact hmono _ _ hle hE1_P
        · have hdisj : Disjoint E₁ D := by
            rw [Finset.disjoint_right]
            intro e heD
            exact (Finset.mem_sdiff.mp (hD.1 heD)).2
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact absurd h1 hnot
            · exact h2
          · intro hD'
            exact ⟨Or.inr hD', fun h1 => Finset.disjoint_left.mp hdisj h1 hD'⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), hUcard, hE1_card]
  -- Every `E₂ ∈ A₂` contains at most `m₂.choose m₁` subsets `E₁ ∈ A₁`.
  have hcount_from_2 :
      ∑ E₁ ∈ A₁, (A₂.filter (fun E₂ => E₁ ⊆ E₂)).card ≤ A₂.card * m₂.choose m₁ := by
    have hswap :
        ∑ E₁ ∈ A₁, (A₂.filter (fun E₂ => E₁ ⊆ E₂)).card =
        ∑ E₂ ∈ A₂, (A₁.filter (fun E₁ => E₁ ⊆ E₂)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun E₂ hE₂ => ?_)
    have hE2_card : E₂.card = m₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₂).1).2
    have hsub : A₁.filter (fun E₁ => E₁ ⊆ E₂) ⊆ E₂.powersetCard m₁ := by
      intro E₁ hE₁
      rw [Finset.mem_filter] at hE₁
      rw [Finset.mem_powersetCard]
      exact ⟨hE₁.2, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁.1).1).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, hE2_card])
  have hmul_nat : A₁.card * (N - m₁).choose (m₂ - m₁) ≤ A₂.card * m₂.choose m₁ :=
    hcount_from_1 ▸ hcount_from_2
  -- Identity: `N.choose m₁ * (N - m₁).choose (m₂ - m₁) = N.choose m₂ * m₂.choose m₁`.
  have hid : N.choose m₁ * (N - m₁).choose (m₂ - m₁) = N.choose m₂ * m₂.choose m₁ := by
    have h1 := Nat.choose_mul (n := N) (k := m₂) (s := m₁) hm12
    exact h1.symm
  have hcross : A₁.card * N.choose m₂ ≤ A₂.card * N.choose m₁ := by
    have hpos : 0 < m₂.choose m₁ := Nat.choose_pos hm12
    have hpos2 : 0 < (N - m₁).choose (m₂ - m₁) := Nat.choose_pos (by omega)
    have hstep :
        (A₁.card * N.choose m₂) * m₂.choose m₁ ≤ (A₂.card * N.choose m₁) * m₂.choose m₁ := by
      calc
        (A₁.card * N.choose m₂) * m₂.choose m₁
            = A₁.card * (N.choose m₂ * m₂.choose m₁) := by ring
        _ = A₁.card * (N.choose m₁ * (N - m₁).choose (m₂ - m₁)) := by rw [hid]
        _ = (A₁.card * (N - m₁).choose (m₂ - m₁)) * N.choose m₁ := by ring
        _ ≤ (A₂.card * m₂.choose m₁) * N.choose m₁ := Nat.mul_le_mul_right _ hmul_nat
        _ = (A₂.card * N.choose m₁) * m₂.choose m₁ := by ring
    exact Nat.le_of_mul_le_mul_right hstep hpos
  unfold uniformGnmProb
  have hpos1 : (0 : ℝ) < (N.choose m₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < (N.choose m₂ : ℝ) := by exact_mod_cast Nat.choose_pos hm2
  rw [div_le_div_iff₀ hpos1 hpos2]
  exact_mod_cast hcross

/-! ### Part 2: Deterministic Pósa Rotation-Extension Lemma and Boosters -/

/-- A simple path in `G` is a nonempty nodup list of adjacent vertices. -/
def IsSimplePath {n : ℕ} (G : SimpleGraph (Fin n)) (P : List (Fin n)) : Prop :=
  P.Nodup ∧ P ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]

lemma isSimplePath_length_le {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsSimplePath G P) : P.length ≤ n := by
  have h := hP.1.length_le_card
  simpa using h

lemma isSimplePath_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsSimplePath G P) : IsSimplePath G P.reverse := by
  refine ⟨List.nodup_reverse.mpr hP.1, List.reverse_ne_nil_iff.mpr hP.2.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hj : P.length - 1 - (i + 1) + 1 < P.length := by omega
  have hidx : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
  have hadj := hP.2.2 (P.length - 1 - (i + 1)) hj
  exact G.symm.symm _ _ (by convert hadj using 2; omega)

lemma exists_simplePath_len_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ P : List (Fin n), IsSimplePath G P ∧ P.length = 1 :=
  ⟨[⟨0, hn⟩], ⟨by simp, by simp, fun i hi => by simp at hi⟩, rfl⟩

/-- Maximum length of a simple path in `G` (for `n ≥ 1`, lies in `[1, n]`). -/
noncomputable def maxPathLen {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.findGreatest (fun k => ∃ P : List (Fin n), IsSimplePath G P ∧ P.length = k) n

lemma exists_maxPath {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ P : List (Fin n), IsSimplePath G P ∧ P.length = maxPathLen G := by
  exact Nat.findGreatest_spec (P := fun k => ∃ P : List (Fin n), IsSimplePath G P ∧ P.length = k)
    (m := 1) hn (exists_simplePath_len_one hn G)

lemma length_le_maxPathLen {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsSimplePath G P) : P.length ≤ maxPathLen G := by
  exact Nat.le_findGreatest (isSimplePath_length_le hP) ⟨P, hP, rfl⟩

lemma maxPathLen_le {n : ℕ} (G : SimpleGraph (Fin n)) : maxPathLen G ≤ n := by
  exact Nat.findGreatest_le n

lemma maxPathLen_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂) (hn : 0 < n) :
    maxPathLen G₁ ≤ maxPathLen G₂ := by
  obtain ⟨P, hP, hlen⟩ := exists_maxPath hn G₁
  rw [← hlen]
  exact length_le_maxPathLen ⟨hP.1, hP.2.1, fun i hi => hle (hP.2.2 i hi)⟩

/-- External neighborhood of a vertex set `S` in `G`. -/
noncomputable def extNbrs {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v)

/-- Pósa expander: connected, and every `S` with `1 ≤ |S| ≤ n/4` has `|extNbrs G S| ≥ 2 |S|`. -/
def IsPosaExpander {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ S : Finset (Fin n), 1 ≤ S.card → 4 * S.card ≤ n →
    2 * S.card ≤ (extNbrs G S).card

lemma isPosaExpander_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    (hexp : IsPosaExpander G₁) : IsPosaExpander G₂ := by
  have : Nonempty (Fin n) := hexp.1.nonempty
  refine ⟨⟨fun u v => ?_⟩, fun S h1 h4 => (hexp.2 S h1 h4).trans (Finset.card_le_card (fun v hv => ?_))⟩
  · obtain ⟨W⟩ := hexp.1 u v
    exact ⟨W.map (SimpleGraph.Hom.ofLE hle)⟩
  · rw [extNbrs, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, let ⟨u, hu, hadj⟩ := hv.2.2; ⟨u, hu, hle hadj⟩⟩

/-- Add an edge `e : EdgeSet n` to a graph `G`. -/
noncomputable def addEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : EdgeSet n) : SimpleGraph (Fin n) :=
  graphOfEdges n (insert e (edgesOfG G))

lemma le_addEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : EdgeSet n) : G ≤ addEdge G e := by
  intro u v huv
  exact ⟨G.ne_of_adj huv, Finset.mem_insert_of_mem ((mem_edgesOfG_mkEdge G _).mpr huv)⟩

lemma adj_addEdge_self {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : u ≠ v) :
    (addEdge G (mkEdge h)).Adj u v :=
  ⟨h, Finset.mem_insert_self _ _⟩

/-- A non-edge `e` is a booster for `G` if adding `e` either makes `G` Hamiltonian or strictly
increases `maxPathLen G`. -/
def IsBooster {n : ℕ} (G : SimpleGraph (Fin n)) (e : EdgeSet n) : Prop :=
  e ∉ edgesOfG G ∧ (IsHamiltonian (addEdge G e) ∨ maxPathLen G < maxPathLen (addEdge G e))

/-- Key endpoint lemma: if `P` is a maximum-length simple path in a connected non-Hamiltonian
graph `G` on `Fin n` (`n ≥ 3`), then its endpoints `P[0]` and `P.getLast` are non-adjacent,
and adding the edge `{P[0], P.getLast}` is a booster! -/
private lemma endpoints_of_maxPath_booster {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hnotHam : ¬ IsHamiltonian G)
    {P : List (Fin n)} (hP : IsSimplePath G P) (hmax : P.length = maxPathLen G) :
    ∃ hne : P[0]'(List.length_pos_iff.mpr hP.2.1) ≠ P.getLast hP.2.1,
      IsBooster G (mkEdge hne) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.2.1
  -- First show `P.length ≥ 2` since `G` is connected and `n ≥ 3`.
  have hlen2 : 2 ≤ P.length := by
    by_contra hlt
    have hlen1 : P.length = 1 := by omega
    let v₀ : Fin n := P[0]'hpos
    let v₁ : Fin n := ⟨(v₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hv01 : v₀ ≠ v₁ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [v₁] at hval
      by_cases hlt' : v₀.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
      · have hvlast : v₀.1 = n - 1 := by omega
        rw [hvlast, show n - 1 + 1 = n by omega, Nat.mod_self] at hval
        omega
    obtain ⟨w⟩ := hconn v₀ v₁
    have hex_adj : ∀ {a b : Fin n}, G.Walk a b → a ≠ b → ∃ u, G.Adj a u := by
      intro a b W hab
      cases W with
      | nil => exact absurd rfl hab
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨u, hadj⟩ := hex_adj w hv01
    have hQ : IsSimplePath G [v₀, u] := by
      refine ⟨by simp [G.ne_of_adj hadj], by simp, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hadj
    have hle := length_le_maxPathLen hQ
    simp only [List.length_cons, List.length_nil] at hle
    omega
  set u₀ := P[0]'hpos
  set u_end := P.getLast hP.2.1
  have hgetLast : u_end = P[P.length - 1]'(by omega) := List.getLast_eq_getElem hP.2.1
  have hne : u₀ ≠ u_end := by
    rw [hgetLast]
    intro heq
    have hidx := (List.Nodup.getElem_inj_iff hP.1).mp heq
    omega
  -- Helper: if `G' ≥ G` has `G'.Adj u₀ u_end`, then `IsHamiltonian G'` or `maxPathLen G < maxPathLen G'`.
  have hclose : ∀ (G' : SimpleGraph (Fin n)), G ≤ G' → G'.Adj u₀ u_end →
      IsHamiltonian G' ∨ maxPathLen G < maxPathLen G' := by
    intro G' hle hadj_ends
    by_cases hfull : P.length = n
    · -- Spanning cycle -> Hamiltonian!
      left
      refine ⟨hn, fun i => P[i.1]'(by omega), ?_, fun i => ?_⟩
      · have hinj : Function.Injective (fun i : Fin n => P[i.1]'(by omega)) := by
          intro i j hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp hij)
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      · by_cases hlast : i.1 + 1 < n
        · simp only [Nat.mod_eq_of_lt hlast]
          exact hle (hP.2.2 i.1 (by omega))
        · have hi : i.1 = n - 1 := by omega
          have hmod : (i.1 + 1) % n = 0 := by
            rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self]
          simp only [hmod]
          have h1 : P[i.1]'(by omega) = u_end := by
            rw [hgetLast]; congr 1; omega
          rw [h1]
          exact G'.symm.symm _ _ hadj_ends
    · -- `P.length < n`: find a vertex outside `P` adjacent in `G` to some `P[j]`,
      -- break the cycle at `P[j]` and prepend that vertex to get a path of length `P.length + 1`.
      right
      have hPcard : P.toFinset.card < n := by
        rw [List.toFinset_card_of_nodup hP.1]
        have := isSimplePath_length_le hP
        omega
      have hex_out : ∃ w : Fin n, w ∉ P.toFinset := by
        by_contra hall
        push Not at hall
        have hEq : P.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hEq, Finset.card_univ, Fintype.card_fin] at hPcard
        omega
      obtain ⟨w₀, hw₀⟩ := hex_out
      -- Walk from `u₀ ∈ P` to `w₀ ∉ P` in `G` gives an edge `x ∈ P` to `w ∉ P`.
      have hex_edge : ∃ x ∈ P, ∃ w ∉ P, G.Adj x w := by
        obtain ⟨W⟩ := hconn u₀ w₀
        have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ P → b ∉ P → ∃ x ∈ P, ∃ w ∉ P, G.Adj x w := by
          intro a b W'
          induction W' with
          | nil => intro ha hb; exact absurd ha hb
          | @cons a b c hab _ ih =>
            intro ha hc
            by_cases hb : b ∈ P
            · exact ih hb hc
            · exact ⟨a, ha, b, hb, hab⟩
        exact hstep W (List.getElem_mem hpos) (by simpa [List.mem_toFinset] using hw₀)
      obtain ⟨x, hxP, w, hwP, hxw⟩ := hex_edge
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxP
      -- Build the rotated cycle starting at `P[j]`, then prepend `w`:
      -- `Q = w :: (P.drop j ++ P.take j)`? Wait: `(P.drop j)` goes `P[j] → ... → P[L-1]`,
      -- then `P[L-1] ~ P[0]` in `G'`, then `(P.take j)` goes `P[0] → ... → P[j-1]`!
      let Q : List (Fin n) := w :: (P.drop j ++ P.take j)
      have hQlen : Q.length = P.length + 1 := by
        simp [Q, List.length_drop, List.length_take]; omega
      have hQnodup : Q.Nodup := by
        have hrot_perm : (P.drop j ++ P.take j).Perm P := by
          have := List.perm_append_comm (l₁ := P.drop j) (l₂ := P.take j)
          rw [List.take_append_drop] at this
          exact this
        have hrot_nodup : (P.drop j ++ P.take j).Nodup := hrot_perm.nodup_iff.mpr hP.1
        rw [List.nodup_cons]
        exact ⟨fun hw => hwP (hrot_perm.subset hw), hrot_nodup⟩
      have hQadj : ∀ (i : ℕ) (hi : i + 1 < Q.length), G'.Adj Q[i] Q[i + 1] := by
        intro i hi
        set R := P.drop j ++ P.take j
        have hRlen : R.length = P.length := by
          simp [R, List.length_drop, List.length_take]; omega
        have hRget : ∀ (t : ℕ) (ht : t < R.length),
            R[t] = P[(j + t) % P.length]'(Nat.mod_lt _ hpos) := by
          intro t ht
          dsimp only [R]
          by_cases hlt : t < (P.drop j).length
          · rw [List.getElem_append_left hlt, List.getElem_drop]
            congr 1
            rw [List.length_drop] at hlt
            rw [Nat.mod_eq_of_lt (by omega)]
          · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
            congr 1
            rw [List.length_drop] at hlt ⊢
            have h1 : j + t = P.length + (t - (P.length - j)) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        cases i with
        | zero =>
          change G'.Adj w (R[0]'(by omega))
          rw [hRget 0 (by omega)]
          simp only [add_zero, Nat.mod_eq_of_lt hj]
          exact G'.symm.symm _ _ (hle hxw)
        | succ t =>
          change G'.Adj (R[t]'(by omega)) (R[t + 1]'(by omega))
          rw [hRget t (by omega), hRget (t + 1) (by omega)]
          set a := (j + t) % P.length
          by_cases ha : a + 1 < P.length
          · have hb : (j + (t + 1)) % P.length = a + 1 := by
              have : j + (t + 1) = (j + t) + 1 := by omega
              rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P.length)]
              exact Nat.mod_eq_of_lt ha
            simp only [hb]
            exact hle (hP.2.2 a ha)
          · have ha_last : a = P.length - 1 := by
              have := Nat.mod_lt (j + t) hpos; omega
            have hb : (j + (t + 1)) % P.length = 0 := by
              have : j + (t + 1) = (j + t) + 1 := by omega
              rw [this, Nat.add_mod, show (j + t) % P.length = P.length - 1 from ha_last,
                Nat.mod_eq_of_lt (by omega : 1 < P.length), show P.length - 1 + 1 = P.length by omega,
                Nat.mod_self]
            simp only [hb]
            have h1 : P[a]'(Nat.mod_lt _ hpos) = u_end := by
              rw [hgetLast]; congr 1
            rw [h1]
            exact G'.symm.symm _ _ hadj_ends
      have hQpath : IsSimplePath G' Q := ⟨hQnodup, by simp [Q], hQadj⟩
      have hle' := length_le_maxPathLen hQpath
      omega
  -- Now deduce `¬ G.Adj u₀ u_end` (otherwise `hclose G le_rfl` gives a contradiction!).
  have hnotAdj : ¬ G.Adj u₀ u_end := by
    intro hadj
    rcases hclose G le_rfl hadj with hHam | hlt
    · exact hnotHam hHam
    · exact lt_irrefl _ hlt
  refine ⟨hne, ?_, ?_⟩
  · rw [mem_edgesOfG_mkEdge]; exact hnotAdj
  · exact hclose (addEdge G (mkEdge hne)) (le_addEdge G _) (adj_addEdge_self G hne)

/-- Elementary Pósa rotation at index `i`: given `Q = [q₀, ..., qᵢ, q_{i+1}, ..., q_k]`,
returns `[q₀, ..., qᵢ, q_k, ..., q_{i+1}]`. -/
def posaRotate {n : ℕ} (Q : List (Fin n)) (i : ℕ) : List (Fin n) :=
  Q.take (i + 1) ++ (Q.drop (i + 1)).reverse

lemma posaRotate_length {n : ℕ} (Q : List (Fin n)) (i : ℕ) :
    (posaRotate Q i).length = Q.length := by
  unfold posaRotate
  rw [List.length_append, List.length_reverse, List.length_take, List.length_drop]
  omega

lemma posaRotate_perm {n : ℕ} (Q : List (Fin n)) (i : ℕ) :
    (posaRotate Q i).Perm Q := by
  unfold posaRotate
  have h1 : (Q.take (i + 1) ++ (Q.drop (i + 1)).reverse).Perm (Q.take (i + 1) ++ Q.drop (i + 1)) :=
    List.Perm.append_left _ (List.reverse_perm _)
  rwa [List.take_append_drop] at h1

lemma posaRotate_head {n : ℕ} {Q : List (Fin n)} (hQ : Q ≠ []) (i : ℕ) :
    (posaRotate Q i)[0]'(by rw [posaRotate_length]; exact List.length_pos_iff.mpr hQ) =
    Q[0]'(List.length_pos_iff.mpr hQ) := by
  have h1 : 0 < (Q.take (i + 1)).length := by
    rw [List.length_take]; have := List.length_pos_iff.mpr hQ; omega
  simp only [posaRotate]
  rw [List.getElem_append_left h1, List.getElem_take]

lemma posaRotate_getLast {n : ℕ} {Q : List (Fin n)} {i : ℕ} (hi : i + 1 < Q.length) :
    (posaRotate Q i).getLast (by intro h; have := congrArg List.length h; rw [posaRotate_length, List.length_nil] at this; omega) =
    Q[i + 1]'hi := by
  have hdrop_ne : Q.drop (i + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
  have hrev_ne : (Q.drop (i + 1)).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hdrop_ne
  simp only [posaRotate]
  rw [List.getLast_append_of_ne_nil _ hrev_ne, List.getLast_reverse, List.head_eq_getElem_zero,
    List.getElem_drop]

lemma isSimplePath_posaRotate {n : ℕ} {G : SimpleGraph (Fin n)} {Q : List (Fin n)}
    (hQ : IsSimplePath G Q) {i : ℕ} (hi : i + 1 < Q.length)
    (hadj : G.Adj (Q.getLast hQ.2.1) (Q[i]'(by omega))) :
    IsSimplePath G (posaRotate Q i) := by
  have hne : posaRotate Q i ≠ [] := by
    intro h; have := congrArg List.length h; rw [posaRotate_length, List.length_nil] at this; omega
  refine ⟨(posaRotate_perm Q i).nodup_iff.mpr hQ.1, hne, fun t ht => ?_⟩
  rw [posaRotate_length] at ht
  have hAlen : (Q.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  simp only [posaRotate]
  by_cases h1 : t + 1 < i + 1
  · rw [List.getElem_append_left (by omega : t < (Q.take (i + 1)).length),
        List.getElem_append_left (by omega : t + 1 < (Q.take (i + 1)).length),
        List.getElem_take, List.getElem_take]
    exact hQ.2.2 t ht
  · by_cases h2 : t = i
    · subst h2
      rw [List.getElem_append_left (by omega : t < (Q.take (t + 1)).length),
          List.getElem_append_right (by omega : (Q.take (t + 1)).length ≤ t + 1),
          List.getElem_take, List.getElem_reverse, List.getElem_drop]
      have hidx : t + 1 + ((Q.drop (t + 1)).length - 1 - (t + 1 - (Q.take (t + 1)).length)) = Q.length - 1 := by
        rw [List.length_drop, hAlen]; omega
      have hget : Q[t + 1 + ((Q.drop (t + 1)).length - 1 - (t + 1 - (Q.take (t + 1)).length))]'(by omega) =
          Q.getLast hQ.2.1 := by
        rw [List.getLast_eq_getElem hQ.2.1]; congr 1
      rw [hget]
      exact G.symm.symm _ _ hadj
    · have ht_gt : (Q.take (i + 1)).length ≤ t := by omega
      rw [List.getElem_append_right ht_gt,
          List.getElem_append_right (by omega : (Q.take (i + 1)).length ≤ t + 1),
          List.getElem_reverse, List.getElem_reverse, List.getElem_drop, List.getElem_drop]
      set idx := i + 1 + ((Q.drop (i + 1)).length - 1 - (t + 1 - (Q.take (i + 1)).length))
      have hidx_lt : idx + 1 < Q.length := by dsimp only [idx]; rw [List.length_drop, hAlen]; omega
      have hstep := hQ.2.2 idx hidx_lt
      exact G.symm.symm _ _ (by convert hstep using 2; dsimp only [idx]; rw [List.length_drop, hAlen]; omega)

/-- Two vertices `u, v` are adjacent along a list `L`. -/
def AdjInList {n : ℕ} (L : List (Fin n)) (u v : Fin n) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < L.length), (L[j] = u ∧ L[j + 1] = v) ∨ (L[j] = v ∧ L[j + 1] = u)

/-- Any edge `{u, v}` of `Q` is either still an edge of `posaRotate Q i`, OR one of `{u, v}` is
the new endpoint `Q[i + 1]`! -/
lemma adjInList_posaRotate_or_endpoint {n : ℕ} {Q : List (Fin n)} {i : ℕ} (hi : i + 1 < Q.length)
    {u v : Fin n} (hadj : AdjInList Q u v)
    (hu : u ≠ Q[i + 1]'hi) (hv : v ≠ Q[i + 1]'hi) :
    AdjInList (posaRotate Q i) u v := by
  rcases hadj with ⟨j, hj, hpair⟩
  have hAlen : (Q.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have hne_j : j ≠ i := by
    intro hji
    subst hji
    rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hv h2.symm
    · exact hu h2.symm
  by_cases hlt : j < i
  · refine ⟨j, by rw [posaRotate_length]; exact hj, ?_⟩
    simp only [posaRotate]
    rw [List.getElem_append_left (by omega : j < (Q.take (i + 1)).length),
        List.getElem_append_left (by omega : j + 1 < (Q.take (i + 1)).length),
        List.getElem_take, List.getElem_take]
    exact hpair
  · -- `j ≥ i + 1`: the edge `(Q[j], Q[j+1])` appears reversed in `B`.
    have hj_ge : i + 1 ≤ j := by omega
    let t : ℕ := Q.length - 2 - j
    refine ⟨i + 1 + t, by rw [posaRotate_length]; omega, ?_⟩
    simp only [posaRotate]
    rw [List.getElem_append_right (by omega : (Q.take (i + 1)).length ≤ i + 1 + t),
        List.getElem_append_right (by omega : (Q.take (i + 1)).length ≤ i + 1 + t + 1),
        List.getElem_reverse, List.getElem_reverse, List.getElem_drop, List.getElem_drop]
    have hidx1 : i + 1 + ((Q.drop (i + 1)).length - 1 - (i + 1 + t - (Q.take (i + 1)).length)) = j + 1 := by
      rw [List.length_drop, hAlen]; omega
    have hidx2 : i + 1 + ((Q.drop (i + 1)).length - 1 - (i + 1 + t + 1 - (Q.take (i + 1)).length)) = j := by
      rw [List.length_drop, hAlen]; omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by convert h2 using 1; congr 1, by convert h1 using 1; congr 1⟩
    · exact Or.inl ⟨by convert h2 using 1; congr 1, by convert h1 using 1; congr 1⟩

/-- Inductive predicate: `Q` is reachable from `P` by a finite sequence of Pósa rotations in `G`. -/
inductive PosaReach {n : ℕ} (G : SimpleGraph (Fin n)) (P : List (Fin n)) : List (Fin n) → Prop
  | base : PosaReach G P P
  | rot {Q : List (Fin n)} (hQ : PosaReach G P Q) (hne : Q ≠ []) (i : ℕ) (hi : i + 1 < Q.length)
      (hadj : G.Adj (Q.getLast hne) (Q[i]'(by omega))) :
      PosaReach G P (posaRotate Q i)

lemma posaReach_isSimplePath {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsSimplePath G P) {Q : List (Fin n)} (hR : PosaReach G P Q) :
    IsSimplePath G Q ∧ Q.Perm P ∧ Q.length = P.length ∧
    Q[0]'(List.length_pos_iff.mpr (by
      induction hR with
      | base => exact hP.2.1
      | rot _ _hne i hi _ _ =>
        intro h; have := congrArg List.length h; rw [posaRotate_length, List.length_nil] at this; omega)) =
    P[0]'(List.length_pos_iff.mpr hP.2.1) := by
  induction hR with
  | base => exact ⟨hP, List.Perm.refl _, rfl, rfl⟩
  | rot hR' hne i hi hadj ih =>
    refine ⟨isSimplePath_posaRotate ih.1 hi hadj, (posaRotate_perm _ i).trans ih.2.1,
      (posaRotate_length _ i).trans ih.2.2.1, ?_⟩
    rw [posaRotate_head hne i]
    exact ih.2.2.2

/-- The set of endpoints of all paths reachable from `P` by Pósa rotations. -/
noncomputable def posaEndSet {n : ℕ} (G : SimpleGraph (Fin n)) (P : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ Q, ∃ hne : Q ≠ [], PosaReach G P Q ∧ Q.getLast hne = x)

/-- Unbroken-edge invariant: any `P`-edge `{u, v}` with `u ∉ posaEndSet G P` and
`v ∉ posaEndSet G P` remains an adjacent pair in every Pósa-reachable path `Q`. -/
lemma posaReach_preserves_unbroken {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    {u v : Fin n} (hadjP : AdjInList P u v)
    (hu : u ∉ posaEndSet G P) (hv : v ∉ posaEndSet G P)
    {Q : List (Fin n)} (hR : PosaReach G P Q) :
    AdjInList Q u v := by
  induction hR with
  | base => exact hadjP
  | @rot Q' hR' hne i hi hadj ih =>
    have hnew_mem : Q'[i + 1]'hi ∈ posaEndSet G P := by
      rw [posaEndSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, posaRotate Q' i,
        by intro h; have := congrArg List.length h; rw [posaRotate_length, List.length_nil] at this; omega,
        PosaReach.rot hR' hne i hi hadj, posaRotate_getLast hi⟩
    have hu' : u ≠ Q'[i + 1]'hi := fun h => hu (h ▸ hnew_mem)
    have hv' : v ≠ Q'[i + 1]'hi := fun h => hv (h ▸ hnew_mem)
    exact adjInList_posaRotate_or_endpoint hi ih hu' hv'

/-- Pósa's key neighborhood inequality: for any maximum-length simple path `P` in `G`,
every external neighbor of `posaEndSet G P` is adjacent along `P` to some vertex of
`posaEndSet G P`, and hence `|extNbrs G (posaEndSet G P)| ≤ 2 * |posaEndSet G P| - 1`. -/
private lemma card_extNbrs_posaEndSet_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : List (Fin n)} (hP : IsSimplePath G P) (hmax : P.length = maxPathLen G) :
    (extNbrs G (posaEndSet G P)).card < 2 * (posaEndSet G P).card := by
  set S := posaEndSet G P
  have hlast_mem : P.getLast hP.2.1 ∈ S := by
    dsimp only [S]; rw [posaEndSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, P, hP.2.1, PosaReach.base, rfl⟩
  -- Every vertex `y ∈ extNbrs G S` lies on `P` and is `AdjInList P` to some vertex of `S`.
  have hy_P_nbr : ∀ y ∈ extNbrs G S, ∃ z ∈ S, AdjInList P y z := by
    intro y hy
    rw [extNbrs, Finset.mem_filter] at hy
    rcases hy with ⟨_, hyNotS, x, hxS, hxy⟩
    dsimp only [S] at hxS; rw [posaEndSet, Finset.mem_filter] at hxS
    rcases hxS with ⟨_, Q, hQne, hQR, hQlast⟩
    have hQinfo := posaReach_isSimplePath hP hQR
    have hQpath : IsSimplePath G Q := hQinfo.1
    have hQperm : Q.Perm P := hQinfo.2.1
    have hQlen : Q.length = P.length := hQinfo.2.2.1
    -- `y ∈ Q` (otherwise `Q ++ [y]` is a simple path of length `P.length + 1`, contradicting `hmax`).
    have hyQ : y ∈ Q := by
      by_contra hyNotQ
      have hQext : IsSimplePath G (Q ++ [y]) := by
        refine ⟨?_, by simp, fun j hj => ?_⟩
        · rw [List.nodup_append]
          refine ⟨hQpath.1, by simp, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          exact fun h => hyNotQ (h ▸ ha)
        · rw [List.length_append, List.length_singleton] at hj
          by_cases hj' : j + 1 < Q.length
          · rw [List.getElem_append_left (by omega : j < Q.length),
                List.getElem_append_left hj']
            exact hQpath.2.2 j hj'
          · have hj_eq : j = Q.length - 1 := by omega
            have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
            rw [List.getElem_append_left (by omega : j < Q.length),
                List.getElem_append_right (by omega : Q.length ≤ j + 1)]
            have hidx : j + 1 - Q.length = 0 := by omega
            simp only [hidx, List.getElem_singleton]
            have hQj : Q[j]'(by omega) = x := by
              rw [← hQlast, List.getLast_eq_getElem hQne]; congr 1
            rw [hQj]; exact hxy
      have hle := length_le_maxPathLen hQext
      rw [List.length_append, List.length_singleton, hQlen, hmax] at hle
      omega
    have hyP : y ∈ P := hQperm.subset hyQ
    obtain ⟨i, hiQ, hyQi⟩ := List.getElem_of_mem hyQ
    have hi_lt : i + 1 < Q.length := by
      by_contra hge
      have hi_last : i = Q.length - 1 := by omega
      have hyx : y = x := by
        rw [← hyQi, ← hQlast, List.getLast_eq_getElem hQne]; congr 1
      exact hyNotS (hyx ▸ (by dsimp only [S]; rw [posaEndSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Q, hQne, hQR, hQlast⟩))
    -- Rotating `Q` at `i` shows `Q[i + 1] ∈ S`!
    have hQi1_S : Q[i + 1]'hi_lt ∈ S := by
      have hadj' : G.Adj (Q.getLast hQne) (Q[i]'hiQ) := by
        rw [hQlast, hyQi]; exact hxy
      dsimp only [S]; rw [posaEndSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, posaRotate Q i,
        by intro h; have := congrArg List.length h; rw [posaRotate_length, List.length_nil] at this; omega,
        PosaReach.rot hQR hQne i hi_lt hadj', posaRotate_getLast hi_lt⟩
    -- Now suppose for contradiction that NO `P`-neighbor of `y` belongs to `S`.
    by_contra hno_Pnbr
    push Not at hno_Pnbr
    obtain ⟨j, hjP, hyPj⟩ := List.getElem_of_mem hyP
    -- Every `P`-neighbor of `y` is outside `S`, so its `P`-edge to `y` is preserved in `Q`!
    -- Count how many `P`-neighbors `y` has vs `Q`-neighbors of `y`!
    by_cases hj0 : j = 0
    · -- `y = P[0] = Q[0]`, so `i = 0`! Since `P.length ≥ 2` (as `i + 1 < Q.length = P.length`),
      -- `P[1]` is a `P`-neighbor of `y`, hence `P[1] ∉ S`, so `{y, P[1]}` is unbroken in `Q`.
      -- Since `Q[0] = y` has ONLY ONE neighbor in `Q` (namely `Q[1]`), `Q[1] = P[1] ∈ S`, contradiction!
      have hi0 : i = 0 := by
        have hQ0 : Q[0]'(by omega) = P[0]'(by omega) := hQinfo.2.2.2
        have heq : Q[i]'hiQ = Q[0]'(by omega) := by
          rw [hyQi, ← hyPj, hQ0]; congr 1
        exact (List.Nodup.getElem_inj_iff hQpath.1).mp heq
      have h1P : 1 < P.length := by omega
      have hP01 : AdjInList P y (P[1]'h1P) :=
        ⟨0, h1P, Or.inl ⟨by rw [← hyPj]; congr 1; exact hj0.symm, rfl⟩⟩
      have hP1_notS : P[1]'h1P ∉ S := fun hm => hno_Pnbr (P[1]'h1P) hm hP01
      have hQ01 : AdjInList Q y (P[1]'h1P) :=
        posaReach_preserves_unbroken hP01 hyNotS hP1_notS hQR
      rcases hQ01 with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have ht0 : t = 0 := by
          have : Q[t]'(by omega) = Q[0]'(by omega) := by
            rw [h1, ← hyQi]; congr 1
          exact (List.Nodup.getElem_inj_iff hQpath.1).mp this
        have hP1_eq : P[1]'h1P = Q[i + 1]'hi_lt := by
          rw [← h2]; congr 1; omega
        exact hP1_notS (hP1_eq ▸ hQi1_S)
      · have ht1 : t + 1 = 0 := by
          have : Q[t + 1]'ht = Q[0]'(by omega) := by
            rw [h2, ← hyQi]; congr 1
          exact (List.Nodup.getElem_inj_iff hQpath.1).mp this
        omega
    · -- `j > 0`, and `j < P.length - 1` (since `P[P.length - 1] = P.getLast ∈ S` while `y ∉ S`).
      have hj_last : j + 1 < P.length := by
        by_contra hge
        have hjeq : j = P.length - 1 := by omega
        have hyLast : y = P.getLast hP.2.1 := by
          rw [← hyPj, List.getLast_eq_getElem hP.2.1]; congr 1
        exact hyNotS (hyLast ▸ hlast_mem)
      -- Thus `y` has TWO distinct `P`-neighbors: `p₁ = P[j - 1]` and `p₂ = P[j + 1]`,
      -- both outside `S`, so BOTH `{y, p₁}` and `{y, p₂}` are `AdjInList Q`!
      set p₁ := P[j - 1]'(by omega)
      set p₂ := P[j + 1]'hj_last
      have hp12 : p₁ ≠ p₂ := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        omega
      have hPp1 : AdjInList P y p₁ :=
        ⟨j - 1, by omega, Or.inr ⟨rfl, by rw [← hyPj]; congr 1; omega⟩⟩
      have hPp2 : AdjInList P y p₂ :=
        ⟨j, hj_last, Or.inl ⟨hyPj, rfl⟩⟩
      have hp1_notS : p₁ ∉ S := fun hm => hno_Pnbr p₁ hm hPp1
      have hp2_notS : p₂ ∉ S := fun hm => hno_Pnbr p₂ hm hPp2
      have hQp1 : AdjInList Q y p₁ := posaReach_preserves_unbroken hPp1 hyNotS hp1_notS hQR
      have hQp2 : AdjInList Q y p₂ := posaReach_preserves_unbroken hPp2 hyNotS hp2_notS hQR
      -- Any `AdjInList Q y z` forces `z = Q[i + 1]` OR (`i > 0` and `z = Q[i - 1]`).
      have hQ_nbr_cases : ∀ z, AdjInList Q y z →
          z = Q[i + 1]'hi_lt ∨ ∃ hi0 : 0 < i, z = Q[i - 1]'(by omega) := by
        intro z hz
        rcases hz with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hti : t = i := (List.Nodup.getElem_inj_iff hQpath.1).mp (h1.trans hyQi.symm)
          left; rw [← h2]; congr 1; omega
        · have hti : t + 1 = i := (List.Nodup.getElem_inj_iff hQpath.1).mp (h2.trans hyQi.symm)
          right; refine ⟨by omega, ?_⟩; rw [← h1]; congr 1; omega
      rcases hQ_nbr_cases p₁ hQp1 with hp1_eq | ⟨hi0, hp1_prev⟩
      · exact hp1_notS (hp1_eq ▸ hQi1_S)
      · rcases hQ_nbr_cases p₂ hQp2 with hp2_eq | ⟨_, hp2_prev⟩
        · exact hp2_notS (hp2_eq ▸ hQi1_S)
        · exact hp12 (hp1_prev.trans hp2_prev.symm)
  -- Now bound `|extNbrs G S|` by counting `P`-neighbors of vertices in `S`.
  -- Every `z ∈ S` lies on `P`, has at most 2 `P`-neighbors, and `P.getLast ∈ S` has at most 1!
  let pNbrs : Fin n → Finset (Fin n) := fun z => Finset.univ.filter (fun y => AdjInList P y z)
  have hsub : extNbrs G S ⊆ S.biUnion pNbrs := by
    intro y hy
    obtain ⟨z, hzS, hadj⟩ := hy_P_nbr y hy
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have hpNbrs_le_two : ∀ z, (pNbrs z).card ≤ 2 := by
    intro z
    by_cases hzP : z ∈ P
    · obtain ⟨j, hjP, rfl⟩ := List.getElem_of_mem hzP
      let B : Finset (Fin n) :=
        (if h1 : 0 < j then ({P[j - 1]'(by omega)} : Finset (Fin n)) else ∅) ∪
        (if h2 : j + 1 < P.length then ({P[j + 1]'h2} : Finset (Fin n)) else ∅)
      have hsubB : pNbrs (P[j]'hjP) ⊆ B := by
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have ht1 : t + 1 = j := (List.Nodup.getElem_inj_iff hP.1).mp h2
          have hposj : 0 < j := by omega
          apply Finset.mem_union_left
          simp only [hposj, ↓reduceDIte, Finset.mem_singleton]
          rw [← h1]; congr 1; omega
        · have htj : t = j := (List.Nodup.getElem_inj_iff hP.1).mp h1
          have hltj : j + 1 < P.length := by omega
          apply Finset.mem_union_right
          simp only [hltj, ↓reduceDIte, Finset.mem_singleton]
          rw [← h2]; congr 1; omega
      have hBcard : B.card ≤ 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 : (if h1 : 0 < j then ({P[j - 1]'(by omega)} : Finset (Fin n)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h2 : (if h2 : j + 1 < P.length then ({P[j + 1]'h2} : Finset (Fin n)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      exact (Finset.card_le_card hsubB).trans hBcard
    · have hempty : pNbrs z = ∅ := by
        ext y
        simp only [pNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨t, ht, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact hzP (h2 ▸ List.getElem_mem ht)
        · exact hzP (h1 ▸ List.getElem_mem (by omega))
      rw [hempty]; simp
  have hpNbrs_last : (pNbrs (P.getLast hP.2.1)).card ≤ 1 := by
    let B : Finset (Fin n) :=
      if h : 1 < P.length then {P[P.length - 2]'(by omega)} else ∅
    have hsubB : pNbrs (P.getLast hP.2.1) ⊆ B := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [List.getLast_eq_getElem hP.2.1] at h2
        have ht1 : t + 1 = P.length - 1 := (List.Nodup.getElem_inj_iff hP.1).mp h2
        have hlen : 1 < P.length := by omega
        simp only [B, hlen, ↓reduceDIte, Finset.mem_singleton]
        rw [← h1]; congr 1; omega
      · rw [List.getLast_eq_getElem hP.2.1] at h1
        have htl : t = P.length - 1 := (List.Nodup.getElem_inj_iff hP.1).mp h1
        omega
    have hBcard : B.card ≤ 1 := by dsimp only [B]; split_ifs <;> simp
    exact (Finset.card_le_card hsubB).trans hBcard
  have hcard_biUnion : (S.biUnion pNbrs).card < 2 * S.card := by
    calc
      (S.biUnion pNbrs).card ≤ ∑ z ∈ S, (pNbrs z).card := Finset.card_biUnion_le
      _ = (pNbrs (P.getLast hP.2.1)).card + ∑ z ∈ S.erase (P.getLast hP.2.1), (pNbrs z).card :=
        (Finset.add_sum_erase S _ hlast_mem).symm
      _ ≤ 1 + ∑ _z ∈ S.erase (P.getLast hP.2.1), 2 :=
        Nat.add_le_add hpNbrs_last (Finset.sum_le_sum (fun z _ => hpNbrs_le_two z))
      _ = 1 + 2 * (S.erase (P.getLast hP.2.1)).card := by simp [mul_comm]
      _ < 2 * S.card := by
        rw [Finset.card_erase_of_mem hlast_mem]
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hlast_mem⟩
        omega
  exact (Finset.card_le_card hsub).trans_lt hcard_biUnion

/-- **Pósa's Booster Lower Bound (`posa_booster_bound`):**
Every connected non-Hamiltonian Pósa expander `G` on `Fin n` (`n ≥ 4`) has at least
`n ^ 2 / 32` distinct booster edges (in exact integers: `n ^ 2 ≤ 32 * |boosters G|`). -/
theorem posa_booster_bound {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hexp : IsPosaExpander G) (hnotHam : ¬ IsHamiltonian G) :
    n ^ 2 ≤ 32 * ((Finset.univ : Finset (EdgeSet n)).filter (fun e => IsBooster G e)).card := by
  obtain ⟨P, hP, hPmax⟩ := exists_maxPath (by omega : 0 < n) G
  -- Helper: any maximum-length path `R` has `4 * |posaEndSet G R| > n`.
  have hend_large : ∀ R : List (Fin n), IsSimplePath G R → R.length = maxPathLen G →
      n < 4 * (posaEndSet G R).card := by
    intro R hR hRmax
    by_contra hle
    push Not at hle
    have hne : 1 ≤ (posaEndSet G R).card := by
      refine Finset.card_pos.mpr ⟨R.getLast hR.2.1, ?_⟩
      rw [posaEndSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, R, hR.2.1, PosaReach.base, rfl⟩
    have hexpR := hexp.2 (posaEndSet G R) hne hle
    have hposaR := card_extNbrs_posaEndSet_lt hR hRmax
    omega
  set A := posaEndSet G P
  have hA : n < 4 * A.card := hend_large P hP hPmax
  -- For each `x ∈ A`, pick a maximum-length path `Q_x` ending at `x`, reverse it so it starts at `x`,
  -- and let `B x := posaEndSet G Q_x.reverse`. Every `y ∈ B x` forms a booster `{x, y}`!
  have hexQ : ∀ x ∈ A, ∃ Q : List (Fin n), IsSimplePath G Q ∧ Q.length = maxPathLen G ∧
      ∃ hne : Q ≠ [], Q[0]'(List.length_pos_iff.mpr hne) = x := by
    intro x hx
    dsimp only [A] at hx; rw [posaEndSet, Finset.mem_filter] at hx
    rcases hx with ⟨_, Q, hQne, hQR, hQlast⟩
    have hQinfo := posaReach_isSimplePath hP hQR
    refine ⟨Q.reverse, isSimplePath_reverse hQinfo.1, by rw [List.length_reverse, hQinfo.2.2.1, hPmax],
      List.reverse_ne_nil_iff.mpr hQne, ?_⟩
    rw [List.getElem_reverse]
    have hidx : Q.length - 1 - 0 = Q.length - 1 := by omega
    simp only [hidx]
    rw [← List.getLast_eq_getElem hQne]
    exact hQlast
  let orderedBoosters : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => ∃ hne : p.1 ≠ p.2, IsBooster G (mkEdge hne))
  have hord_ge : ∀ x ∈ A, n < 4 * (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).card := by
    intro x hx
    obtain ⟨Qx, hQx, hQxmax, hQxne, hQx0⟩ := hexQ x hx
    have hBx := hend_large Qx hQx hQxmax
    have hsub : posaEndSet G Qx ⊆ Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne)) := by
      intro y hy
      rw [posaEndSet, Finset.mem_filter] at hy
      rcases hy with ⟨_, R, hRne, hRR, hRlast⟩
      have hRinfo := posaReach_isSimplePath hQx hRR
      obtain ⟨hne', hboost⟩ := endpoints_of_maxPath_booster (by omega) hexp.1 hnotHam hRinfo.1
        (hRinfo.2.2.1.trans hQxmax)
      have hR0 : R[0]'(List.length_pos_iff.mpr hRinfo.1.2.1) = x := hRinfo.2.2.2.trans hQx0
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne_xy : x ≠ y := by rw [← hR0, ← hRlast]; exact hne'
      have hmk_eq : mkEdge hne_xy = mkEdge hne' := by
        apply Subtype.ext; simp [mkEdge, hR0, hRlast]
      exact ⟨hne_xy, hmk_eq ▸ hboost⟩
    have hle := Finset.card_le_card hsub
    omega
  have hord_total : n ^ 2 < 16 * orderedBoosters.card := by
    have h1 : A.card * n < 4 * ∑ x ∈ A, (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).card := by
      have hlt : ∑ _x ∈ A, n < ∑ x ∈ A, 4 * (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).card := by
        refine Finset.sum_lt_sum (fun x hx => le_of_lt (hord_ge x hx)) ?_
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact ⟨x₀, hx₀, hord_ge x₀ hx₀⟩
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
      exact hlt
    have hsum_le :
        ∑ x ∈ A, (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).card ≤
        orderedBoosters.card := by
      have h2 : ∑ x ∈ A, (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).card =
          (A.biUnion (fun x => (Finset.univ.filter (fun y => ∃ hne : x ≠ y, IsBooster G (mkEdge hne))).image (fun y => (x, y)))).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        · intro x₁ _ x₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [h2]
      apply Finset.card_le_card
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨x, _, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    nlinarith
  -- Map each ordered booster `(x, y)` to the unordered edge `mkEdge hxy`; each edge has at most 2 preimages.
  let boostEdges := (Finset.univ : Finset (EdgeSet n)).filter (fun e => IsBooster G e)
  have htwo_to_one : orderedBoosters.card ≤ 2 * boostEdges.card := by
    let f : Fin n × Fin n → EdgeSet n := fun p =>
      if h : p.1 ≠ p.2 then mkEdge h else mkEdge (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by
        intro h'; have := congrArg Fin.val h'; simp at this)
    have hf_maps : ∀ p ∈ orderedBoosters, f p ∈ boostEdges := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hb⟩
      have hfp : f p = mkEdge hne := by dsimp only [f]; simp [hne]
      rw [hfp, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hb⟩
    have hfiber : ∀ e ∈ boostEdges, (orderedBoosters.filter (fun p => f p = e)).card ≤ 2 := by
      intro ⟨e, he⟩ hmem
      revert he hmem
      refine Sym2.ind (fun u v => ?_) e
      intro huv _
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using huv
      have hsub : orderedBoosters.filter (fun p => f p = ⟨s(u, v), huv⟩) ⊆ {(u, v), (v, u)} := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases (Finset.mem_filter.mp hp.1).2 with ⟨hpne, _⟩
        have hfp : f p = mkEdge hpne := by dsimp only [f]; simp [hpne]
        have heq : s(p.1, p.2) = s(u, v) := congrArg Subtype.val (hfp.symm.trans hp.2)
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp_eq : p = (u, v) := Prod.ext h1 h2
          rw [hp_eq]; exact Finset.mem_insert_self _ _
        · have hp_eq : p = (v, u) := Prod.ext h1 h2
          rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    calc
      orderedBoosters.card
          = ∑ e ∈ boostEdges, (orderedBoosters.filter (fun p => f p = e)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hf_maps]
      _ ≤ ∑ _e ∈ boostEdges, 2 := Finset.sum_le_sum hfiber
      _ = 2 * boostEdges.card := by simp [mul_comm]
  dsimp only [boostEdges] at htwo_to_one
  omega

/-! ### Part 3: Exact Hypergeometric Tail Bounds in `G(n, m₁)` -/

/-- Falling-factorial inclusion bound:
`((N - k).choose (m - k) : ℝ) / (N.choose m : ℝ) ≤ (m / N) ^ k` for `k ≤ m ≤ N`. -/
private lemma choose_inclusion_ratio_le {N m k : ℕ} (hkm : k ≤ m) (hmN : m ≤ N) (hN : 0 < N) :
    ((N - k).choose (m - k) : ℝ) / (N.choose m : ℝ) ≤ ((m : ℝ) / (N : ℝ)) ^ k := by
  have hpos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
  rw [div_le_iff₀ hpos]
  -- Prove `N ^ k * (N - k).choose (m - k) ≤ m ^ k * N.choose m` in `ℕ` by induction on `k`!
  have hnat : N ^ k * (N - k).choose (m - k) ≤ m ^ k * N.choose m := by
    induction k with
    | zero => simp
    | succ r ih =>
      have hih := ih (by omega)
      -- Use `(N - r) * (N - (r + 1)).choose (m - (r + 1)) = (m - r) * (N - r).choose (m - r)`.
      have hstep : (N - r) * (N - (r + 1)).choose (m - (r + 1)) =
          (m - r) * (N - r).choose (m - r) := by
        have h1 := Nat.choose_mul (n := N - r) (k := m - r) (s := 1) (by omega)
        simp only [Nat.choose_one_right] at h1
        have hNr : N - r - 1 = N - (r + 1) := by omega
        have hmr : m - r - 1 = m - (r + 1) := by omega
        rw [hNr, hmr] at h1
        linarith
      have hN_mul_step : N * (m - r) ≤ m * (N - r) := by
        have h1 : N * m = N * (m - r) + N * r := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : m * N = m * (N - r) + m * r := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        have hcomm : N * m = m * N := mul_comm N m
        have h3 : m * r ≤ N * r := Nat.mul_le_mul_right r hmN
        omega
      have hNr_pos : 0 < N - r := by omega
      have hchain : (N - r) * (N ^ (r + 1) * (N - (r + 1)).choose (m - (r + 1))) ≤
          (N - r) * (m ^ (r + 1) * N.choose m) := by
        calc
          (N - r) * (N ^ (r + 1) * (N - (r + 1)).choose (m - (r + 1)))
              = N ^ r * N * ((N - r) * (N - (r + 1)).choose (m - (r + 1))) := by
            rw [pow_succ]; ring
          _ = N ^ r * (N * (m - r)) * (N - r).choose (m - r) := by rw [hstep]; ring
          _ ≤ N ^ r * (m * (N - r)) * (N - r).choose (m - r) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_mul_step)
          _ = (N - r) * m * (N ^ r * (N - r).choose (m - r)) := by ring
          _ ≤ (N - r) * m * (m ^ r * N.choose m) := Nat.mul_le_mul_left _ hih
          _ = (N - r) * (m ^ (r + 1) * N.choose m) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hchain hNr_pos
  have hreal : ((N : ℝ) ^ k) * ((N - k).choose (m - k) : ℝ) ≤
      ((m : ℝ) ^ k) * (N.choose m : ℝ) := by
    exact_mod_cast hnat
  rw [div_pow]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hNk_pos]
  linarith

/-- Falling-factorial disjointness bound:
`((N - k).choose m : ℝ) / (N.choose m : ℝ) ≤ Real.exp (- (k * m : ℝ) / N)` for `m ≤ N`, `N > 0`. -/
private lemma choose_disjoint_ratio_le {N m k : ℕ} (hmN : m ≤ N) (hN : 0 < N) :
    ((N - k).choose m : ℝ) / (N.choose m : ℝ) ≤ Real.exp (- ((k : ℝ) * (m : ℝ) / (N : ℝ))) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hbig : N - k < m
  · rw [Nat.choose_eq_zero_of_lt hbig, Nat.cast_zero, zero_div]
    exact le_of_lt (Real.exp_pos _)
  · push Not at hbig
    have hpos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    -- First show `(N - k).choose m / N.choose m ≤ ((N - k) / N) ^ m`.
    have hpow : ((N - k).choose m : ℝ) / (N.choose m : ℝ) ≤ (((N - k : ℕ) : ℝ) / (N : ℝ)) ^ m := by
      rw [div_le_iff₀ hpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ m)]
      have hnat : ∀ m' ≤ N, m' ≤ N - k → (N - k).choose m' * N ^ m' ≤ (N - k) ^ m' * N.choose m' := by
        intro m'
        induction m' with
        | zero => intro _ _; simp
        | succ r ih =>
          intro hrN hrNk
          have hih := ih (by omega) (by omega)
          have h1 : (N - k).choose (r + 1) * (r + 1) = (N - k).choose r * (N - k - r) := by
            have := Nat.choose_succ_right_eq (N - k) r
            linarith
          have h2 : N.choose (r + 1) * (r + 1) = N.choose r * (N - r) := by
            have := Nat.choose_succ_right_eq N r
            linarith
          have hcross : (N - k - r) * N ≤ (N - k) * (N - r) := by
            have ha : N - k ≤ N := Nat.sub_le N k
            have hb : (N - k - r) * N + r * N = (N - k) * N := by
              rw [← add_mul, Nat.sub_add_cancel (by omega)]
            have hc : (N - k) * (N - r) + (N - k) * r = (N - k) * N := by
              rw [← mul_add, Nat.sub_add_cancel (by omega)]
            have hd : (N - k) * r ≤ r * N := by
              rw [mul_comm r N]; exact Nat.mul_le_mul_right r ha
            omega
          have hr1_pos : 0 < r + 1 := Nat.succ_pos r
          have hchain : ((N - k).choose (r + 1) * N ^ (r + 1)) * (r + 1) ≤
              ((N - k) ^ (r + 1) * N.choose (r + 1)) * (r + 1) := by
            calc
              ((N - k).choose (r + 1) * N ^ (r + 1)) * (r + 1)
                  = ((N - k).choose (r + 1) * (r + 1)) * N ^ (r + 1) := by ring
              _ = ((N - k).choose r * (N - k - r)) * (N ^ r * N) := by rw [h1, pow_succ]
              _ = ((N - k).choose r * N ^ r) * ((N - k - r) * N) := by ring
              _ ≤ ((N - k) ^ r * N.choose r) * ((N - k) * (N - r)) :=
                Nat.mul_le_mul hih hcross
              _ = (N - k) ^ (r + 1) * (N.choose r * (N - r)) := by rw [pow_succ]; ring
              _ = ((N - k) ^ (r + 1) * N.choose (r + 1)) * (r + 1) := by rw [← h2]; ring
          exact Nat.le_of_mul_le_mul_right hchain hr1_pos
      exact_mod_cast hnat m hmN hbig
    -- Now `((N - k) / N) ^ m = (1 - k / N) ^ m ≤ exp (- k / N) ^ m = exp (- k * m / N)`.
    have hkN : k ≤ N := by omega
    have hbase : ((N - k : ℕ) : ℝ) / (N : ℝ) = 1 - (k : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hkN, sub_div, div_self (ne_of_gt (by positivity : (0 : ℝ) < (N : ℝ)))]
    have h1 : 1 - (k : ℝ) / (N : ℝ) ≤ Real.exp (- ((k : ℝ) / (N : ℝ))) := by
      have := Real.add_one_le_exp (- ((k : ℝ) / (N : ℝ)))
      linarith
    have hnonneg : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
      rw [← hbase]; positivity
    calc
      ((N - k).choose m : ℝ) / (N.choose m : ℝ)
          ≤ (1 - (k : ℝ) / (N : ℝ)) ^ m := by rw [← hbase]; exact hpow
      _ ≤ (Real.exp (- ((k : ℝ) / (N : ℝ)))) ^ m := pow_le_pow_left₀ hnonneg h1 m
      _ = Real.exp (- ((k : ℝ) * (m : ℝ) / (N : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Exact probability that a fixed subset `A : Finset (EdgeSet n)` is contained in `G ~ G(n, m)`. -/
private lemma gnm_prob_subset_le {n m : ℕ} (hm : m ≤ n.choose 2) (hn : 2 ≤ n)
    (A : Finset (EdgeSet n)) :
    uniformGnmProb n m (fun G => A ⊆ edgesOfG G) ≤
      ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) ^ A.card := by
  set N := n.choose 2
  have hNpos : 0 < N := by
    have : 2 ≤ n := hn
    exact Nat.choose_pos this
  by_cases hAm : m < A.card
  · have hempty : ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => A ⊆ edgesOfG (graphOfEdges n E)) = ∅ := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_powersetCard, edgesOfG_graphOfEdges,
        Finset.notMem_empty, iff_false, not_and]
      intro hE hsub
      have := Finset.card_le_card hsub
      omega
    rw [uniformGnmProb_eq]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hAm
    have hcard_eq :
        (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => A ⊆ edgesOfG (graphOfEdges n E))).card =
        (N - A.card).choose (m - A.card) := by
      have hbij :
          (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
            (fun E => A ⊆ edgesOfG (graphOfEdges n E))).card =
          (((Finset.univ : Finset (EdgeSet n)) \ A).powersetCard (m - A.card)).card := by
        refine Finset.card_bij (fun E _ => E \ A) ?_ ?_ ?_
        · intro E hE
          rw [Finset.mem_filter, Finset.mem_powersetCard, edgesOfG_graphOfEdges] at hE
          rw [Finset.mem_powersetCard]
          refine ⟨fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE.2, hE.1.2]
        · intro E₁ hE₁ E₂ hE₂ heq
          rw [Finset.mem_filter, edgesOfG_graphOfEdges] at hE₁ hE₂
          ext e
          by_cases he : e ∈ A
          · exact ⟨fun _ => hE₂.2 he, fun _ => hE₁.2 he⟩
          · have := Finset.ext_iff.mp heq e
            simpa [Finset.mem_sdiff, he] using this
        · intro D hD
          rw [Finset.mem_powersetCard] at hD
          have hdisj : Disjoint A D := by
            rw [Finset.disjoint_right]
            intro e heD
            exact (Finset.mem_sdiff.mp (hD.1 heD)).2
          refine ⟨A ∪ D, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard, edgesOfG_graphOfEdges]
            exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hD.2]; omega⟩,
              Finset.subset_union_left⟩
          · ext e
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hnot⟩
              · exact absurd h1 hnot
              · exact h2
            · intro heD
              exact ⟨Or.inr heD, fun h1 => Finset.disjoint_left.mp hdisj h1 heD⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, card_edgeSet]
    rw [uniformGnmProb_eq]
    rw [hcard_eq]
    exact choose_inclusion_ratio_le hAm hm hNpos

/-- Exact probability that a fixed subset `A : Finset (EdgeSet n)` is disjoint from `G ~ G(n, m)`. -/
private lemma gnm_prob_disjoint_le {n m : ℕ} (hm : m ≤ n.choose 2) (hn : 2 ≤ n)
    (A : Finset (EdgeSet n)) :
    uniformGnmProb n m (fun G => Disjoint A (edgesOfG G)) ≤
      Real.exp (- ((A.card : ℝ) * (m : ℝ) / ((n.choose 2 : ℕ) : ℝ))) := by
  set N := n.choose 2
  have hNpos : 0 < N := Nat.choose_pos hn
  have hcard_eq :
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => Disjoint A (edgesOfG (graphOfEdges n E)))).card =
      (N - A.card).choose m := by
    have hfilt :
        ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => Disjoint A (edgesOfG (graphOfEdges n E))) =
        ((Finset.univ : Finset (EdgeSet n)) \ A).powersetCard m := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_powersetCard, edgesOfG_graphOfEdges,
        true_and, Finset.disjoint_right, Finset.subset_iff, Finset.mem_sdiff,
        Finset.mem_univ]
      tauto
    rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, card_edgeSet]
  rw [uniformGnmProb_eq]
  rw [hcard_eq]
  exact choose_disjoint_ratio_le hm hNpos

/-- Exact probability that a fixed vertex `v` has degree `≤ d₀` in `G ~ G(n, m)`. -/
private lemma gnm_prob_deg_le {n m d₀ : ℕ} (hn : 2 ≤ n) (hm : m ≤ n.choose 2)
    (hmargin : n - 1 + m < n.choose 2) (v : Fin n) :
    uniformGnmProb n m (fun G => (Finset.univ.filter (fun u => G.Adj v u)).card ≤ d₀) ≤
      (∑ j ∈ Finset.range (d₀ + 1),
        (((n - 1).choose j : ℕ) : ℝ) *
        ((m : ℝ) / (((n.choose 2 - (n - 1) - m : ℕ) : ℝ))) ^ j) *
      Real.exp (- (((n - 1 : ℕ) : ℝ) * (m : ℝ) / ((n.choose 2 : ℕ) : ℝ))) := by
  set N := n.choose 2
  have hNpos : 0 < N := Nat.choose_pos hn
  set M := N - (n - 1)
  have hmM : m < M := by omega
  -- Let `Iv` be the `n - 1` edges incident to `v`.
  let Iv : Finset (EdgeSet n) := Finset.univ.filter (fun e => v ∈ e.1)
  have hIv_card : Iv.card = n - 1 := by
    have hbij : ((Finset.univ : Finset (Fin n)).erase v).card = Iv.card := by
      refine Finset.card_bij (fun u hu => mkEdge (Finset.ne_of_mem_erase hu).symm) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [mkEdge]⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have hv1 : v ≠ u₁ := (Finset.ne_of_mem_erase hu₁).symm
        have hv2 : v ≠ u₂ := (Finset.ne_of_mem_erase hu₂).symm
        have hsym : s(v, u₁) = s(v, u₂) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd h1 hv2
      · intro ⟨e, he⟩ hmem
        have hve : v ∈ e := (Finset.mem_filter.mp hmem).2
        clear hmem
        revert he hve
        refine Sym2.ind (fun a b => ?_) e
        intro hab hvab
        have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab
        rw [Sym2.mem_iff] at hvab
        rcases hvab with rfl | rfl
        · refine ⟨b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, Subtype.ext rfl⟩
        · refine ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Subtype.ext Sym2.eq_swap⟩
    rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  -- For any `E : Finset (EdgeSet n)`, `deg_{graphOfEdges n E}(v) = (E ∩ Iv).card`.
  have hdeg_eq : ∀ E : Finset (EdgeSet n),
      (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card = (E ∩ Iv).card := by
    intro E
    refine Finset.card_bij (fun u hu => mkEdge ((Finset.mem_filter.mp hu).2.1)) ?_ ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hne, hmem⟩
      exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkEdge]⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hsym : s(v, u₁) = s(v, u₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact absurd h1 ((Finset.mem_filter.mp hu₂).2.1)
    · intro ⟨e, he⟩ hmem
      have heE : ⟨e, he⟩ ∈ E := (Finset.mem_inter.mp hmem).1
      have hve : v ∈ e := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
      clear hmem
      revert he heE hve
      refine Sym2.ind (fun a b => ?_) e
      intro hab heE hvab
      have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab
      rw [Sym2.mem_iff] at hvab
      rcases hvab with rfl | rfl
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, heE⟩, Subtype.ext rfl⟩
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, ?_⟩, Subtype.ext Sym2.eq_swap⟩
        convert heE using 1
        exact Subtype.ext Sym2.eq_swap
  -- Count `E ∈ univ.powersetCard m` with `(E ∩ Iv).card = j`.
  have hcount_j : ∀ j : ℕ,
      (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)).card ≤
      (n - 1).choose j * M.choose (m - j) := by
    intro j
    by_cases hjm : m < j
    · have hempty : ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => (E ∩ Iv).card = j) = ∅ := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro hE hcard
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E) (s₂ := Iv))
        omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · push Not at hjm
      have hcard_prod :
          ((Iv.powersetCard j) ×ˢ (((Finset.univ : Finset (EdgeSet n)) \ Iv).powersetCard (m - j))).card =
          (n - 1).choose j * M.choose (m - j) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          card_edgeSet, hIv_card]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn (fun E => (E ∩ Iv, E \ Iv)) ?_ ?_
      · intro E hE
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hE
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hE.2⟩,
          ⟨fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩, ?_⟩⟩
        have hdisj : Disjoint (E ∩ Iv) (E \ Iv) := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
        have hun : (E ∩ Iv) ∪ (E \ Iv) = E := by ext e; by_cases h : e ∈ Iv <;> simp [h]
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, hE.1.2, hE.2] at hsum
        dsimp only
        omega
      · intro E₁ _ E₂ _ heq
        have h1 : E₁ ∩ Iv = E₂ ∩ Iv := (Prod.mk.inj heq).1
        have h2 : E₁ \ Iv = E₂ \ Iv := (Prod.mk.inj heq).2
        have hu1 : (E₁ ∩ Iv) ∪ (E₁ \ Iv) = E₁ := by ext e; by_cases h : e ∈ Iv <;> simp [h]
        have hu2 : (E₂ ∩ Iv) ∪ (E₂ \ Iv) = E₂ := by ext e; by_cases h : e ∈ Iv <;> simp [h]
        rw [← hu1, ← hu2, h1, h2]
  -- Ratio bound `M.choose (m - j) / M.choose m ≤ (m / (M - m)) ^ j` for `j ≤ m`:
  have hratio_le : ∀ j ≤ m,
      (M.choose (m - j) : ℝ) / (M.choose m : ℝ) ≤ ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j := by
    intro j hjm
    have hMpos : (0 : ℝ) < (M.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hmM)
    have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - m by omega)
    rw [div_le_iff₀ hMpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hMm_pos j)]
    have hnat : M.choose (m - j) * (M - m) ^ j ≤ m ^ j * M.choose m := by
      induction j with
      | zero => simp
      | succ r ih =>
        have hih := ih (by omega)
        -- `M.choose (m - (r + 1)) * (M - (m - (r + 1))) = M.choose (m - r) * (m - r)`.
        have hstep : M.choose (m - (r + 1)) * (M - (m - (r + 1))) =
            M.choose (m - r) * (m - r) := by
          have h1 := Nat.choose_succ_right_eq M (m - (r + 1))
          have hmr : m - (r + 1) + 1 = m - r := by omega
          rw [hmr] at h1
          linarith
        have h1 : M - m ≤ M - (m - (r + 1)) := by omega
        have h2 : m - r ≤ m := Nat.sub_le m r
        calc
          M.choose (m - (r + 1)) * (M - m) ^ (r + 1)
              = (M.choose (m - (r + 1)) * (M - m)) * (M - m) ^ r := by rw [pow_succ]; ring
          _ ≤ (M.choose (m - (r + 1)) * (M - (m - (r + 1)))) * (M - m) ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = (M.choose (m - r) * (m - r)) * (M - m) ^ r := by rw [hstep]
          _ = (m - r) * (M.choose (m - r) * (M - m) ^ r) := by ring
          _ ≤ m * (m ^ r * M.choose m) := Nat.mul_le_mul h2 hih
          _ = m ^ (r + 1) * M.choose m := by rw [pow_succ]; ring
    exact_mod_cast hnat
  -- Split `deg(v) ≤ d₀` over `j ∈ Finset.range (d₀ + 1)`.
  have htotal_le :
      ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
        (fun E => (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card ≤ d₀)).card : ℝ) ≤
      (∑ j ∈ Finset.range (d₀ + 1),
        (((n - 1).choose j : ℕ) : ℝ) * ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j) * (M.choose m : ℝ) := by
    have hsplit :
        (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card ≤ d₀)).card ≤
        ∑ j ∈ Finset.range (d₀ + 1),
          (((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)).card := by
      have hsub :
          ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
            (fun E => (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card ≤ d₀) ⊆
          (Finset.range (d₀ + 1)).biUnion (fun j =>
            ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)) := by
        intro E hE
        rw [Finset.mem_filter] at hE
        rw [Finset.mem_biUnion]
        refine ⟨(E ∩ Iv).card, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hE.1, rfl⟩⟩
        rw [← hdeg_eq E]; omega
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsplitR :
        ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card ≤ d₀)).card : ℝ) ≤
        ∑ j ∈ Finset.range (d₀ + 1),
          ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)).card : ℝ) := by
      exact_mod_cast hsplit
    refine hsplitR.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hjm : j ≤ m
    · have hcR :
          ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)).card : ℝ) ≤
          (((n - 1).choose j : ℕ) : ℝ) * (M.choose (m - j) : ℝ) := by
        exact_mod_cast hcount_j j
      have hMpos : (0 : ℝ) < (M.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hmM)
      have hrj := (div_le_iff₀ hMpos).mp (hratio_le j hjm)
      calc
        ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter (fun E => (E ∩ Iv).card = j)).card : ℝ)
            ≤ (((n - 1).choose j : ℕ) : ℝ) * (M.choose (m - j) : ℝ) := hcR
        _ ≤ (((n - 1).choose j : ℕ) : ℝ) * (((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j * (M.choose m : ℝ)) :=
          mul_le_mul_of_nonneg_left hrj (by positivity)
        _ = (((n - 1).choose j : ℕ) : ℝ) * ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j * (M.choose m : ℝ) := by ring
    · have hempty : ((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
          (fun E => (E ∩ Iv).card = j) = ∅ := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro hE hcard
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E) (s₂ := Iv))
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  rw [uniformGnmProb_eq]
  have hNchoose_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hdisj := choose_disjoint_ratio_le (N := N) (m := m) (k := n - 1) hm hNpos
  calc
    ((((Finset.univ : Finset (EdgeSet n)).powersetCard m).filter
      (fun E => (Finset.univ.filter (fun u => (graphOfEdges n E).Adj v u)).card ≤ d₀)).card : ℝ) /
      (N.choose m : ℝ)
        ≤ ((∑ j ∈ Finset.range (d₀ + 1),
            (((n - 1).choose j : ℕ) : ℝ) * ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j) * (M.choose m : ℝ)) /
          (N.choose m : ℝ) := div_le_div_of_nonneg_right htotal_le (le_of_lt hNchoose_pos)
    _ = (∑ j ∈ Finset.range (d₀ + 1),
          (((n - 1).choose j : ℕ) : ℝ) * ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j) *
        ((M.choose m : ℝ) / (N.choose m : ℝ)) := by ring
    _ ≤ (∑ j ∈ Finset.range (d₀ + 1),
          (((n - 1).choose j : ℕ) : ℝ) * ((m : ℝ) / ((M - m : ℕ) : ℝ)) ^ j) *
        Real.exp (- (((n - 1 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdisj (Finset.sum_nonneg (fun _ _ => by positivity))

/-! ### Part 4: Elementary Binomial & Exponential-Logarithm Inequalities -/

/-- For every `x ≥ 0` and `k : ℕ`, `x ^ k / k! ≤ Real.exp x`. -/
private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hsingle : x ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  exact hsingle.trans hsum

/-- Classic Stirling-free binomial upper bound: for `k ≥ 1`,
`(n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k`. -/
private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hdesc : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hdescR : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hdesc
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdescR
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := pow_div_factorial_le_exp (le_of_lt hk_pos) k
  have h3 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [div_pow]; field_simp [ne_of_gt hk_pos]
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
      rw [← mul_pow]; congr 1; ring

/-- Elementary bound `Real.exp 1 ≤ 3`. -/
private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- For any `c > 0` and `k : ℕ`, `t ^ k * exp (- c * t) → 0` as `t → ∞`:
explicitly, for all `t > 0`, `t ^ k * exp (- c * t) ≤ (k + 1)! / (c ^ (k + 1) * t)`. -/
private lemma pow_mul_exp_neg_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (k : ℕ) :
    t ^ k * Real.exp (- (c * t)) ≤ ((k + 1).factorial : ℝ) / (c ^ (k + 1) * t) := by
  have h1 : (c * t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c * t) :=
    pow_div_factorial_le_exp (le_of_lt (mul_pos hc ht)) (k + 1)
  have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hmul : (c * t) ^ (k + 1) * Real.exp (- (c * t)) ≤ ((k + 1).factorial : ℝ) := by
    have h2 : (c * t) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (c * t) := by
      have := (div_le_iff₀ hfac_pos).mp h1
      linarith
    calc
      (c * t) ^ (k + 1) * Real.exp (- (c * t))
          ≤ (((k + 1).factorial : ℝ) * Real.exp (c * t)) * Real.exp (- (c * t)) :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
      _ = ((k + 1).factorial : ℝ) * (Real.exp (c * t) * Real.exp (- (c * t))) := by ring
      _ = ((k + 1).factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [le_div_iff₀ (mul_pos (pow_pos hc (k + 1)) ht)]
  calc
    t ^ k * Real.exp (- (c * t)) * (c ^ (k + 1) * t)
        = (c * t) ^ (k + 1) * Real.exp (- (c * t)) := by rw [mul_pow, pow_succ]; ring
    _ ≤ ((k + 1).factorial : ℝ) := hmul

/-- For all `x ≥ 1` and `m : ℕ` with `m ≥ 1`, `Real.log x ≤ x` and `Real.log (Real.log x) ≤ Real.log x`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have h := Real.log_le_sub_one_of_pos hx
  linarith

/-! ### Part 5: Expansion and Connectivity in `G(n, m₁)` -/

/-- Edges inside a vertex subset `U ⊆ Fin n`. -/
noncomputable def edgesIn {n : ℕ} (U : Finset (Fin n)) : Finset (EdgeSet n) :=
  Finset.univ.filter (fun e => ∀ x ∈ e.1, x ∈ U)

lemma card_edgesIn {n : ℕ} (U : Finset (Fin n)) : (edgesIn U).card = U.card.choose 2 := by
  have hbij : (edgesIn U).card = (U.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro ⟨e, he⟩ hmem
      rw [edgesIn, Finset.mem_filter] at hmem
      revert he hmem
      refine Sym2.ind (fun u v => ?_) e
      intro huv hmem
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using huv
      rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hmem.2 u (by simp)
      · rw [hx]; exact hmem.2 v (by simp)
    · intro ⟨e₁, he₁⟩ hmem1 ⟨e₂, he₂⟩ hmem2 heq
      clear hmem1 hmem2
      apply Subtype.ext
      dsimp only at heq
      revert he₁ he₂ heq
      refine Sym2.ind (fun a b => Sym2.ind (fun c d => ?_) e₂) e₁
      intro hab hcd hset
      have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab
      have hset' : ({a, b} : Finset (Fin n)) = {c, d} := by
        simpa [Sym2.toFinset_mk_eq] using hset
      have ha : a ∈ ({c, d} : Finset (Fin n)) := hset' ▸ by simp
      have hb : b ∈ ({c, d} : Finset (Fin n)) := hset' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h1
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT.2
      refine ⟨mkEdge huv, ?_, by simp [mkEdge, Sym2.toFinset_mk_eq]⟩
      rw [edgesIn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      simp only [mkEdge, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hT.1 (by simp)
      · exact hT.1 (by simp)
  rw [hbij, Finset.card_powersetCard]

/-- Edges crossing between two disjoint vertex subsets `S, T ⊆ Fin n`. -/
noncomputable def edgesBetween {n : ℕ} (S T : Finset (Fin n)) : Finset (EdgeSet n) :=
  Finset.univ.filter (fun e => ∃ u ∈ S, ∃ v ∈ T, e.1 = s(u, v))

lemma card_edgesBetween {n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    (edgesBetween S T).card = S.card * T.card := by
  have hbij : (S ×ˢ T).card = (edgesBetween S T).card := by
    refine Finset.card_bij (fun (p : Fin n × Fin n) hp => mkEdge (fun (h : p.1 = p.2) => by
        have h1 : p.1 ∈ S := (Finset.mem_product.mp hp).1
        have h2 : p.2 ∈ T := (Finset.mem_product.mp hp).2
        rw [← h] at h2
        exact Finset.disjoint_left.mp hdisj h1 h2)) ?_ ?_ ?_
    · intro p hp
      rw [edgesBetween, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).1
          (by rw [h1]; exact (Finset.mem_product.mp hp₂).2)
    · intro ⟨e, he⟩ hmem
      rw [edgesBetween, Finset.mem_filter] at hmem
      rcases hmem.2 with ⟨u, huS, v, hvT, heq⟩
      refine ⟨(u, v), Finset.mem_product.mpr ⟨huS, hvT⟩, Subtype.ext heq.symm⟩
  rw [← hbij, Finset.card_product]

/-- Deterministic sufficiency for `IsPosaExpander G`:
if `δ(G) ≥ 20`, no subset `U` with `20 ≤ |U| ≤ umax` spans `≥ 3 |U|` edges,
no disjoint pair `(S, T)` with `s_min ≤ |S| ≤ n/4` and `|T| = n - 3|S|` has 0 crossing edges,
and no set `C` with `n/4 < |C| ≤ n/2` has 0 crossing edges to `V \ C`,
then `G` is a connected Pósa expander! -/
private lemma isPosaExpander_of_good_events {n smin : ℕ} (hn : 4 ≤ n) (_hsmin : 1 ≤ smin)
    {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, 20 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card)
    (hsmall : ∀ U : Finset (Fin n), 20 ≤ U.card → U.card ≤ 3 * smin →
      (edgesIn U ∩ edgesOfG G).card < 3 * U.card)
    (hcut : ∀ S T : Finset (Fin n), Disjoint S T → smin ≤ S.card → 4 * S.card ≤ n →
      T.card = n - 3 * S.card → ¬ Disjoint (edgesBetween S T) (edgesOfG G))
    (hconnCut : ∀ C : Finset (Fin n), n < 4 * C.card → 2 * C.card ≤ n →
      ¬ Disjoint (edgesBetween C (Finset.univ \ C)) (edgesOfG G)) :
    IsPosaExpander G := by
  -- First prove expansion: `∀ S, 1 ≤ S.card → 4 * S.card ≤ n → 2 * S.card ≤ (extNbrs G S).card`.
  have hexp : ∀ S : Finset (Fin n), 1 ≤ S.card → 4 * S.card ≤ n → 2 * S.card ≤ (extNbrs G S).card := by
    intro S hS1 hS4
    by_contra hlt
    push Not at hlt
    by_cases hSsmall : S.card ≤ smin
    · -- Small regime: `U = S ∪ extNbrs G S` has `20 ≤ |U| ≤ 3 * smin` and `≥ 3 * |U|` edges!
      set U := S ∪ extNbrs G S
      have hdisjSU : Disjoint S (extNbrs G S) := by
        rw [Finset.disjoint_right]
        intro v hv; exact (Finset.mem_filter.mp hv).2.1
      have hUcard : U.card = S.card + (extNbrs G S).card := Finset.card_union_of_disjoint hdisjSU
      have hUle : U.card ≤ 3 * S.card - 1 := by omega
      have hUge20 : 20 ≤ U.card := by
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hsub : Finset.univ.filter (fun u => G.Adj v₀ u) ⊆ U := by
          intro u hu
          have hadj : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
          by_cases huS : u ∈ S
          · exact Finset.mem_union_left _ huS
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, v₀, hv₀, hadj⟩)
        exact (hdeg v₀).trans (Finset.card_le_card hsub)
      -- Every edge incident to `v ∈ S` has both endpoints in `U`, so `2 * |edgesIn U ∩ E(G)| ≥ ∑_{v ∈ S} deg(v) ≥ 20 |S|`.
      have hdeg_sum : 20 * S.card ≤ 2 * (edgesIn U ∩ edgesOfG G).card := by
        have h1 : 20 * S.card ≤ ∑ v ∈ S, (Finset.univ.filter (fun u => G.Adj v u)).card := by
          calc
            20 * S.card = ∑ _v ∈ S, 20 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun v _ => hdeg v)
        -- Map ordered pairs `(v, u)` with `v ∈ S, G.Adj v u` into `edgesIn U ∩ edgesOfG G` (at most 2-to-1).
        let ordPairs : Finset (Fin n × Fin n) :=
          (S ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
        have hord_card : ordPairs.card = ∑ v ∈ S, (Finset.univ.filter (fun u => G.Adj v u)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
          · intro ⟨v, u⟩ h
            rw [Finset.mem_sigma, Finset.mem_filter] at h
            exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, h.2.2⟩, rfl⟩
        let f : Fin n × Fin n → EdgeSet n := fun p =>
          if h : p.1 ≠ p.2 then mkEdge h else mkEdge (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by
            intro h'; have := congrArg Fin.val h'; simp at this)
        have hf_maps : ∀ p ∈ ordPairs, f p ∈ edgesIn U ∩ edgesOfG G := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          have hne : p.1 ≠ p.2 := G.ne_of_adj hp.2
          have hfp : f p = mkEdge hne := by dsimp only [f]; simp [hne]
          rw [hfp, Finset.mem_inter, edgesIn, Finset.mem_filter, mem_edgesOfG_mkEdge]
          refine ⟨⟨Finset.mem_univ _, fun x hx => ?_⟩, hp.2⟩
          simp only [mkEdge, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ hp.1.1
          · by_cases hp2S : p.2 ∈ S
            · exact Finset.mem_union_left _ hp2S
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2S, p.1, hp.1.1, hp.2⟩)
        have hfiber : ∀ e ∈ edgesIn U ∩ edgesOfG G, (ordPairs.filter (fun p => f p = e)).card ≤ 2 := by
          intro ⟨e, he⟩ hmem
          revert he hmem
          refine Sym2.ind (fun a b => ?_) e
          intro hab _
          have hsub : ordPairs.filter (fun p => f p = ⟨s(a, b), hab⟩) ⊆ {(a, b), (b, a)} := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have hne : p.1 ≠ p.2 := G.ne_of_adj (Finset.mem_filter.mp hp.1).2
            have hfp : f p = mkEdge hne := by dsimp only [f]; simp [hne]
            have heq : s(p.1, p.2) = s(a, b) := congrArg Subtype.val (hfp.symm.trans hp.2)
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp_eq : p = (a, b) := Prod.ext h1 h2
              rw [hp_eq]; exact Finset.mem_insert_self _ _
            · have hp_eq : p = (b, a) := Prod.ext h1 h2
              rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
        have hle2 : ordPairs.card ≤ 2 * (edgesIn U ∩ edgesOfG G).card := by
          calc
            ordPairs.card = ∑ e ∈ edgesIn U ∩ edgesOfG G, (ordPairs.filter (fun p => f p = e)).card := by
              rw [← Finset.card_eq_sum_card_fiberwise hf_maps]
            _ ≤ ∑ _e ∈ edgesIn U ∩ edgesOfG G, 2 := Finset.sum_le_sum hfiber
            _ = 2 * (edgesIn U ∩ edgesOfG G).card := by simp [mul_comm]
        omega
      have hbad := hsmall U hUge20 (by omega)
      omega
    · -- Large regime `smin < S.card ≤ n/4`: take `T ⊆ univ \ (S ∪ extNbrs G S)` of size `n - 3 * S.card`.
      set rem := Finset.univ \ (S ∪ extNbrs G S)
      have hrem_card : n - 3 * S.card ≤ rem.card := by
        have h1 : (S ∪ extNbrs G S).card ≤ S.card + (extNbrs G S).card := Finset.card_union_le _ _
        have h2 : rem.card = n - (S ∪ extNbrs G S).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem_card
      have hdisjST : Disjoint S T := by
        rw [Finset.disjoint_right]
        intro x hxT hxS
        exact (Finset.mem_sdiff.mp (hTsub hxT)).2 (Finset.mem_union_left _ hxS)
      have hnoEdge : Disjoint (edgesBetween S T) (edgesOfG G) := by
        rw [Finset.disjoint_left]
        intro ⟨e, he⟩ hmemB hmemG
        rw [edgesBetween, Finset.mem_filter] at hmemB
        rcases hmemB.2 with ⟨u, huS, v, hvT, heq⟩
        have hne : u ≠ v := fun h => Finset.disjoint_left.mp hdisjST huS (h ▸ hvT)
        have hmk : (⟨e, he⟩ : EdgeSet n) = mkEdge hne := Subtype.ext heq
        rw [hmk, mem_edgesOfG_mkEdge] at hmemG
        have hvnotS : v ∉ S := fun h => Finset.disjoint_left.mp hdisjST h hvT
        have hvNbr : v ∈ extNbrs G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnotS, u, huS, hmemG⟩
        exact (Finset.mem_sdiff.mp (hTsub hvT)).2 (Finset.mem_union_right _ hvNbr)
      exact hcut S T hdisjST (by omega) hS4 hTcard hnoEdge
  -- Now deduce `G.Connected` from `hexp` and `hconnCut`!
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨fun u v => ?_⟩, hexp⟩
  by_contra hnotReach
  -- Let `C = {w : G.Reachable u w}`. Then `u ∈ C`, `v ∉ C`, and NO edges cross between `C` and `univ \ C`.
  let C : Finset (Fin n) := Finset.univ.filter (fun w => G.Reachable u w)
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  have hC_lt : C.card < n := by
    have hvnot : v ∉ C := fun h => hnotReach (Finset.mem_filter.mp h).2
    have hsub : C ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hw), Finset.mem_univ _⟩
    calc
      C.card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      _ < n := by omega
  have hno_cross : ∀ (A : Finset (Fin n)), (A = C ∨ A = Finset.univ \ C) →
      Disjoint (edgesBetween A (Finset.univ \ A)) (edgesOfG G) := by
    intro A hA
    rw [Finset.disjoint_left]
    intro ⟨e, he⟩ hmemB hmemG
    rw [edgesBetween, Finset.mem_filter] at hmemB
    rcases hmemB.2 with ⟨a, haA, b, hbNotA, heq⟩
    have hne : a ≠ b := fun h => (Finset.mem_sdiff.mp hbNotA).2 (h ▸ haA)
    have hmk : (⟨e, he⟩ : EdgeSet n) = mkEdge hne := Subtype.ext heq
    rw [hmk, mem_edgesOfG_mkEdge] at hmemG
    rcases hA with rfl | rfl
    · have haR : G.Reachable u a := (Finset.mem_filter.mp haA).2
      have hbR : G.Reachable u b := haR.trans hmemG.reachable
      exact (Finset.mem_sdiff.mp hbNotA).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbR⟩)
    · have hbR : G.Reachable u b := by
        by_contra hbnot
        exact (Finset.mem_sdiff.mp hbNotA).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hbnot (Finset.mem_filter.mp h).2⟩)
      have haR : G.Reachable u a := hbR.trans (G.symm.symm _ _ hmemG).reachable
      exact (Finset.mem_sdiff.mp haA).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haR⟩)
  -- Pick `D ∈ {C, univ \ C}` with `1 ≤ D.card` and `2 * D.card ≤ n`.
  let D : Finset (Fin n) := if 2 * C.card ≤ n then C else Finset.univ \ C
  have hD_or : D = C ∨ D = Finset.univ \ C := by dsimp only [D]; split_ifs <;> simp
  have hD_card_ge1 : 1 ≤ D.card := by
    dsimp only [D]
    split_ifs
    · exact hC_pos
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  have hD_card_le : 2 * D.card ≤ n := by
    dsimp only [D]
    split_ifs with h
    · exact h
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  have hD_disj : Disjoint (edgesBetween D (Finset.univ \ D)) (edgesOfG G) := hno_cross D hD_or
  by_cases hD4 : 4 * D.card ≤ n
  · -- Then `extNbrs G D` has size `≥ 2 * D.card ≥ 2`, giving a crossing edge!
    have hexpD := hexp D hD_card_ge1 hD4
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (extNbrs G D).card)
    rw [extNbrs, Finset.mem_filter] at hw
    rcases hw with ⟨_, hwNotD, a, haD, haw⟩
    have hne : a ≠ w := G.ne_of_adj haw
    have hmemB : mkEdge hne ∈ edgesBetween D (Finset.univ \ D) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haD, w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwNotD⟩, rfl⟩
    exact Finset.disjoint_left.mp hD_disj hmemB ((mem_edgesOfG_mkEdge G hne).mpr haw)
  · exact hconnCut D (by omega) hD_card_le hD_disj

/-- Union bound over all 4 bad events in `G(n, m₁)`:
for `n ≥ 4`, `smin ≥ 1`, `n - 1 + m₁ < n.choose 2`, `m₁ ≤ n.choose 2`,
bounds `uniformGnmProb n m₁ (fun G => ¬ IsPosaExpander G)`. -/
private lemma prob_not_expander_le {n m₁ smin : ℕ} (hn : 4 ≤ n) (hsmin : 1 ≤ smin)
    (hm1 : m₁ ≤ n.choose 2) (hmargin : n - 1 + m₁ < n.choose 2) :
    let N := n.choose 2
    let p₁ : ℝ := (m₁ : ℝ) / (N : ℝ)
    uniformGnmProb n m₁ (fun G => ¬ IsPosaExpander G) ≤
      (n : ℝ) * (∑ j ∈ Finset.range 20,
        (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
        Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁)) +
      (∑ u ∈ Finset.Icc 20 (3 * smin),
        ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u)) +
      (∑ s ∈ Finset.Icc smin (n / 4),
        ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
        Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁))) +
      (∑ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
        ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁))) := by
  dsimp only
  set N := n.choose 2
  set p₁ : ℝ := (m₁ : ℝ) / (N : ℝ)
  -- Define the 4 bad graph events.
  let B₁ : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 19
  let B₂ : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ U : Finset (Fin n), 20 ≤ U.card ∧ U.card ≤ 3 * smin ∧ 3 * U.card ≤ (edgesIn U ∩ edgesOfG G).card
  let B₃ : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ S T : Finset (Fin n), Disjoint S T ∧ smin ≤ S.card ∧ 4 * S.card ≤ n ∧
      T.card = n - 3 * S.card ∧ Disjoint (edgesBetween S T) (edgesOfG G)
  let B₄ : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ C : Finset (Fin n), n < 4 * C.card ∧ 2 * C.card ≤ n ∧
      Disjoint (edgesBetween C (Finset.univ \ C)) (edgesOfG G)
  have hcover : ∀ G : SimpleGraph (Fin n), ¬ IsPosaExpander G → B₁ G ∨ B₂ G ∨ B₃ G ∨ B₄ G := by
    intro G hnot
    by_contra hnone
    dsimp only [B₁, B₂, B₃, B₄] at hnone
    push Not at hnone
    rcases hnone with ⟨h1, h2, h3, h4⟩
    apply hnot
    exact isPosaExpander_of_good_events hn hsmin
      (fun v => by have := h1 v; omega)
      (fun U hU1 hU2 => by have := h2 U hU1 hU2; omega)
      (fun S T hd h1' h4' hT => h3 S T hd h1' h4' hT)
      (fun C h1' h2' => h4 C h1' h2')
  have hunion :
      uniformGnmProb n m₁ (fun G => ¬ IsPosaExpander G) ≤
      uniformGnmProb n m₁ B₁ + uniformGnmProb n m₁ B₂ + uniformGnmProb n m₁ B₃ + uniformGnmProb n m₁ B₄ := by
    have h1 := uniformGnmProb_mono_prop n m₁ hcover
    have h2 := uniformGnmProb_or_le n m₁ B₁ (fun G => B₂ G ∨ B₃ G ∨ B₄ G)
    have h3 := uniformGnmProb_or_le n m₁ B₂ (fun G => B₃ G ∨ B₄ G)
    have h4 := uniformGnmProb_or_le n m₁ B₃ B₄
    linarith
  -- Bound B₁:
  have hB1 : uniformGnmProb n m₁ B₁ ≤
      (n : ℝ) * (∑ j ∈ Finset.range 20,
        (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
        Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁)) := by
    have h1 := uniformGnmProb_exists_le n m₁ (Finset.univ : Finset (Fin n))
      (fun v G => (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 19)
    have hB1_eq : B₁ = (fun G => ∃ v ∈ (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 19) := by ext G; simp [B₁]
    rw [hB1_eq]
    refine h1.trans ?_
    calc
      ∑ v ∈ (Finset.univ : Finset (Fin n)),
          uniformGnmProb n m₁ (fun G => (Finset.univ.filter (fun u => G.Adj v u)).card ≤ 19)
          ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)),
              (∑ j ∈ Finset.range 20,
                (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
              Real.exp (- (((n - 1 : ℕ) : ℝ) * (m₁ : ℝ) / (N : ℝ))) :=
        Finset.sum_le_sum (fun v _ => gnm_prob_deg_le (by omega) hm1 hmargin v)
      _ = (n : ℝ) * (∑ j ∈ Finset.range 20,
            (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
          Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p₁]
        rw [mul_div_assoc]; ring
  -- Bound B₂:
  have hB2 : uniformGnmProb n m₁ B₂ ≤
      ∑ u ∈ Finset.Icc 20 (3 * smin),
        ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u) := by
    have h2 : uniformGnmProb n m₁ B₂ ≤
        ∑ u ∈ Finset.Icc 20 (3 * smin),
          uniformGnmProb n m₁ (fun G => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            ∃ A ∈ (edgesIn U).powersetCard (3 * u), A ⊆ edgesOfG G) := by
      refine (uniformGnmProb_mono_prop n m₁ (fun G hG => ?_)).trans (uniformGnmProb_exists_le n m₁ _ _)
      rcases hG with ⟨U, hU1, hU2, hE3⟩
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hE3
      exact ⟨U.card, Finset.mem_Icc.mpr ⟨hU1, hU2⟩, U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        A, Finset.mem_powersetCard.mpr ⟨fun e he => (Finset.mem_inter.mp (hAsub he)).1, hAcard⟩,
        fun e he => (Finset.mem_inter.mp (hAsub he)).2⟩
    refine h2.trans (Finset.sum_le_sum (fun u _ => ?_))
    refine (uniformGnmProb_exists_le n m₁ _ _).trans ?_
    calc
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          uniformGnmProb n m₁ (fun G => ∃ A ∈ (edgesIn U).powersetCard (3 * u), A ⊆ edgesOfG G)
          ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              ∑ A ∈ (edgesIn U).powersetCard (3 * u), uniformGnmProb n m₁ (fun G => A ⊆ edgesOfG G) :=
        Finset.sum_le_sum (fun U _ => uniformGnmProb_exists_le n m₁ _ _)
      _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              ∑ _A ∈ (edgesIn U).powersetCard (3 * u), p₁ ^ (3 * u) := by
        refine Finset.sum_le_sum (fun U _ => Finset.sum_le_sum (fun A hA => ?_))
        have hAcard : A.card = 3 * u := (Finset.mem_powersetCard.mp hA).2
        simpa [p₁, hAcard] using gnm_prob_subset_le hm1 (by omega) A
      _ = ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u) := by
        have hinner : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            (∑ _A ∈ (edgesIn U).powersetCard (3 * u), p₁ ^ (3 * u)) =
            (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u) := by
          intro U hU
          have hUc : U.card = u := (Finset.mem_powersetCard.mp hU).2
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_edgesIn, hUc]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, mul_assoc]
  -- Bound B₃:
  have hB3 : uniformGnmProb n m₁ B₃ ≤
      ∑ s ∈ Finset.Icc smin (n / 4),
        ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
        Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁)) := by
    have h3 : uniformGnmProb n m₁ B₃ ≤
        ∑ s ∈ Finset.Icc smin (n / 4),
          uniformGnmProb n m₁ (fun G =>
            ∃ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
                  ((Finset.univ : Finset (Fin n)).powersetCard (n - 3 * s)),
              Disjoint p.1 p.2 ∧ Disjoint (edgesBetween p.1 p.2) (edgesOfG G)) := by
      refine (uniformGnmProb_mono_prop n m₁ (fun G hG => ?_)).trans (uniformGnmProb_exists_le n m₁ _ _)
      rcases hG with ⟨S, T, hdisj, hs1, hs4, hTcard, hnoE⟩
      exact ⟨S.card, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, (S, T),
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, hdisj, hnoE⟩
    refine h3.trans (Finset.sum_le_sum (fun s _ => ?_))
    refine (uniformGnmProb_exists_le n m₁ _ _).trans ?_
    calc
      ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
            ((Finset.univ : Finset (Fin n)).powersetCard (n - 3 * s)),
          uniformGnmProb n m₁ (fun G => Disjoint p.1 p.2 ∧ Disjoint (edgesBetween p.1 p.2) (edgesOfG G))
          ≤ ∑ _p ∈ ((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
                ((Finset.univ : Finset (Fin n)).powersetCard (n - 3 * s)),
              Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        by_cases hdisj : Disjoint p.1 p.2
        · refine (uniformGnmProb_mono_prop n m₁ (fun _ h => h.2)).trans ?_
          have hcardB : (edgesBetween p.1 p.2).card = s * (n - 3 * s) := by
            rw [card_edgesBetween hdisj, hp.1.2, hp.2.2]
          have h := gnm_prob_disjoint_le hm1 (by omega) (edgesBetween p.1 p.2)
          rw [hcardB] at h
          simpa [p₁, mul_div_assoc] using h
        · have hzero : uniformGnmProb n m₁
              (fun G => Disjoint p.1 p.2 ∧ Disjoint (edgesBetween p.1 p.2) (edgesOfG G)) = 0 := by
            rw [uniformGnmProb_eq]
            have hempty : ((Finset.univ : Finset (EdgeSet n)).powersetCard m₁).filter
                (fun E => Disjoint p.1 p.2 ∧ Disjoint (edgesBetween p.1 p.2) (edgesOfG (graphOfEdges n E))) = ∅ := by
              ext E; simp [hdisj]
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
          rw [hzero]; exact le_of_lt (Real.exp_pos _)
      _ = ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
            Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_powersetCard,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  -- Bound B₄:
  have hB4 : uniformGnmProb n m₁ B₄ ≤
      ∑ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
        ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁)) := by
    have h4 : uniformGnmProb n m₁ B₄ ≤
        ∑ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
          uniformGnmProb n m₁ (fun G =>
            ∃ C ∈ (Finset.univ : Finset (Fin n)).powersetCard c,
              Disjoint (edgesBetween C (Finset.univ \ C)) (edgesOfG G)) := by
      refine (uniformGnmProb_mono_prop n m₁ (fun G hG => ?_)).trans (uniformGnmProb_exists_le n m₁ _ _)
      rcases hG with ⟨C, hC4, hC2, hnoE⟩
      exact ⟨C.card, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, C,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hnoE⟩
    refine h4.trans (Finset.sum_le_sum (fun c _ => ?_))
    refine (uniformGnmProb_exists_le n m₁ _ _).trans ?_
    calc
      ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard c,
          uniformGnmProb n m₁ (fun G => Disjoint (edgesBetween C (Finset.univ \ C)) (edgesOfG G))
          ≤ ∑ _C ∈ (Finset.univ : Finset (Fin n)).powersetCard c,
              Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁)) := by
        refine Finset.sum_le_sum (fun C hC => ?_)
        have hCc : C.card = c := (Finset.mem_powersetCard.mp hC).2
        have hdisj : Disjoint C (Finset.univ \ C) := disjoint_sdiff_self_right
        have hcardB : (edgesBetween C (Finset.univ \ C)).card = c * (n - c) := by
          rw [card_edgesBetween hdisj, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCc]
        have h := gnm_prob_disjoint_le hm1 (by omega) (edgesBetween C (Finset.univ \ C))
        rw [hcardB] at h
        simpa [p₁, mul_div_assoc] using h
      _ = ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  linarith

/-! ### Part 6: Exact Finite Sprinkling from `G(n, m₁)` to `G(n, m₁ + m₂)` -/

/-- Recursive finset of ordered sequences of `k` distinct edges outside `E₁`. -/
noncomputable def orderedAdds {n : ℕ} (E₁ : Finset (EdgeSet n)) : ℕ → Finset (List (EdgeSet n))
  | 0 => {[]}
  | k + 1 => by
    classical
    exact (orderedAdds E₁ k).biUnion (fun L =>
      ((Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L.toFinset)).image (fun e => L ++ [e]))

private lemma mem_orderedAdds_iff {n : ℕ} (E₁ : Finset (EdgeSet n)) :
    ∀ k L, L ∈ orderedAdds E₁ k ↔ L.length = k ∧ L.Nodup ∧ ∀ e ∈ L, e ∉ E₁ := by
  intro k
  induction k with
  | zero =>
    intro L
    simp only [orderedAdds, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    intro L
    simp only [orderedAdds, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_union, List.mem_toFinset, not_or]
    constructor
    · rintro ⟨L₀, hL₀, e, ⟨heE1, heL0⟩, rfl⟩
      rcases (ih L₀).mp hL₀ with ⟨hlen, hnodup, hdisj⟩
      refine ⟨by simp [hlen], ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        exact fun h => heL0 (h ▸ ha)
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx0 | rfl
        · exact hdisj x hx0
        · exact heE1
    · rintro ⟨hlen, hnodup, hdisj⟩
      have hne : L ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      let L₀ := L.dropLast
      let e := L.getLast hne
      have hL_eq : L₀ ++ [e] = L := List.dropLast_append_getLast hne
      have hL0_len : L₀.length = r := by rw [List.length_dropLast, hlen]; omega
      rw [← hL_eq, List.nodup_append] at hnodup
      have hL0_mem : L₀ ∈ orderedAdds E₁ r :=
        (ih L₀).mpr ⟨hL0_len, hnodup.1, fun x hx => hdisj x (hL_eq ▸ List.mem_append_left _ hx)⟩
      have heE1 : e ∉ E₁ := hdisj e (hL_eq ▸ List.mem_append_right _ (by simp))
      have heL0 : e ∉ L₀ := fun hm => hnodup.2.2 e hm e (by simp) rfl
      exact ⟨L₀, hL0_mem, e, ⟨heE1, heL0⟩, hL_eq⟩

/-- Number of ordered sequences in `orderedAdds E₁ k` equals `(N - |E₁|).descFactorial k`. -/
private lemma card_orderedAdds {n : ℕ} (E₁ : Finset (EdgeSet n)) (k : ℕ) :
    (orderedAdds E₁ k).card = (n.choose 2 - E₁.card).descFactorial k := by
  induction k with
  | zero => simp [orderedAdds]
  | succ r ih =>
    unfold orderedAdds
    rw [Finset.card_biUnion]
    · have hinner : ∀ L ∈ orderedAdds E₁ r,
          (((Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L.toFinset)).image (fun e => L ++ [e])).card =
          n.choose 2 - E₁.card - r := by
        intro L hL
        rcases (mem_orderedAdds_iff E₁ r L).mp hL with ⟨hlen, hnodup, hdisj⟩
        rw [Finset.card_image_of_injective _ (fun _ _ h => List.singleton_inj.mp (List.append_cancel_left h))]
        have hdisj_fin : Disjoint E₁ L.toFinset := by
          rw [Finset.disjoint_right]
          intro e he; exact hdisj e (List.mem_toFinset.mp he)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_union_of_disjoint hdisj_fin, List.toFinset_card_of_nodup hnodup, hlen,
          Finset.card_univ, card_edgeSet]
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ih, Nat.descFactorial_succ, mul_comm]
    · intro L₁ _ L₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro L h1 h2
      rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, heq⟩
      have hlen1 := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at hlen1
      have hdrop := congrArg List.dropLast heq
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil] at hdrop
      exact hne hdrop.symm

/-- Every `D` of size `k` disjoint from `E₁` arises as `L.toFinset` for exactly `k!` lists
`L ∈ orderedAdds E₁ k`. -/
private lemma card_orderedAdds_with_toFinset {n : ℕ} (E₁ : Finset (EdgeSet n)) (k : ℕ) :
    ∀ D : Finset (EdgeSet n), D.card = k → Disjoint E₁ D →
      ((orderedAdds E₁ k).filter (fun L => L.toFinset = D)).card = k.factorial := by
  induction k with
  | zero =>
    intro D hD _
    have hD0 : D = ∅ := Finset.card_eq_zero.mp hD
    subst hD0
    have hfilt : (orderedAdds E₁ 0).filter (fun L => L.toFinset = ∅) = {[]} := by
      ext L; simp [orderedAdds]
    rw [hfilt]; simp
  | succ r ih =>
    intro D hD hdisj
    -- Partition by the last element `e ∈ D`.
    have hbij :
        ((orderedAdds E₁ (r + 1)).filter (fun L => L.toFinset = D)).card =
        ∑ e ∈ D, ((orderedAdds E₁ r).filter (fun L₀ => L₀.toFinset = D.erase e)).card := by
      have hunion :
          (orderedAdds E₁ (r + 1)).filter (fun L => L.toFinset = D) =
          D.biUnion (fun e => ((orderedAdds E₁ r).filter (fun L₀ => L₀.toFinset = D.erase e)).image
            (fun L₀ => L₀ ++ [e])) := by
        ext L
        simp only [Finset.mem_filter, mem_orderedAdds_iff, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hlen, hnodup, hdisjL⟩, htoFin⟩
          have hne : L ≠ [] := fun h => by rw [h] at hlen; simp at hlen
          let L₀ := L.dropLast
          let e := L.getLast hne
          have hL_eq : L₀ ++ [e] = L := List.dropLast_append_getLast hne
          have heD : e ∈ D := by rw [← htoFin, List.mem_toFinset]; exact List.getLast_mem hne
          rw [← hL_eq, List.nodup_append] at hnodup
          have henotL0 : e ∉ L₀ := fun hm => hnodup.2.2 e hm e (by simp) rfl
          refine ⟨e, heD, L₀, ⟨⟨by rw [List.length_dropLast, hlen]; omega, hnodup.1,
            fun x hx => hdisjL x (hL_eq ▸ List.mem_append_left _ hx)⟩, ?_⟩, hL_eq⟩
          ext x
          rw [List.mem_toFinset, Finset.mem_erase, ← htoFin, List.mem_toFinset, ← hL_eq,
            List.mem_append, List.mem_singleton]
          constructor
          · intro hx0; exact ⟨fun h => henotL0 (h ▸ hx0), Or.inl hx0⟩
          · rintro ⟨hne', hx0 | rfl⟩
            · exact hx0
            · exact absurd rfl hne'
        · rintro ⟨e, heD, L₀, ⟨⟨hlen0, hnodup0, hdisj0⟩, htoFin0⟩, rfl⟩
          have henotL0 : e ∉ L₀ := by
            intro hm
            have : e ∈ D.erase e := htoFin0 ▸ List.mem_toFinset.mpr hm
            exact (Finset.mem_erase.mp this).1 rfl
          refine ⟨⟨by simp [hlen0], ?_, ?_⟩, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hnodup0, by simp, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact fun h => henotL0 (h ▸ ha)
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx0 | rfl
            · exact hdisj0 x hx0
            · exact Finset.disjoint_right.mp hdisj heD
          · ext x
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_union, Finset.mem_singleton, htoFin0, Finset.mem_erase]
            by_cases hxe : x = e
            · subst hxe; simp [heD]
            · simp [hxe]
      rw [hunion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro L h1 h2
        rcases Finset.mem_image.mp h1 with ⟨L₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨L₂, _, heq⟩
        have hlast := congrArg (fun l => l.getLast?) heq
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        exact hne hlast.symm
    rw [hbij]
    have hinner : ∀ e ∈ D, ((orderedAdds E₁ r).filter (fun L₀ => L₀.toFinset = D.erase e)).card = r.factorial :=
      fun e he => ih (D.erase e) (by rw [Finset.card_erase_of_mem he, hD]; omega)
        (hdisj.mono_right (Finset.erase_subset e D))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hD, Nat.factorial_succ]

/-- Hit-set counting lemma for exact finite sprinkling:
for any Pósa expander `E₁` (`n ≥ 4`), any step count `k`, and any fixed index set `H : Finset ℕ`,
let `badWithHits E₁ k H` be the ordered sequences `L ∈ orderedAdds E₁ k` such that
`graphOfEdges n (E₁ ∪ L.toFinset)` is NOT Hamiltonian and every step `t < k` satisfies
`t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) L[t]`.
Then `16 ^ (k - (H ∩ range k).card) * |badWithHits| ≤ 15 ^ (k - (H ∩ range k).card) * (N - |E₁|).descFactorial k`. -/
private lemma card_badWithHits_le {n : ℕ} (hn : 4 ≤ n) {E₁ : Finset (EdgeSet n)}
    (hexp : IsPosaExpander (graphOfEdges n E₁)) (H : Finset ℕ) (k : ℕ) :
    let bad := (orderedAdds E₁ k).filter (fun L =>
      ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
      ∀ (t : ℕ) (ht : t < L.length),
        (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))
    16 ^ (k - (H ∩ Finset.range k).card) * bad.card ≤
      15 ^ (k - (H ∩ Finset.range k).card) * (n.choose 2 - E₁.card).descFactorial k := by
  induction k with
  | zero =>
    dsimp only
    have hle : ((orderedAdds E₁ 0).filter (fun L =>
        ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
        ∀ (t : ℕ) (ht : t < L.length),
          (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))).card ≤ 1 := by
      exact (Finset.card_filter_le _ _).trans (by simp [orderedAdds])
    simpa using hle
  | succ r ih =>
    dsimp only at ih ⊢
    set bad_r := (orderedAdds E₁ r).filter (fun L =>
      ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
      ∀ (t : ℕ) (ht : t < L.length),
        (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))
    set bad_s := (orderedAdds E₁ (r + 1)).filter (fun L =>
      ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
      ∀ (t : ℕ) (ht : t < L.length),
        (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))
    set avail : ℕ := n.choose 2 - E₁.card - r
    -- Every `L ∈ bad_s` has `L = L₀ ++ [e]` with `L₀ ∈ bad_r` and `e ∉ E₁ ∪ L₀.toFinset`.
    let extOf : List (EdgeSet n) → Finset (EdgeSet n) := fun L₀ =>
      ((Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L₀.toFinset)).filter
        (fun e => r ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ L₀.toFinset)) e)
    have hsub : bad_s ⊆ bad_r.biUnion (fun L₀ => (extOf L₀).image (fun e => L₀ ++ [e])) := by
      intro L hL
      rw [Finset.mem_filter, mem_orderedAdds_iff] at hL
      rcases hL with ⟨⟨hlen, hnodup, hdisj⟩, hnotHam, hhits⟩
      have hne : L ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      let L₀ := L.dropLast
      let e := L.getLast hne
      have hL_eq : L₀ ++ [e] = L := List.dropLast_append_getLast hne
      have hL0_len : L₀.length = r := by rw [List.length_dropLast, hlen]; omega
      rw [← hL_eq, List.nodup_append] at hnodup
      have hL0_ord : L₀ ∈ orderedAdds E₁ r :=
        (mem_orderedAdds_iff E₁ r L₀).mpr
          ⟨hL0_len, hnodup.1, fun x hx => hdisj x (hL_eq ▸ List.mem_append_left _ hx)⟩
      have hL0_notHam : ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L₀.toFinset)) := by
        intro hHam
        apply hnotHam
        have hle : graphOfEdges n (E₁ ∪ L₀.toFinset) ≤ graphOfEdges n (E₁ ∪ L.toFinset) := by
          intro u v ⟨h, hm⟩
          refine ⟨h, ?_⟩
          rw [Finset.mem_union] at hm ⊢
          rcases hm with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_toFinset.mpr (hL_eq ▸ List.mem_append_left _ (List.mem_toFinset.mp h2)))
        exact isHamiltonian_mono hle hHam
      have hL0_hits : ∀ (t : ℕ) (ht : t < L₀.length),
          (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L₀.take t).toFinset)) (L₀[t]'ht)) := by
        intro t ht
        have htL : t < L.length := by omega
        have htake : L₀.take t = L.take t := by
          rw [← hL_eq, List.take_append_of_le_length (by omega)]
        have hget : L₀[t]'ht = L[t]'htL := by
          have : (L₀ ++ [e])[t]'(by rw [hL_eq]; exact htL) = L₀[t]'ht :=
            List.getElem_append_left ht
          rw [← this]; congr 1
        rw [htake, hget]
        exact hhits t htL
      have hL0_bad : L₀ ∈ bad_r := Finset.mem_filter.mpr ⟨hL0_ord, hL0_notHam, hL0_hits⟩
      have he_avail : e ∈ (Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L₀.toFinset) := by
        rw [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (he1 | he0)
        · exact hdisj e (hL_eq ▸ List.mem_append_right _ (by simp)) he1
        · exact hnodup.2.2 e he0 e (by simp) rfl
      have he_hit : r ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ L₀.toFinset)) e := by
        have hrL : r < L.length := by omega
        have htake_r : L.take r = L₀ := by
          rw [← hL_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hget_r : L[r]'hrL = e := by
          have : (L₀ ++ [e])[r]'(by rw [hL_eq]; exact hrL) = e := by
            rw [List.getElem_append_right (by omega : L₀.length ≤ r)]
            simp [hL0_len]
          simpa [hL_eq] using this
        have hhr := hhits r hrL
        rw [htake_r, hget_r] at hhr
        exact hhr
      exact Finset.mem_biUnion.mpr ⟨L₀, hL0_bad,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he_avail, he_hit⟩, hL_eq⟩⟩
    have hcard_le : bad_s.card ≤ ∑ L₀ ∈ bad_r, (extOf L₀).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum (fun L₀ _ => Finset.card_image_le)
    -- Bound `(extOf L₀).card` for each `L₀ ∈ bad_r`.
    have havail_card : ∀ L₀ ∈ bad_r,
        ((Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L₀.toFinset)).card = avail := by
      intro L₀ hL₀
      rcases (mem_orderedAdds_iff E₁ r L₀).mp (Finset.mem_filter.mp hL₀).1 with ⟨hlen, hnodup, hdisj⟩
      have hdisj_fin : Disjoint E₁ L₀.toFinset := by
        rw [Finset.disjoint_right]; intro e he; exact hdisj e (List.mem_toFinset.mp he)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_union_of_disjoint hdisj_fin, List.toFinset_card_of_nodup hnodup, hlen,
        Finset.card_univ, card_edgeSet]
      omega
    have hr_inter : H ∩ Finset.range (r + 1) =
        if r ∈ H then insert r (H ∩ Finset.range r) else H ∩ Finset.range r := by
      ext t
      split_ifs with hrH
      · simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨htH, htr⟩
          by_cases hteq : t = r
          · exact Or.inl hteq
          · exact Or.inr ⟨htH, by omega⟩
        · rintro (hteq | ⟨htH, htr⟩)
          · rw [hteq]; exact ⟨hrH, Nat.lt_succ_self r⟩
          · exact ⟨htH, by omega⟩
      · simp only [Finset.mem_inter, Finset.mem_range]
        constructor
        · rintro ⟨htH, htr⟩
          exact ⟨htH, by have : t ≠ r := fun h => hrH (h ▸ htH); omega⟩
        · rintro ⟨htH, htr⟩; exact ⟨htH, by omega⟩
    have hr_not_in : r ∉ H ∩ Finset.range r := by simp
    have hcard_inter_le : (H ∩ Finset.range r).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_range])
    by_cases hrH : r ∈ H
    · -- `r ∈ H`: exponent `k - |H ∩ range k|` does not change, and `(extOf L₀).card ≤ avail`.
      have hexp_eq : r + 1 - (H ∩ Finset.range (r + 1)).card = r - (H ∩ Finset.range r).card := by
        simp only [hr_inter, hrH, ↓reduceIte, Finset.card_insert_of_notMem hr_not_in]; omega
      rw [hexp_eq, Nat.descFactorial_succ]
      have hbad_le : bad_s.card ≤ bad_r.card * avail := by
        calc
          bad_s.card ≤ ∑ L₀ ∈ bad_r, (extOf L₀).card := hcard_le
          _ ≤ ∑ _L₀ ∈ bad_r, avail := Finset.sum_le_sum (fun L₀ hL₀ =>
            (Finset.card_filter_le _ _).trans (le_of_eq (havail_card L₀ hL₀)))
          _ = bad_r.card * avail := by simp
      calc
        16 ^ (r - (H ∩ Finset.range r).card) * bad_s.card
            ≤ 16 ^ (r - (H ∩ Finset.range r).card) * (bad_r.card * avail) :=
          Nat.mul_le_mul_left _ hbad_le
        _ = (16 ^ (r - (H ∩ Finset.range r).card) * bad_r.card) * avail := by ring
        _ ≤ (15 ^ (r - (H ∩ Finset.range r).card) * (n.choose 2 - E₁.card).descFactorial r) * avail :=
          Nat.mul_le_mul_right _ ih
        _ = 15 ^ (r - (H ∩ Finset.range r).card) * (avail * (n.choose 2 - E₁.card).descFactorial r) := by ring
    · -- `r ∉ H`: exponent increases by 1, and every `L₀ ∈ bad_r` avoids `≥ n² / 32` boosters!
      have hexp_eq : r + 1 - (H ∩ Finset.range (r + 1)).card = (r - (H ∩ Finset.range r).card) + 1 := by
        simp only [hr_inter, hrH, ↓reduceIte]; omega
      rw [hexp_eq, pow_succ, pow_succ, Nat.descFactorial_succ]
      have hext_shrink : ∀ L₀ ∈ bad_r, 16 * (extOf L₀).card ≤ 15 * avail := by
        intro L₀ hL₀
        set G₀ := graphOfEdges n (E₁ ∪ L₀.toFinset)
        have hleG₀ : graphOfEdges n E₁ ≤ G₀ := fun _ _ ⟨h, hm⟩ => ⟨h, Finset.mem_union_left _ hm⟩
        have hG₀_exp : IsPosaExpander G₀ := isPosaExpander_mono hleG₀ hexp
        have hG₀_notHam : ¬ IsHamiltonian G₀ := (Finset.mem_filter.mp hL₀).2.1
        have hboost := posa_booster_bound hn hG₀_exp hG₀_notHam
        set Bset := (Finset.univ : Finset (EdgeSet n)).filter (fun e => IsBooster G₀ e)
        have hBsub : Bset ⊆ (Finset.univ : Finset (EdgeSet n)) \ (E₁ ∪ L₀.toFinset) := by
          intro e he
          have hnotE : e ∉ edgesOfG G₀ := (Finset.mem_filter.mp he).2.1
          rw [edgesOfG_graphOfEdges] at hnotE
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE⟩
        have hdisj_ext : Disjoint (extOf L₀) Bset := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have h1 := (Finset.mem_filter.mp he1).2
          have h2 : IsBooster G₀ e := (Finset.mem_filter.mp he2).2
          exact hrH (h1.mpr h2)
        have hsum_le : (extOf L₀).card + Bset.card ≤ avail := by
          rw [← Finset.card_union_of_disjoint hdisj_ext, ← havail_card L₀ hL₀]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hBsub)
        -- `2 * avail ≤ 2 * n.choose 2 = n * (n - 1) ≤ n ^ 2 ≤ 32 * Bset.card`, so `avail ≤ 16 * Bset.card`.
        have h2N : 2 * n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
          have hle : n * (n - 1) ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
          omega
        have havail_le_N : avail ≤ n.choose 2 := by omega
        omega
      have hbad_le : 16 * bad_s.card ≤ 15 * avail * bad_r.card := by
        calc
          16 * bad_s.card ≤ 16 * ∑ L₀ ∈ bad_r, (extOf L₀).card := Nat.mul_le_mul_left 16 hcard_le
          _ = ∑ L₀ ∈ bad_r, 16 * (extOf L₀).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _L₀ ∈ bad_r, 15 * avail := Finset.sum_le_sum hext_shrink
          _ = 15 * avail * bad_r.card := by simp [mul_comm]
      calc
        16 ^ (r - (H ∩ Finset.range r).card) * 16 * bad_s.card
            = 16 ^ (r - (H ∩ Finset.range r).card) * (16 * bad_s.card) := by ring
        _ ≤ 16 ^ (r - (H ∩ Finset.range r).card) * (15 * avail * bad_r.card) :=
          Nat.mul_le_mul_left _ hbad_le
        _ = (15 * avail) * (16 ^ (r - (H ∩ Finset.range r).card) * bad_r.card) := by ring
        _ ≤ (15 * avail) * (15 ^ (r - (H ∩ Finset.range r).card) * (n.choose 2 - E₁.card).descFactorial r) :=
          Nat.mul_le_mul_left _ ih
        _ = 15 ^ (r - (H ∩ Finset.range r).card) * 15 * (avail * (n.choose 2 - E₁.card).descFactorial r) := by ring

/-- Exact finite sprinkling bound: for any Pósa expander `E₁` of size `m₁` (`n ≥ 4`, `m₁ + m₂ ≤ N`),
the fraction of `m₂`-edge extensions `E₀ = E₁ ∪ D` that fail to be Hamiltonian is at most
`∑ j ∈ Finset.range n, (m₂.choose j : ℝ) * (15 / 16) ^ (m₂ - j)`. -/
private lemma sprinkling_non_hamiltonian_conditional {n m₁ m₂ : ℕ} (hn : 4 ≤ n)
    (_hm : m₁ + m₂ ≤ n.choose 2) {E₁ : Finset (EdgeSet n)} (hE1card : E₁.card = m₁)
    (hexp : IsPosaExpander (graphOfEdges n E₁)) :
    let N := n.choose 2
    let badExt := (((Finset.univ : Finset (EdgeSet n)) \ E₁).powersetCard m₂).filter
      (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))
    (badExt.card : ℝ) ≤
      (∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)) *
        ((N - m₁).choose m₂ : ℝ) := by
  dsimp only
  set N := n.choose 2
  set badExt := (((Finset.univ : Finset (EdgeSet n)) \ E₁).powersetCard m₂).filter
    (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))
  set badLists := (orderedAdds E₁ m₂).filter (fun L => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)))
  -- Step 1: `m₂! * badExt.card ≤ badLists.card` (exact equality via `card_orderedAdds_with_toFinset`).
  have hlists_ge : badExt.card * m₂.factorial ≤ badLists.card := by
    have hdisj_fib : Set.PairwiseDisjoint (badExt : Set (Finset (EdgeSet n)))
        (fun D => (orderedAdds E₁ m₂).filter (fun L => L.toFinset = D)) := by
      intro D₁ _ D₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro L h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub : badExt.biUnion (fun D => (orderedAdds E₁ m₂).filter (fun L => L.toFinset = D)) ⊆ badLists := by
      intro L hL
      rcases Finset.mem_biUnion.mp hL with ⟨D, hD, hLD⟩
      rw [Finset.mem_filter] at hD hLD ⊢
      exact ⟨hLD.1, hLD.2.symm ▸ hD.2⟩
    calc
      badExt.card * m₂.factorial = ∑ _D ∈ badExt, m₂.factorial := by simp
      _ = ∑ D ∈ badExt, ((orderedAdds E₁ m₂).filter (fun L => L.toFinset = D)).card := by
        refine Finset.sum_congr rfl (fun D hD => ?_)
        have hDpow := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1)
        have hdisjED : Disjoint E₁ D := by
          rw [Finset.disjoint_right]; intro e he; exact (Finset.mem_sdiff.mp (hDpow.1 he)).2
        exact (card_orderedAdds_with_toFinset E₁ m₂ D hDpow.2 hdisjED).symm
      _ = (badExt.biUnion (fun D => (orderedAdds E₁ m₂).filter (fun L => L.toFinset = D))).card :=
        (Finset.card_biUnion hdisj_fib).symm
      _ ≤ badLists.card := Finset.card_le_card hsub
  -- Step 2: Every `L ∈ badLists` has `< n` booster hits!
  let hitSetOf : List (EdgeSet n) → Finset ℕ := fun L =>
    (Finset.range m₂).filter (fun t =>
      ∃ ht : t < L.length, IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht))
  have hhit_lt : ∀ L ∈ badLists, (hitSetOf L).card < n := by
    intro L hL
    have hLord := (mem_orderedAdds_iff E₁ m₂ L).mp (Finset.mem_filter.mp hL).1
    have hLnotHam : ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) := (Finset.mem_filter.mp hL).2
    -- Prove by induction on `k ≤ m₂`: `1 + ((hitSetOf L) ∩ range k).card ≤ maxPathLen (G_k)`.
    have hgrow : ∀ k ≤ m₂,
        1 + ((hitSetOf L).filter (fun t => t < k)).card ≤
        maxPathLen (graphOfEdges n (E₁ ∪ (L.take k).toFinset)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, add_zero]
        obtain ⟨P, hP, hPlen⟩ := exists_simplePath_len_one (by omega : 0 < n)
          (graphOfEdges n (E₁ ∪ (L.take 0).toFinset))
        rw [← hPlen]
        exact length_le_maxPathLen hP
      | succ t ih =>
        have hih := ih (by omega)
        have htL : t < L.length := by omega
        set Gt := graphOfEdges n (E₁ ∪ (L.take t).toFinset)
        set Gs := graphOfEdges n (E₁ ∪ (L.take (t + 1)).toFinset)
        have htake_succ : (L.take (t + 1)).toFinset = insert (L[t]'htL) (L.take t).toFinset := by
          rw [List.take_add_one, List.getElem?_eq_getElem htL, Option.toList_some,
            List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.union_comm, Finset.singleton_union]
        have hGs_eq : Gs = addEdge Gt (L[t]'htL) := by
          dsimp only [Gs, addEdge, Gt]
          rw [edgesOfG_graphOfEdges, htake_succ, Finset.union_insert]
        have hleG : Gt ≤ Gs := by rw [hGs_eq]; exact le_addEdge Gt _
        have hfilt_step : (hitSetOf L).filter (fun x => x < t + 1) =
            if t ∈ hitSetOf L then insert t ((hitSetOf L).filter (fun x => x < t))
            else (hitSetOf L).filter (fun x => x < t) := by
          ext x
          split_ifs with htH
          · simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hxH, hxlt⟩
              by_cases hxt : x = t
              · exact Or.inl hxt
              · exact Or.inr ⟨hxH, by omega⟩
            · rintro (hxt | ⟨hxH, hxlt⟩)
              · rw [hxt]; exact ⟨htH, Nat.lt_succ_self t⟩
              · exact ⟨hxH, by omega⟩
          · simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxH, hxlt⟩
              exact ⟨hxH, by have : x ≠ t := fun h => htH (h ▸ hxH); omega⟩
            · rintro ⟨hxH, hxlt⟩; exact ⟨hxH, by omega⟩
        rw [hfilt_step]
        split_ifs with htH
        · rw [Finset.card_insert_of_notMem (by simp)]
          have hboost : IsBooster Gt (L[t]'htL) := by
            rcases (Finset.mem_filter.mp htH).2 with ⟨_, hb⟩
            exact hb
          rcases hboost.2 with hHam_s | hlt_len
          · exfalso
            apply hLnotHam
            rw [← hGs_eq] at hHam_s
            have hle_end : Gs ≤ graphOfEdges n (E₁ ∪ L.toFinset) := by
              intro u v ⟨h, hm⟩
              refine ⟨h, ?_⟩
              rw [Finset.mem_union] at hm ⊢
              rcases hm with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h2)))
            exact isHamiltonian_mono hle_end hHam_s
          · rw [← hGs_eq] at hlt_len
            omega
        · exact hih.trans (maxPathLen_mono hleG (by omega))
    have hfin := hgrow m₂ le_rfl
    have hfilt_all : (hitSetOf L).filter (fun t => t < m₂) = hitSetOf L := by
      ext t
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro ht; exact Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rw [hfilt_all] at hfin
    have hmax_le := maxPathLen_le (graphOfEdges n (E₁ ∪ (L.take m₂).toFinset))
    omega
  -- Step 3: Partition `badLists` by `H = hitSetOf L` (of size `j < n`) and sum `card_badWithHits_le`.
  have hbadLists_le :
      (badLists.card : ℝ) ≤
      (∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)) *
        (((N - m₁).descFactorial m₂ : ℕ) : ℝ) := by
    have hsub : badLists ⊆
        (Finset.range n).biUnion (fun j =>
          ((Finset.range m₂).powersetCard j).biUnion (fun H =>
            (orderedAdds E₁ m₂).filter (fun L =>
              ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
              ∀ (t : ℕ) (ht : t < L.length),
                (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht))))) := by
      intro L hL
      have hLord := (mem_orderedAdds_iff E₁ m₂ L).mp (Finset.mem_filter.mp hL).1
      rw [Finset.mem_biUnion]
      refine ⟨(hitSetOf L).card, Finset.mem_range.mpr (hhit_lt L hL), ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨hitSetOf L, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2, fun t ht => ?_⟩
      simp only [hitSetOf, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, _, hb⟩; exact hb
      · intro hb; exact ⟨by omega, ht, hb⟩
    have hcard_sum : badLists.card ≤
        ∑ j ∈ Finset.range n, ∑ H ∈ (Finset.range m₂).powersetCard j,
          ((orderedAdds E₁ m₂).filter (fun L =>
            ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
            ∀ (t : ℕ) (ht : t < L.length),
              (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
    have hcard_sumR : (badLists.card : ℝ) ≤
        ∑ j ∈ Finset.range n, ∑ H ∈ (Finset.range m₂).powersetCard j,
          (((orderedAdds E₁ m₂).filter (fun L =>
            ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
            ∀ (t : ℕ) (ht : t < L.length),
              (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))).card : ℝ) := by
      exact_mod_cast hcard_sum
    refine hcard_sumR.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc
      ∑ H ∈ (Finset.range m₂).powersetCard j,
          (((orderedAdds E₁ m₂).filter (fun L =>
            ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
            ∀ (t : ℕ) (ht : t < L.length),
              (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))).card : ℝ)
          ≤ ∑ _H ∈ (Finset.range m₂).powersetCard j,
              ((15 : ℝ) / 16) ^ (m₂ - j) * (((N - m₁).descFactorial m₂ : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun H hH => ?_)
        have hHsub : H ⊆ Finset.range m₂ := (Finset.mem_powersetCard.mp hH).1
        have hHcard : H.card = j := (Finset.mem_powersetCard.mp hH).2
        have hbound := card_badWithHits_le hn hexp H m₂
        rw [Finset.inter_eq_left.mpr hHsub, hHcard, hE1card] at hbound
        have hboundR : (16 : ℝ) ^ (m₂ - j) *
            (((orderedAdds E₁ m₂).filter (fun L =>
              ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ L.toFinset)) ∧
              ∀ (t : ℕ) (ht : t < L.length),
                (t ∈ H ↔ IsBooster (graphOfEdges n (E₁ ∪ (L.take t).toFinset)) (L[t]'ht)))).card : ℝ) ≤
            (15 : ℝ) ^ (m₂ - j) * (((N - m₁).descFactorial m₂ : ℕ) : ℝ) := by
          exact_mod_cast hbound
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ (m₂ - j))]
        linarith
      _ = ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j) * (((N - m₁).descFactorial m₂ : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]
  -- Step 4: Divide by `m₂!` using `(N - m₁).descFactorial m₂ = m₂! * (N - m₁).choose m₂`.
  have hfac_pos : (0 : ℝ) < (m₂.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m₂
  have hdesc_eq : (((N - m₁).descFactorial m₂ : ℕ) : ℝ) =
      (m₂.factorial : ℝ) * ((N - m₁).choose m₂ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (N - m₁) m₂
  have hlists_geR : (badExt.card : ℝ) * (m₂.factorial : ℝ) ≤ (badLists.card : ℝ) := by
    exact_mod_cast hlists_ge
  have hmul : (badExt.card : ℝ) * (m₂.factorial : ℝ) ≤
      ((∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)) *
        ((N - m₁).choose m₂ : ℝ)) * (m₂.factorial : ℝ) := by
    calc
      (badExt.card : ℝ) * (m₂.factorial : ℝ) ≤ (badLists.card : ℝ) := hlists_geR
      _ ≤ (∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)) *
            (((N - m₁).descFactorial m₂ : ℕ) : ℝ) := hbadLists_le
      _ = _ := by rw [hdesc_eq]; ring
  exact le_of_mul_le_mul_right hmul hfac_pos

/-- Combine Stage 1 (`G(n, m₁)`) and Stage 2 (`m₂` sprinkled edges) into `G(n, m₁ + m₂)`:
`Pr_{G(n, m₁ + m₂)}[¬ Ham] ≤ Pr_{G(n, m₁)}[¬ Exp] + ∑_{j < n} m₂.choose j * (15/16)^(m₂ - j)`. -/
private lemma prob_not_hamiltonian_two_stage {n m₁ m₂ : ℕ} (hn : 4 ≤ n)
    (hm : m₁ + m₂ ≤ n.choose 2) :
    uniformGnmProb n (m₁ + m₂) (fun G => ¬ IsHamiltonian G) ≤
      uniformGnmProb n m₁ (fun G => ¬ IsPosaExpander G) +
      ∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j) := by
  set N := n.choose 2
  set m₀ := m₁ + m₂
  set U := (Finset.univ : Finset (EdgeSet n))
  set bad0 := (U.powersetCard m₀).filter (fun E => ¬ IsHamiltonian (graphOfEdges n E))
  set all1 := U.powersetCard m₁
  -- Every `E₀ ∈ bad0` contains exactly `m₀.choose m₁` subsets `E₁ ∈ all1`, each with `E₀ = E₁ ∪ (E₀ \ E₁)`.
  have hdouble :
      bad0.card * m₀.choose m₁ =
      ∑ E₁ ∈ all1, (((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card := by
    -- Express both sides as the number of pairs `(E₁, E₀) ∈ all1 × bad0` with `E₁ ⊆ E₀`.
    have hLHS :
        bad0.card * m₀.choose m₁ = ∑ E₀ ∈ bad0, (all1.filter (fun E₁ => E₁ ⊆ E₀)).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun E₀ hE₀ => ?_)
      have hE0_card : E₀.card = m₀ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₀).1).2
      have hfilt : all1.filter (fun E₁ => E₁ ⊆ E₀) = E₀.powersetCard m₁ := by
        ext E₁; simp [all1, U, Finset.mem_filter, Finset.mem_powersetCard]; tauto
      rw [hfilt, Finset.card_powersetCard, hE0_card]
    have hRHS :
        ∑ E₁ ∈ all1, (bad0.filter (fun E₀ => E₁ ⊆ E₀)).card =
        ∑ E₁ ∈ all1, (((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card := by
      refine Finset.sum_congr rfl (fun E₁ hE₁ => ?_)
      have hE1_card : E₁.card = m₁ := (Finset.mem_powersetCard.mp hE₁).2
      refine Finset.card_bij (fun E₀ _ => E₀ \ E₁) ?_ ?_ ?_
      · intro E₀ hE₀
        rw [Finset.mem_filter] at hE₀
        have hE0_pow := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₀.1).1
        have hE0_not := (Finset.mem_filter.mp hE₀.1).2
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀.2, hE0_pow.2, hE1_card]; omega
        · rw [Finset.union_sdiff_of_subset hE₀.2]; exact hE0_not
      · intro E₀ h1 E₀' h2 heq
        have hs1 := (Finset.mem_filter.mp h1).2
        have hs2 := (Finset.mem_filter.mp h2).2
        rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
      · intro D hD
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hD
        have hdisj : Disjoint E₁ D := by
          rw [Finset.disjoint_right]; intro e he; exact (Finset.mem_sdiff.mp (hD.1.1 he)).2
        refine ⟨E₁ ∪ D, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hD.2⟩,
            Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hE1_card, hD.1.2]
        · ext e
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact absurd h1 hnot
            · exact h2
          · intro heD; exact ⟨Or.inr heD, fun h1 => Finset.disjoint_left.mp hdisj h1 heD⟩
    rw [hLHS, ← hRHS]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- Bound each term in the RHS sum:
  -- if `E₁` is not an expander, bound by `(N - m₁).choose m₂`;
  -- if `E₁` is an expander, apply `sprinkling_non_hamiltonian_conditional`.
  set S_sprink : ℝ := ∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)
  have hsum_le :
      (bad0.card : ℝ) * (m₀.choose m₁ : ℝ) ≤
      (((all1.filter (fun E₁ => ¬ IsPosaExpander (graphOfEdges n E₁))).card : ℝ) +
        (all1.card : ℝ) * S_sprink) * ((N - m₁).choose m₂ : ℝ) := by
    have hdoubleR :
        (bad0.card : ℝ) * (m₀.choose m₁ : ℝ) =
        ∑ E₁ ∈ all1, ((((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hdoubleR]
    calc
      ∑ E₁ ∈ all1, ((((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card : ℝ)
          ≤ ∑ E₁ ∈ all1, ((if ¬ IsPosaExpander (graphOfEdges n E₁) then (1 : ℝ) else 0) + S_sprink) *
              ((N - m₁).choose m₂ : ℝ) := by
        refine Finset.sum_le_sum (fun E₁ hE₁ => ?_)
        have hE1card : E₁.card = m₁ := (Finset.mem_powersetCard.mp hE₁).2
        by_cases hexp : IsPosaExpander (graphOfEdges n E₁)
        · simp only [hexp, not_true_eq_false, ↓reduceIte, zero_add]
          exact sprinkling_non_hamiltonian_conditional hn hm hE1card hexp
        · simp only [hexp, not_false_eq_true, ↓reduceIte]
          have htriv :
              ((((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card : ℝ) ≤
              ((N - m₁).choose m₂ : ℝ) := by
            have hle : (((U \ E₁).powersetCard m₂).filter (fun D => ¬ IsHamiltonian (graphOfEdges n (E₁ ∪ D)))).card ≤
                ((U \ E₁).powersetCard m₂).card := Finset.card_filter_le _ _
            rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, card_edgeSet, hE1card] at hle
            exact_mod_cast hle
          have hS_nn : 0 ≤ S_sprink := Finset.sum_nonneg (fun _ _ => by positivity)
          have hch_nn : (0 : ℝ) ≤ ((N - m₁).choose m₂ : ℝ) := by positivity
          nlinarith
      _ = (((all1.filter (fun E₁ => ¬ IsPosaExpander (graphOfEdges n E₁))).card : ℝ) +
            (all1.card : ℝ) * S_sprink) * ((N - m₁).choose m₂ : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  -- Divide by `N.choose m₀ * m₀.choose m₁ = N.choose m₁ * (N - m₁).choose m₂`.
  have hid : (N.choose m₀ : ℝ) * (m₀.choose m₁ : ℝ) = (N.choose m₁ : ℝ) * ((N - m₁).choose m₂ : ℝ) := by
    have hnat := Nat.choose_mul (n := N) (k := m₀) (s := m₁) (by omega : m₁ ≤ m₀)
    have hsub : m₀ - m₁ = m₂ := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hden1 : (0 : ℝ) < (N.choose m₀ : ℝ) * (m₀.choose m₁ : ℝ) := by
    have h1 : 0 < N.choose m₀ := Nat.choose_pos hm
    have h2 : 0 < m₀.choose m₁ := Nat.choose_pos (by omega)
    exact_mod_cast Nat.mul_pos h1 h2
  have hden2 : (0 : ℝ) < (N.choose m₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hden3 : (0 : ℝ) < ((N - m₁).choose m₂ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hall1_card : (all1.card : ℝ) = (N.choose m₁ : ℝ) := by
    exact_mod_cast card_powersetCard_edgeSet n m₁
  rw [uniformGnmProb_eq, uniformGnmProb_eq]
  calc
    (bad0.card : ℝ) / (N.choose m₀ : ℝ)
        = ((bad0.card : ℝ) * (m₀.choose m₁ : ℝ)) / ((N.choose m₀ : ℝ) * (m₀.choose m₁ : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m₀.choose m₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      field_simp [ne_of_gt hm_pos]
    _ ≤ ((((all1.filter (fun E₁ => ¬ IsPosaExpander (graphOfEdges n E₁))).card : ℝ) +
          (all1.card : ℝ) * S_sprink) * ((N - m₁).choose m₂ : ℝ)) /
          ((N.choose m₁ : ℝ) * ((N - m₁).choose m₂ : ℝ)) := by
      rw [← hid]
      exact div_le_div_of_nonneg_right hsum_le (le_of_lt hden1)
    _ = ((all1.filter (fun E₁ => ¬ IsPosaExpander (graphOfEdges n E₁))).card : ℝ) / (N.choose m₁ : ℝ) + S_sprink := by
      rw [hall1_card]
      field_simp [ne_of_gt hden2, ne_of_gt hden3]

/-! ### Part 7: Asymptotic Assembly — Erdős Problem #746 (JSP-000614) -/

set_option maxHeartbeats 1200000 in
/-- **Erdős Problem #746 (JSP-000614, Pósa [Po76], Korshunov [Ko77], Komlós–Szemerédi [KoSz83]):**
For every `ε > 0` and `δ > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀` and all edge
counts `m` with `(1/2 + ε) * n * log n ≤ m ≤ n.choose 2`, the probability that a uniformly
random graph `G ~ G(n, m)` on `n` vertices is Hamiltonian is at least `1 - δ`. -/
theorem erdos_746 (ε : ℝ) (hε : 0 < ε) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ,
      (1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) →
      m ≤ Nat.choose n 2 →
      1 - δ ≤ uniformGnmProb n m IsHamiltonian := by
  intro δ hδ
  -- Shrink `ε` to `ε' = min ε (1 / 4)` so `(1/2 + ε') ≤ 3/4` while `0 < ε' ≤ ε`.
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_quarter : ε' ≤ 1 / 4 := min_le_right _ _
  -- Choose a single large explicit threshold `N₀` where all 5 tail terms are `≤ δ / 5`.
  -- Parameterize via `L := Real.log n`: pick `L₀` large enough, then `N₀ := Nat.ceil (Real.exp L₀) + 1000`.
  -- Bound each of the 5 error terms explicitly as a function of `L = Real.log n`:
  -- Term 1 (min deg < 20): `≤ 20 * (5 * L) ^ 19 * exp (- ε' * L)`
  -- Term 2 (small dense `20 ≤ u ≤ 3 * smin`): `≤ 2 * (1000 / L) ^ 20`
  -- Term 3 (medium + large cut `smin ≤ s ≤ n / 4`): `≤ n * exp (- n / L) + n * exp (- n * L / 100)`
  -- Term 4 (disconnected cut `n/4 < c ≤ n/2`): `≤ n * exp (- n * L / 16)`
  -- Term 5 (sprinkling): `≤ n * exp (- ε' * n * L / 64)`
  -- Pick `L₁` large enough for all logarithmic inequalities.
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, (20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / ((ε' : ℝ) ^ 20 * (K₁ : ℝ)) ≤ δ / 5 ∧ 1 ≤ K₁ := by
    refine ⟨Nat.ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / ((ε' : ℝ) ^ 20 * (δ / 5))) + 1, ?_, by omega⟩
    have hKpos : (0 : ℝ) < ((Nat.ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) /
        ((ε' : ℝ) ^ 20 * (δ / 5))) + 1 : ℕ) : ℝ) := by positivity
    have hceil : (20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / ((ε' : ℝ) ^ 20 * (δ / 5)) ≤
        ((Nat.ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) /
          ((ε' : ℝ) ^ 20 * (δ / 5))) + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / ((ε' : ℝ) ^ 20 * (δ / 5)))
      push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity)).mp hceil
    have h2 : (ε' : ℝ) ^ 20 * (δ / 5) * ((Nat.ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) /
        ((ε' : ℝ) ^ 20 * (δ / 5))) + 1 : ℕ) : ℝ) =
        (δ / 5) * ((ε' : ℝ) ^ 20 * ((Nat.ceil ((20 : ℝ) * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) /
          ((ε' : ℝ) ^ 20 * (δ / 5))) + 1 : ℕ) : ℝ)) := by ring
    linarith
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, (2 : ℝ) * ((1000 : ℝ) / (K₂ : ℝ)) ^ 20 ≤ δ / 5 ∧ 2000 ≤ K₂ := by
    let M₂ : ℕ := Nat.ceil (1000 * (10 / δ + 1)) + 2000
    refine ⟨M₂, ?_, by omega⟩
    have hM2_ge : (1000 : ℝ) * (10 / δ + 1) ≤ (M₂ : ℝ) := by
      have := Nat.le_ceil (1000 * (10 / δ + 1))
      dsimp only [M₂]; push_cast; linarith
    have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by dsimp only [M₂]; positivity
    have hrat_le : (1000 : ℝ) / (M₂ : ℝ) ≤ 1 / (10 / δ + 1) := by
      rw [div_le_div_iff₀ hM2_pos (by positivity)]
      linarith
    have hrat_le1 : (1000 : ℝ) / (M₂ : ℝ) ≤ 1 := by
      refine hrat_le.trans ?_
      rw [div_le_one (by positivity)]; linarith [div_pos (by norm_num : (0 : ℝ) < 10) hδ]
    have hpow_le : ((1000 : ℝ) / (M₂ : ℝ)) ^ 20 ≤ (1000 : ℝ) / (M₂ : ℝ) := by
      calc
        ((1000 : ℝ) / (M₂ : ℝ)) ^ 20 = ((1000 : ℝ) / (M₂ : ℝ)) ^ 19 * ((1000 : ℝ) / (M₂ : ℝ)) := by ring
        _ ≤ 1 ^ 19 * ((1000 : ℝ) / (M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrat_le1 19) (by positivity)
        _ = (1000 : ℝ) / (M₂ : ℝ) := by ring
    have hsmall : (2 : ℝ) * (1 / (10 / δ + 1)) ≤ δ / 5 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have hpos_d : 0 < δ := hδ
      have : (δ / 5) * (10 / δ + 1) = 2 + δ / 5 := by field_simp [ne_of_gt hpos_d]; ring
      linarith
    linarith
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℕ, (100 : ℝ) / (K₃ : ℝ) ≤ δ / 5 ∧ 1000 ≤ K₃ := by
    let M₃ : ℕ := Nat.ceil (500 / δ) + 1000
    refine ⟨M₃, ?_, by omega⟩
    have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by dsimp only [M₃]; positivity
    have hceil : 500 / δ ≤ (M₃ : ℝ) := by
      have := Nat.le_ceil (500 / δ); dsimp only [M₃]; push_cast; linarith
    rw [div_le_iff₀ hM3_pos]
    have h1 := (div_le_iff₀ hδ).mp hceil
    linarith
  let K4 : ℕ := Nat.ceil (300000 / ε' ^ 2) + 1000
  let L₀ : ℝ := max (max (K₁ : ℝ) (K₂ : ℝ)) (max (K₃ : ℝ) (K4 : ℝ))
  have hL0_ge_K1 : (K₁ : ℝ) ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL0_ge_K2 : (K₂ : ℝ) ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL0_ge_K3 : (K₃ : ℝ) ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL0_ge_K4 : (K4 : ℝ) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL0_ge_2000 : (2000 : ℝ) ≤ L₀ := by
    have : (2000 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂.2
    linarith
  -- Set `N₀ := Nat.ceil (Real.exp L₀) + 10000`.
  refine ⟨Nat.ceil (Real.exp L₀) + 10000, fun n hn m hm_low hm_high => ?_⟩
  have hn_ge_exp : Real.exp L₀ ≤ (n : ℝ) := by
    have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp L₀) ≤ n by omega)
    linarith
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge_L0 : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) hn_ge_exp
    rwa [Real.log_exp] at this
  have hL_ge_2000 : (2000 : ℝ) ≤ L := le_trans hL0_ge_2000 hL_ge_L0
  have hL_pos : 0 < L := by linarith
  -- Useful relation: `L ^ 4 ≤ n` (in fact `L ^ 4 / 24 ≤ exp L = n`, so `L ^ 4 ≤ 24 * n`, and even `L ^ 3 ≤ n / 1000`!).
  have hL_pow_n : ∀ k : ℕ, L ^ k ≤ (k.factorial : ℝ) * (n : ℝ) := by
    intro k
    have h1 := pow_div_factorial_le_exp (le_of_lt hL_pos) k
    rw [Real.exp_log hn_pos] at h1
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 := (div_le_iff₀ hfac_pos).mp h1
    linarith
  have hL4_le_n : L ^ 4 * 10000 ≤ (n : ℝ) := by
    have h7 := hL_pow_n 7
    have hfac7 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac7] at h7
    have hL3 : (5040 : ℝ) * 10000 ≤ L ^ 3 := by
      have h2000 : (2000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge_2000 3
      linarith
    have h4nn : 0 ≤ L ^ 4 := pow_nonneg (le_of_lt hL_pos) 4
    have hmul : L ^ 4 * (5040 * 10000) ≤ L ^ 4 * L ^ 3 := mul_le_mul_of_nonneg_left hL3 h4nn
    have hpow : L ^ 4 * L ^ 3 = L ^ 7 := by ring
    linarith
  have hL_le_n_div : L ≤ (n : ℝ) / 10000 := by
    have hL2 : L ^ 2 ≤ L ^ 4 := by
      have h1 : (1 : ℝ) ≤ L ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2000) hL_ge_2000 2; linarith
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L ^ 4 := by ring
    have h1 : L ≤ L ^ 4 := by
      have hL12 : L ≤ L ^ 2 := by
        calc L = L * 1 := (mul_one _).symm
          _ ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL_pos)
          _ = L ^ 2 := (sq L).symm
      exact hL12.trans hL2
    linarith
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by
    have h1 : (1 : ℝ) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2000) hL_ge_2000 2; linarith
    calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L ^ 4 := by ring
  -- Choose `m₀ := Nat.ceil ((1/2 + ε') * n * L)` and `m₁ := Nat.ceil ((1/2 + ε' / 2) * n * L)`.
  set m₀ : ℕ := Nat.ceil ((1 / 2 + ε') * (n : ℝ) * L)
  set m₁ : ℕ := Nat.ceil ((1 / 2 + ε' / 2) * (n : ℝ) * L)
  have hm0_le_m : m₀ ≤ m := by
    apply Nat.ceil_le.mpr
    have h1 : (1 / 2 + ε') * (n : ℝ) * L ≤ (1 / 2 + ε) * (n : ℝ) * L := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans hm_low
  have hm1_le_m0 : m₁ ≤ m₀ := by
    apply Nat.ceil_mono
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set m₂ : ℕ := m₀ - m₁
  have hm0_eq : m₁ + m₂ = m₀ := Nat.add_sub_of_le hm1_le_m0
  have hm0_le_N : m₀ ≤ n.choose 2 := hm0_le_m.trans hm_high
  -- Useful bounds on `N = n.choose 2`, `m₁`, `m₂`, `p₁ = m₁ / N`.
  set N := n.choose 2
  have hN_eq : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * N = n * (n - 1) := by
      dsimp only [N]; rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hR : (2 : ℝ) * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
    linarith
  have hn_ge_10000 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10000 ≤ n by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [hN_eq]; exact div_pos (mul_pos hn_pos (by linarith)) (by norm_num)
  have hN_ge : (n : ℝ) ^ 2 / 3 ≤ (N : ℝ) := by
    rw [hN_eq]
    have h1 : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
    have hsq : (n : ℝ) * ((2 / 3 : ℝ) * (n : ℝ)) = (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by ring
    linarith
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [hN_eq]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) - 1 ≤ (n : ℝ)) (le_of_lt hn_pos)
    have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
    linarith
  have hm1_ge : (1 / 2 + ε' / 2) * (n : ℝ) * L ≤ (m₁ : ℝ) := Nat.le_ceil _
  have hm1_le : (m₁ : ℝ) ≤ (1 / 2 + ε' / 2) * (n : ℝ) * L + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 2 + ε' / 2) * (n : ℝ) * L)
    linarith
  have hm0_ge : (1 / 2 + ε') * (n : ℝ) * L ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hm0_le : (m₀ : ℝ) ≤ (1 / 2 + ε') * (n : ℝ) * L + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 2 + ε') * (n : ℝ) * L)
    linarith
  have hnL_ge_100 : (100 : ℝ) ≤ (n : ℝ) * L := by
    calc (100 : ℝ) ≤ 10000 * 2000 := by norm_num
      _ ≤ (n : ℝ) * L := mul_le_mul hn_ge_10000 hL_ge_2000 (by norm_num) (le_of_lt hn_pos)
  have hm1_upper : (m₁ : ℝ) ≤ (n : ℝ) * L := by
    have h1 : (1 / 2 + ε' / 2) * ((n : ℝ) * L) ≤ (3 / 4 : ℝ) * ((n : ℝ) * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (1 / 2 + ε' / 2) * (n : ℝ) * L = (1 / 2 + ε' / 2) * ((n : ℝ) * L) by ring]
  have hm0_upper : (m₀ : ℝ) ≤ (n : ℝ) * L := by
    have h1 : (1 / 2 + ε') * ((n : ℝ) * L) ≤ (3 / 4 : ℝ) * ((n : ℝ) * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (1 / 2 + ε') * (n : ℝ) * L = (1 / 2 + ε') * ((n : ℝ) * L) by ring]
  have hnL_le_n2 : (n : ℝ) * L ≤ (n : ℝ) ^ 2 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_left hL_le_n_div (le_of_lt hn_pos)
    have h2 : (n : ℝ) * ((n : ℝ) / 10000) = (n : ℝ) ^ 2 / 10000 := by ring
    linarith
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (n : ℝ) / 10000) (le_of_lt hn_pos)
    have h2 : (n : ℝ) * ((n : ℝ) / 10000) = (n : ℝ) ^ 2 / 10000 := by ring
    linarith
  have hmargin : n - 1 + m₁ < N := by
    have hR : ((n - 1 + m₁ : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast hR
  have hK4_ge : 300000 / ε' ^ 2 ≤ (K4 : ℝ) := by
    have := Nat.le_ceil (300000 / ε' ^ 2); dsimp only [K4]; push_cast; linarith
  have he2L : (300000 : ℝ) ≤ ε' ^ 2 * L := by
    have h := (div_le_iff₀ (by positivity : 0 < ε' ^ 2)).mp (le_trans hK4_ge (le_trans hL0_ge_K4 hL_ge_L0))
    linarith
  have heL : (1000 : ℝ) ≤ ε' * L := by
    have h1 : ε' ^ 2 * L ≤ (1 / 4 : ℝ) * (ε' * L) := by
      calc ε' ^ 2 * L = ε' * (ε' * L) := by ring
        _ ≤ (1 / 4 : ℝ) * (ε' * L) := mul_le_mul_of_nonneg_right hε'_quarter (by positivity)
    linarith
  have hm2_ge : (ε' / 3) * (n : ℝ) * L ≤ (m₂ : ℝ) := by
    have hsub : (m₂ : ℝ) = (m₀ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm1_le_m0
    have h1 : (ε' / 2) * (n : ℝ) * L - 1 ≤ (m₂ : ℝ) := by linarith
    have h2 : (1000 : ℝ) * 10000 ≤ (ε' * L) * (n : ℝ) :=
      mul_le_mul heL hn_ge_10000 (by norm_num) (by positivity)
    have h3 : (ε' * L) * (n : ℝ) = ε' * (n : ℝ) * L := by ring
    linarith
  have hm2_le : (m₂ : ℝ) ≤ (n : ℝ) * L := by
    have hsub : (m₂ : ℝ) = (m₀ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm1_le_m0
    linarith
  set p₁ : ℝ := (m₁ : ℝ) / (N : ℝ)
  have hp1_ge : (1 + ε') * L / (n : ℝ) ≤ p₁ := by
    dsimp only [p₁]
    rw [div_le_div_iff₀ hn_pos hN_pos]
    have h1 : (1 + ε') * L * (N : ℝ) ≤ (1 + ε') * L * ((n : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hN_le (by positivity)
    have h2 : (1 + ε') * L * ((n : ℝ) ^ 2 / 2) = ((1 / 2 + ε' / 2) * (n : ℝ) * L) * (n : ℝ) := by ring
    have h3 : ((1 / 2 + ε' / 2) * (n : ℝ) * L) * (n : ℝ) ≤ (m₁ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hm1_ge (le_of_lt hn_pos)
    linarith
  have hp1_le : p₁ ≤ 3 * L / (n : ℝ) := by
    dsimp only [p₁]
    rw [div_le_div_iff₀ hN_pos hn_pos]
    have h1 : (m₁ : ℝ) * (n : ℝ) ≤ ((n : ℝ) * L) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hm1_upper (le_of_lt hn_pos)
    have h2 : ((n : ℝ) * L) * (n : ℝ) = 3 * L * ((n : ℝ) ^ 2 / 3) := by ring
    have h3 : 3 * L * ((n : ℝ) ^ 2 / 3) ≤ 3 * L * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN_ge (by positivity)
    linarith
  -- Helper: `exp (- (2 * L)) ≤ 100 / (n * L)`.
  have hexp_2L : Real.exp (- (2 * L)) ≤ 100 / ((n : ℝ) * L) := by
    rw [show - (2 * L) = (- L) + (- L) by ring, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]
    rw [show (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = 1 / ((n : ℝ) * (n : ℝ)) by field_simp [ne_of_gt hn_pos]]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) * L ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hn_pos)
    have h2 : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by positivity
    linarith
  have hp_simple : L / (n : ℝ) ≤ p₁ := by
    have h1 : L / (n : ℝ) ≤ (1 + ε') * L / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + ε') (le_of_lt hL_pos)
      linarith
    exact h1.trans hp1_ge
  -- By monotonicity of `IsHamiltonian` in `m`, reduce `m` to `m₀ = m₁ + m₂`.
  have hmono_m : uniformGnmProb n m₀ IsHamiltonian ≤ uniformGnmProb n m IsHamiltonian :=
    uniformGnmProb_mono_m hm0_le_m hm_high (fun _ _ hle hH => isHamiltonian_mono hle hH)
  have hcomp := uniformGnmProb_not n m₀ hm0_le_N IsHamiltonian
  suffices hbad_le_δ : uniformGnmProb n m₀ (fun G => ¬ IsHamiltonian G) ≤ δ by linarith
  -- Apply two-stage sprinkling + expansion union bound!
  set smin : ℕ := Nat.floor ((n : ℝ) / L ^ 2)
  have hsmin_ge : 1 ≤ smin := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) / L ^ 2 := by
      rw [Nat.cast_one, le_div_iff₀ (by positivity : 0 < L ^ 2)]; linarith [hL2_le_L4, hL4_le_n]
    exact Nat.le_floor h1
  have hsmin_le_real : (smin : ℝ) ≤ (n : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
  have hsmin_ge_real : (n : ℝ) / (2 * L ^ 2) ≤ (smin : ℝ) := by
    have h1 : (n : ℝ) / L ^ 2 - 1 < (smin : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (n : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < L ^ 2)]; linarith [hL2_le_L4, hL4_le_n]
    have hdiv : (n : ℝ) / (2 * L ^ 2) = ((n : ℝ) / L ^ 2) / 2 := by ring
    linarith
  have htwo := prob_not_hamiltonian_two_stage (m₁ := m₁) (m₂ := m₂) hn4 (by omega)
  rw [hm0_eq] at htwo
  have hexp_bound := prob_not_expander_le (n := n) (m₁ := m₁) (smin := smin) hn4 hsmin_ge
    (by omega) hmargin
  -- Bound each of the 5 terms by `δ / 5`!
  -- Term 1: minimum degree `< 20`.
  have hT1 :
      (n : ℝ) * (∑ j ∈ Finset.range 20,
        (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
        Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁)) ≤ δ / 5 := by
    -- Notice `((n - 1) : ℝ) * p₁ = 2 * m₁ / n ≥ (1 + ε') * L`.
    have hexp_arg : (1 + ε') * L ≤ ((n - 1 : ℕ) : ℝ) * p₁ := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1 : ((n - 1 : ℕ) : ℝ) * p₁ = 2 * (m₁ : ℝ) / (n : ℝ) := by
        dsimp only [p₁]
        rw [hsub, hN_eq]
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp [ne_of_gt hn_pos, hn1]
      rw [h1, le_div_iff₀ hn_pos]
      have h2 : (1 + ε') * L * (n : ℝ) = 2 * ((1 / 2 + ε' / 2) * (n : ℝ) * L) := by ring
      linarith [hm1_ge, h2]
    have hexp_le : Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁)) ≤ Real.exp (- L) * Real.exp (- (ε' * L)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hexp_arg]
    have hexp_negL : (n : ℝ) * Real.exp (- L) = 1 := by
      rw [Real.exp_neg, Real.exp_log hn_pos, mul_inv_cancel₀ (ne_of_gt hn_pos)]
    -- Bound each term `j < 20`: `(n - 1).choose j * (m₁ / (N - (n - 1) - m₁)) ^ j ≤ (5 * L) ^ 19`.
    have hden_ge : (n : ℝ) ^ 2 / 4 ≤ ((N - (n - 1) - m₁ : ℕ) : ℝ) := by
      have h1 : n - 1 ≤ N := le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hmargin)
      have h2 : m₁ ≤ N - (n - 1) := Nat.le_sub_of_add_le' (le_of_lt hmargin)
      have h3 : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hn4
      have hsub : ((N - (n - 1) - m₁ : ℕ) : ℝ) = (N : ℝ) - ((n - 1 : ℕ) : ℝ) - (m₁ : ℝ) := by
        rw [Nat.cast_sub h2, Nat.cast_sub h1]
      rw [hsub, Nat.cast_sub h3, Nat.cast_one]
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      linarith [hN_ge, hn_le_n2, hnL_le_n2, hm1_upper, hn2_pos]
    have hterm_j : ∀ j ∈ Finset.range 20,
        (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j ≤ (5 * L) ^ 19 := by
      intro j hj
      have hj19 : j ≤ 19 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : (((n - 1).choose j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by
        have h1 : ∀ k : ℕ, (n - 1).choose k ≤ (n - 1) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hid := Nat.choose_succ_right_eq (n - 1) k
            have hstep : (n - 1).choose (k + 1) * (k + 1) ≤ (n - 1) ^ (k + 1) * (k + 1) := by
              calc (n - 1).choose (k + 1) * (k + 1)
                  = (n - 1).choose k * (n - 1 - k) := hid
                _ ≤ (n - 1) ^ k * (n - 1) := Nat.mul_le_mul ih (Nat.sub_le _ _)
                _ = (n - 1) ^ (k + 1) := (pow_succ (n - 1) k).symm
                _ ≤ (n - 1) ^ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
            exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)
        have h2 : (n - 1) ^ j ≤ n ^ j := Nat.pow_le_pow_left (Nat.sub_le n 1) j
        exact_mod_cast (h1 j).trans h2
      have hrat : (n : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ≤ 5 * L := by
        have hden_pos : (0 : ℝ) < ((N - (n - 1) - m₁ : ℕ) : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) ^ 2 / 4 := by positivity
          linarith [hden_ge, this]
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have h1 : (n : ℝ) * (m₁ : ℝ) ≤ (n : ℝ) * ((n : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hm1_upper (le_of_lt hn_pos)
        have h2 : 5 * L * ((n : ℝ) ^ 2 / 4) ≤ 5 * L * ((N - (n - 1) - m₁ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
        have h3 : (n : ℝ) * ((n : ℝ) * L) ≤ 5 * L * ((n : ℝ) ^ 2 / 4) := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ 2 * L := by positivity
          linarith [show (n : ℝ) * ((n : ℝ) * L) = (n : ℝ) ^ 2 * L by ring,
            show 5 * L * ((n : ℝ) ^ 2 / 4) = (5 / 4 : ℝ) * ((n : ℝ) ^ 2 * L) by ring]
        linarith [h1, h2, h3]
      calc
        (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j
            ≤ (n : ℝ) ^ j * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j :=
          mul_le_mul_of_nonneg_right hch (by positivity)
        _ = ((n : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ)))) ^ j := (mul_pow _ _ _).symm
        _ ≤ (5 * L) ^ j := pow_le_pow_left₀ (by positivity) hrat j
        _ ≤ (5 * L) ^ 19 := pow_le_pow_right₀ (by linarith [hL_ge_2000]) hj19
    have hsum_20 :
        ∑ j ∈ Finset.range 20,
          (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j ≤
        20 * (5 * L) ^ 19 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range 20, (5 * L) ^ 19 := Finset.sum_le_sum hterm_j
        _ = 20 * (5 * L) ^ 19 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have hpow_exp := pow_mul_exp_neg_le hL_pos hε'_pos 19
    have hK1_le_L : (K₁ : ℝ) ≤ L := le_trans hL0_ge_K1 hL_ge_L0
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁.2
    calc
      (n : ℝ) * (∑ j ∈ Finset.range 20,
          (((n - 1).choose j : ℕ) : ℝ) * ((m₁ : ℝ) / (((N - (n - 1) - m₁ : ℕ) : ℝ))) ^ j) *
          Real.exp (- (((n - 1 : ℕ) : ℝ) * p₁))
          ≤ (n : ℝ) * (20 * (5 * L) ^ 19) * (Real.exp (- L) * Real.exp (- (ε' * L))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsum_20 (le_of_lt hn_pos)
        · exact hexp_le
        · exact le_of_lt (Real.exp_pos _)
        · positivity
      _ = ((n : ℝ) * Real.exp (- L)) * (20 * (5 : ℝ) ^ 19 * (L ^ 19 * Real.exp (- (ε' * L)))) := by
        rw [mul_pow]; ring
      _ = 20 * (5 : ℝ) ^ 19 * (L ^ 19 * Real.exp (- (ε' * L))) := by rw [hexp_negL, one_mul]
      _ ≤ 20 * (5 : ℝ) ^ 19 * (((20 : ℕ).factorial : ℝ) / (ε' ^ 20 * L)) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ = 20 * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / (ε' ^ 20 * L) := by ring
      _ ≤ 20 * (5 : ℝ) ^ 19 * ((20 : ℕ).factorial : ℝ) / (ε' ^ 20 * (K₁ : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hK1_le_L (by positivity)
      _ ≤ δ / 5 := hK₁.1
  -- Term 2: small dense sets `20 ≤ u ≤ 3 * smin`.
  have hT2 :
      ∑ u ∈ Finset.Icc 20 (3 * smin),
        ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u) ≤ δ / 5 := by
    have hterm_u : ∀ u ∈ Finset.Icc 20 (3 * smin),
        ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u) ≤
        ((1000 : ℝ) / L) ^ u := by
      intro u hu
      have hu20 : 20 ≤ u := (Finset.mem_Icc.mp hu).1
      have hu_max : u ≤ 3 * smin := (Finset.mem_Icc.mp hu).2
      have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
      have hc1 : (n.choose u : ℝ) ≤ (3 * (n : ℝ) / (u : ℝ)) ^ u := by
        refine (choose_le_exp_pow n u (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ u)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right exp_one_le_three (le_of_lt hn_pos)) (le_of_lt hu_pos)
      have hu2_le : ((u.choose 2 : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 / 2 := by
        have hnat : 2 * u.choose 2 ≤ u ^ 2 := by
          rw [Nat.choose_two_right]
          have h1 : 2 * (u * (u - 1) / 2) ≤ u * (u - 1) := Nat.mul_div_le _ 2
          have h2 : u * (u - 1) ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left u (Nat.sub_le u 1)
          omega
        have hR : (2 : ℝ) * ((u.choose 2 : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast hnat
        linarith
      have hc2 : (((u.choose 2).choose (3 * u) : ℕ) : ℝ) ≤ ((u : ℝ) / 2) ^ (3 * u) := by
        refine (choose_le_exp_pow (u.choose 2) (3 * u) (by omega)).trans
          (pow_le_pow_left₀ (by positivity) ?_ (3 * u))
        have h1 : Real.exp 1 * ((u.choose 2 : ℕ) : ℝ) / ((3 * u : ℕ) : ℝ) ≤
            3 * ((u : ℝ) ^ 2 / 2) / (3 * (u : ℝ)) := by
          push_cast
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul exp_one_le_three hu2_le (by positivity) (by norm_num)
        have h2 : 3 * ((u : ℝ) ^ 2 / 2) / (3 * (u : ℝ)) = (u : ℝ) / 2 := by
          field_simp [ne_of_gt hu_pos]
        linarith
      have hbase_le : (3 * (n : ℝ) / (u : ℝ)) * (((u : ℝ) / 2) * (3 * L / (n : ℝ))) ^ 3 ≤ 1000 / L := by
        have hu_le_real : (u : ℝ) ≤ 3 * (n : ℝ) / L ^ 2 := by
          have h1 : (u : ℝ) ≤ 3 * (smin : ℝ) := by exact_mod_cast hu_max
          have h2 : 3 * (smin : ℝ) ≤ 3 * ((n : ℝ) / L ^ 2) :=
            mul_le_mul_of_nonneg_left hsmin_le_real (by norm_num)
          linarith [show 3 * ((n : ℝ) / L ^ 2) = 3 * (n : ℝ) / L ^ 2 by ring]
        have hsimp : (3 * (n : ℝ) / (u : ℝ)) * (((u : ℝ) / 2) * (3 * L / (n : ℝ))) ^ 3 =
            (81 / 8 : ℝ) * ((u : ℝ) ^ 2 * L ^ 3 / (n : ℝ) ^ 2) := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hn_pos]; ring
        rw [hsimp]
        have hu2_bound : (u : ℝ) ^ 2 ≤ (3 * (n : ℝ) / L ^ 2) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hu_pos) hu_le_real 2
        have hfrac : (u : ℝ) ^ 2 * L ^ 3 / (n : ℝ) ^ 2 ≤ 9 / L := by
          rw [div_le_div_iff₀ (by positivity) hL_pos]
          have hmul := mul_le_mul_of_nonneg_right hu2_bound (by positivity : 0 ≤ L ^ 4)
          have hsimp2 : (3 * (n : ℝ) / L ^ 2) ^ 2 * L ^ 4 = 9 * (n : ℝ) ^ 2 := by
            field_simp [ne_of_gt hL_pos]; ring
          have hpow4 : (u : ℝ) ^ 2 * L ^ 3 * L = (u : ℝ) ^ 2 * L ^ 4 := by ring
          linarith
        have hmul81 : (81 / 8 : ℝ) * ((u : ℝ) ^ 2 * L ^ 3 / (n : ℝ) ^ 2) ≤ (81 / 8 : ℝ) * (9 / L) :=
          mul_le_mul_of_nonneg_left hfrac (by norm_num)
        have h729 : (81 / 8 : ℝ) * (9 / L) ≤ 1000 / L := by
          rw [show (81 / 8 : ℝ) * (9 / L) = (729 / 8 : ℝ) / L by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hL_pos)
        exact hmul81.trans h729
      calc
        ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u)
            ≤ (3 * (n : ℝ) / (u : ℝ)) ^ u * ((u : ℝ) / 2) ^ (3 * u) * (3 * L / (n : ℝ)) ^ (3 * u) := by
          apply mul_le_mul
          · exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
          · exact pow_le_pow_left₀ (by positivity) hp1_le (3 * u)
          · positivity
          · positivity
        _ = ((3 * (n : ℝ) / (u : ℝ)) * (((u : ℝ) / 2) * (3 * L / (n : ℝ))) ^ 3) ^ u := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ (1000 / L) ^ u := pow_le_pow_left₀ (by positivity) hbase_le u
    -- Sum geometric series `∑_{u=20}^{3*smin} r^u ≤ 2 * r^20` for `r = 1000 / L ≤ 1/2`.
    set r : ℝ := 1000 / L
    have hr_half : r ≤ 1 / 2 := by
      dsimp only [r]; rw [div_le_iff₀ hL_pos]; linarith
    have hr_nn : 0 ≤ r := by positivity
    have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, r ^ (20 + i) ≤ 2 * r ^ 20 := by
      intro k
      induction k with
      | zero => simp; positivity
      | succ m _ =>
        have hstep : ∑ i ∈ Finset.range (m + 1), r ^ (20 + i) =
            r ^ 20 * ∑ i ∈ Finset.range (m + 1), r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by rw [pow_add])
        rw [hstep]
        have hsum_le : ∑ i ∈ Finset.range (m + 1), r ^ i ≤ 2 := by
          have h1 : (1 - r) * (∑ i ∈ Finset.range (m + 1), r ^ i) = 1 - r ^ (m + 1) := by
            rw [mul_comm, ← geom_sum_mul_neg]
          have h2 : 0 ≤ r ^ (m + 1) := pow_nonneg hr_nn _
          have h3 : 0 ≤ ∑ i ∈ Finset.range (m + 1), r ^ i := Finset.sum_nonneg (fun _ _ => pow_nonneg hr_nn _)
          have h4 : (1 / 2 : ℝ) * (∑ i ∈ Finset.range (m + 1), r ^ i) ≤
              (1 - r) * (∑ i ∈ Finset.range (m + 1), r ^ i) :=
            mul_le_mul_of_nonneg_right (by linarith) h3
          linarith
        exact mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hr_nn 20) |>.trans_eq (mul_comm _ _)
    have hIcc_le : ∑ u ∈ Finset.Icc 20 (3 * smin), r ^ u ≤ 2 * r ^ 20 := by
      by_cases hle : 20 ≤ 3 * smin
      · have heq : ∑ u ∈ Finset.Icc 20 (3 * smin), r ^ u =
            ∑ i ∈ Finset.range (3 * smin + 1 - 20), r ^ (20 + i) := by
          refine Finset.sum_bij (fun u _ => u - 20) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
          · intro u₁ h1 u₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨20 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; rw [Finset.mem_Icc] at hu; congr 1; omega
        rw [heq]; exact hgeom _
      · have hempty : Finset.Icc 20 (3 * smin) = ∅ := Finset.Icc_eq_empty hle
        rw [hempty, Finset.sum_empty]; positivity
    have hK2_le_L : (K₂ : ℝ) ≤ L := le_trans hL0_ge_K2 hL_ge_L0
    have hK2_pos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast (show 0 < K₂ by omega)
    calc
      ∑ u ∈ Finset.Icc 20 (3 * smin),
          ((n.choose u : ℕ) : ℝ) * (((u.choose 2).choose (3 * u) : ℕ) : ℝ) * p₁ ^ (3 * u)
          ≤ ∑ u ∈ Finset.Icc 20 (3 * smin), r ^ u := Finset.sum_le_sum hterm_u
      _ ≤ 2 * r ^ 20 := hIcc_le
      _ ≤ 2 * ((1000 : ℝ) / (K₂ : ℝ)) ^ 20 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ hr_nn (div_le_div_of_nonneg_left (by norm_num) hK2_pos hK2_le_L) 20
      _ ≤ δ / 5 := hK₂.1
  -- Term 3: medium & large cut `smin ≤ s ≤ n / 4`.
  have hT3 :
      ∑ s ∈ Finset.Icc smin (n / 4),
        ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
        Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁)) ≤ δ / 5 := by
    have hterm_s : ∀ s ∈ Finset.Icc smin (n / 4),
        ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
        Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁)) ≤ 100 / ((n : ℝ) * L) := by
      intro s hs
      have hs_ge : smin ≤ s := (Finset.mem_Icc.mp hs).1
      have hs_le : s ≤ n / 4 := (Finset.mem_Icc.mp hs).2
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      -- Use symmetry `n.choose (n - 3 * s) = n.choose (3 * s)`.
      have hsym : n.choose (n - 3 * s) = n.choose (3 * s) :=
        Nat.choose_symm (by omega : 3 * s ≤ n)
      rw [hsym]
      by_cases hmed : 10 * s ≤ n
      · -- Medium regime `smin ≤ s ≤ n / 10`: `n - 3 * s ≥ (7 / 10) * n`.
        have hch1 : (n.choose s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s := by
          refine (choose_le_exp_pow n s (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ s)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right exp_one_le_three (le_of_lt hn_pos)) (le_of_lt hs_pos)
        have hch2 : (n.choose (3 * s) : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ (3 * s) := by
          refine (choose_le_exp_pow n (3 * s) (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ (3 * s))
          have h1 : Real.exp 1 * (n : ℝ) / ((3 * s : ℕ) : ℝ) ≤ 3 * (n : ℝ) / (s : ℝ) := by
            push_cast
            rw [div_le_div_iff₀ (by positivity) hs_pos]
            have h2 := mul_le_mul_of_nonneg_right exp_one_le_three (by positivity : 0 ≤ (n : ℝ) * (s : ℝ))
            have h3 : (0 : ℝ) ≤ (n : ℝ) * (s : ℝ) := by positivity
            linarith [show Real.exp 1 * (n : ℝ) * (s : ℝ) = Real.exp 1 * ((n : ℝ) * (s : ℝ)) by ring,
              show 3 * (n : ℝ) * (3 * (s : ℝ)) = 9 * ((n : ℝ) * (s : ℝ)) by ring]
          exact h1
        have hn_div_s : 3 * (n : ℝ) / (s : ℝ) ≤ 6 * L ^ 2 := by
          have hs_real : (n : ℝ) / (2 * L ^ 2) ≤ (s : ℝ) :=
            le_trans hsmin_ge_real (by exact_mod_cast hs_ge)
          rw [div_le_iff₀ hs_pos]
          have h1 := mul_le_mul_of_nonneg_left hs_real (by positivity : 0 ≤ 6 * L ^ 2)
          have h2 : 6 * L ^ 2 * ((n : ℝ) / (2 * L ^ 2)) = 3 * (n : ℝ) := by
            field_simp [ne_of_gt hL_pos]; ring
          linarith
        -- `6 * L ^ 2 ≤ exp (L / 10)` via `(L / 10) ^ 4 / 24 ≤ exp (L / 10)`.
        have h6L2_le_exp : 6 * L ^ 2 ≤ Real.exp (L / 10) := by
          have h4 := pow_div_factorial_le_exp (by positivity : 0 ≤ L / 10) 4
          have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac4] at h4
          have hL2_big : (2000 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge_2000 2
          have hquad : 6 * L ^ 2 ≤ (L / 10) ^ 4 / 24 := by
            have hmul : 6 * (240000 : ℝ) * L ^ 2 ≤ L ^ 2 * L ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have hsimp : (L / 10) ^ 4 / 24 = (L ^ 2 * L ^ 2) / 240000 := by ring
            rw [hsimp, le_div_iff₀ (by norm_num : (0 : ℝ) < 240000)]
            linarith
          exact hquad.trans h4
        have hprod_le : (n.choose s : ℝ) * (n.choose (3 * s) : ℝ) ≤ Real.exp (4 * (s : ℝ) * (L / 10)) := by
          calc
            (n.choose s : ℝ) * (n.choose (3 * s) : ℝ)
                ≤ (6 * L ^ 2) ^ s * (6 * L ^ 2) ^ (3 * s) :=
              mul_le_mul (hch1.trans (pow_le_pow_left₀ (by positivity) hn_div_s s))
                (hch2.trans (pow_le_pow_left₀ (by positivity) hn_div_s (3 * s)))
                (by positivity) (by positivity)
            _ = (6 * L ^ 2) ^ (4 * s) := by rw [← pow_add]; congr 1; omega
            _ ≤ (Real.exp (L / 10)) ^ (4 * s) := pow_le_pow_left₀ (by positivity) h6L2_le_exp (4 * s)
            _ = Real.exp (4 * (s : ℝ) * (L / 10)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hcut_exp : (7 / 10 : ℝ) * (s : ℝ) * L ≤ ((s * (n - 3 * s) : ℕ) : ℝ) * p₁ := by
          have hsub : ((n - 3 * s : ℕ) : ℝ) = (n : ℝ) - 3 * (s : ℝ) := by
            rw [Nat.cast_sub (by omega : 3 * s ≤ n)]; push_cast; rfl
          have hns : (7 / 10 : ℝ) * (n : ℝ) ≤ ((n - 3 * s : ℕ) : ℝ) := by
            rw [hsub]
            have : 10 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmed
            linarith
          push_cast
          calc
            (7 / 10 : ℝ) * (s : ℝ) * L = (s : ℝ) * ((7 / 10 : ℝ) * (n : ℝ)) * (L / (n : ℝ)) := by
              field_simp [ne_of_gt hn_pos]
            _ ≤ (s : ℝ) * ((n - 3 * s : ℕ) : ℝ) * p₁ := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hns (le_of_lt hs_pos)) hp_simple
                (by positivity) (by positivity)
        have h2L : 2 * L ≤ (3 / 10 : ℝ) * (s : ℝ) * L := by
          have hs_real : (n : ℝ) / (2 * L ^ 2) ≤ (s : ℝ) :=
            le_trans hsmin_ge_real (by exact_mod_cast hs_ge)
          have h1 : (20 : ℝ) ≤ (n : ℝ) / (2 * L ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h2 : (20 : ℝ) * ((3 / 10 : ℝ) * L) ≤ (s : ℝ) * ((3 / 10 : ℝ) * L) :=
            mul_le_mul_of_nonneg_right (h1.trans hs_real) (by positivity)
          linarith [show (3 / 10 : ℝ) * (s : ℝ) * L = (s : ℝ) * ((3 / 10 : ℝ) * L) by ring]
        calc
          (n.choose s : ℝ) * (n.choose (3 * s) : ℝ) * Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁))
              ≤ Real.exp (4 * (s : ℝ) * (L / 10)) * Real.exp (- ((7 / 10 : ℝ) * (s : ℝ) * L)) :=
            mul_le_mul hprod_le (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by positivity)
          _ = Real.exp (- ((3 / 10 : ℝ) * (s : ℝ) * L)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (- (2 * L)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 100 / ((n : ℝ) * L) := hexp_2L
      · -- Large regime `n / 10 < s ≤ n / 4`: `n - 3 * s ≥ n / 4`, binomials `≤ 2 ^ (2 * n) ≤ exp (2 * n)`.
        have hch1 : (n.choose s : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.choose_le_two_pow n s : n.choose s ≤ 2 ^ n)
        have hch2 : (n.choose (3 * s) : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.choose_le_two_pow n (3 * s) : n.choose (3 * s) ≤ 2 ^ n)
        have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc
            (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
            _ ≤ (Real.exp 1) ^ (2 * n) := pow_le_pow_left₀ (by norm_num) h2e (2 * n)
            _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hcut_exp : (1 / 40 : ℝ) * (n : ℝ) * L ≤ ((s * (n - 3 * s) : ℕ) : ℝ) * p₁ := by
          have hsub : ((n - 3 * s : ℕ) : ℝ) = (n : ℝ) - 3 * (s : ℝ) := by
            rw [Nat.cast_sub (by omega : 3 * s ≤ n)]; push_cast; rfl
          have hns : (n : ℝ) / 4 ≤ ((n - 3 * s : ℕ) : ℝ) := by
            rw [hsub]
            have : 4 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 * s ≤ n by omega)
            linarith
          have hs10 : (n : ℝ) / 10 ≤ (s : ℝ) := by
            have : (n : ℝ) < 10 * (s : ℝ) := by exact_mod_cast (show n < 10 * s by omega)
            linarith
          push_cast
          calc
            (1 / 40 : ℝ) * (n : ℝ) * L = ((n : ℝ) / 10) * ((n : ℝ) / 4) * (L / (n : ℝ)) := by
              field_simp [ne_of_gt hn_pos]; ring
            _ ≤ (s : ℝ) * ((n - 3 * s : ℕ) : ℝ) * p₁ :=
              mul_le_mul (mul_le_mul hs10 hns (by positivity) (le_of_lt hs_pos)) hp_simple
                (by positivity) (by positivity)
        have h2n_le : 2 * (n : ℝ) - (1 / 40 : ℝ) * (n : ℝ) * L ≤ - (2 * L) := by
          have h1 : (50 : ℝ) * (n : ℝ) ≤ (1 / 40 : ℝ) * (n : ℝ) * L := by
            have := mul_le_mul_of_nonneg_left hL_ge_2000 (le_of_lt hn_pos)
            linarith [show (1 / 40 : ℝ) * (n : ℝ) * L = (1 / 40 : ℝ) * ((n : ℝ) * L) by ring]
          linarith
        calc
          (n.choose s : ℝ) * (n.choose (3 * s) : ℝ) * Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁))
              ≤ Real.exp (2 * (n : ℝ)) * Real.exp (- ((1 / 40 : ℝ) * (n : ℝ) * L)) :=
            mul_le_mul ((mul_le_mul hch1 hch2 (by positivity) (by positivity)).trans h2pow)
              (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by positivity)
          _ = Real.exp (2 * (n : ℝ) - (1 / 40 : ℝ) * (n : ℝ) * L) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (- (2 * L)) := Real.exp_le_exp.mpr h2n_le
          _ ≤ 100 / ((n : ℝ) * L) := hexp_2L
    have hK3_le_L : (K₃ : ℝ) ≤ L := le_trans hL0_ge_K3 hL_ge_L0
    have hK3_pos : (0 : ℝ) < (K₃ : ℝ) := by exact_mod_cast (show 0 < K₃ by omega)
    have hcard_Icc : ((Finset.Icc smin (n / 4)).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.Icc smin (n / 4)).card ≤ n := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast h1
    calc
      ∑ s ∈ Finset.Icc smin (n / 4),
          ((n.choose s : ℕ) : ℝ) * ((n.choose (n - 3 * s) : ℕ) : ℝ) *
          Real.exp (- (((s * (n - 3 * s) : ℕ) : ℝ) * p₁))
          ≤ ∑ _s ∈ Finset.Icc smin (n / 4), (100 / ((n : ℝ) * L)) := Finset.sum_le_sum hterm_s
      _ = ((Finset.Icc smin (n / 4)).card : ℝ) * (100 / ((n : ℝ) * L)) := by simp
      _ ≤ (n : ℝ) * (100 / ((n : ℝ) * L)) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 100 / L := by field_simp [ne_of_gt hn_pos]
      _ ≤ 100 / (K₃ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hK3_pos hK3_le_L
      _ ≤ δ / 5 := hK₃.1
  -- Term 4: disconnected cut `n / 4 < c ≤ n / 2`.
  have hT4 :
      ∑ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
        ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁)) ≤ δ / 5 := by
    have hterm_c : ∀ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
        ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁)) ≤ 100 / ((n : ℝ) * L) := by
      intro c hc
      have hc1 : n / 4 + 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hc2 : c ≤ n / 2 := (Finset.mem_Icc.mp hc).2
      have hch : (n.choose c : ℝ) ≤ Real.exp (n : ℝ) := by
        have h1 : (n.choose c : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n c
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        calc
          (n.choose c : ℝ) ≤ (2 : ℝ) ^ n := h1
          _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
          _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hcut_exp : (1 / 8 : ℝ) * (n : ℝ) * L ≤ ((c * (n - c) : ℕ) : ℝ) * p₁ := by
        have hc_ge : (n : ℝ) / 4 ≤ (c : ℝ) := by
          have : (n : ℝ) < 4 * (c : ℝ) := by exact_mod_cast (show n < 4 * c by omega)
          linarith
        have hnc_ge : (n : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : c ≤ n)]
          have : 2 * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * c ≤ n by omega)
          linarith
        push_cast
        calc
          (1 / 8 : ℝ) * (n : ℝ) * L = ((n : ℝ) / 4) * ((n : ℝ) / 2) * (L / (n : ℝ)) := by
            field_simp [ne_of_gt hn_pos]; ring
          _ ≤ (c : ℝ) * ((n - c : ℕ) : ℝ) * p₁ :=
            mul_le_mul (mul_le_mul hc_ge hnc_ge (by positivity) (by positivity)) hp_simple
              (by positivity) (by positivity)
      have hn_exp_le : (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) * L ≤ - (2 * L) := by
        have h1 : (250 : ℝ) * (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) * L := by
          have := mul_le_mul_of_nonneg_left hL_ge_2000 (le_of_lt hn_pos)
          linarith [show (1 / 8 : ℝ) * (n : ℝ) * L = (1 / 8 : ℝ) * ((n : ℝ) * L) by ring]
        linarith
      calc
        ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁))
            ≤ Real.exp (n : ℝ) * Real.exp (- ((1 / 8 : ℝ) * (n : ℝ) * L)) :=
          mul_le_mul hch (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = Real.exp ((n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) * L) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (- (2 * L)) := Real.exp_le_exp.mpr hn_exp_le
        _ ≤ 100 / ((n : ℝ) * L) := hexp_2L
    have hK3_le_L : (K₃ : ℝ) ≤ L := le_trans hL0_ge_K3 hL_ge_L0
    have hK3_pos : (0 : ℝ) < (K₃ : ℝ) := by exact_mod_cast (show 0 < K₃ by omega)
    have hcard_Icc : ((Finset.Icc (n / 4 + 1) (n / 2)).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.Icc (n / 4 + 1) (n / 2)).card ≤ n := by rw [Nat.card_Icc]; omega
      exact_mod_cast h1
    calc
      ∑ c ∈ Finset.Icc (n / 4 + 1) (n / 2),
          ((n.choose c : ℕ) : ℝ) * Real.exp (- (((c * (n - c) : ℕ) : ℝ) * p₁))
          ≤ ∑ _c ∈ Finset.Icc (n / 4 + 1) (n / 2), (100 / ((n : ℝ) * L)) := Finset.sum_le_sum hterm_c
      _ = ((Finset.Icc (n / 4 + 1) (n / 2)).card : ℝ) * (100 / ((n : ℝ) * L)) := by simp
      _ ≤ (n : ℝ) * (100 / ((n : ℝ) * L)) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 100 / L := by field_simp [ne_of_gt hn_pos]
      _ ≤ 100 / (K₃ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hK3_pos hK3_le_L
      _ ≤ δ / 5 := hK₃.1
  -- Term 5: sprinkling tail `∑_{j < n} m₂.choose j * (15/16)^(m₂ - j)`.
  have hT5 :
      ∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j) ≤ δ / 5 := by
    have hm2_ge_2n : 2 * n ≤ m₂ := by
      have h1 : (2 : ℝ) * (n : ℝ) ≤ (ε' / 3) * (n : ℝ) * L := by
        have := mul_le_mul_of_nonneg_left heL (le_of_lt hn_pos)
        linarith [show (ε' / 3) * (n : ℝ) * L = (1 / 3 : ℝ) * ((n : ℝ) * (ε' * L)) by ring]
      have hR : ((2 * n : ℕ) : ℝ) ≤ (m₂ : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    have hterm_j : ∀ j ∈ Finset.range n,
        ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j) ≤ 100 / ((n : ℝ) * L) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hch_mono : m₂.choose j ≤ m₂.choose n := by
        have hstep : ∀ k < n, m₂.choose k ≤ m₂.choose (k + 1) := by
          intro k hk
          have hid := Nat.choose_succ_right_eq m₂ k
          have hle1 : m₂.choose k * (k + 1) ≤ m₂.choose k * (m₂ - k) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [← hid] at hle1
          exact Nat.le_of_mul_le_mul_right hle1 (Nat.succ_pos k)
        have hind : ∀ d : ℕ, j + d ≤ n → m₂.choose j ≤ m₂.choose (j + d) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            exact (ih (by omega)).trans (hstep (j + d) (by omega))
        simpa [Nat.add_sub_of_le (le_of_lt hj_lt)] using hind (n - j) (by omega)
      have hch_bound : (m₂.choose j : ℝ) ≤ (3 * L) ^ n := by
        have h1 : (m₂.choose j : ℝ) ≤ (m₂.choose n : ℝ) := by exact_mod_cast hch_mono
        have h2 := choose_le_exp_pow m₂ n (by omega)
        have h3 : Real.exp 1 * (m₂ : ℝ) / (n : ℝ) ≤ 3 * L := by
          rw [div_le_iff₀ hn_pos]
          have ha := mul_le_mul exp_one_le_three hm2_le (by positivity) (by norm_num)
          linarith [show 3 * ((n : ℝ) * L) = 3 * L * (n : ℝ) by ring]
        exact h1.trans (h2.trans (pow_le_pow_left₀ (by positivity) h3 n))
      -- `3 * L ≤ exp ((ε' / 200) * L)` via `t ^ 2 / 2 ≤ exp t` since `ε' ^ 2 * L ≥ 300000 > 240000`.
      have h3L_le : 3 * L ≤ Real.exp ((ε' / 200) * L) := by
        have h2 := pow_div_factorial_le_exp (by positivity : 0 ≤ (ε' / 200) * L) 2
        have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hfac2] at h2
        have hquad : 3 * L ≤ ((ε' / 200) * L) ^ 2 / 2 := by
          have hmul : (300000 : ℝ) * L ≤ (ε' ^ 2 * L) * L :=
            mul_le_mul_of_nonneg_right he2L (le_of_lt hL_pos)
          have hsimp : ((ε' / 200) * L) ^ 2 / 2 = ((ε' ^ 2 * L) * L) / 80000 := by ring
          rw [hsimp, le_div_iff₀ (by norm_num : (0 : ℝ) < 80000)]
          linarith
        exact hquad.trans h2
      have h3Ln : (3 * L) ^ n ≤ Real.exp ((ε' / 200) * (n : ℝ) * L) := by
        calc
          (3 * L) ^ n ≤ (Real.exp ((ε' / 200) * L)) ^ n := pow_le_pow_left₀ (by positivity) h3L_le n
          _ = Real.exp ((ε' / 200) * (n : ℝ) * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
      -- `(15 / 16) ^ (m₂ - j) ≤ exp (- (m₂ - n) / 16) ≤ exp (- (ε' / 64) * n * L)`.
      have h1516 : ((15 : ℝ) / 16) ^ (m₂ - j) ≤ Real.exp (- ((ε' / 64) * (n : ℝ) * L)) := by
        have h1 : (15 : ℝ) / 16 ≤ Real.exp (- (1 / 16 : ℝ)) := by
          have := Real.add_one_le_exp (- (1 / 16 : ℝ)); linarith
        have hsub_ge : ((ε' / 4) * (n : ℝ) * L) ≤ ((m₂ - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ m₂)]
          have hjR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hj_lt)
          have h12 : (n : ℝ) ≤ (ε' / 12) * (n : ℝ) * L := by
            have := mul_le_mul_of_nonneg_left heL (le_of_lt hn_pos)
            linarith [show (ε' / 12) * (n : ℝ) * L = (1 / 12 : ℝ) * ((n : ℝ) * (ε' * L)) by ring]
          linarith
        calc
          ((15 : ℝ) / 16) ^ (m₂ - j) ≤ (Real.exp (- (1 / 16 : ℝ))) ^ (m₂ - j) :=
            pow_le_pow_left₀ (by norm_num) h1 (m₂ - j)
          _ = Real.exp (- (((m₂ - j : ℕ) : ℝ) / 16)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (- ((ε' / 64) * (n : ℝ) * L)) := Real.exp_le_exp.mpr (by linarith)
      have hfin_exp : ((ε' / 200) - (ε' / 64)) * (n : ℝ) * L ≤ - (2 * L) := by
        have h1 : (n : ℝ) * 1000 ≤ (n : ℝ) * (ε' * L) :=
          mul_le_mul_of_nonneg_left heL (le_of_lt hn_pos)
        have h2 : (ε' / 200 - ε' / 64) * (n : ℝ) * L = (- (17 / 1600 : ℝ)) * ((n : ℝ) * (ε' * L)) := by ring
        linarith
      calc
        ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)
            ≤ Real.exp ((ε' / 200) * (n : ℝ) * L) * Real.exp (- ((ε' / 64) * (n : ℝ) * L)) :=
          mul_le_mul (hch_bound.trans h3Ln) h1516 (by positivity) (by positivity)
        _ = Real.exp (((ε' / 200) - (ε' / 64)) * (n : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (- (2 * L)) := Real.exp_le_exp.mpr hfin_exp
        _ ≤ 100 / ((n : ℝ) * L) := hexp_2L
    have hK3_le_L : (K₃ : ℝ) ≤ L := le_trans hL0_ge_K3 hL_ge_L0
    have hK3_pos : (0 : ℝ) < (K₃ : ℝ) := by exact_mod_cast (show 0 < K₃ by omega)
    calc
      ∑ j ∈ Finset.range n, ((m₂.choose j : ℕ) : ℝ) * ((15 : ℝ) / 16) ^ (m₂ - j)
          ≤ ∑ _j ∈ Finset.range n, (100 / ((n : ℝ) * L)) := Finset.sum_le_sum hterm_j
      _ = (n : ℝ) * (100 / ((n : ℝ) * L)) := by simp
      _ = 100 / L := by field_simp [ne_of_gt hn_pos]
      _ ≤ 100 / (K₃ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hK3_pos hK3_le_L
      _ ≤ δ / 5 := hK₃.1
  linarith

end JSP000614

