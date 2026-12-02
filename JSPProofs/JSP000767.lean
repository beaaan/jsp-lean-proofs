import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Erdős Problem #924 (JSP-000767) — Folkman / Nešetřil–Rödl Clique-Ramsey Theorem

Complete, clean-room Lean 4 formalization of the theorem of **Jon Folkman (1970)** and
**Jaroslav Nešetřil and Vojtěch Rödl (1976)**
(*The Ramsey property for graphs with forbidden complete subgraphs*,
J. Combinatorial Theory Ser. B **20** (1976), 243–249),
resolving **Erdős Problem #924** (posed by Erdős and Hajnal in 1967):

> For every `k ≥ 2` and `l ≥ 3`, there exists a finite `K_{l+1}`-free graph `G` such that every
> `k`-coloring of the edges of `G` contains a monochromatic `K_l`.

## Proof Architecture
1. **Multicolor Ramsey Theorem (`ramsey_two`, `ramsey_multicolor`):**
   Finite edge Ramsey theorem for `k` colors on `Sym2 (Fin R)`.
2. **Hales–Jewett Theorem (`hales_jewett`):**
   Self-contained color-focusing induction on alphabet size `m` via focused sheaves of combinatorial
   lines.
3. **Partite Lemma (`partite_lemma` — Nešetřil–Rödl 1976):**
   Given an `r`-partite `K_{l+1}`-free graph `B` (`l ≥ 2`), distinct parts `p₁ ≠ p₂`, and `k ≥ 1`,
   constructs an `r`-partite `K_{l+1}`-free graph `C` such that every `k`-edge-coloring of `C`
   admits a part-preserving embedding `B ↪ C` whose `(p₁, p₂)`-edges are monochromatic.
4. **Partite Construction (`nesetril_rodl_clique_ramsey`, `erdos_924`):**
   Starts from `P₀` (the disjoint union of `C(R, l)` copies of `K_l` on `R` parts, where `R` is the
   multicolor Ramsey number for `(k, l)`), iterates `partite_lemma` over all pairs `p₁ < p₂`, and
   unwinds backwards to obtain a monochromatic `K_l` inside the `K_{l+1}`-free final graph.
-/

namespace JSP000767

open Classical

/-! ### Section 1: Multicolor Ramsey Theorem -/

section Ramsey

private lemma ramsey_two_aux :
    ∀ s a b : ℕ, a + b = s →
      ∃ R : ℕ, ∀ χ : Sym2 (Fin R) → Bool,
        (∃ S : Finset (Fin R), S.card = a ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = false) ∨
        (∃ S : Finset (Fin R), S.card = b ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = true) := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, fun _ => Or.inl ⟨∅, rfl, by simp⟩⟩
  | succ s ih =>
    intro a b hab
    rcases a with _ | a
    · exact ⟨0, fun _ => Or.inl ⟨∅, rfl, by simp⟩⟩
    rcases b with _ | b
    · exact ⟨0, fun _ => Or.inr ⟨∅, rfl, by simp⟩⟩
    obtain ⟨R₁, hR₁⟩ := ih a (b + 1) (by omega)
    obtain ⟨R₂, hR₂⟩ := ih (a + 1) b (by omega)
    refine ⟨R₁ + R₂ + 1, fun χ => ?_⟩
    let v₀ : Fin (R₁ + R₂ + 1) := ⟨0, Nat.succ_pos _⟩
    let rest : Finset (Fin (R₁ + R₂ + 1)) := Finset.univ.erase v₀
    let F : Finset (Fin (R₁ + R₂ + 1)) := rest.filter (fun u => χ s(v₀, u) = false)
    let T : Finset (Fin (R₁ + R₂ + 1)) := rest.filter (fun u => χ s(v₀, u) = true)
    have hrest_card : rest.card = R₁ + R₂ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hFT : F.card + T.card = R₁ + R₂ := by
      have hdisj : Disjoint F T := by
        rw [Finset.disjoint_left]
        intro u huF huT
        have h1 := (Finset.mem_filter.mp huF).2
        have h2 := (Finset.mem_filter.mp huT).2
        rw [h1] at h2; cases h2
      have hunion : F ∪ T = rest := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, F, T]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          cases hc : χ s(v₀, u)
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨h, rfl⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hrest_card]
    by_cases hF : R₁ ≤ F.card
    · let eF := F.equivFin
      let emb : Fin R₁ → Fin (R₁ + R₂ + 1) := fun i => (eF.symm (Fin.castLE hF i)).1
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        have h1 : eF.symm (Fin.castLE hF i) = eF.symm (Fin.castLE hF j) := Subtype.ext hij
        have h2 := eF.symm.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have hemb_mem : ∀ i, emb i ∈ F := fun i => (eF.symm (Fin.castLE hF i)).2
      let χ₁ : Sym2 (Fin R₁) → Bool := fun e => χ (e.map emb)
      rcases hR₁ χ₁ with ⟨S', hS'card, hS'mono⟩ | ⟨S', hS'card, hS'mono⟩
      · left
        let S := insert v₀ (S'.image emb)
        have hv₀_not : v₀ ∉ S'.image emb := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have hmemF := hemb_mem i
          rw [hi] at hmemF
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmemF).1).1 rfl
        refine ⟨S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_image_of_injective _ hemb_inj, hS'card]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
              exact (Finset.mem_filter.mp (hemb_mem j)).2
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
              rw [Sym2.eq_swap]
              exact (Finset.mem_filter.mp (hemb_mem i)).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu'
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
              have hij : i ≠ j := fun h => huv (congrArg emb h)
              simpa [χ₁] using hS'mono i hi j hj hij
      · right
        refine ⟨S'.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hemb_inj, hS'card]
        · intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hij : i ≠ j := fun h => huv (congrArg emb h)
          simpa [χ₁] using hS'mono i hi j hj hij
    · have hT : R₂ ≤ T.card := by omega
      let eT := T.equivFin
      let emb : Fin R₂ → Fin (R₁ + R₂ + 1) := fun i => (eT.symm (Fin.castLE hT i)).1
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        have h1 : eT.symm (Fin.castLE hT i) = eT.symm (Fin.castLE hT j) := Subtype.ext hij
        have h2 := eT.symm.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have hemb_mem : ∀ i, emb i ∈ T := fun i => (eT.symm (Fin.castLE hT i)).2
      let χ₂ : Sym2 (Fin R₂) → Bool := fun e => χ (e.map emb)
      rcases hR₂ χ₂ with ⟨S', hS'card, hS'mono⟩ | ⟨S', hS'card, hS'mono⟩
      · left
        refine ⟨S'.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hemb_inj, hS'card]
        · intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hij : i ≠ j := fun h => huv (congrArg emb h)
          simpa [χ₂] using hS'mono i hi j hj hij
      · right
        let S := insert v₀ (S'.image emb)
        have hv₀_not : v₀ ∉ S'.image emb := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have hmemT := hemb_mem i
          rw [hi] at hmemT
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmemT).1).1 rfl
        refine ⟨S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_image_of_injective _ hemb_inj, hS'card]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
              exact (Finset.mem_filter.mp (hemb_mem j)).2
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
              rw [Sym2.eq_swap]
              exact (Finset.mem_filter.mp (hemb_mem i)).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu'
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
              have hij : i ≠ j := fun h => huv (congrArg emb h)
              simpa [χ₂] using hS'mono i hi j hj hij

private lemma ramsey_two (a b : ℕ) :
    ∃ R : ℕ, ∀ χ : Sym2 (Fin R) → Bool,
      (∃ S : Finset (Fin R), S.card = a ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = false) ∨
      (∃ S : Finset (Fin R), S.card = b ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = true) :=
  ramsey_two_aux (a + b) a b rfl

private lemma ramsey_multicolor (k l : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℕ, ∀ χ : Sym2 (Fin R) → Fin k,
      ∃ (c : Fin k) (S : Finset (Fin R)),
        S.card = l ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = c := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · refine ⟨l, fun χ => ⟨⟨0, Nat.zero_lt_one⟩, Finset.univ, by simp, ?_⟩⟩
      intro u _ v _ _
      exact Fin.ext (by omega)
    · obtain ⟨R', hR'⟩ := ih (Nat.succ_pos k)
      obtain ⟨R, hR⟩ := ramsey_two l R'
      refine ⟨R, fun χ => ?_⟩
      let c₀ : Fin (k + 2) := ⟨0, Nat.succ_pos _⟩
      let χ₂ : Sym2 (Fin R) → Bool := fun e => decide (χ e ≠ c₀)
      rcases hR χ₂ with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
      · refine ⟨c₀, S, hScard, fun u hu v hv huv => ?_⟩
        have h := hSmono u hu v hv huv
        simp only [χ₂, decide_eq_false_iff_not, not_not] at h
        exact h
      · let eT := T.equivFin
        let emb : Fin R' → Fin R := fun i => (eT.symm (Fin.cast hTcard.symm i)).1
        have hemb_inj : Function.Injective emb := by
          intro i j hij
          have h1 : eT.symm (Fin.cast hTcard.symm i) = eT.symm (Fin.cast hTcard.symm j) := Subtype.ext hij
          have h2 := eT.symm.injective h1
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        have hemb_mem : ∀ i, emb i ∈ T := fun i => (eT.symm (Fin.cast hTcard.symm i)).2
        let down : Fin (k + 2) → Fin (k + 1) := fun c =>
          if h : c.val = 0 then ⟨0, Nat.succ_pos k⟩ else ⟨c.val - 1, by omega⟩
        let χ' : Sym2 (Fin R') → Fin (k + 1) := fun e => down (χ (e.map emb))
        obtain ⟨c', S', hS'card, hS'mono⟩ := hR' χ'
        refine ⟨⟨c'.val + 1, by omega⟩, S'.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hemb_inj, hS'card]
        · intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hij : i ≠ j := fun h => huv (congrArg emb h)
          have hne0 : χ s(emb i, emb j) ≠ c₀ := by
            have ht := hTmono (emb i) (hemb_mem i) (emb j) (hemb_mem j) huv
            simpa [χ₂] using ht
          have hvalne : (χ s(emb i, emb j)).val ≠ 0 := fun hv0 =>
            hne0 (Fin.ext hv0)
          have hd : down (χ s(emb i, emb j)) = c' := by
            simpa [χ'] using hS'mono i hi j hj hij
          simp only [down, hvalne, ↓reduceDIte] at hd
          apply Fin.ext
          have hval := congrArg Fin.val hd
          dsimp at hval ⊢
          omega

end Ramsey

/-! ### Section 2: Hales–Jewett Theorem -/

section HalesJewett

/-- Point `a` along the combinatorial line defined by base word `f` and wildcard set `W`. -/
private def linePt {N : ℕ} {α : Type*} (f : Fin N → α) (W : Finset (Fin N)) (a : α) : Fin N → α :=
  fun t => if t ∈ W then a else f t

/-- Concatenate two wildcard sets on `Fin N₁` and `Fin N₂` into `Fin (N₁ + N₂)`. -/
private def unionWild {N₁ N₂ : ℕ} (W₁ : Finset (Fin N₁)) (W₂ : Finset (Fin N₂)) :
    Finset (Fin (N₁ + N₂)) :=
  W₁.map (Fin.castAddEmb N₂) ∪ W₂.map (Fin.natAddEmb N₁)

private lemma mem_unionWild_left {N₁ N₂ : ℕ} (W₁ : Finset (Fin N₁)) (W₂ : Finset (Fin N₂))
    (i : Fin N₁) : Fin.castAdd N₂ i ∈ unionWild W₁ W₂ ↔ i ∈ W₁ := by
  simp only [unionWild, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨j', _, h⟩)
    · have : i' = i := Fin.ext (by simpa using congrArg Fin.val h)
      rwa [← this]
    · exfalso
      have := congrArg Fin.val h
      simp at this
      omega
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

private lemma mem_unionWild_right {N₁ N₂ : ℕ} (W₁ : Finset (Fin N₁)) (W₂ : Finset (Fin N₂))
    (j : Fin N₂) : Fin.natAdd N₁ j ∈ unionWild W₁ W₂ ↔ j ∈ W₂ := by
  simp only [unionWild, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i', _, h⟩ | ⟨j', hj', h⟩)
    · exfalso
      have := congrArg Fin.val h
      simp at this
      omega
    · have : j' = j := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      rwa [← this]
  · intro hj
    exact Or.inr ⟨j, hj, rfl⟩

private lemma linePt_addCases {N₁ N₂ : ℕ} {α : Type*}
    (f₁ : Fin N₁ → α) (f₂ : Fin N₂ → α)
    (W₁ : Finset (Fin N₁)) (W₂ : Finset (Fin N₂)) (a : α) :
    linePt (Fin.addCases f₁ f₂) (unionWild W₁ W₂) a =
      Fin.addCases (linePt f₁ W₁ a) (linePt f₂ W₂ a) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · simp only [linePt, Fin.addCases_left, mem_unionWild_left]
  · simp only [linePt, Fin.addCases_right, mem_unionWild_right]

private lemma unionWild_nonempty_left {N₁ N₂ : ℕ} {W₁ : Finset (Fin N₁)} {W₂ : Finset (Fin N₂)}
    (h : W₁.Nonempty) : (unionWild W₁ W₂).Nonempty := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Fin.castAdd N₂ i, (mem_unionWild_left W₁ W₂ i).mpr hi⟩

private lemma unionWild_nonempty_right {N₁ N₂ : ℕ} {W₁ : Finset (Fin N₁)} {W₂ : Finset (Fin N₂)}
    (h : W₂.Nonempty) : (unionWild W₁ W₂).Nonempty := by
  obtain ⟨j, hj⟩ := h
  exact ⟨Fin.natAdd N₁ j, (mem_unionWild_right W₁ W₂ j).mpr hj⟩

/-- A monochromatic combinatorial line in `Fin N → Fin m`. -/
private def HasMonoLine {N m : ℕ} {C : Type} (χ : (Fin N → Fin m) → C) : Prop :=
  ∃ (f : Fin N → Fin m) (W : Finset (Fin N)) (c : C),
    W.Nonempty ∧ ∀ a : Fin m, χ (linePt f W a) = c

/-- An `r`-focused sheaf of combinatorial lines in `Fin N → Fin (m + 1)` sharing their last point `x`
with `r` pairwise distinct colors on the first `m` letters. -/
private def HasFocusedSheaf {N m : ℕ} {C : Type} (χ : (Fin N → Fin (m + 1)) → C) (r : ℕ) : Prop :=
  ∃ (x : Fin N → Fin (m + 1)) (f : Fin r → Fin N → Fin (m + 1))
    (W : Fin r → Finset (Fin N)) (c : Fin r → C),
    Function.Injective c ∧
    (∀ j : Fin r, (W j).Nonempty) ∧
    (∀ j : Fin r, linePt (f j) (W j) (Fin.last m) = x) ∧
    (∀ j : Fin r, ∀ a : Fin m, χ (linePt (f j) (W j) a.castSucc) = c j)

/-- Color-focusing lemma: assuming Hales–Jewett for alphabet `m`, every `r ≥ 0` admits a dimension
`N` where every `C`-coloring of `(Fin (m + 1))^N` has either a monochromatic line or an
`r`-focused sheaf. -/
private lemma hales_jewett_sheaf (m : ℕ) (hm : 1 ≤ m)
    (ih_m : ∀ (C : Type) [Fintype C] [Nonempty C],
      ∃ N : ℕ, ∀ χ : (Fin N → Fin m) → C, HasMonoLine χ)
    (C : Type) [Fintype C] [Nonempty C] :
    ∀ r : ℕ, ∃ N : ℕ, ∀ χ : (Fin N → Fin (m + 1)) → C,
      HasMonoLine χ ∨ HasFocusedSheaf χ r := by
  intro r
  induction r with
  | zero =>
    refine ⟨1, fun _ => Or.inr ⟨fun _ => Fin.last m, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩⟩
    · intro i; exact Fin.elim0 i
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
  | succ r ihr =>
    obtain ⟨N₁, hN₁⟩ := ihr
    let C' := (Fin N₁ → Fin (m + 1)) → C
    have : Nonempty C' := ⟨fun _ => Classical.arbitrary C⟩
    obtain ⟨N₂, hN₂⟩ := ih_m C'
    refine ⟨N₁ + N₂, fun χ => ?_⟩
    let liftWord : (Fin N₂ → Fin m) → (Fin N₂ → Fin (m + 1)) := fun v t => (v t).castSucc
    let Ψ : (Fin N₂ → Fin m) → C' := fun v u => χ (Fin.addCases u (liftWord v))
    obtain ⟨g, U, ψ, hUne, hΨ⟩ := hN₂ Ψ
    have hψ_eq : ∀ (u : Fin N₁ → Fin (m + 1)) (a : Fin m),
        χ (Fin.addCases u (linePt (liftWord g) U a.castSucc)) = ψ u := by
      intro u a
      have h1 : linePt (liftWord g) U a.castSucc = liftWord (linePt g U a) := by
        funext t
        simp only [linePt, liftWord]
        split_ifs <;> rfl
      rw [h1]
      exact congrFun (hΨ a) u
    have lift_mono : HasMonoLine ψ → HasMonoLine χ := by
      rintro ⟨f₀, W₀, c₀, hW₀ne, hmono⟩
      let a₀ : Fin m := ⟨0, hm⟩
      let f_lift : Fin (N₁ + N₂) → Fin (m + 1) :=
        Fin.addCases f₀ (linePt (liftWord g) U a₀.castSucc)
      let W_lift := unionWild W₀ (∅ : Finset (Fin N₂))
      refine ⟨f_lift, W_lift, c₀, unionWild_nonempty_left hW₀ne, fun a => ?_⟩
      have h0 : linePt (linePt (liftWord g) U a₀.castSucc) (∅ : Finset (Fin N₂)) a =
          linePt (liftWord g) U a₀.castSucc := by
        funext t; simp [linePt]
      have hl : linePt f_lift W_lift a =
          Fin.addCases (linePt f₀ W₀ a) (linePt (liftWord g) U a₀.castSucc) := by
        dsimp only [f_lift, W_lift]
        rw [linePt_addCases, h0]
      rw [hl, hψ_eq, hmono a]
    rcases hN₁ ψ with hmono | ⟨x₀, f, W, c, hc_inj, hWne, hfocus, hcolor⟩
    · exact Or.inl (lift_mono hmono)
    · by_cases hex : ∃ j : Fin r, c j = ψ x₀
      · obtain ⟨j, hj⟩ := hex
        left
        apply lift_mono
        refine ⟨f j, W j, c j, hWne j, fun a => ?_⟩
        by_cases hlast : a = Fin.last m
        · rw [hlast, hfocus j, hj]
        · have hlt : a.val < m := by
            have := a.isLt
            have hne : a.val ≠ m := fun h => hlast (Fin.ext h)
            omega
          have ha : a = (⟨a.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          rw [ha]
          exact hcolor j ⟨a.val, hlt⟩
      · right
        push Not at hex
        let x₂ : Fin N₂ → Fin (m + 1) := linePt (liftWord g) U (Fin.last m)
        let x_new : Fin (N₁ + N₂) → Fin (m + 1) := Fin.addCases x₀ x₂
        let f_new : Fin (r + 1) → Fin (N₁ + N₂) → Fin (m + 1) :=
          Fin.snoc (fun j => Fin.addCases (f j) (liftWord g)) (Fin.addCases x₀ (liftWord g))
        let W_new : Fin (r + 1) → Finset (Fin (N₁ + N₂)) :=
          Fin.snoc (fun j => unionWild (W j) U) (unionWild ∅ U)
        let c_new : Fin (r + 1) → C := Fin.snoc c (ψ x₀)
        refine ⟨x_new, f_new, W_new, c_new, ?_, ?_, ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
            simp only [c_new, Fin.snoc_last, Fin.snoc_castSucc] at h
            exact (hex j' h.symm).elim
          · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
            · simp only [c_new, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact (hex i' h).elim
            · simp only [c_new, Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (hc_inj h)
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [W_new, Fin.snoc_last]
            exact unionWild_nonempty_right hUne
          · simp only [W_new, Fin.snoc_castSucc]
            exact unionWild_nonempty_right hUne
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [f_new, W_new, Fin.snoc_last]
            have h0 : linePt x₀ (∅ : Finset (Fin N₁)) (Fin.last m) = x₀ := by
              funext t; simp [linePt]
            rw [linePt_addCases, h0]
          · simp only [f_new, W_new, Fin.snoc_castSucc]
            rw [linePt_addCases, hfocus j']
        · intro j a
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [f_new, W_new, c_new, Fin.snoc_last]
            rw [linePt_addCases]
            have h0 : linePt x₀ (∅ : Finset (Fin N₁)) a.castSucc = x₀ := by
              funext t; simp [linePt]
            rw [h0, hψ_eq]
          · simp only [f_new, W_new, c_new, Fin.snoc_castSucc]
            rw [linePt_addCases, hψ_eq, hcolor j' a]

/-- **Hales–Jewett Theorem:** For every alphabet size `m ≥ 1` and every finite nonempty color type
`C`, there exists a dimension `N` such that every coloring `χ : (Fin N → Fin m) → C` admits a
monochromatic combinatorial line. -/
private lemma hales_jewett (m : ℕ) (hm : 1 ≤ m) :
    ∀ (C : Type) [Fintype C] [Nonempty C],
      ∃ N : ℕ, ∀ χ : (Fin N → Fin m) → C, HasMonoLine χ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · intro C _ _
      refine ⟨1, fun χ => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, Finset.univ,
        χ (fun _ => ⟨0, Nat.zero_lt_one⟩), Finset.univ_nonempty, fun a => ?_⟩⟩
      congr 1; funext t; exact Fin.ext (by omega)
    · intro C _ _
      have ih_m := ih (Nat.succ_pos m)
      obtain ⟨N, hN⟩ := hales_jewett_sheaf (m + 1) (Nat.succ_pos m) ih_m C (Fintype.card C + 1)
      refine ⟨N, fun χ => ?_⟩
      rcases hN χ with hmono | ⟨_, _, _, c, hc_inj, _, _, _⟩
      · exact hmono
      · exfalso
        have hle := Fintype.card_le_of_injective c hc_inj
        rw [Fintype.card_fin] at hle
        omega

/-- Hales–Jewett theorem for an arbitrary finite nonempty alphabet `α`. -/
private lemma hales_jewett_fintype (α C : Type) [Fintype α] [Nonempty α] [Fintype C] [Nonempty C] :
    ∃ N : ℕ, ∀ χ : (Fin N → α) → C,
      ∃ (f : Fin N → α) (W : Finset (Fin N)) (c : C),
        W.Nonempty ∧ ∀ a : α, χ (linePt f W a) = c := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hm : 1 ≤ Fintype.card α := Fintype.card_pos
  obtain ⟨N, hN⟩ := hales_jewett (Fintype.card α) hm C
  refine ⟨N, fun χ => ?_⟩
  let χ' : (Fin N → Fin (Fintype.card α)) → C := fun w => χ (fun t => e.symm (w t))
  obtain ⟨f', W, c, hWne, hmono⟩ := hN χ'
  refine ⟨fun t => e.symm (f' t), W, c, hWne, fun a => ?_⟩
  have hpt : linePt (fun t => e.symm (f' t)) W a = fun t => e.symm (linePt f' W (e a) t) := by
    funext t
    simp only [linePt]
    split_ifs <;> simp
  rw [hpt]
  exact hmono (e a)

end HalesJewett

/-! ### Section 3: The Nešetřil–Rödl Partite Lemma -/

section PartiteLemma

/-- An `r`-partite `K_{l+1}`-free finite simple graph. -/
private structure PartiteGraph (r l : ℕ) where
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  G : SimpleGraph V
  part : V → Fin r
  proper : ∀ u v, G.Adj u v → part u ≠ part v
  cliqueFree : G.CliqueFree (l + 1)

attribute [instance] PartiteGraph.fintypeV PartiteGraph.decEqV

/-- A part-preserving injective graph homomorphism between `r`-partite graphs. -/
private structure PartiteEmb {r l : ℕ} (B C : PartiteGraph r l) where
  toFun : B.V → C.V
  inj : Function.Injective toFun
  part_eq : ∀ v, C.part (toFun v) = B.part v
  map_adj : ∀ u v, B.G.Adj u v → C.G.Adj (toFun u) (toFun v)

private def PartiteEmb.id {r l : ℕ} (B : PartiteGraph r l) : PartiteEmb B B where
  toFun := fun x => x
  inj := Function.injective_id
  part_eq := fun _ => rfl
  map_adj := fun _ _ h => h

private def PartiteEmb.comp {r l : ℕ} {A B C : PartiteGraph r l}
    (ψ : PartiteEmb B C) (φ : PartiteEmb A B) : PartiteEmb A C where
  toFun := ψ.toFun ∘ φ.toFun
  inj := ψ.inj.comp φ.inj
  part_eq := fun v => by simp [ψ.part_eq, φ.part_eq]
  map_adj := fun u v h => ψ.map_adj _ _ (φ.map_adj u v h)

/-- **Nešetřil–Rödl Partite Lemma (1976):**
For any `r`-partite `K_{l+1}`-free graph `B` (`l ≥ 2`), distinct parts `p₁ ≠ p₂`, and `k ≥ 1`,
there exists an `r`-partite `K_{l+1}`-free graph `C` such that every `k`-coloring of the edges of
`C` admits a part-preserving embedding `φ : B ↪ C` whose `(p₁, p₂)`-edges are all the same color. -/
private lemma partite_lemma {r l : ℕ} (hl : 2 ≤ l) (B : PartiteGraph r l)
    (p₁ p₂ : Fin r) (hp : p₁ ≠ p₂) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : PartiteGraph r l,
      ∀ χ : Sym2 C.V → Fin k,
        ∃ (φ : PartiteEmb B C) (c : Fin k),
          ∀ u v : B.V, B.part u = p₁ → B.part v = p₂ → B.G.Adj u v →
            χ s(φ.toFun u, φ.toFun v) = c := by
  let V₁ : Type := {v : B.V // B.part v = p₁}
  let V₂ : Type := {v : B.V // B.part v = p₂}
  let V₃ : Type := {v : B.V // B.part v ≠ p₁ ∧ B.part v ≠ p₂}
  let E₀ : Type := {e : V₁ × V₂ // B.G.Adj e.1.1 e.2.1}
  by_cases hE₀ : Nonempty E₀
  · have : Nonempty E₀ := hE₀
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨N, hHJ⟩ := hales_jewett_fintype E₀ (Fin k)
    let Line : Type := {L : (Fin N → E₀) × Finset (Fin N) // L.2.Nonempty}
    let lineMap₁ : Line → V₁ → (Fin N → V₁) :=
      fun L a t => if t ∈ L.1.2 then a else (L.1.1 t).1.1
    let lineMap₂ : Line → V₂ → (Fin N → V₂) :=
      fun L b t => if t ∈ L.1.2 then b else (L.1.1 t).1.2
    have hlm₁_inj : ∀ L : Line, Function.Injective (lineMap₁ L) := by
      intro L a₁ a₂ h
      obtain ⟨t₀, ht₀⟩ := L.2
      have := congrFun h t₀
      simpa [lineMap₁, ht₀] using this
    have hlm₂_inj : ∀ L : Line, Function.Injective (lineMap₂ L) := by
      intro L b₁ b₂ h
      obtain ⟨t₀, ht₀⟩ := L.2
      have := congrFun h t₀
      simpa [lineMap₂, ht₀] using this
    let CV : Type := (Fin N → V₁) ⊕ ((Fin N → V₂) ⊕ (Line × V₃))
    let CAdj : CV → CV → Prop := fun x y =>
      match x, y with
      | Sum.inl u, Sum.inr (Sum.inl v) => ∀ t : Fin N, B.G.Adj (u t).1 (v t).1
      | Sum.inr (Sum.inl v), Sum.inl u => ∀ t : Fin N, B.G.Adj (u t).1 (v t).1
      | Sum.inl u, Sum.inr (Sum.inr (L, w)) => ∃ a : V₁, u = lineMap₁ L a ∧ B.G.Adj a.1 w.1
      | Sum.inr (Sum.inr (L, w)), Sum.inl u => ∃ a : V₁, u = lineMap₁ L a ∧ B.G.Adj a.1 w.1
      | Sum.inr (Sum.inl v), Sum.inr (Sum.inr (L, w)) =>
          ∃ b : V₂, v = lineMap₂ L b ∧ B.G.Adj b.1 w.1
      | Sum.inr (Sum.inr (L, w)), Sum.inr (Sum.inl v) =>
          ∃ b : V₂, v = lineMap₂ L b ∧ B.G.Adj b.1 w.1
      | Sum.inr (Sum.inr (L₁, w₁)), Sum.inr (Sum.inr (L₂, w₂)) =>
          L₁ = L₂ ∧ B.G.Adj w₁.1 w₂.1
      | _, _ => False
    let CG : SimpleGraph CV :=
      { Adj := CAdj
        symm := ⟨by
          rintro (u | v | ⟨L₁, w₁⟩) (u' | v' | ⟨L₂, w₂⟩) h
          all_goals dsimp only [CAdj] at h ⊢
          all_goals try exact h
          exact ⟨h.1.symm, B.G.symm.symm _ _ h.2⟩⟩
        loopless := ⟨fun x => match x with
          | Sum.inl _ => fun h => h
          | Sum.inr (Sum.inl _) => fun h => h
          | Sum.inr (Sum.inr (_, w)) => fun h => B.G.loopless.irrefl w.1 h.2⟩ }
    let Cpart : CV → Fin r := fun x =>
      match x with
      | Sum.inl _ => p₁
      | Sum.inr (Sum.inl _) => p₂
      | Sum.inr (Sum.inr (_, w)) => B.part w.1
    have hCproper : ∀ x y : CV, CG.Adj x y → Cpart x ≠ Cpart y := fun x y =>
      match x, y with
      | Sum.inl _, Sum.inl _ => fun h => False.elim h
      | Sum.inl _, Sum.inr (Sum.inl _) => fun _ => hp
      | Sum.inl _, Sum.inr (Sum.inr (_, w₂)) => fun _ => w₂.2.1.symm
      | Sum.inr (Sum.inl _), Sum.inl _ => fun _ => hp.symm
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => fun h => False.elim h
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (_, w₂)) => fun _ => w₂.2.2.symm
      | Sum.inr (Sum.inr (_, w₁)), Sum.inl _ => fun _ => w₁.2.1
      | Sum.inr (Sum.inr (_, w₁)), Sum.inr (Sum.inl _) => fun _ => w₁.2.2
      | Sum.inr (Sum.inr (_, w₁)), Sum.inr (Sum.inr (_, w₂)) => fun h => B.proper w₁.1 w₂.1 h.2
    have hCcf : CG.CliqueFree (l + 1) := by
      intro Q hQ
      rcases hQ with ⟨hQclique, hQcard⟩
      -- Step 1: `Q` cannot lie entirely in parts `{p₁, p₂}` since `l + 1 ≥ 3`.
      have hpart_inj : Set.InjOn Cpart (Q : Set CV) := by
        intro x hx y hy hxy
        by_contra hne
        exact hCproper x y (hQclique hx hy hne) hxy
      have hex3 : ∃ q₀ ∈ Q, Cpart q₀ ≠ p₁ ∧ Cpart q₀ ≠ p₂ := by
        by_contra hall
        push Not at hall
        have hsub : Q.image Cpart ⊆ {p₁, p₂} := by
          intro p hp'
          obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hp'
          by_cases h1 : Cpart q = p₁
          · simp [h1]
          · simp [hall q hqQ h1]
        have hle1 : Q.card ≤ ({p₁, p₂} : Finset (Fin r)).card := by
          rw [← Finset.card_image_of_injOn hpart_inj]
          exact Finset.card_le_card hsub
        have hle2 : ({p₁, p₂} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨q₀, hq₀Q, hq₀p1, hq₀p2⟩ := hex3
      -- `q₀` must be of the form `Sum.inr (Sum.inr (L₀, w₀))`.
      cases hq₀_eq : q₀ with
      | inl _ => exfalso; exact hq₀p1 (by simp [hq₀_eq, Cpart])
      | inr q₀' =>
        cases q₀' with
        | inl _ => exfalso; exact hq₀p2 (by simp [hq₀_eq, Cpart])
        | inr p₀ =>
          rcases p₀ with ⟨L₀, w₀⟩
          -- Step 2: Every vertex of `Q` projects cleanly into `B.V` along line `L₀`.
          have hmem_prop : ∀ q ∈ Q,
              match q with
              | Sum.inl u => ∃ a : V₁, u = lineMap₁ L₀ a
              | Sum.inr (Sum.inl v) => ∃ b : V₂, v = lineMap₂ L₀ b
              | Sum.inr (Sum.inr (L, _)) => L = L₀ := by
            intro q hqQ
            by_cases hqq0 : q = q₀
            · subst hqq0; rw [hq₀_eq]
            · have hadj : CG.Adj q₀ q := hQclique hq₀Q hqQ (Ne.symm hqq0)
              rw [hq₀_eq] at hadj
              cases q with
              | inl u =>
                dsimp only [CG, CAdj] at hadj
                rcases hadj with ⟨a, ha, _⟩
                exact ⟨a, ha⟩
              | inr q' =>
                cases q' with
                | inl v =>
                  dsimp only [CG, CAdj] at hadj
                  rcases hadj with ⟨b, hb, _⟩
                  exact ⟨b, hb⟩
                | inr p' =>
                  rcases p' with ⟨L, w⟩
                  dsimp only [CG, CAdj] at hadj
                  exact hadj.1.symm
          let proj : CV → B.V := fun q =>
            match q with
            | Sum.inl u =>
                if h : ∃ a : V₁, u = lineMap₁ L₀ a then (Classical.choose h).1 else w₀.1
            | Sum.inr (Sum.inl v) =>
                if h : ∃ b : V₂, v = lineMap₂ L₀ b then (Classical.choose h).1 else w₀.1
            | Sum.inr (Sum.inr (_, w)) => w.1
          have hproj_inl : ∀ (u : Fin N → V₁) (a : V₁), u = lineMap₁ L₀ a →
              proj (Sum.inl u) = a.1 := by
            intro u a ha
            have hex : ∃ a' : V₁, u = lineMap₁ L₀ a' := ⟨a, ha⟩
            simp only [proj, hex, ↓reduceDIte]
            have hch : u = lineMap₁ L₀ (Classical.choose hex) := Classical.choose_spec hex
            have heq : Classical.choose hex = a := hlm₁_inj L₀ (hch.symm.trans ha)
            rw [heq]
          have hproj_inrl : ∀ (v : Fin N → V₂) (b : V₂), v = lineMap₂ L₀ b →
              proj (Sum.inr (Sum.inl v)) = b.1 := by
            intro v b hb
            have hex : ∃ b' : V₂, v = lineMap₂ L₀ b' := ⟨b, hb⟩
            simp only [proj, hex, ↓reduceDIte]
            have hch : v = lineMap₂ L₀ (Classical.choose hex) := Classical.choose_spec hex
            have heq : Classical.choose hex = b := hlm₂_inj L₀ (hch.symm.trans hb)
            rw [heq]
          have hproj_adj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → B.G.Adj (proj q₁) (proj q₂) := by
            intro q₁ h1 q₂ h2 hne
            have hadj : CG.Adj q₁ q₂ := hQclique h1 h2 hne
            have hm1 := hmem_prop q₁ h1
            have hm2 := hmem_prop q₂ h2
            cases q₁ with
            | inl u =>
              rcases hm1 with ⟨a, ha⟩
              rw [hproj_inl u a ha]
              cases q₂ with
              | inl _ => exact False.elim hadj
              | inr q₂' =>
                cases q₂' with
                | inl v =>
                  rcases hm2 with ⟨b, hb⟩
                  rw [hproj_inrl v b hb]
                  dsimp only [CG, CAdj] at hadj
                  obtain ⟨t₀, ht₀⟩ := L₀.2
                  have ht := hadj t₀
                  rw [ha, hb] at ht
                  simpa [lineMap₁, lineMap₂, ht₀] using ht
                | inr p₂' =>
                  rcases p₂' with ⟨L₂, w₂⟩
                  dsimp only at hm2
                  rw [hm2] at hadj
                  dsimp only [CG, CAdj, proj] at hadj ⊢
                  rcases hadj with ⟨a', ha', hadj'⟩
                  have : a' = a := hlm₁_inj L₀ (ha'.symm.trans ha)
                  rwa [← this]
            | inr q₁' =>
              cases q₁' with
              | inl v =>
                rcases hm1 with ⟨b, hb⟩
                rw [hproj_inrl v b hb]
                cases q₂ with
                | inl u =>
                  rcases hm2 with ⟨a, ha⟩
                  rw [hproj_inl u a ha]
                  dsimp only [CG, CAdj] at hadj
                  obtain ⟨t₀, ht₀⟩ := L₀.2
                  have ht := hadj t₀
                  rw [ha, hb] at ht
                  exact B.G.symm.symm _ _ (by simpa [lineMap₁, lineMap₂, ht₀] using ht)
                | inr q₂' =>
                  cases q₂' with
                  | inl _ => exact False.elim hadj
                  | inr p₂' =>
                    rcases p₂' with ⟨L₂, w₂⟩
                    dsimp only at hm2
                    rw [hm2] at hadj
                    dsimp only [CG, CAdj, proj] at hadj ⊢
                    rcases hadj with ⟨b', hb', hadj'⟩
                    have : b' = b := hlm₂_inj L₀ (hb'.symm.trans hb)
                    rwa [← this]
              | inr p₁' =>
                rcases p₁' with ⟨L₁, w₁⟩
                dsimp only at hm1
                rw [hm1] at hadj
                cases q₂ with
                | inl u =>
                  rcases hm2 with ⟨a, ha⟩
                  rw [hproj_inl u a ha]
                  dsimp only [CG, CAdj, proj] at hadj ⊢
                  rcases hadj with ⟨a', ha', hadj'⟩
                  have : a' = a := hlm₁_inj L₀ (ha'.symm.trans ha)
                  rw [← this]
                  exact B.G.symm.symm _ _ hadj'
                | inr q₂' =>
                  cases q₂' with
                  | inl v =>
                    rcases hm2 with ⟨b, hb⟩
                    rw [hproj_inrl v b hb]
                    dsimp only [CG, CAdj, proj] at hadj ⊢
                    rcases hadj with ⟨b', hb', hadj'⟩
                    have : b' = b := hlm₂_inj L₀ (hb'.symm.trans hb)
                    rw [← this]
                    exact B.G.symm.symm _ _ hadj'
                  | inr p₂' =>
                    rcases p₂' with ⟨L₂, w₂⟩
                    dsimp only [CG, CAdj, proj] at hadj ⊢
                    exact hadj.2
          have hproj_inj : Set.InjOn proj (Q : Set CV) := by
            intro q₁ h1 q₂ h2 heq
            by_contra hne
            exact B.G.ne_of_adj (hproj_adj q₁ h1 q₂ h2 hne) heq
          apply B.cliqueFree (Q.image proj)
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            obtain ⟨q₁, h1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            obtain ⟨q₂, h2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            exact hproj_adj q₁ h1 q₂ h2 (fun h => hxy (congrArg proj h))
          · rw [Finset.card_image_of_injOn hproj_inj, hQcard]
    let C : PartiteGraph r l :=
      { V := CV
        fintypeV := inferInstance
        decEqV := inferInstance
        G := CG
        part := Cpart
        proper := hCproper
        cliqueFree := hCcf }
    refine ⟨C, fun χ => ?_⟩
    let ψ : (Fin N → E₀) → Fin k := fun w =>
      χ s(Sum.inl (fun t => (w t).1.1), Sum.inr (Sum.inl (fun t => (w t).1.2)))
    obtain ⟨f, W, c, hWne, hmono⟩ := hHJ ψ
    let L : Line := ⟨(f, W), hWne⟩
    let toFun : B.V → C.V := fun x =>
      if h1 : B.part x = p₁ then Sum.inl (lineMap₁ L ⟨x, h1⟩)
      else if h2 : B.part x = p₂ then Sum.inr (Sum.inl (lineMap₂ L ⟨x, h2⟩))
      else Sum.inr (Sum.inr (L, ⟨x, h1, h2⟩))
    have hφ_part : ∀ x : B.V, C.part (toFun x) = B.part x := by
      intro x
      dsimp only [toFun]
      split_ifs with h1 h2
      · simp [C, Cpart, h1]
      · simp [C, Cpart, h2]
      · simp [C, Cpart]
    have hφ_inj : Function.Injective toFun := by
      intro x y hxy
      have hp_eq : B.part x = B.part y := by rw [← hφ_part x, ← hφ_part y, hxy]
      by_cases hx1 : B.part x = p₁
      · have hy1 : B.part y = p₁ := hp_eq.symm.trans hx1
        simp only [toFun, dite_eq_left hx1, dite_eq_left hy1] at hxy
        exact congrArg Subtype.val (hlm₁_inj L (Sum.inl.inj hxy))
      · have hy1 : B.part y ≠ p₁ := by rw [← hp_eq]; exact hx1
        by_cases hx2 : B.part x = p₂
        · have hy2 : B.part y = p₂ := hp_eq.symm.trans hx2
          simp only [toFun, dite_eq_right hx1, dite_eq_right hy1, dite_eq_left hx2, dite_eq_left hy2] at hxy
          exact congrArg Subtype.val (hlm₂_inj L (Sum.inl.inj (Sum.inr.inj hxy)))
        · have hy2 : B.part y ≠ p₂ := by rw [← hp_eq]; exact hx2
          simp only [toFun, dite_eq_right hx1, dite_eq_right hy1, dite_eq_right hx2, dite_eq_right hy2] at hxy
          exact congrArg Subtype.val (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hxy)))
    have hφ_adj : ∀ u v : B.V, B.G.Adj u v → C.G.Adj (toFun u) (toFun v) := by
      intro u v huv
      have hpu : B.part u ≠ B.part v := B.proper u v huv
      by_cases hu1 : B.part u = p₁
      · by_cases hv1 : B.part v = p₁
        · exact (hpu (hu1.trans hv1.symm)).elim
        · by_cases hv2 : B.part v = p₂
          · simp only [toFun, dite_eq_left hu1, dite_eq_right hv1, dite_eq_left hv2]
            dsimp only [C, CG, CAdj]
            intro t
            dsimp only [lineMap₁, lineMap₂]
            split_ifs
            · exact huv
            · exact (L.1.1 t).2
          · simp only [toFun, dite_eq_left hu1, dite_eq_right hv1, dite_eq_right hv2]
            dsimp only [C, CG, CAdj]
            exact ⟨⟨u, hu1⟩, rfl, huv⟩
      · by_cases hu2 : B.part u = p₂
        · by_cases hv1 : B.part v = p₁
          · simp only [toFun, dite_eq_right hu1, dite_eq_left hu2, dite_eq_left hv1]
            dsimp only [C, CG, CAdj]
            intro t
            dsimp only [lineMap₁, lineMap₂]
            split_ifs
            · exact B.G.symm.symm _ _ huv
            · exact (L.1.1 t).2
          · by_cases hv2 : B.part v = p₂
            · exact (hpu (hu2.trans hv2.symm)).elim
            · simp only [toFun, dite_eq_right hu1, dite_eq_left hu2, dite_eq_right hv1, dite_eq_right hv2]
              dsimp only [C, CG, CAdj]
              exact ⟨⟨u, hu2⟩, rfl, huv⟩
        · by_cases hv1 : B.part v = p₁
          · simp only [toFun, dite_eq_right hu1, dite_eq_right hu2, dite_eq_left hv1]
            dsimp only [C, CG, CAdj]
            exact ⟨⟨v, hv1⟩, rfl, B.G.symm.symm _ _ huv⟩
          · by_cases hv2 : B.part v = p₂
            · simp only [toFun, dite_eq_right hu1, dite_eq_right hu2, dite_eq_right hv1, dite_eq_left hv2]
              dsimp only [C, CG, CAdj]
              exact ⟨⟨v, hv2⟩, rfl, B.G.symm.symm _ _ huv⟩
            · simp only [toFun, dite_eq_right hu1, dite_eq_right hu2, dite_eq_right hv1, dite_eq_right hv2]
              dsimp only [C, CG, CAdj]
              exact ⟨rfl, huv⟩
    refine ⟨⟨toFun, hφ_inj, hφ_part, hφ_adj⟩, c, fun u v hu hv huv => ?_⟩
    dsimp only
    have h1 : toFun u = Sum.inl (lineMap₁ L ⟨u, hu⟩) := by
      simp only [toFun, dite_eq_left hu]
    have h2 : toFun v = Sum.inr (Sum.inl (lineMap₂ L ⟨v, hv⟩)) := by
      have hv1 : B.part v ≠ p₁ := by rw [hv]; exact hp.symm
      simp only [toFun, dite_eq_right hv1, dite_eq_left hv]
    rw [h1, h2]
    let e : E₀ := ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
    have he1 : lineMap₁ L ⟨u, hu⟩ = fun t => (linePt f W e t).1.1 := by
      funext t
      simp only [lineMap₁, linePt, L, e]
      split_ifs <;> rfl
    have he2 : lineMap₂ L ⟨v, hv⟩ = fun t => (linePt f W e t).1.2 := by
      funext t
      simp only [lineMap₂, linePt, L, e]
      split_ifs <;> rfl
    rw [he1, he2]
    exact hmono e
  · -- No `(p₁, p₂)`-edges in `B`: take `C = B` and the identity embedding.
    refine ⟨B, fun _ => ⟨PartiteEmb.id B, ⟨0, hk⟩, fun u v hu hv huv => ?_⟩⟩
    exact False.elim (hE₀ ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩⟩)

/-- Iterated Partite Lemma over an arbitrary list of distinct part pairs `pairs`. -/
private lemma partite_lemma_list {r l : ℕ} (hl : 2 ≤ l) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (pairs : List (Fin r × Fin r)), (∀ p ∈ pairs, p.1 ≠ p.2) →
      ∀ B : PartiteGraph r l,
        ∃ C : PartiteGraph r l,
          ∀ χ : Sym2 C.V → Fin k,
            ∃ (φ : PartiteEmb B C) (col : Fin r × Fin r → Fin k),
              ∀ p ∈ pairs, ∀ u v : B.V,
                B.part u = p.1 → B.part v = p.2 → B.G.Adj u v →
                  χ s(φ.toFun u, φ.toFun v) = col p := by
  intro pairs
  induction pairs with
  | nil =>
    intro _ B
    exact ⟨B, fun _ => ⟨PartiteEmb.id B, fun _ => ⟨0, hk⟩, fun _ hp => nomatch hp⟩⟩
  | cons hd tl ih =>
    intro hne B
    have hhd : hd.1 ≠ hd.2 := hne hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ p.2 := fun p hp => hne p (List.mem_cons_of_mem hd hp)
    obtain ⟨B₁, hB₁⟩ := partite_lemma hl B hd.1 hd.2 hhd k hk
    obtain ⟨C, hC⟩ := ih htl B₁
    refine ⟨C, fun χ => ?_⟩
    obtain ⟨ψ, col_tl, hψ⟩ := hC χ
    let χ₁ : Sym2 B₁.V → Fin k := fun e => χ (e.map ψ.toFun)
    obtain ⟨φ₁, c_hd, hφ₁⟩ := hB₁ χ₁
    let col : Fin r × Fin r → Fin k := fun p => if p = hd then c_hd else col_tl p
    refine ⟨ψ.comp φ₁, col, fun p hp u v hu hv huv => ?_⟩
    by_cases hphd : p = hd
    · subst hphd
      simp only [col, ↓reduceIte]
      simpa [χ₁, PartiteEmb.comp] using hφ₁ u v hu hv huv
    · have hptl : p ∈ tl := (List.mem_cons.mp hp).resolve_left hphd
      simp only [col, hphd, ↓reduceIte]
      exact hψ p hptl (φ₁.toFun u) (φ₁.toFun v)
        (by rw [φ₁.part_eq, hu]) (by rw [φ₁.part_eq, hv]) (φ₁.map_adj u v huv)

end PartiteLemma

/-! ### Section 4: The Nešetřil–Rödl Partite Construction & Erdős #924 -/

section MainTheorem

/-- The base `R`-partite `K_{l+1}`-free graph `P₀`: disjoint union of `C(R, l)` copies of `K_l`,
one copy for each `l`-element subset `S ⊆ Fin R`, with vertex `(S, x)` in part `x.1`. -/
private def basePartiteGraph (R l : ℕ) : PartiteGraph R l :=
  let V0 := Σ S : {S : Finset (Fin R) // S.card = l}, {x : Fin R // x ∈ S.1}
  let G0 : SimpleGraph V0 :=
    { Adj := fun u v => u.1 = v.1 ∧ u.2.1 ≠ v.2.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  { V := V0
    fintypeV := inferInstance
    decEqV := inferInstance
    G := G0
    part := fun u => u.2.1
    proper := fun _ _ h => h.2
    cliqueFree := by
      intro Q ⟨hQclique, hQcard⟩
      have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q₀, hq₀⟩ := hQne
      have hpart_inj : Set.InjOn (fun u : V0 => u.2.1) (Q : Set V0) := by
        intro u hu v hv huv
        by_contra hne
        exact (hQclique hu hv hne).2 huv
      have hsub : Q.image (fun u : V0 => u.2.1) ⊆ q₀.1.1 := by
        intro x hx
        obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hx
        by_cases hqq : q = q₀
        · subst hqq; exact q.2.2
        · have h1 : q.1 = q₀.1 := (hQclique hqQ hq₀ hqq).1
          rw [← h1]; exact q.2.2
      have hle : Q.card ≤ q₀.1.1.card := by
        rw [← Finset.card_image_of_injOn hpart_inj]
        exact Finset.card_le_card hsub
      rw [hQcard, q₀.1.2] at hle
      omega }

/-- **Nešetřil–Rödl Clique-Ramsey Theorem (1976) (general form for all `k ≥ 1`, `l ≥ 2`):**
For every `k ≥ 1` and `l ≥ 2`, there exists a finite `K_{l+1}`-free simple graph `G` on `Fin N`
such that every `k`-coloring of its edges contains a monochromatic `K_l`. -/
theorem nesetril_rodl_clique_ramsey (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.CliqueFree (l + 1) ∧
      ∀ χ : Sym2 (Fin N) → Fin k,
        ∃ (c : Fin k) (S : Finset (Fin N)),
          S.card = l ∧ G.IsClique (S : Set (Fin N)) ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = c := by
  obtain ⟨R, hR⟩ := ramsey_multicolor k l hk
  let P₀ := basePartiteGraph R l
  let pairs : List (Fin R × Fin R) :=
    (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).toList
  have hpairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    exact ne_of_lt hlt
  obtain ⟨C, hC⟩ := partite_lemma_list hl k hk pairs hpairs_ne P₀
  let e : C.V ≃ Fin (Fintype.card C.V) := Fintype.equivFin C.V
  let G : SimpleGraph (Fin (Fintype.card C.V)) :=
    { Adj := fun i j => C.G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => C.G.symm.symm _ _ h⟩
      loopless := ⟨fun i h => C.G.loopless.irrefl (e.symm i) h⟩ }
  refine ⟨Fintype.card C.V, G, ?_, ?_⟩
  · intro Q ⟨hQclique, hQcard⟩
    apply C.cliqueFree (Q.image e.symm)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hQclique hi hj (fun h => hxy (congrArg e.symm h))
    · rw [Finset.card_image_of_injective _ e.symm.injective, hQcard]
  · intro χ
    let χC : Sym2 C.V → Fin k := fun edge => χ (edge.map e)
    obtain ⟨φ, col, hφ⟩ := hC χC
    -- Define a `k`-coloring of `Sym2 (Fin R)` from `col` on ordered pairs `i < j`.
    let χR : Sym2 (Fin R) → Fin k :=
      Sym2.lift ⟨fun i j => if i < j then col (i, j) else col (j, i), by
        intro i j
        by_cases hlt : i < j
        · have hnot : ¬ j < i := not_lt_of_gt hlt
          simp [hlt, hnot]
        · by_cases hgt : j < i
          · simp [hlt, hgt]
          · have heq : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst heq; rfl⟩
    obtain ⟨c, S₀, hS₀card, hS₀mono⟩ := hR χR
    -- Take the copy of `K_l` in `P₀` indexed by `S₀`, embed via `e ∘ φ`.
    let S_sub : {S : Finset (Fin R) // S.card = l} := ⟨S₀, hS₀card⟩
    let vOf : {x : Fin R // x ∈ S₀} → Fin (Fintype.card C.V) := fun x => e (φ.toFun ⟨S_sub, x⟩)
    have hvOf_inj : Function.Injective vOf := by
      intro x y hxy
      have h1 : (⟨S_sub, x⟩ : P₀.V) = ⟨S_sub, y⟩ := φ.inj (e.injective hxy)
      exact eq_of_heq (Sigma.mk.inj h1).2
    let S : Finset (Fin (Fintype.card C.V)) := Finset.univ.image vOf
    refine ⟨c, S, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hvOf_inj, Finset.card_univ, Fintype.card_coe, hS₀card]
    · intro u hu v hv huv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x.1 ≠ y.1 := fun h => huv (congrArg vOf (Subtype.ext h))
      have hadj0 : P₀.G.Adj ⟨S_sub, x⟩ ⟨S_sub, y⟩ := ⟨rfl, hxy⟩
      have hadjC : C.G.Adj (φ.toFun ⟨S_sub, x⟩) (φ.toFun ⟨S_sub, y⟩) := φ.map_adj _ _ hadj0
      simpa [G, vOf] using hadjC
    · intro u hu v hv huv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x.1 ≠ y.1 := fun h => huv (congrArg vOf (Subtype.ext h))
      have hcol_xy : χR s(x.1, y.1) = c := hS₀mono x.1 x.2 y.1 y.2 hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hp : (x.1, y.1) ∈ pairs :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have h1 := hφ (x.1, y.1) hp ⟨S_sub, x⟩ ⟨S_sub, y⟩ rfl rfl ⟨rfl, hxy⟩
        have h2 : χR s(x.1, y.1) = col (x.1, y.1) := by simp [χR, hlt]
        have h3 : col (x.1, y.1) = c := h2.symm.trans hcol_xy
        simpa [χC, vOf, h3] using h1
      · have hp : (y.1, x.1) ∈ pairs :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have h1 := hφ (y.1, x.1) hp ⟨S_sub, y⟩ ⟨S_sub, x⟩ rfl rfl ⟨rfl, hxy.symm⟩
        have hnot : ¬ x.1 < y.1 := not_lt_of_gt hgt
        have h2 : χR s(x.1, y.1) = col (y.1, x.1) := by simp [χR, hnot]
        have h3 : col (y.1, x.1) = c := h2.symm.trans hcol_xy
        rw [Sym2.eq_swap]
        simpa [χC, vOf, h3] using h1

/-- **Erdős Problem #924 (JSP-000767) — Resolved by Folkman (1970) and Nešetřil–Rödl (1976):**
For every `k ≥ 2` and `l ≥ 3`, there exists a finite `K_{l+1}`-free graph `G` such that every
`k`-coloring of the edges of `G` contains a monochromatic `K_l`. -/
theorem erdos_924 (k l : ℕ) (hk : 2 ≤ k) (hl : 3 ≤ l) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.CliqueFree (l + 1) ∧
      ∀ χ : Sym2 (Fin N) → Fin k,
        ∃ (c : Fin k) (S : Finset (Fin N)),
          S.card = l ∧ G.IsClique (S : Set (Fin N)) ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → χ s(u, v) = c :=
  nesetril_rodl_clique_ramsey k l (by omega) (by omega)

end MainTheorem

end JSP000767
