import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import JSPProofs.JSP000888

/-!
# JSP-000528 — Erdős Problem #652: Bipartite Distinct Distances & Few-Distance Points in ℝ²

This file formalizes the resolution of **Erdős Problem #652** (Mathialagan 2021, *On Bipartite
Distinct Distances in the Plane*, arXiv:1912.01883, combined with Elekes's circle-grid construction):

1. **Part 1 — Genus-0 Rotation Systems & Combinatorial Crossing-System Uncrossing:**
   Purely finite-combinatorial Euler characteristic `χ(R) = V - E + F + iso` on rotation systems
   (`inducePerm`, `numCycles_inducePerm`, `numCycles_le_numCycles_mul_swap`, edge deletion `Δχ ≥ 0`,
   degree-2 smoothing `Δχ = 0`, degree-4 crossing splicing `Δχ ≥ 0`, `eulerChar = 2` on
   `MaxStraightPlanar`, simple planar bound `E ≤ 3V - 6`, and `crossingRotSys_crossing_lemma`).
2. **Part 2 — Circular-Arc Drawings & Multigraph Crossing Lemma:**
   Approximates crossing-free circular-arc subdivisions by straight-line planar graphs via the
   tiny-ball radial-cap construction, yielding the simple & multigraph Crossing Number Inequalities
   for circular-arc graphs.
3. **Part 3 — Rich Perpendicular Bisectors & Mathialagan's Bipartite Distinct Distances Theorem:**
   Dyadic bisector bound (`bisector_bound` via `JSP000888.rich_lines_bound`) and
   `mathialagan_bipartite_distances` (`2 ≤ |P| ≤ |Q|^(1/3) → ∃ p ∈ P, Ω(√(|P||Q|))` distances to `Q`).
4. **Part 4 — Elekes's Circle-Grid Construction & Erdős Problem #652 (`erdos_652`):**
   Explicit matching `O(√(kn))` construction (`elekes_circle_grid`) and the full resolution
   `erdos_652` showing `α_k = Θ(√k) → ∞`.
-/

namespace JSP000528

open JSP000888

/-!
## Part 1: Pure Combinatorial Rotation Systems, Induced Permutations & Surgery Invariants
-/

lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have h : Fintype.card {x : α // x ≠ a} = Fintype.card α - Fintype.card {x : α // x = a} :=
    Fintype.card_subtype_compl (p := fun x : α => x = a)
  have h1 : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

lemma card_subtype_notMem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card {x : α // x ∉ S} + S.card = Fintype.card α := by
  have h := Fintype.card_subtype_compl (p := fun x : α => x ∈ S)
  have hS : Fintype.card {x : α // x ∈ S} = S.card := Fintype.card_coe S
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  omega

/-- The finite orbit of `d` under a permutation `f : Equiv.Perm D`. -/
def orbitFinset {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) (d : D) : Finset D :=
  (Finset.range (Fintype.card D + 1)).image (fun k => f^[k] d)

/-- The number of cycles (orbits) of a permutation `f : Equiv.Perm D`. -/
def numCycles {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) : ℕ :=
  (Finset.univ.image (orbitFinset f)).card

lemma mem_orbitFinset_self {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) (d : D) :
    d ∈ orbitFinset f d :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩

lemma exists_pos_iterate_eq {D : Type*} [Fintype D] (f : Equiv.Perm D) (d : D) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card D ∧ f^[p] d = d := by
  classical
  have hlt : (Finset.univ : Finset D).card < (Finset.range (Fintype.card D + 1)).card := by
    rw [Finset.card_univ, Finset.card_range]; omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun k => f^[k] d) (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_range] at hi hj
  have hcancel : ∀ n a b : ℕ, f^[n + a] d = f^[n + b] d → f^[a] d = f^[b] d := by
    intro n; induction n with
    | zero => intro a b h; simpa using h
    | succ n ih =>
      intro a b h
      apply ih
      apply f.injective
      rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f,
        Nat.succ_eq_add_one, Nat.succ_eq_add_one]
      have h1 : n + a + 1 = n + 1 + a := by omega
      have h2 : n + b + 1 = n + 1 + b := by omega
      rwa [h1, h2]
  rcases lt_or_gt_of_ne hij with hlt' | hgt'
  · refine ⟨j - i, by omega, by omega, ?_⟩
    apply hcancel i (j - i) 0
    have : i + (j - i) = j := by omega
    simpa [this] using heq.symm
  · refine ⟨i - j, by omega, by omega, ?_⟩
    apply hcancel j (i - j) 0
    have : j + (i - j) = i := by omega
    simpa [this] using heq

lemma mem_orbitFinset_iff {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) (d x : D) :
    x ∈ orbitFinset f d ↔ ∃ k : ℕ, f^[k] d = x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp0, hple, hpeq⟩ := exists_pos_iterate_eq f d
    have hmod : ∀ m : ℕ, f^[m] d = f^[m % p] d := by
      intro m
      have hdiv : m = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
      have hper : ∀ q : ℕ, f^[p * q] d = d := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hpeq]
      conv_lhs => rw [hdiv, Function.iterate_add_apply, hper]
    rw [hmod k]
    exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hp0) (by omega)), rfl⟩

lemma orbitFinset_eq_of_mem {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D)
    {d x : D} (hx : x ∈ orbitFinset f d) : orbitFinset f x = orbitFinset f d := by
  obtain ⟨k, rfl⟩ := (mem_orbitFinset_iff f d x).mp hx
  obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq f d
  have hper : ∀ q : ℕ, f^[p * q] d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hpeq]
  ext y
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [Function.iterate_add_apply]⟩
  · rintro ⟨m, rfl⟩
    have hle : k ≤ p * k := Nat.le_mul_of_pos_left k hp0
    refine ⟨m + (p * k - k), ?_⟩
    rw [← Function.iterate_add_apply]
    have : m + (p * k - k) + k = m + p * k := by omega
    rw [this, Function.iterate_add_apply, hper k]

lemma orbitFinset_apply {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) (d : D) :
    orbitFinset f (f d) = orbitFinset f d :=
  orbitFinset_eq_of_mem f ((mem_orbitFinset_iff f d (f d)).mpr ⟨1, rfl⟩)

lemma orbitFinset_symm_apply {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) (d : D) :
    orbitFinset f (f.symm d) = orbitFinset f d := by
  have := orbitFinset_apply f (f.symm d)
  simpa using this.symm

lemma orbitFinset_disjoint_or_eq {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D)
    (d₁ d₂ : D) : Disjoint (orbitFinset f d₁) (orbitFinset f d₂) ∨ orbitFinset f d₁ = orbitFinset f d₂ := by
  by_cases h : (orbitFinset f d₁ ∩ orbitFinset f d₂).Nonempty
  · right
    rcases h with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rw [← orbitFinset_eq_of_mem f h1, orbitFinset_eq_of_mem f h2]
  · left
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp h

lemma sum_card_orbitFinset {D : Type*} [Fintype D] [DecidableEq D] (f : Equiv.Perm D) :
    (∑ C ∈ Finset.univ.image (orbitFinset f), C.card) = Fintype.card D := by
  have hdisj : (Finset.univ.image (orbitFinset f) : Set (Finset D)).PairwiseDisjoint id := by
    intro C₁ h1 C₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨d₂, _, rfl⟩
    exact (orbitFinset_disjoint_or_eq f d₁ d₂).resolve_right hne
  change (∑ C ∈ Finset.univ.image (orbitFinset f), (id C).card) = Fintype.card D
  rw [← Finset.card_biUnion hdisj]
  have hunion : (Finset.univ.image (orbitFinset f)).biUnion id = Finset.univ := by
    ext d; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbitFinset f d, ⟨d, rfl⟩, mem_orbitFinset_self f d⟩
  rw [hunion, Finset.card_univ]

lemma orbitFinset_eq_of_agree {D : Type*} [Fintype D] [DecidableEq D]
    {f g : Equiv.Perm D} {d : D} (h : ∀ x ∈ orbitFinset f d, g x = f x) :
    orbitFinset g d = orbitFinset f d := by
  have hiter : ∀ k : ℕ, g^[k] d = f^[k] d := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact h _ ((mem_orbitFinset_iff f d _).mpr ⟨k, rfl⟩)
  ext x
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hiter k).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, hiter k⟩

lemma numCycles_congr {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂] [DecidableEq D₁] [DecidableEq D₂]
    (e : D₁ ≃ D₂) (f : Equiv.Perm D₁) :
    numCycles (e.symm.trans (f.trans e)) = numCycles f := by
  set g : Equiv.Perm D₂ := e.symm.trans (f.trans e)
  have hiter : ∀ (k : ℕ) (x : D₁), g^[k] (e x) = e (f^[k] x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [g]
  have horb : ∀ x : D₁, orbitFinset g (e x) = (orbitFinset f x).image e := by
    intro x; ext y
    rw [mem_orbitFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      rw [hiter k x]
      exact ⟨f^[k] x, (mem_orbitFinset_iff f x _).mpr ⟨k, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, rfl⟩ := (mem_orbitFinset_iff f x z).mp hz
      exact ⟨k, hiter k x⟩
  unfold numCycles
  symm
  refine Finset.card_bij (fun C _ => C.image e) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, horb x⟩
  · intro C₁ _ C₂ _ heq
    ext x
    constructor <;> intro hx
    · have : e x ∈ C₂.image e := heq ▸ Finset.mem_image_of_mem e hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · have : e x ∈ C₁.image e := heq.symm ▸ Finset.mem_image_of_mem e hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨y, _, rfl⟩
    refine ⟨orbitFinset f (e.symm y), Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, rfl⟩, ?_⟩
    have := horb (e.symm y)
    simpa using this.symm

/-- Core transposition bound: multiplying a permutation `f` by a single transposition `swap u v`
decreases `numCycles` by at most `1`. -/
lemma numCycles_le_numCycles_mul_swap {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (u v : D) :
    numCycles f ≤ numCycles (f * Equiv.swap u v) + 1 := by
  classical
  set g : Equiv.Perm D := f * Equiv.swap u v
  let Of : Finset (Finset D) := Finset.univ.image (orbitFinset f)
  let Og : Finset (Finset D) := Finset.univ.image (orbitFinset g)
  let O_rest : Finset (Finset D) := Of.filter (fun C => u ∉ C ∧ v ∉ C)
  have hsub : O_rest ⊆ Og := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCf, huC, hvC⟩
    rcases Finset.mem_image.mp hCf with ⟨d, _, rfl⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ d, ?_⟩
    exact orbitFinset_eq_of_agree (fun x hx => by
      have hxu : x ≠ u := fun h => huC (h ▸ hx)
      have hxv : x ≠ v := fun h => hvC (h ▸ hx)
      simp [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv])
  have hu_in_Og : orbitFinset g u ∈ Og := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hu_notin_rest : orbitFinset g u ∉ O_rest := by
    intro h; exact (Finset.mem_filter.mp h).2.1 (mem_orbitFinset_self g u)
  have hOg_ge : O_rest.card + 1 ≤ Og.card := by
    have hins : insert (orbitFinset g u) O_rest ⊆ Og := Finset.insert_subset hu_in_Og hsub
    have := Finset.card_le_card hins
    rwa [Finset.card_insert_of_notMem hu_notin_rest] at this
  have hdiff_sub : Of \ O_rest ⊆ {orbitFinset f u, orbitFinset f v} := by
    intro C hC
    rcases Finset.mem_sdiff.mp hC with ⟨hCf, hnot⟩
    rcases Finset.mem_image.mp hCf with ⟨d, _, rfl⟩
    simp only [O_rest, Finset.mem_filter, hCf, true_and] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hu : u ∈ orbitFinset f d
    · exact Or.inl (orbitFinset_eq_of_mem f hu).symm
    · have hv : v ∈ orbitFinset f d := by tauto
      exact Or.inr (orbitFinset_eq_of_mem f hv).symm
  have hOf_le : Of.card ≤ O_rest.card + 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => u ∉ C ∧ v ∉ C) Of)
    have h2 : (Of \ O_rest).card ≤ 2 := le_trans (Finset.card_le_card hdiff_sub) Finset.card_le_two
    change (Of \ O_rest).card + O_rest.card = Of.card at h1
    omega
  change Of.card ≤ Og.card + 1
  omega

/-- If `u ≠ v` lie in the SAME `f`-orbit, then multiplying by `Equiv.swap u v` splits
that orbit into two, so `numCycles (f * Equiv.swap u v) = numCycles f + 1`. -/
lemma numCycles_mul_swap_of_same_orbit {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) {u v : D} (huv : u ≠ v) (hmem : v ∈ orbitFinset f u) :
    numCycles (f * Equiv.swap u v) = numCycles f + 1 := by
  classical
  set g : Equiv.Perm D := f * Equiv.swap u v
  -- First show `u ∉ orbitFinset g v`:
  have hu_not : u ∉ orbitFinset g v := by
    have hex : ∃ k : ℕ, 0 < k ∧ f^[k] u = v := by
      rcases (mem_orbitFinset_iff f u v).mp hmem with ⟨k, hk⟩
      cases k with
      | zero => exact absurd hk huv
      | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
    set a := Nat.find hex
    have ha0 : 0 < a := (Nat.find_spec hex).1
    have hfa : f^[a] u = v := (Nat.find_spec hex).2
    have hmin : ∀ j, 0 < j → j < a → f^[j] u ≠ v := fun j hj0 hjlt =>
      fun h => Nat.find_min hex hjlt ⟨hj0, h⟩
    have hne_u : ∀ j, 0 < j → j ≤ a → f^[j] u ≠ u := by
      intro j hj0 hjle hju
      have hjlt : j < a := lt_of_le_of_ne hjle (fun h => huv (by rw [← hfa, ← h, hju]))
      have hsub : f^[a - j] u = v := by
        have h1 : f^[a - j] (f^[j] u) = f^[a] u := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hju, hfa] at h1; exact h1
      exact hmin (a - j) (by omega) (by omega) hsub
    have hg_step : ∀ r : ℕ, r < a → g^[r + 1] v = f^[r + 1] u := by
      intro r; induction r with
      | zero =>
        intro _; change f (Equiv.swap u v v) = f u; simp
      | succ r ih =>
        intro hr
        rw [Function.iterate_succ_apply' g, ih (by omega)]
        rw [Function.iterate_succ_apply' f (r + 1) u]
        have h1 : f^[r + 1] u ≠ u := hne_u (r + 1) (by omega) (by omega)
        have h2 : f^[r + 1] u ≠ v := hmin (r + 1) (by omega) (by omega)
        change f (Equiv.swap u v (f^[r + 1] u)) = f (f^[r + 1] u)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hga : g^[a] v = v := by
      have := hg_step (a - 1) (by omega)
      have ha1 : a - 1 + 1 = a := by omega
      rwa [ha1, hfa] at this
    have hg_mod : ∀ m : ℕ, g^[m] v = g^[m % a] v := by
      intro m
      have hdiv : ∀ q r : ℕ, g^[q * a + r] v = g^[r] v := by
        intro q r; induction q with
        | zero => simp
        | succ q ih =>
          have : (q + 1) * a + r = (q * a + r) + a := by ring
          rw [this, Function.iterate_add_apply, hga, ih]
      conv_lhs => rw [← Nat.div_add_mod m a, mul_comm]
      exact hdiv (m / a) (m % a)
    intro hu_mem
    rcases (mem_orbitFinset_iff g v u).mp hu_mem with ⟨m, hm⟩
    rw [hg_mod m] at hm
    have hlt : m % a < a := Nat.mod_lt m ha0
    cases hrem : m % a with
    | zero => rw [hrem] at hm; exact huv hm.symm
    | succ r =>
      rw [hrem, hg_step r (by omega)] at hm
      exact hne_u (r + 1) (by omega) (by omega) hm
  -- Now compare `Of` and `Og` outside `{u, v}`!
  let Of := Finset.univ.image (orbitFinset f)
  let Og := Finset.univ.image (orbitFinset g)
  let O_rest := Of.filter (fun C => u ∉ C ∧ v ∉ C)
  have hrest_sub_Og : O_rest ⊆ Og := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCf, hu, hv⟩
    rcases Finset.mem_image.mp hCf with ⟨d, _, rfl⟩
    have hag : orbitFinset f d = orbitFinset g d := (orbitFinset_eq_of_agree (by
      intro x hx
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      have hxv : x ≠ v := fun h => hv (h ▸ hx)
      change f (Equiv.swap u v x) = f x
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxv])).symm
    rw [hag]; exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
  have hOf_sdiff : Of \ O_rest = {orbitFinset f u} := by
    ext C; simp only [Finset.mem_sdiff, O_rest, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hCf, hnot⟩
      rcases Finset.mem_image.mp hCf with ⟨d, _, rfl⟩
      have hmem_uv : u ∈ orbitFinset f d ∨ v ∈ orbitFinset f d := by tauto
      rcases hmem_uv with hu | hv
      · exact (orbitFinset_eq_of_mem f hu).symm
      · have h1 := orbitFinset_eq_of_mem f hv
        have h2 := orbitFinset_eq_of_mem f hmem
        exact h1.symm.trans h2
    · rintro rfl
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), fun h => h.2.1 (mem_orbitFinset_self f u)⟩
  have hOg_sdiff : Og \ O_rest = {orbitFinset g u, orbitFinset g v} := by
    ext C; simp only [Finset.mem_sdiff, O_rest, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hCg, hnot⟩
      rcases Finset.mem_image.mp hCg with ⟨d, _, rfl⟩
      by_cases hu : u ∈ orbitFinset g d
      · exact Or.inl (orbitFinset_eq_of_mem g hu).symm
      · by_cases hv : v ∈ orbitFinset g d
        · exact Or.inr (orbitFinset_eq_of_mem g hv).symm
        · exfalso; apply hnot
          have hag : orbitFinset g d = orbitFinset f d := (orbitFinset_eq_of_agree (by
            intro x hx
            have hxu : x ≠ u := fun h => hu (h ▸ hx)
            have hxv : x ≠ v := fun h => hv (h ▸ hx)
            change f x = f (Equiv.swap u v x)
            rw [Equiv.swap_apply_of_ne_of_ne hxu hxv])).symm
          rw [hag]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ d), hag ▸ hu, hag ▸ hv⟩
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), fun h => h.2.1 (mem_orbitFinset_self g u)⟩
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), fun h => h.2.2 (mem_orbitFinset_self g v)⟩
  have hne_orbs : orbitFinset g u ≠ orbitFinset g v := fun h =>
    hu_not (h ▸ mem_orbitFinset_self g u)
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => u ∉ C ∧ v ∉ C) Of)
  have h2 := Finset.card_sdiff_add_card_eq_card hrest_sub_Og
  change (Of \ O_rest).card + O_rest.card = Of.card at h1
  rw [hOf_sdiff, Finset.card_singleton] at h1
  rw [hOg_sdiff, Finset.card_pair hne_orbs] at h2
  change Og.card = Of.card + 1
  omega

/-- Unique-exit orbit lemma: if `a ∉ A`, `f a ∈ A`, and `e` is the ONLY element of `A`
whose `f`-image leaves `A`, then `f e ∈ orbitFinset f a`. -/
lemma orbit_hits_unique_exit {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (A : Finset D) (a e : D)
    (ha_not : a ∉ A) (hfa_in : f a ∈ A)
    (hexit : ∀ z ∈ A, z ≠ e → f z ∈ A) :
    f e ∈ orbitFinset f a := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ f^[k] a ∉ A := by
    obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq f a
    exact ⟨p, hp0, by rw [hpeq]; exact ha_not⟩
  set k := Nat.find hex
  have hk0 : 0 < k := (Nat.find_spec hex).1
  have hk_not : f^[k] a ∉ A := (Nat.find_spec hex).2
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at hk_not; exact hk_not hfa_in
  have hprev_in : f^[k - 1] a ∈ A := by
    by_contra hnot
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, hnot⟩
  have hfk_eq : f (f^[k - 1] a) = f^[k] a := by
    rw [← Function.iterate_succ_apply' f]; congr 1; omega
  have heq : f^[k - 1] a = e := by
    by_contra hne
    exact hk_not (hfk_eq ▸ hexit _ hprev_in hne)
  rw [← heq, hfk_eq]
  exact (mem_orbitFinset_iff f a _).mpr ⟨k, rfl⟩

/-! ### First-return (induced) permutation on the complement of a subset `S : Finset D` -/

/-- Minimal positive return time `k ≥ 1` of `f` from `x ∉ S` back to `{d | d ∉ S}`. -/
noncomputable def returnTime {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) : ℕ :=
  Nat.find (show ∃ k : ℕ, 0 < k ∧ f^[k] x.1 ∉ S from by
    obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq f x.1
    exact ⟨p, hp0, by rw [hpeq]; exact x.2⟩)

lemma returnTime_pos {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) :
    0 < returnTime f S x :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ f^[k] x.1 ∉ S from by
    obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq f x.1
    exact ⟨p, hp0, by rw [hpeq]; exact x.2⟩)).1

lemma returnTime_notMem {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) :
    f^[returnTime f S x] x.1 ∉ S :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ f^[k] x.1 ∉ S from by
    obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq f x.1
    exact ⟨p, hp0, by rw [hpeq]; exact x.2⟩)).2

lemma returnTime_mem_of_lt {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) {j : ℕ}
    (hj0 : 0 < j) (hjlt : j < returnTime f S x) :
    f^[j] x.1 ∈ S := by
  by_contra hnot
  exact Nat.find_min _ hjlt ⟨hj0, hnot⟩

lemma returnTime_eq_of_spec {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) {k : ℕ}
    (hk0 : 0 < k) (hk_not : f^[k] x.1 ∉ S) (hmin : ∀ j, 0 < j → j < k → f^[j] x.1 ∈ S) :
    returnTime f S x = k := by
  have hle : returnTime f S x ≤ k := Nat.find_min' _ ⟨hk0, hk_not⟩
  by_contra hne
  have hlt : returnTime f S x < k := lt_of_le_of_ne hle hne
  exact returnTime_notMem f S x (hmin _ (returnTime_pos f S x) hlt)

/-- The first-return (induced) permutation of `f` on `{d : D // d ∉ S}`. -/
noncomputable def inducePerm {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) : Equiv.Perm {d : D // d ∉ S} where
  toFun x := ⟨f^[returnTime f S x] x.1, returnTime_notMem f S x⟩
  invFun x := ⟨f.symm^[returnTime f.symm S x] x.1, returnTime_notMem f.symm S x⟩
  left_inv x := by
    apply Subtype.ext
    set k := returnTime f S x
    set y : {d : D // d ∉ S} := ⟨f^[k] x.1, returnTime_notMem f S x⟩
    have hinv_iter : ∀ j : ℕ, j ≤ k → f.symm^[j] y.1 = f^[k - j] x.1 := by
      intro j hj; induction j with
      | zero => simp [y]
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply', Equiv.symm_apply_apply]
    have hrt_y : returnTime f.symm S y = k := by
      apply returnTime_eq_of_spec f.symm S y (returnTime_pos f S x)
      · rw [hinv_iter k le_rfl, Nat.sub_self]; exact x.2
      · intro j hj0 hjlt
        rw [hinv_iter j (le_of_lt hjlt)]
        exact returnTime_mem_of_lt f S x (by omega) (by omega)
    dsimp [y]
    rw [hrt_y, hinv_iter k le_rfl, Nat.sub_self]; rfl
  right_inv x := by
    apply Subtype.ext
    set k := returnTime f.symm S x
    set y : {d : D // d ∉ S} := ⟨f.symm^[k] x.1, returnTime_notMem f.symm S x⟩
    have hinv_iter : ∀ j : ℕ, j ≤ k → f^[j] y.1 = f.symm^[k - j] x.1 := by
      intro j hj; induction j with
      | zero => simp [y]
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply', Equiv.apply_symm_apply]
    have hrt_y : returnTime f S y = k := by
      apply returnTime_eq_of_spec f S y (returnTime_pos f.symm S x)
      · rw [hinv_iter k le_rfl, Nat.sub_self]; exact x.2
      · intro j hj0 hjlt
        rw [hinv_iter j (le_of_lt hjlt)]
        exact returnTime_mem_of_lt f.symm S x (by omega) (by omega)
    dsimp [y]
    rw [hrt_y, hinv_iter k le_rfl, Nat.sub_self]; rfl

lemma inducePerm_symm {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) :
    (inducePerm f S).symm = inducePerm f.symm S := rfl

lemma orbitFinset_inducePerm {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) (x : {d : D // d ∉ S}) :
    (orbitFinset (inducePerm f S) x).image Subtype.val = (orbitFinset f x.1) \ S := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨z, ⟨m, rfl⟩, rfl⟩
    refine ⟨?_, ((inducePerm f S)^[m] x).2⟩
    have hreach : ∀ m : ℕ, ∃ r : ℕ, f^[r] x.1 = ((inducePerm f S)^[m] x).1 := by
      intro m; induction m with
      | zero => exact ⟨0, rfl⟩
      | succ m ih =>
        rcases ih with ⟨r, hr⟩
        rw [Function.iterate_succ_apply' (inducePerm f S)]
        change ∃ r', f^[r'] x.1 = f^[returnTime f S ((inducePerm f S)^[m] x)] ((inducePerm f S)^[m] x).1
        rw [← hr, ← Function.iterate_add_apply]
        exact ⟨_, rfl⟩
    exact hreach m
  · rintro ⟨⟨k, rfl⟩, hyS⟩
    suffices h : ∀ (k : ℕ) (z : {d : D // d ∉ S}), f^[k] z.1 ∉ S →
        ∃ m : ℕ, ((inducePerm f S)^[m] z).1 = f^[k] z.1 by
      obtain ⟨m, hm⟩ := h k x hyS
      exact ⟨(inducePerm f S)^[m] x, ⟨m, rfl⟩, hm⟩
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      cases k with
      | zero => exact ⟨0, rfl⟩
      | succ k =>
        set r := returnTime f S z
        have hr0 : 0 < r := returnTime_pos f S z
        have hr_le : r ≤ k + 1 := Nat.find_min' _ ⟨Nat.succ_pos k, hz⟩
        have hstep : f^[k + 1 - r] ((inducePerm f S) z).1 = f^[k + 1] z.1 := by
          change f^[k + 1 - r] (f^[r] z.1) = f^[k + 1] z.1
          rw [← Function.iterate_add_apply]
          have : k + 1 - r + r = k + 1 := by omega
          rw [this]
        obtain ⟨m, hm⟩ := ih (k + 1 - r) (by omega) ((inducePerm f S) z) (by rwa [hstep])
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm, hstep]⟩

/-- Exact cycle-count identity for `inducePerm`:
`numCycles (inducePerm f S) + #{C ∈ orbits f | C ⊆ S} = numCycles f`. -/
lemma numCycles_inducePerm {D : Type*} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) (S : Finset D) :
    numCycles (inducePerm f S) +
      ((Finset.univ.image (orbitFinset f)).filter (fun C => C ⊆ S)).card =
    numCycles f := by
  classical
  let O := Finset.univ.image (orbitFinset f)
  have hpart := Finset.card_filter_add_card_filter_not (s := O) (p := fun C => C ⊆ S)
  suffices hbij : numCycles (inducePerm f S) = (O.filter (fun C => ¬ C ⊆ S)).card by
    dsimp [O] at hpart hbij
    unfold numCycles at hbij ⊢
    omega
  unfold numCycles
  symm
  refine Finset.card_bij (fun C _ => C.subtype (fun d => d ∉ S)) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCO, hnotS⟩
    rcases Finset.mem_image.mp hCO with ⟨d, _, rfl⟩
    have hex : ∃ x : {d : D // d ∉ S}, x.1 ∈ orbitFinset f d := by
      rw [Finset.not_subset] at hnotS
      rcases hnotS with ⟨a, ha1, ha2⟩
      exact ⟨⟨a, ha2⟩, ha1⟩
    obtain ⟨x, hx⟩ := hex
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
    rw [← orbitFinset_eq_of_mem f hx]
    ext z
    simp only [Finset.mem_subtype]
    have hmem : z.1 ∈ (orbitFinset (inducePerm f S) x).image Subtype.val ↔
        z.1 ∈ (orbitFinset f x.1) \ S := by rw [orbitFinset_inducePerm]
    simp only [Finset.mem_image, Finset.mem_sdiff, z.2, not_false_eq_true, and_true] at hmem
    constructor
    · intro hz; exact hmem.mp ⟨z, hz, rfl⟩
    · intro hz; rcases hmem.mpr hz with ⟨w, hw, hweq⟩; rwa [Subtype.ext hweq] at hw
  · intro C₁ h1 C₂ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨h1O, h1n⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2O, _⟩
    rcases Finset.mem_image.mp h1O with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp h2O with ⟨d₂, _, rfl⟩
    rw [Finset.not_subset] at h1n
    rcases h1n with ⟨a, ha1, ha2⟩
    let x : {d : D // d ∉ S} := ⟨a, ha2⟩
    have hx_sub : x ∈ (orbitFinset f d₁).subtype (fun d => d ∉ S) := Finset.mem_subtype.mpr ha1
    rw [heq, Finset.mem_subtype] at hx_sub
    rw [← orbitFinset_eq_of_mem f ha1, orbitFinset_eq_of_mem f hx_sub]
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
    refine ⟨orbitFinset f x.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, ?_⟩
      intro hsub; exact x.2 (hsub (mem_orbitFinset_self f x.1))
    · ext z
      simp only [Finset.mem_subtype]
      have hmem : z.1 ∈ (orbitFinset (inducePerm f S) x).image Subtype.val ↔
          z.1 ∈ (orbitFinset f x.1) \ S := by rw [orbitFinset_inducePerm]
      simp only [Finset.mem_image, Finset.mem_sdiff, z.2, not_false_eq_true, and_true] at hmem
      constructor
      · intro hz; rcases hmem.mpr hz with ⟨w, hw, hweq⟩; rwa [Subtype.ext hweq] at hw
      · intro hz; exact hmem.mp ⟨z, hz, rfl⟩

/-- A combinatorial rotation system on finite vertex set `V` and finite dart set `D`:
- `src : D → V` assigns each dart its source vertex,
- `α : Equiv.Perm D` is a fixed-point-free involution pairing each dart with its opposite dart,
- `σ : Equiv.Perm D` is a vertex-preserving permutation acting transitively on each vertex fiber. -/
structure RotSys (V D : Type*) [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] where
  src : D → V
  α : Equiv.Perm D
  α_invol : ∀ d : D, α (α d) = d
  α_ne : ∀ d : D, α d ≠ d
  σ : Equiv.Perm D
  σ_src : ∀ d : D, src (σ d) = src d
  σ_trans : ∀ d₁ d₂ : D, src d₁ = src d₂ → ∃ k : ℕ, σ^[k] d₁ = d₂

/-- Number of isolated (degree-0) vertices of a rotation system. -/
def RotSys.numIso {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : ℕ :=
  (Finset.univ.filter (fun v : V => ∀ d : D, R.src d ≠ v)).card

/-- Face-walk permutation `φ = σ⁻¹ ∘ α` of a rotation system. -/
def RotSys.phi {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : Equiv.Perm D :=
  R.σ.symm * R.α

/-- Combinatorial Euler characteristic `χ(R) = |V| - |D|/2 + numCycles(σ⁻¹ ∘ α) + numIso(R)`. -/
def RotSys.eulerChar {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : ℤ :=
  (Fintype.card V : ℤ) - ((Fintype.card D / 2 : ℕ) : ℤ) +
    (numCycles R.phi : ℤ) + (R.numIso : ℤ)

/-- Any finite type with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_invol {D : Type*} [Fintype D] [DecidableEq D]
    (α : Equiv.Perm D) (hinv : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    2 * (Fintype.card D / 2) = Fintype.card D := by
  have hsum := sum_card_orbitFinset α
  have hcard2 : ∀ C ∈ Finset.univ.image (orbitFinset α), C.card = 2 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
    have heq : orbitFinset α d = {d, α d} := by
      ext x; rw [mem_orbitFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hpar : ∀ m : ℕ, α^[m] d = d ∨ α^[m] d = α d := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with h | h
            · right; rw [h]
            · left; rw [h, hinv]
        exact hpar k
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [heq, Finset.card_pair (hne d).symm]
  rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-! ### Connected components & Planarity invariant `2 * numComp ≤ eulerChar` -/

/-- Underlying adjacency relation of a rotation system. -/
def RotSys.adj {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (u v : V) : Prop :=
  ∃ d : D, R.src d = u ∧ R.src (R.α d) = v

lemma RotSys.adj_symm {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) {u v : V} (h : R.adj u v) : R.adj v u := by
  rcases h with ⟨d, rfl, rfl⟩
  exact ⟨R.α d, rfl, by rw [R.α_invol]⟩

/-- Reachability (connected-component equivalence relation) of a rotation system. -/
def RotSys.reach {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : V → V → Prop :=
  Relation.ReflTransGen R.adj

lemma RotSys.reach_refl {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (u : V) : R.reach u u :=
  Relation.ReflTransGen.refl

lemma RotSys.reach_symm {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) {u v : V} (h : R.reach u v) : R.reach v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (R.adj_symm hab)) ih

lemma RotSys.reach_trans {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) {u v w : V} (h1 : R.reach u v) (h2 : R.reach v w) : R.reach u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Connected component of `v` in `R`. -/
noncomputable def RotSys.compFinset {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (v : V) : Finset V :=
  letI := Classical.decPred (R.reach v)
  Finset.univ.filter (fun w => R.reach v w)

lemma RotSys.mem_compFinset {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (v w : V) : w ∈ R.compFinset v ↔ R.reach v w := by
  classical
  simp [RotSys.compFinset]

lemma RotSys.compFinset_eq_of_reach {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) {u v : V} (h : R.reach u v) : R.compFinset u = R.compFinset v := by
  ext w; rw [R.mem_compFinset, R.mem_compFinset]
  exact ⟨fun hu => R.reach_trans (R.reach_symm h) hu, fun hv => R.reach_trans h hv⟩

/-- Number of connected components of a rotation system. -/
noncomputable def RotSys.numComp {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : ℕ :=
  (Finset.univ.image R.compFinset).card

lemma RotSys.numComp_pos {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) [Nonempty V] : 0 < R.numComp := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨R.compFinset v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩

/-- Hereditary genus-0 (planar) invariant for rotation systems:
`2 * numComp(R) ≤ eulerChar(R) = |V| - |D|/2 + numCycles(φ) + numIso(R)`. -/
def RotSys.IsPlanar {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) : Prop :=
  2 * (R.numComp : ℤ) ≤ R.eulerChar

/-- Removing an isolated vertex drops `numComp` by 1 and `eulerChar` by 2, preserving `IsPlanar`. -/
lemma rotSys_remove_iso {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (v₀ : V) (hiso : ∀ d : D, R.src d ≠ v₀) :
    let V' := {v : V // v ≠ v₀}
    let R' : RotSys V' D :=
      { src := fun d => ⟨R.src d, hiso d⟩
        α := R.α
        α_invol := R.α_invol
        α_ne := R.α_ne
        σ := R.σ
        σ_src := fun d => Subtype.ext (R.σ_src d)
        σ_trans := fun d₁ d₂ h => R.σ_trans d₁ d₂ (congrArg Subtype.val h) }
    R'.eulerChar + 2 = R.eulerChar ∧ R'.numComp + 1 = R.numComp := by
  classical
  intro V' R'
  have hV : Fintype.card V' + 1 = Fintype.card V := card_subtype_ne v₀
  have hiso_card : R'.numIso + 1 = R.numIso := by
    unfold RotSys.numIso
    have hbij : (Finset.univ.filter (fun v : V' => ∀ d : D, R'.src d ≠ v)).card =
        ((Finset.univ.filter (fun v : V => ∀ d : D, R.src d ≠ v)).erase v₀).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨v.2, Finset.mem_univ _, fun d h => hv d (Subtype.ext h)⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_erase, Finset.mem_filter] at hv
        refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro d h; exact hv.2.2 d (congrArg Subtype.val h)
    rw [hbij, Finset.card_erase_of_mem (by simp [hiso])]
    have hpos : 0 < (Finset.univ.filter (fun v : V => ∀ d : D, R.src d ≠ v)).card :=
      Finset.card_pos.mpr ⟨v₀, by simp [hiso]⟩
    omega
  have hreach_iff : ∀ u v : V', R'.reach u v ↔ R.reach u.1 v.1 := by
    intro u v; constructor
    · intro h; induction h with
      | refl => exact R.reach_refl _
      | tail _ hab ih =>
        rcases hab with ⟨d, hd1, hd2⟩
        exact R.reach_trans ih (Relation.ReflTransGen.single ⟨d, congrArg Subtype.val hd1, congrArg Subtype.val hd2⟩)
    · intro h
      have hlift : ∀ a b : V, R.reach a b → ∀ (ha : a ≠ v₀) (hb : b ≠ v₀), R'.reach ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab; induction hab with
        | refl => intro ha hb; exact R'.reach_refl _
        | tail _ hstep ih =>
          intro ha hc
          rcases hstep with ⟨d, hd1, hd2⟩
          have hb : _ ≠ v₀ := hd1 ▸ hiso d
          exact R'.reach_trans (ih ha hb)
            (Relation.ReflTransGen.single ⟨d, Subtype.ext hd1, Subtype.ext hd2⟩)
      exact hlift u.1 v.1 h u.2 v.2
  have hcomp_v0 : R.compFinset v₀ = {v₀} := by
    ext w; rw [R.mem_compFinset, Finset.mem_singleton]
    constructor
    · intro h
      have hrev := R.reach_symm h
      cases hrev with
      | refl => rfl
      | tail _ h2 => rcases h2 with ⟨d', _, hd'2⟩; exact absurd hd'2 (hiso (R.α d'))
    · intro h; rw [h]; exact R.reach_refl v₀
  have hcomp_card : R'.numComp + 1 = R.numComp := by
    unfold RotSys.numComp
    have hbij : (Finset.univ.image R'.compFinset).card =
        ((Finset.univ.image R.compFinset).erase (R.compFinset v₀)).card := by
      refine Finset.card_bij (fun C _ => C.image Subtype.val) ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
        rw [Finset.mem_erase]
        have himg : (R'.compFinset u).image Subtype.val = R.compFinset u.1 := by
          ext w; simp only [Finset.mem_image, R'.mem_compFinset, R.mem_compFinset]
          constructor
          · rintro ⟨z, hz, rfl⟩; exact (hreach_iff u z).mp hz
          · intro hw
            have hwne : w ≠ v₀ := by
              intro heq
              have hru : R.reach v₀ u.1 := by rw [heq] at hw; exact R.reach_symm hw
              have := (R.mem_compFinset v₀ u.1).mpr hru
              rw [hcomp_v0, Finset.mem_singleton] at this; exact u.2 this
            exact ⟨⟨w, hwne⟩, (hreach_iff u ⟨w, hwne⟩).mpr hw, rfl⟩
        rw [himg]
        refine ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ u.1)⟩
        intro heq
        have : u.1 ∈ R.compFinset v₀ := heq ▸ (R.mem_compFinset u.1 u.1).mpr (R.reach_refl u.1)
        rw [hcomp_v0, Finset.mem_singleton] at this; exact u.2 this
      · intro C₁ _ C₂ _ heq
        ext u
        have h1 : u.1 ∈ C₁.image Subtype.val ↔ u.1 ∈ C₂.image Subtype.val := by rw [heq]
        simpa [Subtype.val_injective.eq_iff] using h1
      · intro C hC
        rw [Finset.mem_erase] at hC
        rcases Finset.mem_image.mp hC.2 with ⟨w, _, rfl⟩
        have hwne : w ≠ v₀ := fun h => hC.1 (by rw [h])
        refine ⟨R'.compFinset ⟨w, hwne⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        ext z; simp only [Finset.mem_image, R'.mem_compFinset, R.mem_compFinset]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact (hreach_iff ⟨w, hwne⟩ y).mp hy
        · intro hz
          have hzne : z ≠ v₀ := by
            intro heq
            have hrw : R.reach v₀ w := by rw [← heq]; exact R.reach_symm hz
            have := (R.mem_compFinset v₀ w).mpr hrw
            rw [hcomp_v0, Finset.mem_singleton] at this; exact hwne this
          exact ⟨⟨z, hzne⟩, (hreach_iff ⟨w, hwne⟩ ⟨z, hzne⟩).mpr hz, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v₀))]
    have hpos : 0 < (Finset.univ.image R.compFinset).card :=
      Finset.card_pos.mpr ⟨R.compFinset v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
    omega
  refine ⟨?_, hcomp_card⟩
  unfold RotSys.eulerChar
  have hphi : R'.phi = R.phi := rfl
  rw [hphi]
  omega

/-- **Surgery Lemma 1 (Edge Deletion):** Deleting `{d₀, α d₀}` from a rotation system
(inducing `σ` on `D \ {d₀, α d₀}`) never decreases `eulerChar`! -/
noncomputable def RotSys.deleteEdge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (d₀ : D) : RotSys V {d : D // d ∉ ({d₀, R.α d₀} : Finset D)} where
  src d := R.src d.1
  α :=
    { toFun := fun d => ⟨R.α d.1, by
        have hd := d.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd ⊢
        exact ⟨fun h => hd.2 (by rw [← R.α_invol d.1, h]),
          fun h => hd.1 (by rw [← R.α_invol d.1, h, R.α_invol])⟩⟩
      invFun := fun d => ⟨R.α d.1, by
        have hd := d.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd ⊢
        exact ⟨fun h => hd.2 (by rw [← R.α_invol d.1, h]),
          fun h => hd.1 (by rw [← R.α_invol d.1, h, R.α_invol])⟩⟩
      left_inv := fun d => Subtype.ext (R.α_invol d.1)
      right_inv := fun d => Subtype.ext (R.α_invol d.1) }
  α_invol d := Subtype.ext (R.α_invol d.1)
  α_ne d h := R.α_ne d.1 (congrArg Subtype.val h)
  σ := inducePerm R.σ {d₀, R.α d₀}
  σ_src d := by
    change R.src (R.σ^[returnTime R.σ {d₀, R.α d₀} d] d.1) = R.src d.1
    have hiter : ∀ k : ℕ, R.src (R.σ^[k] d.1) = R.src d.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', R.σ_src, ih]
    exact hiter _
  σ_trans d₁ d₂ h := by
    obtain ⟨k, hk⟩ := R.σ_trans d₁.1 d₂.1 h
    have hmem : d₂.1 ∈ (orbitFinset (inducePerm R.σ {d₀, R.α d₀}) d₁).image Subtype.val := by
      rw [orbitFinset_inducePerm, Finset.mem_sdiff]
      exact ⟨(mem_orbitFinset_iff R.σ d₁.1 d₂.1).mpr ⟨k, hk⟩, d₂.2⟩
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hzeq⟩
    rw [Subtype.ext hzeq] at hz
    exact (mem_orbitFinset_iff _ _ _).mp hz

lemma rotSys_deleteEdge_planar {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (d₀ : D) (hP : R.IsPlanar) :
    (R.deleteEdge d₀).IsPlanar := by
  classical
  set S : Finset D := {d₀, R.α d₀}
  set R' := R.deleteEdge d₀
  set ψ : Equiv.Perm D := R.phi * Equiv.swap d₀ (R.α d₀)
  -- Key identity: `R'.phi = inducePerm ψ S`!
  have hphi_eq : R'.phi = inducePerm ψ S := by
    ext x
    -- Check `ψ` on `S`: `ψ d₀ = R.σ.symm d₀` and `ψ (R.α d₀) = R.σ.symm (R.α d₀)`!
    have hψ_d0 : ψ d₀ = R.σ.symm d₀ := by
      simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_left, R.α_invol]
    have hψ_ad0 : ψ (R.α d₀) = R.σ.symm (R.α d₀) := by
      simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have hψ_out : ∀ y : D, y ∉ S → ψ y = R.σ.symm (R.α y) := by
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
    -- Show by induction that for `j ≥ 1`, if `R.σ.symm^[i] (R.α x.1) ∈ S` for all `1 ≤ i < j`,
    -- then `ψ^[j] x.1 = R.σ.symm^[j] (R.α x.1)`!
    have hiter_eq : ∀ j : ℕ, 1 ≤ j →
        (∀ i, 1 ≤ i → i < j → R.σ.symm^[i] (R.α x.1) ∈ S) →
        ψ^[j] x.1 = R.σ.symm^[j] (R.α x.1) := by
      intro j hj hprev
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => exact hψ_out x.1 x.2
        | succ j =>
          rw [Function.iterate_succ_apply' ψ, Function.iterate_succ_apply' R.σ.symm]
          have h1 := ih (by omega) (fun i hi1 hilt => hprev i hi1 (by omega))
          rw [h1]
          have hmem : R.σ.symm^[j + 1] (R.α x.1) ∈ S := hprev (j + 1) (by omega) (by omega)
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> rw [h]
          · exact hψ_d0
          · exact hψ_ad0
    let ax : {d : D // d ∉ S} := R'.α x
    have hax_val : ax.1 = R.α x.1 := rfl
    set k := returnTime R.σ.symm S ax
    have hk0 : 0 < k := returnTime_pos R.σ.symm S ax
    have hk_not : R.σ.symm^[k] (R.α x.1) ∉ S := returnTime_notMem R.σ.symm S ax
    have hk_lt : ∀ j, 0 < j → j < k → R.σ.symm^[j] (R.α x.1) ∈ S :=
      fun j hj0 hjlt => returnTime_mem_of_lt R.σ.symm S ax hj0 hjlt
    have hrt_ψ : returnTime ψ S x = k := by
      apply returnTime_eq_of_spec ψ S x hk0
      · rw [hiter_eq k hk0 (fun i hi1 hilt => hk_lt i hi1 hilt)]; exact hk_not
      · intro j hj0 hjlt
        rw [hiter_eq j hj0 (fun i hi1 hilt => hk_lt i hi1 (lt_trans hilt hjlt))]
        exact hk_lt j hj0 hjlt
    change (R'.σ.symm (R'.α x)).1 = (inducePerm ψ S x).1
    change R.σ.symm^[k] (R.α x.1) = ψ^[returnTime ψ S x] x.1
    rw [hrt_ψ, hiter_eq k hk0 (fun i hi1 hilt => hk_lt i hi1 hilt)]
  -- Count `ψ`-orbits contained in `S` and compare with `R'.numIso - R.numIso`!
  have hψ_S_eq : ∀ d ∈ S, ψ d = R.σ.symm d := by
    intro d hd; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_left, R.α_invol]
    · simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have horb_sub_iff : ∀ C ∈ Finset.univ.image (orbitFinset ψ), C ⊆ S →
      ∃ v : V, (∀ d ∈ C, R.src d = v) ∧ (∀ d : D, R.src d = v → d ∈ C) ∧
        (∀ d : {d : D // d ∉ S}, R'.src d ≠ v) ∧ ¬ (∀ d : D, R.src d ≠ v) := by
    intro C hC hCS
    rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
    -- Since `orbitFinset ψ d ⊆ S`, `ψ` and `R.σ.symm` agree on `orbitFinset ψ d`!
    have hagree : orbitFinset R.σ.symm d = orbitFinset ψ d :=
      orbitFinset_eq_of_agree (fun x hx => (hψ_S_eq x (hCS hx)).symm)
    -- Every element of `orbitFinset R.σ.symm d` has source `R.src d`, AND by `σ_trans` EVERY dart with source `R.src d` lies in it!
    have hsrc_symm : ∀ x : D, R.src (R.σ.symm x) = R.src x := fun x => by
      have := R.σ_src (R.σ.symm x); simpa using this.symm
    refine ⟨R.src d, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [← hagree, mem_orbitFinset_iff] at hx
      rcases hx with ⟨k, rfl⟩
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hsrc_symm, ih]
    · intro x hx
      rw [← hagree]
      obtain ⟨k, hk⟩ := R.σ_trans x d hx
      -- `R.σ^[k] x = d` implies `R.σ.symm^[k] d = x`!
      have hsymm : R.σ.symm^[k] d = x := by
        rw [← hk]
        clear hk hx
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply' R.σ, Function.iterate_succ_apply R.σ.symm,
            Equiv.symm_apply_apply, ih]
      exact (mem_orbitFinset_iff R.σ.symm d x).mpr ⟨k, hsymm⟩
    · intro x hx
      have hx_in : x.1 ∈ orbitFinset ψ d := by
        rw [← hagree]
        obtain ⟨k, hk⟩ := R.σ_trans x.1 d hx
        have hsymm : R.σ.symm^[k] d = x.1 := by
          rw [← hk]; clear hk hx
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply' R.σ, Function.iterate_succ_apply R.σ.symm,
              Equiv.symm_apply_apply, ih]
        exact (mem_orbitFinset_iff R.σ.symm d x.1).mpr ⟨k, hsymm⟩
      exact x.2 (hCS hx_in)
    · intro hall; exact hall d rfl
  -- Inject `O_in := (Finset.univ.image (orbitFinset ψ)).filter (· ⊆ S)` into `newIso := iso(R') \ iso(R)`!
  let O_in := (Finset.univ.image (orbitFinset ψ)).filter (fun C => C ⊆ S)
  let isoR := Finset.univ.filter (fun v : V => ∀ d : D, R.src d ≠ v)
  let isoR' := Finset.univ.filter (fun v : V => ∀ d : {d : D // d ∉ S}, R'.src d ≠ v)
  have hiso_sub : isoR ⊆ isoR' := by
    intro v hv
    simp only [isoR, isoR', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro d; exact hv d.1
  have hOin_le : O_in.card ≤ (isoR' \ isoR).card := by
    have hcard_att : O_in.attach.card ≤ (isoR' \ isoR).card := by
      refine Finset.card_le_card_of_injOn
        (fun C : {C // C ∈ O_in} =>
          (horb_sub_iff C.1 (Finset.mem_filter.mp C.2).1 (Finset.mem_filter.mp C.2).2).choose) ?_ ?_
      · intro C _
        have hsp := (horb_sub_iff C.1 (Finset.mem_filter.mp C.2).1 (Finset.mem_filter.mp C.2).2).choose_spec
        rw [Finset.mem_coe, Finset.mem_sdiff]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.2.1⟩,
          fun h => hsp.2.2.2 (Finset.mem_filter.mp h).2⟩
      · intro C₁ _ C₂ _ heq
        have hsp1 := (horb_sub_iff C₁.1 (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₁.2).2).choose_spec
        have hsp2 := (horb_sub_iff C₂.1 (Finset.mem_filter.mp C₂.2).1 (Finset.mem_filter.mp C₂.2).2).choose_spec
        apply Subtype.ext
        ext d; constructor <;> intro hd
        · exact hsp2.2.1 d ((hsp1.1 d hd).trans heq)
        · exact hsp1.2.1 d ((hsp2.1 d hd).trans heq.symm)
    rwa [Finset.card_attach] at hcard_att
  have hiso_diff : (isoR' \ isoR).card + R.numIso = R'.numIso :=
    Finset.card_sdiff_add_card_eq_card hiso_sub
  -- Combine `numCycles R.phi ≤ numCycles ψ + 1`, `numCycles R'.phi + O_in.card = numCycles ψ`,
  -- `O_in.card + R.numIso ≤ R'.numIso`, and `card D' + 2 = card D`!
  have hswap := numCycles_le_numCycles_mul_swap R.phi d₀ (R.α d₀)
  have hind := numCycles_inducePerm ψ S
  rw [← hphi_eq] at hind
  have hS_card : S.card = 2 := Finset.card_pair (R.α_ne d₀).symm
  have hD_even := even_card_of_invol R.α R.α_invol R.α_ne
  have hD'_card : Fintype.card {d : D // d ∉ S} + 2 = Fintype.card D := by
    have h1 := card_subtype_notMem S
    omega
  -- Connectivity analysis: `R'.reach` vs `R.reach`!
  set u := R.src d₀
  set v := R.src (R.α d₀)
  have hR'_to_R : ∀ a b : V, R'.reach a b → R.reach a b := by
    intro a b h; induction h with
    | refl => exact R.reach_refl _
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hd1, hd2⟩
      exact R.reach_trans ih (Relation.ReflTransGen.single ⟨d.1, hd1, hd2⟩)
  have hR_split : ∀ a b : V, R.reach a b →
      R'.reach a b ∨ (R'.reach a u ∧ R'.reach v b) ∨ (R'.reach a v ∧ R'.reach u b) := by
    intro a b h; induction h with
    | refl => exact Or.inl (R'.reach_refl _)
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hd1, hd2⟩
      by_cases hdS : d ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hdS
        rcases hdS with rfl | rfl
        · -- edge `u → v`
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨by rw [← hd1] at h1; exact h1, by rw [← hd2]; exact R'.reach_refl v⟩)
          · exact Or.inr (Or.inl ⟨h1, by rw [← hd2]; exact R'.reach_refl v⟩)
          · exact Or.inl (R'.reach_trans h1 (by rw [← hd2]; exact R'.reach_refl v))
        · -- edge `v → u`
          have hu' : R.src (R.α (R.α d₀)) = u := by rw [R.α_invol]
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨by rw [← hd1] at h1; exact h1, by rw [← hd2, hu']; exact R'.reach_refl u⟩)
          · exact Or.inl (R'.reach_trans h1 (by rw [← hd2, hu']; exact R'.reach_refl u))
          · exact Or.inr (Or.inr ⟨h1, by rw [← hd2, hu']; exact R'.reach_refl u⟩)
      · have hadj' : R'.adj _ _ := ⟨⟨d, hdS⟩, hd1, hd2⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (R'.reach_trans h1 (Relation.ReflTransGen.single hadj'))
        · exact Or.inr (Or.inl ⟨h1, R'.reach_trans h2 (Relation.ReflTransGen.single hadj')⟩)
        · exact Or.inr (Or.inr ⟨h1, R'.reach_trans h2 (Relation.ReflTransGen.single hadj')⟩)
  by_cases huv_reach : R'.reach u v
  · -- Non-bridge: `R'.numComp = R.numComp` and `ΔeulerChar ≥ 0`!
    have hcomp_eq : R'.numComp = R.numComp := by
      have hcf : R'.compFinset = R.compFinset := by
        funext a; ext b; rw [R'.mem_compFinset, R.mem_compFinset]
        constructor
        · exact hR'_to_R a b
        · intro h
          rcases hR_split a b h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1
          · exact R'.reach_trans h1 (R'.reach_trans huv_reach h2)
          · exact R'.reach_trans h1 (R'.reach_trans (R'.reach_symm huv_reach) h2)
      unfold RotSys.numComp; rw [hcf]
    unfold RotSys.IsPlanar RotSys.eulerChar at hP ⊢
    rw [hcomp_eq]
    dsimp [O_in, R', RotSys.deleteEdge, ψ, S] at hswap hind hOin_le hiso_diff hD'_card ⊢
    omega
  · -- Bridge (`¬ R'.reach u v`): `R'.numComp = R.numComp + 1` AND `R.α d₀ ∈ orbitFinset R.phi d₀`, so `ΔeulerChar ≥ +2`!
    have huv_R : R.reach u v := Relation.ReflTransGen.single ⟨d₀, rfl, rfl⟩
    have hcomp_succ : R'.numComp = R.numComp + 1 := by
      unfold RotSys.numComp
      let CR := Finset.univ.image R.compFinset
      let CR' := Finset.univ.image R'.compFinset
      let Crest := CR.erase (R.compFinset u)
      have hrest_sub : Crest ⊆ CR' := by
        intro C hC
        rcases Finset.mem_erase.mp hC with ⟨hne, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
        have hnw : ¬ R.reach u w := fun h => hne (R.compFinset_eq_of_reach h).symm
        have heq : R.compFinset w = R'.compFinset w := by
          ext z; rw [R.mem_compFinset, R'.mem_compFinset]
          constructor
          · intro h
            rcases hR_split w z h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exact absurd (R.reach_symm (hR'_to_R w u h1)) hnw
            · exact absurd (R.reach_trans huv_R (R.reach_symm (hR'_to_R w v h1))) hnw
          · exact hR'_to_R w z
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
      have hsdiff : CR' \ Crest = {R'.compFinset u, R'.compFinset v} := by
        ext C; simp only [Finset.mem_sdiff, Crest, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hC', hnot⟩
          rcases Finset.mem_image.mp hC' with ⟨w, _, rfl⟩
          by_cases hwu : R.reach u w
          · rcases hR_split u w hwu with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl (R'.compFinset_eq_of_reach h1).symm
            · exact Or.inr (R'.compFinset_eq_of_reach h2).symm
            · exact absurd h1 huv_reach
          · exfalso; apply hnot
            have heq : R'.compFinset w = R.compFinset w := by
              ext z; rw [R'.mem_compFinset, R.mem_compFinset]
              constructor
              · exact hR'_to_R w z
              · intro h
                rcases hR_split w z h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1
                · exact absurd (R.reach_symm (hR'_to_R w u h1)) hwu
                · exact absurd (R.reach_trans huv_R (R.reach_symm (hR'_to_R w v h1))) hwu
            refine ⟨?_, heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
            intro hcu; apply hwu
            have : w ∈ R.compFinset u := by rw [← hcu, R'.mem_compFinset]; exact R'.reach_refl w
            exact (R.mem_compFinset u w).mp this
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩
            rintro ⟨hne, hmem⟩
            rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
            have huw : R.reach w u := (R.mem_compFinset w u).mp (hw ▸ (R'.mem_compFinset u u).mpr (R'.reach_refl u))
            exact hne (hw.symm.trans (R.compFinset_eq_of_reach huw))
          · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), ?_⟩
            rintro ⟨hne, hmem⟩
            rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
            have hvw : R.reach w v := (R.mem_compFinset w v).mp (hw ▸ (R'.mem_compFinset v v).mpr (R'.reach_refl v))
            exact hne (hw.symm.trans (R.compFinset_eq_of_reach (R.reach_trans hvw (R.reach_symm huv_R))))
      have hne_uv : R'.compFinset u ≠ R'.compFinset v := fun h =>
        huv_reach ((R'.mem_compFinset u v).mp (h ▸ (R'.mem_compFinset v v).mpr (R'.reach_refl v)))
      have h1 := Finset.card_sdiff_add_card_eq_card hrest_sub
      rw [hsdiff, Finset.card_pair hne_uv] at h1
      have h2 : Crest.card + 1 = CR.card := by
        have hpos : 0 < CR.card := Finset.card_pos.mpr ⟨R.compFinset u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        have he := Finset.card_erase_of_mem (Finset.mem_image_of_mem R.compFinset (Finset.mem_univ u))
        change Crest.card = CR.card - 1 at he; omega
      change CR'.card = CR.card + 1; omega
    -- Show `R.α d₀ ∈ orbitFinset R.phi d₀` via `orbit_hits_unique_exit`!
    have hsame_orb : R.α d₀ ∈ orbitFinset R.phi d₀ := by
      let A : Finset D := Finset.univ.filter (fun z : D => R'.reach v (R.src z))
      have hsrc_symm : ∀ z : D, R.src (R.σ.symm z) = R.src z := fun z => by
        have := R.σ_src (R.σ.symm z); simpa using this.symm
      have hd0_not : d₀ ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => huv_reach (R'.reach_symm h)
      have hfd0_in : R.phi d₀ ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        change R'.reach v (R.src (R.σ.symm (R.α d₀)))
        rw [hsrc_symm]; exact R'.reach_refl v
      have hexit : ∀ z ∈ A, z ≠ R.α d₀ → R.phi z ∈ A := by
        intro z hz hzne
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hzd0 : z ≠ d₀ := fun h => hd0_not (h ▸ (by simp [A, hz]))
        have hz_notS : z ∉ S := by simp [S, hzd0, hzne]
        have hadj' : R'.adj (R.src z) (R.src (R.α z)) := ⟨⟨z, hz_notS⟩, rfl, rfl⟩
        change R'.reach v (R.src (R.σ.symm (R.α z)))
        rw [hsrc_symm]
        exact R'.reach_trans hz (Relation.ReflTransGen.single hadj')
      have hhit := orbit_hits_unique_exit R.phi A d₀ (R.α d₀) hd0_not hfd0_in hexit
      have horb_eq := orbitFinset_eq_of_mem R.phi hhit
      rw [← horb_eq]
      obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq R.phi (R.α d₀)
      refine (mem_orbitFinset_iff R.phi _ _).mpr ⟨p - 1, ?_⟩
      rw [← Function.iterate_succ_apply R.phi, Nat.succ_eq_add_one]
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1, hpeq]
    have hswap_eq : numCycles ψ = numCycles R.phi + 1 :=
      numCycles_mul_swap_of_same_orbit R.phi (R.α_ne d₀).symm hsame_orb
    unfold RotSys.IsPlanar RotSys.eulerChar at hP ⊢
    rw [hcomp_succ]
    dsimp [O_in, R', RotSys.deleteEdge, ψ, S] at hswap_eq hind hOin_le hiso_diff hD'_card ⊢
    omega

/-- **Surgery Lemma 2 (Degree-2 Vertex Smoothing):** Smoothing a degree-2 vertex `v₀` whose
two incident darts `d₁, d₂` have opposite darts at vertices `≠ v₀` preserves `eulerChar` AND `numComp`! -/
lemma rotSys_smooth_deg2_planar {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (v₀ : V) (d₁ d₂ : D) (hd12 : d₁ ≠ d₂)
    (hfiber : ∀ d : D, R.src d = v₀ ↔ d = d₁ ∨ d = d₂)
    (hsrc1 : R.src (R.α d₁) ≠ v₀) (hsrc2 : R.src (R.α d₂) ≠ v₀) :
    let V' := {v : V // v ≠ v₀}
    let S : Finset D := {d₁, d₂}
    let D' := {d : D // d ∉ S}
    ∃ R' : RotSys V' D',
      (∀ d : D', (R'.src d).1 = R.src d.1) ∧
      (∀ d : D', (R'.α d).1 =
        if d.1 = R.α d₁ then R.α d₂ else if d.1 = R.α d₂ then R.α d₁ else R.α d.1) ∧
      (∀ d : D', (R'.σ d).1 = R.σ d.1) ∧
      R'.eulerChar = R.eulerChar ∧ R'.numComp = R.numComp := by
  classical
  intro V' S D'
  have hσ_d1 : R.σ d₁ = d₂ := by
    have hmem := (hfiber (R.σ d₁)).mp (by rw [R.σ_src]; exact (hfiber d₁).mpr (Or.inl rfl))
    rcases hmem with h1 | h2
    · exfalso
      obtain ⟨k, hk⟩ := R.σ_trans d₁ d₂ (by rw [(hfiber d₁).mpr (Or.inl rfl), (hfiber d₂).mpr (Or.inr rfl)])
      have hfix : ∀ m : ℕ, R.σ^[m] d₁ = d₁ := by
        intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, h1]
      exact hd12 (by rw [← hk, hfix k])
    · exact h2
  have hσ_d2 : R.σ d₂ = d₁ := by
    have hmem := (hfiber (R.σ d₂)).mp (by rw [R.σ_src]; exact (hfiber d₂).mpr (Or.inr rfl))
    rcases hmem with h1 | h2
    · exact h1
    · exfalso; exact hd12 (R.σ.injective (hσ_d1.trans h2.symm))
  have had1_notS : R.α d₁ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hsrc1 ((hfiber _).mpr (Or.inl h)), fun h => hsrc1 ((hfiber _).mpr (Or.inr h))⟩
  have had2_notS : R.α d₂ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hsrc2 ((hfiber _).mpr (Or.inl h)), fun h => hsrc2 ((hfiber _).mpr (Or.inr h))⟩
  have had_ne : R.α d₁ ≠ R.α d₂ := fun h => hd12 (R.α.injective h)
  have hσ_closed : ∀ d : D', R.σ d.1 ∉ S := by
    intro d hmem
    have hsrc : R.src d.1 = v₀ := by
      rw [← R.σ_src d.1, (hfiber _).mpr]
      simpa [S] using hmem
    exact d.2 (by simpa [S] using (hfiber d.1).mp hsrc)
  have hσ_symm_closed : ∀ d : D', R.σ.symm d.1 ∉ S := by
    intro d hmem
    have hsrc : R.src d.1 = v₀ := by
      have h1 := R.σ_src (R.σ.symm d.1)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans ((hfiber (R.σ.symm d.1)).mpr (by simpa [S] using hmem))
    exact d.2 (by simpa [S] using (hfiber d.1).mp hsrc)
  let αFun : D' → D' := fun d =>
    if h1 : d.1 = R.α d₁ then ⟨R.α d₂, had2_notS⟩
    else if h2 : d.1 = R.α d₂ then ⟨R.α d₁, had1_notS⟩
    else ⟨R.α d.1, by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h1 (by rw [← R.α_invol d.1, h]),
        fun h => h2 (by rw [← R.α_invol d.1, h])⟩⟩
  have hα_val_a1 : ∀ d : D', d.1 = R.α d₁ → (αFun d).1 = R.α d₂ := by
    intro d h; dsimp [αFun]; split_ifs; rfl
  have hα_val_a2 : ∀ d : D', d.1 = R.α d₂ → (αFun d).1 = R.α d₁ := by
    intro d h; dsimp [αFun]; split_ifs
    · exact absurd (h.symm.trans ‹_›) had_ne.symm
    · rfl
  have hα_val_other : ∀ d : D', d.1 ≠ R.α d₁ → d.1 ≠ R.α d₂ → (αFun d).1 = R.α d.1 := by
    intro d h1 h2; dsimp [αFun]; split_ifs <;> try contradiction
    rfl
  have hα_invol : ∀ d : D', αFun (αFun d) = d := by
    intro d; apply Subtype.ext
    by_cases h1 : d.1 = R.α d₁
    · rw [hα_val_a2 (αFun d) (hα_val_a1 d h1), h1]
    · by_cases h2 : d.1 = R.α d₂
      · rw [hα_val_a1 (αFun d) (hα_val_a2 d h2), h2]
      · have hv := hα_val_other d h1 h2
        have h3 : (αFun d).1 ≠ R.α d₁ := by rw [hv]; exact fun h => d.2 (by simp [S, R.α.injective h])
        have h4 : (αFun d).1 ≠ R.α d₂ := by rw [hv]; exact fun h => d.2 (by simp [S, R.α.injective h])
        rw [hα_val_other (αFun d) h3 h4, hv, R.α_invol]
  let σFun : D' → D' := fun d => ⟨R.σ d.1, hσ_closed d⟩
  let R' : RotSys V' D' :=
    { src := fun d => ⟨R.src d.1, fun h => d.2 (by simpa [S] using (hfiber d.1).mp h)⟩
      α := { toFun := αFun, invFun := αFun, left_inv := hα_invol, right_inv := hα_invol }
      α_invol := hα_invol
      α_ne := fun d h => by
        have hval := congrArg Subtype.val h
        dsimp [αFun] at hval
        split_ifs at hval with h1 h2
        · exact had_ne (h1.symm.trans hval.symm)
        · exact had_ne (hval.trans h2)
        · exact R.α_ne d.1 hval
      σ :=
        { toFun := σFun
          invFun := fun d => ⟨R.σ.symm d.1, hσ_symm_closed d⟩
          left_inv := fun d => Subtype.ext (R.σ.symm_apply_apply d.1)
          right_inv := fun d => Subtype.ext (R.σ.apply_symm_apply d.1) }
      σ_src := fun d => Subtype.ext (R.σ_src d.1)
      σ_trans := fun d₁' d₂' h => by
        obtain ⟨k, hk⟩ := R.σ_trans d₁'.1 d₂'.1 (congrArg Subtype.val h)
        refine ⟨k, Subtype.ext ?_⟩
        have hiter : ∀ m : ℕ, (σFun^[m] d₁').1 = R.σ^[m] d₁'.1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply' σFun, Function.iterate_succ_apply' R.σ]
            show R.σ (σFun^[m] d₁').1 = R.σ (R.σ^[m] d₁'.1); rw [ih]
        exact (hiter k).trans hk }
  refine ⟨R', fun _ => rfl, fun d => by dsimp [R', αFun]; split_ifs <;> rfl, fun _ => rfl, ?_⟩
  -- Show `R'.phi = inducePerm R.phi S`!
  have hS_exit : ∀ d ∈ S, R.phi d ∉ S := by
    intro d hd; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd1 | hd2
    · rw [hd1]; exact hσ_symm_closed ⟨R.α d₁, had1_notS⟩
    · rw [hd2]; exact hσ_symm_closed ⟨R.α d₂, had2_notS⟩
  have hphi_eq : R'.phi = inducePerm R.phi S := by
    ext x
    change R.σ.symm (αFun x).1 = R.phi^[returnTime R.phi S x] x.1
    by_cases h1 : x.1 = R.α d₁
    · have hstep1 : R.phi x.1 = d₂ := by
        change R.σ.symm (R.α x.1) = d₂
        rw [h1, R.α_invol]; exact (R.σ.symm_apply_eq.mpr hσ_d2.symm)
      have hrt : returnTime R.phi S x = 2 := by
        apply returnTime_eq_of_spec R.phi S x (by norm_num)
        · change R.phi (R.phi x.1) ∉ S; rw [hstep1]; exact hS_exit d₂ (by simp [S])
        · intro j hj0 hjlt
          have hj1 : j = 1 := by omega
          rw [hj1]; change R.phi x.1 ∈ S; rw [hstep1]; simp [S]
      rw [hrt]; change R.σ.symm (αFun x).1 = R.phi (R.phi x.1)
      rw [hstep1, hα_val_a1 x h1]; rfl
    · by_cases h2 : x.1 = R.α d₂
      · have hstep1 : R.phi x.1 = d₁ := by
          change R.σ.symm (R.α x.1) = d₁
          rw [h2, R.α_invol]; exact (R.σ.symm_apply_eq.mpr hσ_d1.symm)
        have hrt : returnTime R.phi S x = 2 := by
          apply returnTime_eq_of_spec R.phi S x (by norm_num)
          · change R.phi (R.phi x.1) ∉ S; rw [hstep1]; exact hS_exit d₁ (by simp [S])
          · intro j hj0 hjlt
            have hj1 : j = 1 := by omega
            rw [hj1]; change R.phi x.1 ∈ S; rw [hstep1]; simp [S]
        rw [hrt]; change R.σ.symm (αFun x).1 = R.phi (R.phi x.1)
        rw [hstep1, hα_val_a2 x h2]; rfl
      · have hax_notS : R.α x.1 ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h1 (by rw [← R.α_invol x.1, h]), fun h => h2 (by rw [← R.α_invol x.1, h])⟩
        have hstep1 : R.phi^[1] x.1 ∉ S := hσ_symm_closed ⟨R.α x.1, hax_notS⟩
        have hrt : returnTime R.phi S x = 1 :=
          returnTime_eq_of_spec R.phi S x (by norm_num) hstep1 (fun j hj0 hjlt => by omega)
        rw [hrt]; change R.σ.symm (αFun x).1 = R.phi x.1
        rw [hα_val_other x h1 h2]; rfl
  -- Since `∀ d ∈ S, R.phi d ∉ S`, NO `R.phi`-orbit is contained in `S`, so `numCycles R'.phi = numCycles R.phi`!
  have hcyc : numCycles R'.phi = numCycles R.phi := by
    have hind := numCycles_inducePerm R.phi S
    rw [← hphi_eq] at hind
    have h0 : ((Finset.univ.image (orbitFinset R.phi)).filter (fun C => C ⊆ S)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hC hsub
      rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
      have hdS : d ∈ S := hsub (mem_orbitFinset_self R.phi d)
      have hfd : R.phi d ∈ orbitFinset R.phi d := (mem_orbitFinset_iff R.phi d _).mpr ⟨1, rfl⟩
      exact hS_exit d hdS (hsub hfd)
    omega
  -- Check `V' = V - 1`, `D'/2 = D/2 - 1`, `numIso R' = numIso R`!
  have hV : Fintype.card V' + 1 = Fintype.card V := card_subtype_ne v₀
  have hS_card : S.card = 2 := Finset.card_pair hd12
  have hD_even := even_card_of_invol R.α R.α_invol R.α_ne
  have hD'_card : Fintype.card D' + 2 = Fintype.card D := by
    have h1 := card_subtype_notMem S
    change Fintype.card D' + S.card = Fintype.card D at h1
    omega
  have hiso_eq : R'.numIso = R.numIso := by
    unfold RotSys.numIso
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro d hd
      by_cases hdS : d ∈ S
      · exact v.2 (hd.symm.trans ((hfiber d).mpr (by simpa [S] using hdS)))
      · exact hv ⟨d, hdS⟩ (Subtype.ext hd)
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv0 : v ≠ v₀ := fun h => hv d₁ (by rw [h]; exact (hfiber d₁).mpr (Or.inl rfl))
      refine ⟨⟨v, hv0⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hd; exact hv d.1 (congrArg Subtype.val hd)
  refine ⟨?_, ?_⟩
  · unfold RotSys.eulerChar; omega
  · -- Prove `R'.numComp = R.numComp`!
    set u₁ : V' := ⟨R.src (R.α d₁), hsrc1⟩
    set u₂ : V' := ⟨R.src (R.α d₂), hsrc2⟩
    have hv0_u1 : R.adj v₀ u₁.1 := ⟨d₁, (hfiber d₁).mpr (Or.inl rfl), rfl⟩
    have hv0_u2 : R.adj v₀ u₂.1 := ⟨d₂, (hfiber d₂).mpr (Or.inr rfl), rfl⟩
    have hu1_u2' : R'.adj u₁ u₂ := by
      refine ⟨⟨R.α d₁, had1_notS⟩, rfl, Subtype.ext ?_⟩
      change R.src (αFun ⟨R.α d₁, had1_notS⟩).1 = R.src (R.α d₂)
      rw [hα_val_a1 ⟨R.α d₁, had1_notS⟩ rfl]
    have hR'_to_R : ∀ y z : V', R'.reach y z → R.reach y.1 z.1 := by
      intro y z h; induction h with
      | refl => exact R.reach_refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨d, hd1, hd2⟩
        have h1 : R.src d.1 = _ := congrArg Subtype.val hd1
        have h2 : R.src (αFun d).1 = _ := congrArg Subtype.val hd2
        dsimp [αFun] at h2
        split_ifs at h2 with h_a1 h_a2
        · have hy : R.src d.1 = u₁.1 := by rw [h_a1]
          have hz : R.src (R.α d₂) = _ := h2
          exact R.reach_trans ih (R.reach_trans (by rw [← h1, hy]; exact Relation.ReflTransGen.single (R.adj_symm hv0_u1))
            (by rw [← hz]; exact Relation.ReflTransGen.single hv0_u2))
        · have hy : R.src d.1 = u₂.1 := by rw [h_a2]
          have hz : R.src (R.α d₁) = _ := h2
          exact R.reach_trans ih (R.reach_trans (by rw [← h1, hy]; exact Relation.ReflTransGen.single (R.adj_symm hv0_u2))
            (by rw [← hz]; exact Relation.ReflTransGen.single hv0_u1))
        · exact R.reach_trans ih (Relation.ReflTransGen.single ⟨d.1, h1, h2⟩)
    have hR_to_R' : ∀ a b : V, R.reach a b →
        ∀ (y z : V'), (a = y.1 ∨ (a = v₀ ∧ y = u₁)) → (b = z.1 ∨ (b = v₀ ∧ z = u₁)) → R'.reach y z := by
      intro a b h; induction h with
      | refl =>
        intro y z hy hz
        rcases hy with rfl | ⟨rfl, rfl⟩ <;> rcases hz with h | ⟨h1, rfl⟩
        · rw [Subtype.ext h]; exact R'.reach_refl _
        · exact absurd h1 y.2
        · exact absurd h.symm z.2
        · exact R'.reach_refl _
      | @tail b' c' _ hstep ih =>
        intro y z hy hz
        rcases hstep with ⟨d, hd1, hd2⟩
        by_cases hdS : d ∈ S
        · have hb' : b' = v₀ := hd1.symm.trans ((hfiber d).mpr (by simpa [S] using hdS))
          have h1 : R'.reach y u₁ := ih y u₁ hy (Or.inr ⟨hb', rfl⟩)
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hdS
          rcases hdS with rfl | rfl
          · have hc' : c' = u₁.1 := hd2.symm
            rcases hz with h | ⟨h0, rfl⟩
            · have : z = u₁ := Subtype.ext (h.symm.trans hc'); rw [this]; exact h1
            · exact h1
          · have hc' : c' = u₂.1 := hd2.symm
            rcases hz with h | ⟨h0, rfl⟩
            · have : z = u₂ := Subtype.ext (h.symm.trans hc')
              rw [this]; exact R'.reach_trans h1 (Relation.ReflTransGen.single hu1_u2')
            · exact absurd (hc'.symm.trans h0) hsrc2
        · have hb'ne : b' ≠ v₀ := fun h => hdS (by simpa [S] using (hfiber d).mp (hd1.trans h))
          have h1 : R'.reach y ⟨b', hb'ne⟩ := ih y ⟨b', hb'ne⟩ hy (Or.inl rfl)
          by_cases hadS : R.α d ∈ S
          · have hc' : c' = v₀ := hd2.symm.trans ((hfiber (R.α d)).mpr (by simpa [S] using hadS))
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hadS
            rcases hadS with h | h
            · have hd_eq : d = R.α d₁ := by rw [← R.α_invol d, h]
              have hb'eq : (⟨b', hb'ne⟩ : V') = u₁ :=
                Subtype.ext (show b' = R.src (R.α d₁) from hd1.symm.trans (by rw [hd_eq]))
              rcases hz with h' | ⟨_, rfl⟩
              · exact absurd (h'.symm.trans hc') z.2
              · rwa [hb'eq] at h1
            · have hd_eq : d = R.α d₂ := by rw [← R.α_invol d, h]
              have hb'eq : (⟨b', hb'ne⟩ : V') = u₂ :=
                Subtype.ext (show b' = R.src (R.α d₂) from hd1.symm.trans (by rw [hd_eq]))
              rcases hz with h' | ⟨_, rfl⟩
              · exact absurd (h'.symm.trans hc') z.2
              · rw [hb'eq] at h1; exact R'.reach_trans h1 (Relation.ReflTransGen.single (R'.adj_symm hu1_u2'))
          · have hc'ne : c' ≠ v₀ := fun h => hadS (by simpa [S] using (hfiber (R.α d)).mp (hd2.trans h))
            have hne1 : d ≠ R.α d₁ := fun h => hadS (by rw [h, R.α_invol]; simp [S])
            have hne2 : d ≠ R.α d₂ := fun h => hadS (by rw [h, R.α_invol]; simp [S])
            have hadj' : R'.adj ⟨b', hb'ne⟩ ⟨c', hc'ne⟩ := by
              refine ⟨⟨d, hdS⟩, Subtype.ext hd1, Subtype.ext ?_⟩
              change R.src (αFun ⟨d, hdS⟩).1 = c'
              rw [hα_val_other ⟨d, hdS⟩ hne1 hne2]; exact hd2
            rcases hz with h' | ⟨h0, _⟩
            · have hz_eq : z = ⟨c', hc'ne⟩ := Subtype.ext h'.symm
              rw [hz_eq]; exact R'.reach_trans h1 (Relation.ReflTransGen.single hadj')
            · exact absurd h0 hc'ne
    have hreach_iff : ∀ y z : V', R'.reach y z ↔ R.reach y.1 z.1 := fun y z =>
      ⟨hR'_to_R y z, fun h => hR_to_R' y.1 z.1 h y z (Or.inl rfl) (Or.inl rfl)⟩
    unfold RotSys.numComp
    symm
    refine Finset.card_bij (fun C _ => Finset.univ.filter (fun z : V' => z.1 ∈ C)) ?_ ?_ ?_
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨w, _, rfl⟩
      by_cases hw : w = v₀
      · rw [hw]
        have heq : Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset v₀) = R'.compFinset u₁ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
          rw [hreach_iff]
          exact ⟨fun h => R.reach_trans (Relation.ReflTransGen.single (R.adj_symm hv0_u1)) h,
            fun h => R.reach_trans (Relation.ReflTransGen.single hv0_u1) h⟩
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u₁)
      · have heq : Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset w) = R'.compFinset ⟨w, hw⟩ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
          exact (hreach_iff ⟨w, hw⟩ z).symm
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨w, hw⟩ : V'))
    · intro C₁ hC₁ C₂ hC₂ heq
      rcases Finset.mem_image.mp hC₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨w₂, _, rfl⟩
      have hex : ∃ z : V', z.1 ∈ R.compFinset w₁ := by
        by_cases hw : w₁ = v₀
        · rw [hw]; exact ⟨u₁, (R.mem_compFinset v₀ u₁.1).mpr (Relation.ReflTransGen.single hv0_u1)⟩
        · exact ⟨(⟨w₁, hw⟩ : V'), (R.mem_compFinset w₁ w₁).mpr (R.reach_refl w₁)⟩
      obtain ⟨z, hz1⟩ := hex
      have hz2 : z.1 ∈ R.compFinset w₂ := by
        have hmem : z ∈ Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset w₁) := by simp [hz1]
        rw [heq] at hmem; exact (Finset.mem_filter.mp hmem).2
      have h1 := R.compFinset_eq_of_reach ((R.mem_compFinset w₁ z.1).mp hz1)
      have h2 := R.compFinset_eq_of_reach ((R.mem_compFinset w₂ z.1).mp hz2)
      exact h1.trans h2.symm
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨z, _, rfl⟩
      refine ⟨R.compFinset z.1, Finset.mem_image_of_mem _ (Finset.mem_univ z.1), ?_⟩
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
      exact (hreach_iff z y).symm

/-- **Surgery Lemma 3 (Degree-4 Crossing Splicing):** Splicing a degree-4 vertex `x` with cyclic
darts `(a, b, c, d)` (`σ a = b, σ b = c, σ c = d, σ d = a`, opposite darts at vertices `≠ x`)
by removing `x` and `{a, b, c, d}` and pairing `α a ↔ α d` and `α b ↔ α c` preserves `IsPlanar`! -/
lemma rotSys_splice_deg4_planar {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (R : RotSys V D) (x : V) (a b c d : D) (hP : R.IsPlanar)
    (hdist : ({a, b, c, d} : Finset D).card = 4)
    (hfiber : ∀ z : D, R.src z = x ↔ z ∈ ({a, b, c, d} : Finset D))
    (hσa : R.σ a = b) (hσb : R.σ b = c) (hσc : R.σ c = d) (hσd : R.σ d = a)
    (hno_loop : ∀ z ∈ ({a, b, c, d} : Finset D), R.src (R.α z) ≠ x) :
    let V' := {v : V // v ≠ x}
    let S : Finset D := {a, b, c, d}
    let D' := {z : D // z ∉ S}
    ∃ R' : RotSys V' D',
      (∀ z : D', (R'.src z).1 = R.src z.1) ∧
      (∀ z : D', (R'.α z).1 =
        if z.1 = R.α a then R.α d
        else if z.1 = R.α d then R.α a
        else if z.1 = R.α b then R.α c
        else if z.1 = R.α c then R.α b
        else R.α z.1) ∧
      (∀ z : D', (R'.σ z).1 = R.σ z.1) ∧
      R'.IsPlanar := by
  classical
  intro V' S D'
  -- Extract pairwise distinctness of `a, b, c, d`:
  have hab : a ≠ b := by
    intro h; subst h
    have : ({a, a, c, d} : Finset D).card ≤ 3 := by
      have : ({a, a, c, d} : Finset D) = {a, c, d} := by ext z; simp
      rw [this]; exact Finset.card_le_three
    omega
  have hac : a ≠ c := by
    intro h; subst h
    have : ({a, b, a, d} : Finset D) = {a, b, d} := by ext z; simp; tauto
    have hle : ({a, b, a, d} : Finset D).card ≤ 3 := by rw [this]; exact Finset.card_le_three
    omega
  have had : a ≠ d := by
    intro h; subst h
    have : ({a, b, c, a} : Finset D) = {a, b, c} := by ext z; simp; tauto
    have hle : ({a, b, c, a} : Finset D).card ≤ 3 := by rw [this]; exact Finset.card_le_three
    omega
  have hbc : b ≠ c := by
    intro h; subst h
    have : ({a, b, b, d} : Finset D) = {a, b, d} := by ext z; simp
    have hle : ({a, b, b, d} : Finset D).card ≤ 3 := by rw [this]; exact Finset.card_le_three
    omega
  have hbd : b ≠ d := by
    intro h; subst h
    have : ({a, b, c, b} : Finset D) = {a, b, c} := by ext z; simp; tauto
    have hle : ({a, b, c, b} : Finset D).card ≤ 3 := by rw [this]; exact Finset.card_le_three
    omega
  have hcd : c ≠ d := by
    intro h; subst h
    have : ({a, b, c, c} : Finset D) = {a, b, c} := by ext z; simp
    have hle : ({a, b, c, c} : Finset D).card ≤ 3 := by rw [this]; exact Finset.card_le_three
    omega
  have hα_notS : ∀ z ∈ S, R.α z ∉ S := fun z hz hm => hno_loop z hz ((hfiber _).mpr hm)
  have hσ_closed : ∀ z : D', R.σ z.1 ∉ S := fun z hm =>
    z.2 ((hfiber z.1).mp (by rw [← R.σ_src z.1]; exact (hfiber _).mpr hm))
  have hσ_symm_closed : ∀ z : D', R.σ.symm z.1 ∉ S := fun z hm =>
    z.2 ((hfiber z.1).mp (by
      have h1 := R.σ_src (R.σ.symm z.1); rw [Equiv.apply_symm_apply] at h1
      exact h1.trans ((hfiber (R.σ.symm z.1)).mpr hm)))
  have hαa_not : R.α a ∉ S := hα_notS a (by simp [S])
  have hαb_not : R.α b ∉ S := hα_notS b (by simp [S])
  have hαc_not : R.α c ∉ S := hα_notS c (by simp [S])
  have hαd_not : R.α d ∉ S := hα_notS d (by simp [S])
  let αFun : D' → D' := fun z =>
    if h1 : z.1 = R.α a then ⟨R.α d, hαd_not⟩
    else if h2 : z.1 = R.α d then ⟨R.α a, hαa_not⟩
    else if h3 : z.1 = R.α b then ⟨R.α c, hαc_not⟩
    else if h4 : z.1 = R.α c then ⟨R.α b, hαb_not⟩
    else ⟨R.α z.1, by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h1 (by rw [← R.α_invol z.1, h]), fun h => h3 (by rw [← R.α_invol z.1, h]),
        fun h => h4 (by rw [← R.α_invol z.1, h]), fun h => h2 (by rw [← R.α_invol z.1, h])⟩⟩
  have hα_inj := R.α.injective
  have hda_ne : R.α d ≠ R.α a := fun h => had (hα_inj h.symm)
  have hca_ne : R.α c ≠ R.α a := fun h => hac (hα_inj h.symm)
  have hcd_ne : R.α c ≠ R.α d := fun h => hcd (hα_inj h)
  have hcb_ne : R.α c ≠ R.α b := fun h => hbc (hα_inj h.symm)
  have hba_ne : R.α b ≠ R.α a := fun h => hab (hα_inj h.symm)
  have hbd_ne : R.α b ≠ R.α d := fun h => hbd (hα_inj h)
  have hα_val_a : ∀ z : D', z.1 = R.α a → (αFun z).1 = R.α d := by
    intro z h; dsimp [αFun]; split_ifs; rfl
  have hα_val_d : ∀ z : D', z.1 = R.α d → (αFun z).1 = R.α a := by
    intro z h; dsimp [αFun]; split_ifs
    · exact absurd (h.symm.trans ‹_›) hda_ne
    · rfl
  have hα_val_b : ∀ z : D', z.1 = R.α b → (αFun z).1 = R.α c := by
    intro z h; dsimp [αFun]; split_ifs
    · exact absurd (h.symm.trans ‹_›) hba_ne
    · exact absurd (h.symm.trans ‹_›) hbd_ne
    · rfl
  have hα_val_c : ∀ z : D', z.1 = R.α c → (αFun z).1 = R.α b := by
    intro z h; dsimp [αFun]; split_ifs
    · exact absurd (h.symm.trans ‹_›) hca_ne
    · exact absurd (h.symm.trans ‹_›) hcd_ne
    · exact absurd (h.symm.trans ‹_›) hcb_ne
    · rfl
  have hα_val_other : ∀ z : D', z.1 ≠ R.α a → z.1 ≠ R.α d → z.1 ≠ R.α b → z.1 ≠ R.α c → (αFun z).1 = R.α z.1 := by
    intro z h1 h2 h3 h4; dsimp [αFun]; split_ifs <;> try contradiction
    rfl
  have hα_invol : ∀ z : D', αFun (αFun z) = z := by
    intro z; apply Subtype.ext
    by_cases h1 : z.1 = R.α a
    · rw [hα_val_d (αFun z) (hα_val_a z h1), h1]
    · by_cases h2 : z.1 = R.α d
      · rw [hα_val_a (αFun z) (hα_val_d z h2), h2]
      · by_cases h3 : z.1 = R.α b
        · rw [hα_val_c (αFun z) (hα_val_b z h3), h3]
        · by_cases h4 : z.1 = R.α c
          · rw [hα_val_b (αFun z) (hα_val_c z h4), h4]
          · have hv := hα_val_other z h1 h2 h3 h4
            have ha' : (αFun z).1 ≠ R.α a := by rw [hv]; exact fun h => z.2 (by simp [S, hα_inj h])
            have hd' : (αFun z).1 ≠ R.α d := by rw [hv]; exact fun h => z.2 (by simp [S, hα_inj h])
            have hb' : (αFun z).1 ≠ R.α b := by rw [hv]; exact fun h => z.2 (by simp [S, hα_inj h])
            have hc' : (αFun z).1 ≠ R.α c := by rw [hv]; exact fun h => z.2 (by simp [S, hα_inj h])
            rw [hα_val_other (αFun z) ha' hd' hb' hc', hv, R.α_invol]
  let σFun : D' → D' := fun z => ⟨R.σ z.1, hσ_closed z⟩
  let R' : RotSys V' D' :=
    { src := fun z => ⟨R.src z.1, fun h => z.2 ((hfiber z.1).mp h)⟩
      α := { toFun := αFun, invFun := αFun, left_inv := hα_invol, right_inv := hα_invol }
      α_invol := hα_invol
      α_ne := fun z h => by
        have hval := congrArg Subtype.val h
        dsimp [αFun] at hval
        split_ifs at hval with h1 h2 h3 h4
        · exact had (hα_inj (h1.symm.trans hval.symm))
        · exact had (hα_inj (hval.trans h2))
        · exact hbc (hα_inj (h3.symm.trans hval.symm))
        · exact hbc (hα_inj (hval.trans h4))
        · exact R.α_ne z.1 hval
      σ :=
        { toFun := σFun
          invFun := fun z => ⟨R.σ.symm z.1, hσ_symm_closed z⟩
          left_inv := fun z => Subtype.ext (R.σ.symm_apply_apply z.1)
          right_inv := fun z => Subtype.ext (R.σ.apply_symm_apply z.1) }
      σ_src := fun z => Subtype.ext (R.σ_src z.1)
      σ_trans := fun z₁ z₂ h => by
        obtain ⟨k, hk⟩ := R.σ_trans z₁.1 z₂.1 (congrArg Subtype.val h)
        refine ⟨k, Subtype.ext ?_⟩
        have hiter : ∀ m : ℕ, (σFun^[m] z₁).1 = R.σ^[m] z₁.1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply' σFun, Function.iterate_succ_apply' R.σ]
            show R.σ (σFun^[m] z₁).1 = R.σ (R.σ^[m] z₁.1); rw [ih]
        exact (hiter k).trans hk }
  refine ⟨R', fun _ => rfl, fun z => by dsimp [R', αFun]; split_ifs <;> rfl, fun _ => rfl, ?_⟩
  -- Key identity: `R'.phi = inducePerm (R.phi * Equiv.swap a c) S`!
  set ψ : Equiv.Perm D := R.phi * Equiv.swap a c
  have hS_exit : ∀ z ∈ S, ψ z ∉ S := by
    intro z hz
    have hsw_mem : Equiv.swap a c z ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc]; tauto
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]; tauto
    exact hσ_symm_closed ⟨R.α (Equiv.swap a c z), hα_notS _ hsw_mem⟩
  have hσs_a : R.σ.symm a = d := R.σ.symm_apply_eq.mpr hσd.symm
  have hσs_b : R.σ.symm b = a := R.σ.symm_apply_eq.mpr hσa.symm
  have hσs_c : R.σ.symm c = b := R.σ.symm_apply_eq.mpr hσb.symm
  have hσs_d : R.σ.symm d = c := R.σ.symm_apply_eq.mpr hσc.symm
  have hphi_eq : R'.phi = inducePerm ψ S := by
    ext z
    change R.σ.symm (αFun z).1 = ψ^[returnTime ψ S z] z.1
    have hza : z.1 ≠ a := fun h => z.2 (by simp [S, h])
    have hzc : z.1 ≠ c := fun h => z.2 (by simp [S, h])
    have hψz : ψ z.1 = R.σ.symm (R.α z.1) := by
      simp [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzc]
    by_cases h1 : z.1 = R.α a
    · have hst : ψ z.1 = d := by rw [hψz, h1, R.α_invol, hσs_a]
      have hrt : returnTime ψ S z = 2 := by
        apply returnTime_eq_of_spec ψ S z (by norm_num)
        · change ψ (ψ z.1) ∉ S; rw [hst]; exact hS_exit d (by simp [S])
        · intro j hj0 hjlt; have hj1 : j = 1 := by omega
          rw [hj1]; change ψ z.1 ∈ S; rw [hst]; simp [S]
      rw [hrt]; change R.σ.symm (αFun z).1 = ψ (ψ z.1)
      rw [hst, hα_val_a z h1]
      simp only [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]
    · by_cases h2 : z.1 = R.α d
      · have hst : ψ z.1 = c := by rw [hψz, h2, R.α_invol, hσs_d]
        have hrt : returnTime ψ S z = 2 := by
          apply returnTime_eq_of_spec ψ S z (by norm_num)
          · change ψ (ψ z.1) ∉ S; rw [hst]; exact hS_exit c (by simp [S])
          · intro j hj0 hjlt; have hj1 : j = 1 := by omega
            rw [hj1]; change ψ z.1 ∈ S; rw [hst]; simp [S]
        rw [hrt]; change R.σ.symm (αFun z).1 = ψ (ψ z.1)
        rw [hst, hα_val_d z h2]
        simp only [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      · by_cases h3 : z.1 = R.α b
        · have hst : ψ z.1 = a := by rw [hψz, h3, R.α_invol, hσs_b]
          have hrt : returnTime ψ S z = 2 := by
            apply returnTime_eq_of_spec ψ S z (by norm_num)
            · change ψ (ψ z.1) ∉ S; rw [hst]; exact hS_exit a (by simp [S])
            · intro j hj0 hjlt; have hj1 : j = 1 := by omega
              rw [hj1]; change ψ z.1 ∈ S; rw [hst]; simp [S]
          rw [hrt]; change R.σ.symm (αFun z).1 = ψ (ψ z.1)
          rw [hst, hα_val_b z h3]
          simp only [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        · by_cases h4 : z.1 = R.α c
          · have hst : ψ z.1 = b := by rw [hψz, h4, R.α_invol, hσs_c]
            have hrt : returnTime ψ S z = 2 := by
              apply returnTime_eq_of_spec ψ S z (by norm_num)
              · change ψ (ψ z.1) ∉ S; rw [hst]; exact hS_exit b (by simp [S])
              · intro j hj0 hjlt; have hj1 : j = 1 := by omega
                rw [hj1]; change ψ z.1 ∈ S; rw [hst]; simp [S]
            rw [hrt]; change R.σ.symm (αFun z).1 = ψ (ψ z.1)
            rw [hst, hα_val_c z h4]
            simp only [ψ, RotSys.phi, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
          · have haz_not : R.α z.1 ∉ S := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => h1 (by rw [← R.α_invol z.1, h]), fun h => h3 (by rw [← R.α_invol z.1, h]),
                fun h => h4 (by rw [← R.α_invol z.1, h]), fun h => h2 (by rw [← R.α_invol z.1, h])⟩
            have hst : ψ^[1] z.1 ∉ S := by change ψ z.1 ∉ S; rw [hψz]; exact hσ_symm_closed ⟨R.α z.1, haz_not⟩
            have hrt : returnTime ψ S z = 1 :=
              returnTime_eq_of_spec ψ S z (by norm_num) hst (fun j hj0 hjlt => by omega)
            rw [hrt]; change R.σ.symm (αFun z).1 = ψ z.1
            rw [hψz, hα_val_other z h1 h2 h3 h4]
  have hcyc_eq : numCycles R'.phi = numCycles ψ := by
    have hind := numCycles_inducePerm ψ S
    rw [← hphi_eq] at hind
    have h0 : ((Finset.univ.image (orbitFinset ψ)).filter (fun C => C ⊆ S)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hC hsub
      rcases Finset.mem_image.mp hC with ⟨w, _, rfl⟩
      exact hS_exit w (hsub (mem_orbitFinset_self ψ w))
        (hsub ((mem_orbitFinset_iff ψ w _).mpr ⟨1, rfl⟩))
    omega
  have hswap := numCycles_le_numCycles_mul_swap R.phi a c
  have hV : Fintype.card V' + 1 = Fintype.card V := card_subtype_ne x
  have hD_even := even_card_of_invol R.α R.α_invol R.α_ne
  have hS_card : S.card = 4 := hdist
  have hD'_card : Fintype.card D' + 4 = Fintype.card D := by
    have h1 := card_subtype_notMem S
    change Fintype.card D' + S.card = Fintype.card D at h1
    omega
  have hiso_eq : R'.numIso = R.numIso := by
    unfold RotSys.numIso
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro z hz
      by_cases hzS : z ∈ S
      · exact v.2 (hz.symm.trans ((hfiber z).mpr hzS))
      · exact hv ⟨z, hzS⟩ (Subtype.ext hz)
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvx : v ≠ x := fun h => hv a (by rw [h]; exact (hfiber a).mpr (by simp))
      refine ⟨⟨v, hvx⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro z hz; exact hv z.1 (congrArg Subtype.val hz)
  -- Connectivity analysis for `splice_deg4`: `R'.numComp = R.numComp` if `R'.reach u_a u_c`,
  -- else `R'.numComp = R.numComp + 1` AND `c ∈ orbitFinset R.phi a`!
  set u_a : V' := ⟨R.src (R.α a), hno_loop a (by simp)⟩
  set u_b : V' := ⟨R.src (R.α b), hno_loop b (by simp)⟩
  set u_c : V' := ⟨R.src (R.α c), hno_loop c (by simp)⟩
  set u_d : V' := ⟨R.src (R.α d), hno_loop d (by simp)⟩
  have hxa : R.adj x u_a.1 := ⟨a, (hfiber a).mpr (by simp), rfl⟩
  have hxb : R.adj x u_b.1 := ⟨b, (hfiber b).mpr (by simp), rfl⟩
  have hxc : R.adj x u_c.1 := ⟨c, (hfiber c).mpr (by simp), rfl⟩
  have hxd : R.adj x u_d.1 := ⟨d, (hfiber d).mpr (by simp), rfl⟩
  have hua_ud' : R'.adj u_a u_d := by
    refine ⟨⟨R.α a, hαa_not⟩, rfl, Subtype.ext ?_⟩
    change R.src (αFun ⟨R.α a, hαa_not⟩).1 = u_d.1
    rw [hα_val_a ⟨R.α a, hαa_not⟩ rfl]
  have hub_uc' : R'.adj u_b u_c := by
    refine ⟨⟨R.α b, hαb_not⟩, rfl, Subtype.ext ?_⟩
    change R.src (αFun ⟨R.α b, hαb_not⟩).1 = u_c.1
    rw [hα_val_b ⟨R.α b, hαb_not⟩ rfl]
  have hR'_to_R : ∀ y z : V', R'.reach y z → R.reach y.1 z.1 := by
    intro y z h; induction h with
    | refl => exact R.reach_refl _
    | tail _ hstep ih =>
      rcases hstep with ⟨w, hw1, hw2⟩
      have h1 : R.src w.1 = _ := congrArg Subtype.val hw1
      have h2 : R.src (αFun w).1 = _ := congrArg Subtype.val hw2
      dsimp [αFun] at h2
      split_ifs at h2 with h_a h_d h_b h_c
      · exact R.reach_trans ih (R.reach_trans (by rw [← h1, h_a]; exact Relation.ReflTransGen.single (R.adj_symm hxa))
          (by rw [← h2]; exact Relation.ReflTransGen.single hxd))
      · exact R.reach_trans ih (R.reach_trans (by rw [← h1, h_d]; exact Relation.ReflTransGen.single (R.adj_symm hxd))
          (by rw [← h2]; exact Relation.ReflTransGen.single hxa))
      · exact R.reach_trans ih (R.reach_trans (by rw [← h1, h_b]; exact Relation.ReflTransGen.single (R.adj_symm hxb))
          (by rw [← h2]; exact Relation.ReflTransGen.single hxc))
      · exact R.reach_trans ih (R.reach_trans (by rw [← h1, h_c]; exact Relation.ReflTransGen.single (R.adj_symm hxc))
          (by rw [← h2]; exact Relation.ReflTransGen.single hxb))
      · exact R.reach_trans ih (Relation.ReflTransGen.single ⟨w.1, h1, h2⟩)
  have hR_split : ∀ (v₁ v₂ : V), R.reach v₁ v₂ →
      (∃ (h1 : v₁ ≠ x) (h2 : v₂ ≠ x), R'.reach ⟨v₁, h1⟩ ⟨v₂, h2⟩) ∨
      ((v₁ = x ∨ ∃ h1 : v₁ ≠ x, R'.reach ⟨v₁, h1⟩ u_a ∨ R'.reach ⟨v₁, h1⟩ u_c) ∧
       (v₂ = x ∨ ∃ h2 : v₂ ≠ x, R'.reach u_a ⟨v₂, h2⟩ ∨ R'.reach u_c ⟨v₂, h2⟩)) := by
    intro v₁ v₂ h; induction h with
    | refl =>
      by_cases hv : v₁ = x
      · exact Or.inr ⟨Or.inl hv, Or.inl hv⟩
      · exact Or.inl ⟨hv, hv, R'.reach_refl _⟩
    | @tail m w _ hstep ih =>
      rcases hstep with ⟨z, hz1, hz2⟩
      by_cases hzS : z ∈ S
      · -- Edge leaves `m = x` to `w = R.src (R.α z) ∈ {u_a, u_b, u_c, u_d}`!
        have hm : m = x := hz1.symm.trans ((hfiber z).mpr hzS)
        have hw_ne : w ≠ x := hz2 ▸ hno_loop z hzS
        have hw_reach : R'.reach u_a ⟨w, hw_ne⟩ ∨ R'.reach u_c ⟨w, hw_ne⟩ := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl | rfl | rfl
          · left; have : (⟨w, hw_ne⟩ : V') = u_a := Subtype.ext hz2.symm; rw [this]; exact R'.reach_refl _
          · right; have : (⟨w, hw_ne⟩ : V') = u_b := Subtype.ext hz2.symm; rw [this]
            exact Relation.ReflTransGen.single (R'.adj_symm hub_uc')
          · right; have : (⟨w, hw_ne⟩ : V') = u_c := Subtype.ext hz2.symm; rw [this]; exact R'.reach_refl _
          · left; have : (⟨w, hw_ne⟩ : V') = u_d := Subtype.ext hz2.symm; rw [this]
            exact Relation.ReflTransGen.single hua_ud'
        rcases ih with ⟨_, hm_ne, _⟩ | ⟨hs, _⟩
        · exact absurd hm hm_ne
        · exact Or.inr ⟨hs, Or.inr ⟨hw_ne, hw_reach⟩⟩
      · have hm_ne : m ≠ x := fun h => hzS ((hfiber z).mp (hz1.trans h))
        by_cases hazS : R.α z ∈ S
        · -- Edge enters `w = x` from `m ∈ {u_a, u_b, u_c, u_d}`!
          have hw : w = x := hz2.symm.trans ((hfiber (R.α z)).mpr hazS)
          have hm_reach : R'.reach ⟨m, hm_ne⟩ u_a ∨ R'.reach ⟨m, hm_ne⟩ u_c := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hazS
            rcases hazS with h | h | h | h
            · left
              have hme : (⟨m, hm_ne⟩ : V') = u_a :=
                Subtype.ext (show m = R.src (R.α a) from hz1.symm.trans (by rw [← R.α_invol z, h]))
              rw [hme]; exact R'.reach_refl _
            · right
              have hme : (⟨m, hm_ne⟩ : V') = u_b :=
                Subtype.ext (show m = R.src (R.α b) from hz1.symm.trans (by rw [← R.α_invol z, h]))
              rw [hme]; exact Relation.ReflTransGen.single hub_uc'
            · right
              have hme : (⟨m, hm_ne⟩ : V') = u_c :=
                Subtype.ext (show m = R.src (R.α c) from hz1.symm.trans (by rw [← R.α_invol z, h]))
              rw [hme]; exact R'.reach_refl _
            · left
              have hme : (⟨m, hm_ne⟩ : V') = u_d :=
                Subtype.ext (show m = R.src (R.α d) from hz1.symm.trans (by rw [← R.α_invol z, h]))
              rw [hme]; exact Relation.ReflTransGen.single (R'.adj_symm hua_ud')
          rcases ih with ⟨hv1, _, h1m⟩ | ⟨hs, _⟩
          · refine Or.inr ⟨Or.inr ⟨hv1, ?_⟩, Or.inl hw⟩
            rcases hm_reach with hma | hmc
            · exact Or.inl (R'.reach_trans h1m hma)
            · exact Or.inr (R'.reach_trans h1m hmc)
          · exact Or.inr ⟨hs, Or.inl hw⟩
        · -- Edge lies completely in `R'` (`z ∉ S`, `R.α z ∉ S`)!
          have hw_ne : w ≠ x := fun h => hazS ((hfiber (R.α z)).mp (hz2.trans h))
          have hadj' : R'.adj ⟨m, hm_ne⟩ ⟨w, hw_ne⟩ := by
            refine ⟨⟨z, hzS⟩, Subtype.ext hz1, Subtype.ext ?_⟩
            change R.src (αFun ⟨z, hzS⟩).1 = w
            have hza : z ≠ R.α a := fun h => hazS (by rw [h, R.α_invol]; simp [S])
            have hzd : z ≠ R.α d := fun h => hazS (by rw [h, R.α_invol]; simp [S])
            have hzb : z ≠ R.α b := fun h => hazS (by rw [h, R.α_invol]; simp [S])
            have hzc : z ≠ R.α c := fun h => hazS (by rw [h, R.α_invol]; simp [S])
            rw [hα_val_other ⟨z, hzS⟩ hza hzd hzb hzc]; exact hz2
          rcases ih with ⟨hv1, _, h1m⟩ | ⟨hs, ht⟩
          · exact Or.inl ⟨hv1, hw_ne, R'.reach_trans h1m (Relation.ReflTransGen.single hadj')⟩
          · rcases ht with rfl | ⟨_, hma | hmc⟩
            · exact absurd rfl hm_ne
            · exact Or.inr ⟨hs, Or.inr ⟨hw_ne, Or.inl (R'.reach_trans hma (Relation.ReflTransGen.single hadj'))⟩⟩
            · exact Or.inr ⟨hs, Or.inr ⟨hw_ne, Or.inr (R'.reach_trans hmc (Relation.ReflTransGen.single hadj'))⟩⟩
  by_cases huac : R'.reach u_a u_c
  · -- Same component (`R'.reach u_a u_c`): `R'.numComp = R.numComp` and `ΔeulerChar ≥ 0`!
    have hreach_iff : ∀ y z : V', R'.reach y z ↔ R.reach y.1 z.1 := by
      intro y z; constructor
      · exact hR'_to_R y z
      · intro h
        rcases hR_split y.1 z.1 h with ⟨_, _, h'⟩ | ⟨hs, ht⟩
        · exact h'
        · rcases hs with hy | ⟨_, hya | hyc⟩
          · exact absurd hy y.2
          · rcases ht with hz | ⟨_, hza | hzc⟩
            · exact absurd hz z.2
            · exact R'.reach_trans hya hza
            · exact R'.reach_trans hya (R'.reach_trans huac hzc)
          · rcases ht with hz | ⟨_, hza | hzc⟩
            · exact absurd hz z.2
            · exact R'.reach_trans hyc (R'.reach_trans (R'.reach_symm huac) hza)
            · exact R'.reach_trans hyc hzc
    have hcomp_eq : R'.numComp = R.numComp := by
      unfold RotSys.numComp; symm
      refine Finset.card_bij (fun C _ => Finset.univ.filter (fun z : V' => z.1 ∈ C)) ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_image.mp hC with ⟨w, _, rfl⟩
        by_cases hw : w = x
        · rw [hw]
          have heq : Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset x) = R'.compFinset u_a := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
            rw [hreach_iff]
            exact ⟨fun h => R.reach_trans (Relation.ReflTransGen.single (R.adj_symm hxa)) h,
              fun h => R.reach_trans (Relation.ReflTransGen.single hxa) h⟩
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u_a)
        · have heq : Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset w) = R'.compFinset ⟨w, hw⟩ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
            exact (hreach_iff ⟨w, hw⟩ z).symm
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨w, hw⟩ : V'))
      · intro C₁ hC₁ C₂ hC₂ heq
        rcases Finset.mem_image.mp hC₁ with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨w₂, _, rfl⟩
        have hex : ∃ z : V', z.1 ∈ R.compFinset w₁ := by
          by_cases hw : w₁ = x
          · rw [hw]; exact ⟨u_a, (R.mem_compFinset x u_a.1).mpr (Relation.ReflTransGen.single hxa)⟩
          · exact ⟨(⟨w₁, hw⟩ : V'), (R.mem_compFinset w₁ w₁).mpr (R.reach_refl w₁)⟩
        obtain ⟨z, hz1⟩ := hex
        have hz2 : z.1 ∈ R.compFinset w₂ := by
          have hm : z ∈ Finset.univ.filter (fun z : V' => z.1 ∈ R.compFinset w₁) := by simp [hz1]
          rw [heq] at hm; exact (Finset.mem_filter.mp hm).2
        exact (R.compFinset_eq_of_reach ((R.mem_compFinset w₁ z.1).mp hz1)).trans
          (R.compFinset_eq_of_reach ((R.mem_compFinset w₂ z.1).mp hz2)).symm
      · intro C hC
        rcases Finset.mem_image.mp hC with ⟨z, _, rfl⟩
        refine ⟨R.compFinset z.1, Finset.mem_image_of_mem _ (Finset.mem_univ z.1), ?_⟩
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
        exact (hreach_iff z y).symm
    unfold RotSys.IsPlanar RotSys.eulerChar at hP ⊢
    rw [hcomp_eq]; dsimp [ψ] at hswap hcyc_eq; omega
  · -- Cut-vertex (`¬ R'.reach u_a u_c`): `R'.numComp = R.numComp + 1` AND `c ∈ orbitFinset R.phi a`!
    have hcomp_succ : R'.numComp = R.numComp + 1 := by
      unfold RotSys.numComp
      let CR := Finset.univ.image R.compFinset
      let CR' := Finset.univ.image R'.compFinset
      let Crest := CR.erase (R.compFinset x)
      let f : Finset V → Finset V' := fun C => Finset.univ.filter (fun z : V' => z.1 ∈ C)
      have hf_bij : Crest.card = (CR' \ {R'.compFinset u_a, R'.compFinset u_c}).card := by
        refine Finset.card_bij (fun C _ => f C) ?_ ?_ ?_
        · intro C hC
          rcases Finset.mem_erase.mp hC with ⟨hne, hmem⟩
          rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
          have hnw : ¬ R.reach x w := fun h => hne (R.compFinset_eq_of_reach h).symm
          have hw_ne : w ≠ x := fun h => hnw (h ▸ R.reach_refl x)
          have hfeq : f (R.compFinset w) = R'.compFinset ⟨w, hw_ne⟩ := by
            ext z; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
            constructor
            · intro h
              rcases hR_split w z.1 h with ⟨_, _, h'⟩ | ⟨hs, _⟩
              · exact h'
              · exfalso; apply hnw
                rcases hs with hwx | ⟨_, hwa | hwc⟩
                · rw [hwx]; exact R.reach_refl x
                · exact R.reach_trans (Relation.ReflTransGen.single hxa) (R.reach_symm (hR'_to_R _ _ hwa))
                · exact R.reach_trans (Relation.ReflTransGen.single hxc) (R.reach_symm (hR'_to_R _ _ hwc))
            · exact fun h => hR'_to_R ⟨w, hw_ne⟩ z h
          rw [hfeq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rintro (h1 | h2)
          · apply hnw
            have hr : R'.reach ⟨w, hw_ne⟩ u_a := (R'.mem_compFinset _ _).mp (h1 ▸ (R'.mem_compFinset u_a u_a).mpr (R'.reach_refl u_a))
            exact R.reach_trans (Relation.ReflTransGen.single hxa) (R.reach_symm (hR'_to_R _ _ hr))
          · apply hnw
            have hr : R'.reach ⟨w, hw_ne⟩ u_c := (R'.mem_compFinset _ _).mp (h2 ▸ (R'.mem_compFinset u_c u_c).mpr (R'.reach_refl u_c))
            exact R.reach_trans (Relation.ReflTransGen.single hxc) (R.reach_symm (hR'_to_R _ _ hr))
        · intro C₁ hC₁ C₂ hC₂ heq
          rcases Finset.mem_image.mp (Finset.mem_erase.mp hC₁).2 with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_erase.mp hC₂).2 with ⟨w₂, _, rfl⟩
          have hw1 : w₁ ≠ x := fun h => (Finset.mem_erase.mp hC₁).1 (by rw [h])
          have hz1 : ⟨w₁, hw1⟩ ∈ f (R.compFinset w₁) := by simp [f, R.mem_compFinset, R.reach_refl]
          rw [heq] at hz1
          have hz2 : R.reach w₂ w₁ := (R.mem_compFinset w₂ w₁).mp (Finset.mem_filter.mp hz1).2
          exact (R.compFinset_eq_of_reach hz2).symm
        · intro C hC
          rcases Finset.mem_sdiff.mp hC with ⟨hC', hnot⟩
          rcases Finset.mem_image.mp hC' with ⟨z, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hna : ¬ R'.reach u_a z := fun h => hnot.1 (R'.compFinset_eq_of_reach h).symm
          have hnc : ¬ R'.reach u_c z := fun h => hnot.2 (R'.compFinset_eq_of_reach h).symm
          have hnx : ¬ R.reach x z.1 := by
            intro h
            rcases hR_split x z.1 h with ⟨hx, _, _⟩ | ⟨_, ht⟩
            · exact hx rfl
            · rcases ht with hz | ⟨_, hza | hzc⟩
              · exact z.2 hz
              · exact hna hza
              · exact hnc hzc
          refine ⟨R.compFinset z.1, Finset.mem_erase.mpr ⟨fun h => hnx ((R.mem_compFinset x z.1).mp (h ▸ (R.mem_compFinset z.1 z.1).mpr (R.reach_refl _))),
            Finset.mem_image_of_mem _ (Finset.mem_univ z.1)⟩, ?_⟩
          ext y; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, R.mem_compFinset, R'.mem_compFinset]
          constructor
          · intro h
            rcases hR_split z.1 y.1 h with ⟨_, _, h'⟩ | ⟨hs, _⟩
            · exact h'
            · rcases hs with hz | ⟨_, hza | hzc⟩
              · exact absurd hz z.2
              · exact absurd (R'.reach_symm hza) hna
              · exact absurd (R'.reach_symm hzc) hnc
          · exact hR'_to_R z y
      have hsub_ac : ({R'.compFinset u_a, R'.compFinset u_c} : Finset (Finset V')) ⊆ CR' := by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ u_a)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ u_c)
      have hne_ac : R'.compFinset u_a ≠ R'.compFinset u_c := fun h =>
        huac ((R'.mem_compFinset u_a u_c).mp (h ▸ (R'.mem_compFinset u_c u_c).mpr (R'.reach_refl u_c)))
      have h1 := Finset.card_sdiff_add_card_eq_card hsub_ac
      rw [Finset.card_pair hne_ac] at h1
      have h2 : Crest.card + 1 = CR.card := by
        have hpos : 0 < CR.card := Finset.card_pos.mpr ⟨R.compFinset x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        have he := Finset.card_erase_of_mem (Finset.mem_image_of_mem R.compFinset (Finset.mem_univ x))
        change Crest.card = CR.card - 1 at he; omega
      change CR'.card = CR.card + 1; omega
    -- Show `c ∈ orbitFinset R.phi a` via `orbit_hits_unique_exit`!
    have hsame_orb : c ∈ orbitFinset R.phi a := by
      let A : Finset D :=
        (Finset.univ.filter (fun z : D => ∃ h : R.src z ≠ x, R'.reach u_a ⟨R.src z, h⟩)) ∪ {d}
      have hsrc_symm : ∀ z : D, R.src (R.σ.symm z) = R.src z := fun z => by
        have := R.σ_src (R.σ.symm z); simpa using this.symm
      have ha_not : a ∉ A := by
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_or]
        exact ⟨fun ⟨h, _⟩ => h ((hfiber a).mpr (by simp)), had⟩
      have hfa_in : R.phi a ∈ A := by
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        left
        refine ⟨by change R.src (R.σ.symm (R.α a)) ≠ x; rw [hsrc_symm]; exact u_a.2, ?_⟩
        have heq : (⟨R.src (R.phi a), by change R.src (R.σ.symm (R.α a)) ≠ x; rw [hsrc_symm]; exact u_a.2⟩ : V') = u_a :=
          Subtype.ext (hsrc_symm (R.α a))
        rw [heq]; exact R'.reach_refl u_a
      have hexit : ∀ z ∈ A, z ≠ R.α d → R.phi z ∈ A := by
        intro z hz hzne
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hz ⊢
        rcases hz with ⟨hz_ne, hz_reach⟩ | hzd
        · -- `z ∉ S` (since `R.src z ≠ x`):
          have hz_notS : z ∉ S := fun hm => hz_ne ((hfiber z).mpr hm)
          by_cases hza : z = R.α a
          · right; change R.σ.symm (R.α z) = d; rw [hza, R.α_invol, hσs_a]
          · have hzb : z ≠ R.α b := by
              intro h; subst h; apply huac
              exact R'.reach_trans hz_reach (Relation.ReflTransGen.single hub_uc')
            have hzc : z ≠ R.α c := by
              intro h; subst h; exact huac hz_reach
            have haz_notS : R.α z ∉ S := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hza (by rw [← R.α_invol z, h]), fun h => hzb (by rw [← R.α_invol z, h]),
                fun h => hzc (by rw [← R.α_invol z, h]), fun h => hzne (by rw [← R.α_invol z, h])⟩
            have haz_ne : R.src (R.α z) ≠ x := fun h => haz_notS ((hfiber _).mp h)
            have hadj' : R'.adj ⟨R.src z, hz_ne⟩ ⟨R.src (R.α z), haz_ne⟩ := by
              refine ⟨⟨z, hz_notS⟩, rfl, Subtype.ext ?_⟩
              change R.src (αFun ⟨z, hz_notS⟩).1 = R.src (R.α z)
              rw [hα_val_other ⟨z, hz_notS⟩ hza hzne hzb hzc]
            left
            refine ⟨by change R.src (R.σ.symm (R.α z)) ≠ x; rw [hsrc_symm]; exact haz_ne, ?_⟩
            have heq : (⟨R.src (R.phi z), by change R.src (R.σ.symm (R.α z)) ≠ x; rw [hsrc_symm]; exact haz_ne⟩ : V') =
                ⟨R.src (R.α z), haz_ne⟩ := Subtype.ext (hsrc_symm (R.α z))
            rw [heq]; exact R'.reach_trans hz_reach (Relation.ReflTransGen.single hadj')
        · -- `z = d`: `R.phi d = R.σ.symm (R.α d)` has `src = u_d`, adjacent to `u_a` in `R'`!
          rw [hzd]; left
          refine ⟨by change R.src (R.σ.symm (R.α d)) ≠ x; rw [hsrc_symm]; exact u_d.2, ?_⟩
          have heq : (⟨R.src (R.phi d), by change R.src (R.σ.symm (R.α d)) ≠ x; rw [hsrc_symm]; exact u_d.2⟩ : V') = u_d :=
            Subtype.ext (hsrc_symm (R.α d))
          rw [heq]; exact Relation.ReflTransGen.single hua_ud'
      have hhit := orbit_hits_unique_exit R.phi A a (R.α d) ha_not hfa_in hexit
      have hf_ad : R.phi (R.α d) = c := by change R.σ.symm (R.α (R.α d)) = c; rw [R.α_invol, hσs_d]
      rwa [hf_ad] at hhit
    have hswap_eq : numCycles ψ = numCycles R.phi + 1 :=
      numCycles_mul_swap_of_same_orbit R.phi hac hsame_orb
    unfold RotSys.IsPlanar RotSys.eulerChar at hP ⊢
    rw [hcomp_succ]; dsimp [ψ] at hswap_eq hcyc_eq; omega

/-- **Simple Planar Rotation-System Edge Bound:** Any simple graph `H` on `n ≥ 3` vertices
admitting a planar rotation system `R` (`2 * numComp ≤ eulerChar`) has `H.edgeFinset.card ≤ 3 * n - 6`. -/
theorem rotSys_simple_edge_le :
    ∀ (n : ℕ) {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
      (R : RotSys V D),
      Fintype.card V = n → 3 ≤ n → R.IsPlanar →
      (∀ d : D, R.src d ≠ R.src (R.α d)) →
      (∀ d₁ d₂ : D, R.src d₁ = R.src d₂ → R.src (R.α d₁) = R.src (R.α d₂) → d₁ = d₂) →
      Fintype.card D / 2 ≤ 3 * n - 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V D _ _ _ _ R hVn hn3 hP hloopless hsimple
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hχ : 2 ≤ R.eulerChar := by
      have hnc := R.numComp_pos
      unfold RotSys.IsPlanar at hP; omega
    by_cases hdeg : ∀ v : V, 2 ≤ (Finset.univ.filter (fun d : D => R.src d = v)).card
    · -- Min degree `≥ 2`: `numIso = 0`, and EVERY `R.phi`-orbit has size `≥ 3`!
      have hiso0 : R.numIso = 0 := by
        unfold RotSys.numIso
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hall
        have h2 := hdeg v
        have hemp : (Finset.univ.filter (fun d : D => R.src d = v)) = ∅ := by
          ext d; simp [hall d]
        rw [hemp] at h2; simp at h2
      have horb3 : ∀ C ∈ Finset.univ.image (orbitFinset R.phi), 3 ≤ C.card := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
        have h1_ne : R.phi d ≠ d := by
          intro h
          have hsrc : R.src (R.α d) = R.src d := by
            have := congrArg R.src h
            change R.src (R.σ.symm (R.α d)) = R.src d at this
            have hsymm : R.src (R.σ.symm (R.α d)) = R.src (R.α d) := by
              have := R.σ_src (R.σ.symm (R.α d)); simpa using this.symm
            rwa [hsymm] at this
          exact hloopless d hsrc.symm
        have h2_ne : R.phi (R.phi d) ≠ d := by
          intro h
          -- Let `d' := R.phi d = R.σ.symm (R.α d)`. Then `R.src d' = R.src (R.α d)`,
          -- and `R.phi d' = d` gives `R.src (R.α d') = R.src d`!
          -- By `hsimple` applied to `d` and `R.α d'`: `d = R.α d'`, so `d' = R.α d`,
          -- meaning `R.σ.symm (R.α d) = R.α d`, contradicting `2 ≤ deg (R.src (R.α d))`!
          set d' := R.phi d
          have hsymm_src : ∀ z : D, R.src (R.σ.symm z) = R.src z := fun z => by
            have := R.σ_src (R.σ.symm z); simpa using this.symm
          have hs1 : R.src d' = R.src (R.α d) := hsymm_src (R.α d)
          have hs2 : R.src (R.α d') = R.src d := by
            have := congrArg R.src h
            change R.src (R.σ.symm (R.α d')) = R.src d at this
            rwa [hsymm_src] at this
          have heq : d = R.α d' := hsimple d (R.α d') hs2.symm (by rw [R.α_invol, hs1])
          have hd'_eq : d' = R.α d := by rw [heq, R.α_invol]
          have hfix : R.σ (R.α d) = R.α d := by
            have : R.σ.symm (R.α d) = R.α d := hd'_eq
            exact (R.σ.symm_apply_eq.mp this).symm
          have hdeg_ge2 := hdeg (R.src (R.α d))
          have hsub : Finset.univ.filter (fun z : D => R.src z = R.src (R.α d)) ⊆ {R.α d} := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            obtain ⟨k, hk⟩ := R.σ_trans (R.α d) z hz.symm
            have hiter : ∀ m : ℕ, R.σ^[m] (R.α d) = R.α d := by
              intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
            rw [Finset.mem_singleton, ← hk, hiter k]
          have := Finset.card_le_card hsub
          simp at this; omega
        have h12_ne : R.phi (R.phi d) ≠ R.phi d := fun h => h1_ne (R.phi.injective h)
        have hsub : ({d, R.phi d, R.phi (R.phi d)} : Finset D) ⊆ orbitFinset R.phi d := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_orbitFinset_iff]
          rcases hz with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        have h3 : ({d, R.phi d, R.phi (R.phi d)} : Finset D).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h12_ne.symm]
          simp [h1_ne.symm, h2_ne.symm]
        linarith [Finset.card_le_card hsub]
      have hsum := sum_card_orbitFinset R.phi
      have h3F : 3 * numCycles R.phi ≤ Fintype.card D := by
        unfold numCycles
        calc 3 * (Finset.univ.image (orbitFinset R.phi)).card
            = ∑ _C ∈ Finset.univ.image (orbitFinset R.phi), 3 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Finset.univ.image (orbitFinset R.phi), C.card := Finset.sum_le_sum horb3
          _ = Fintype.card D := hsum
      have hD_even := even_card_of_invol R.α R.α_invol R.α_ne
      unfold RotSys.eulerChar at hχ
      omega
    · -- Some vertex `v₀` has degree `≤ 1`:
      push Not at hdeg
      rcases hdeg with ⟨v₀, hv₀⟩
      by_cases hn3' : n = 3
      · -- For `n = 3`, any simple graph has `|D| ≤ 6` (since `d ↦ (src d, src (α d))` injects into off-diagonal `V × V`!)
        have hle6 : Fintype.card D ≤ 6 := by
          have hinj : Function.Injective (fun d : D => (R.src d, R.src (R.α d))) := fun d₁ d₂ h =>
            hsimple d₁ d₂ (congrArg Prod.fst h) (congrArg Prod.snd h)
          have hsub : (Finset.univ.image (fun d : D => (R.src d, R.src (R.α d)))) ⊆
              (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨d, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hloopless d⟩
          have hcard_off : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2)).card =
              n * n - n := by
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ ×ˢ Finset.univ : Finset (V × V))) (p := fun p : V × V => p.1 = p.2)
            have hdiag : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 = p.2)).card = n := by
              rw [← hVn]
              refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro p₁ h1 p₂ h2 heq
                simp only [Finset.mem_filter] at h1 h2
                exact Prod.ext heq (h1.2.symm.trans (heq.trans h2.2))
              · intro v _; exact ⟨(v, v), by simp, rfl⟩
            rw [Finset.card_product, Finset.card_univ, hVn] at hpart
            have hfeq : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => ¬ p.1 = p.2)) =
                ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2)) := rfl
            rw [hfeq] at hpart
            omega
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_off, hn3'] at h1
          omega
        omega
      · -- `n ≥ 4`: if `deg v₀ = 0`, remove `v₀`; if `deg v₀ = 1`, delete its unique incident edge then remove `v₀`!
        have hn4 : 4 ≤ n := by omega
        by_cases hdeg0 : (Finset.univ.filter (fun d : D => R.src d = v₀)).card = 0
        · have hiso : ∀ d : D, R.src d ≠ v₀ := by
            intro d hd
            have hmem : d ∈ Finset.univ.filter (fun d : D => R.src d = v₀) := by simp [hd]
            rw [Finset.card_eq_zero.mp hdeg0] at hmem; simp at hmem
          let V' := {v : V // v ≠ v₀}
          let R' : RotSys V' D :=
            { src := fun d => ⟨R.src d, hiso d⟩
              α := R.α, α_invol := R.α_invol, α_ne := R.α_ne
              σ := R.σ, σ_src := fun d => Subtype.ext (R.σ_src d),
              σ_trans := fun d₁ d₂ h => R.σ_trans d₁ d₂ (congrArg Subtype.val h) }
          have hP' : R'.IsPlanar := by
            have ⟨he, hc⟩ := rotSys_remove_iso R v₀ hiso
            change R'.eulerChar + 2 = R.eulerChar at he
            change R'.numComp + 1 = R.numComp at hc
            unfold RotSys.IsPlanar at hP ⊢; omega
          have hV' : Fintype.card V' = n - 1 := by
            have := card_subtype_ne v₀; change Fintype.card V' + 1 = Fintype.card V at this; omega
          have hIH := ih (n - 1) (by omega) R' hV' (by omega) hP'
            (fun d h => hloopless d (congrArg Subtype.val h))
            (fun d₁ d₂ h1 h2 => hsimple d₁ d₂ (congrArg Subtype.val h1) (congrArg Subtype.val h2))
          omega
        · have hdeg1 : (Finset.univ.filter (fun d : D => R.src d = v₀)).card = 1 := by omega
          rcases Finset.card_eq_one.mp hdeg1 with ⟨d₀, hd₀_eq⟩
          have hd₀_src : R.src d₀ = v₀ := by
            have : d₀ ∈ Finset.univ.filter (fun d : D => R.src d = v₀) := by rw [hd₀_eq]; simp
            exact (Finset.mem_filter.mp this).2
          set R1 := R.deleteEdge d₀
          have hP1 : R1.IsPlanar := rotSys_deleteEdge_planar R d₀ hP
          have hiso1 : ∀ d : {d : D // d ∉ ({d₀, R.α d₀} : Finset D)}, R1.src d ≠ v₀ := by
            intro d hd
            have hmem : d.1 ∈ Finset.univ.filter (fun z : D => R.src z = v₀) := by simp [R1, RotSys.deleteEdge] at hd; simp [hd]
            rw [hd₀_eq, Finset.mem_singleton] at hmem
            exact d.2 (by simp [hmem])
          let V' := {v : V // v ≠ v₀}
          let R2 : RotSys V' {d : D // d ∉ ({d₀, R.α d₀} : Finset D)} :=
            { src := fun d => ⟨R1.src d, hiso1 d⟩
              α := R1.α, α_invol := R1.α_invol, α_ne := R1.α_ne
              σ := R1.σ, σ_src := fun d => Subtype.ext (R1.σ_src d),
              σ_trans := fun d₁ d₂ h => R1.σ_trans d₁ d₂ (congrArg Subtype.val h) }
          have hP2 : R2.IsPlanar := by
            have ⟨he, hc⟩ := rotSys_remove_iso R1 v₀ hiso1
            change R2.eulerChar + 2 = R1.eulerChar at he
            change R2.numComp + 1 = R1.numComp at hc
            unfold RotSys.IsPlanar at hP1 ⊢; omega
          have hV' : Fintype.card V' = n - 1 := by
            have := card_subtype_ne v₀; change Fintype.card V' + 1 = Fintype.card V at this; omega
          have hIH := ih (n - 1) (by omega) R2 hV' (by omega) hP2
            (fun d h => hloopless d.1 (congrArg Subtype.val h))
            (fun d₁ d₂ h1 h2 => Subtype.ext (hsimple d₁.1 d₂.1 (congrArg Subtype.val h1) (congrArg Subtype.val h2)))
          have hD_even := even_card_of_invol R.α R.α_invol R.α_ne
          have hS_card : ({d₀, R.α d₀} : Finset D).card = 2 := Finset.card_pair (R.α_ne d₀).symm
          have hD'_card : Fintype.card {d : D // d ∉ ({d₀, R.α d₀} : Finset D)} + 2 = Fintype.card D := by
            have h1 := card_subtype_notMem ({d₀, R.α d₀} : Finset D)
            omega
          omega

/-!
## Part 1b: Straight-Line Planar Graphs → Planar Rotation Systems & Crossing Uncrossing
-/

/-! ### Cyclic successor permutation on a finite set of real numbers -/

/-- Cyclic successor on a finite set `s : Finset ℝ` (next larger element, wrapping max to min). -/
noncomputable def cyclicNext (s : Finset ℝ) (x : {r : ℝ // r ∈ s}) : {r : ℝ // r ∈ s} :=
  if h : (s.filter (fun y => x.1 < y)).Nonempty then
    ⟨(s.filter (fun y => x.1 < y)).min' h, (Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩
  else
    ⟨s.min' ⟨x.1, x.2⟩, Finset.min'_mem s ⟨x.1, x.2⟩⟩

/-- Cyclic predecessor on a finite set `s : Finset ℝ` (previous smaller element, wrapping min to max). -/
noncomputable def cyclicPrev (s : Finset ℝ) (x : {r : ℝ // r ∈ s}) : {r : ℝ // r ∈ s} :=
  if h : (s.filter (fun y => y < x.1)).Nonempty then
    ⟨(s.filter (fun y => y < x.1)).max' h, (Finset.mem_filter.mp (Finset.max'_mem _ h)).1⟩
  else
    ⟨s.max' ⟨x.1, x.2⟩, Finset.max'_mem s ⟨x.1, x.2⟩⟩

lemma cyclicNext_spec_gt {s : Finset ℝ} {x : {r : ℝ // r ∈ s}}
    (h : (s.filter (fun y => x.1 < y)).Nonempty) :
    x.1 < (cyclicNext s x).1 ∧
    ∀ y ∈ s, x.1 < y → (cyclicNext s x).1 ≤ y := by
  unfold cyclicNext; simp only [h, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h)).2,
    fun y hy hxy => Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hxy⟩)⟩

lemma cyclicNext_spec_wrap {s : Finset ℝ} {x : {r : ℝ // r ∈ s}}
    (h : ¬ (s.filter (fun y => x.1 < y)).Nonempty) :
    (∀ y ∈ s, y ≤ x.1) ∧ (∀ y ∈ s, (cyclicNext s x).1 ≤ y) := by
  unfold cyclicNext; simp only [h, ↓reduceDIte]
  refine ⟨fun y hy => ?_, fun y hy => Finset.min'_le s y hy⟩
  by_contra hlt; push Not at hlt
  exact h ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩

lemma cyclicPrev_spec_lt {s : Finset ℝ} {x : {r : ℝ // r ∈ s}}
    (h : (s.filter (fun y => y < x.1)).Nonempty) :
    (cyclicPrev s x).1 < x.1 ∧
    ∀ y ∈ s, y < x.1 → y ≤ (cyclicPrev s x).1 := by
  unfold cyclicPrev; simp only [h, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem _ h)).2,
    fun y hy hxy => Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, hxy⟩)⟩

lemma cyclicPrev_spec_wrap {s : Finset ℝ} {x : {r : ℝ // r ∈ s}}
    (h : ¬ (s.filter (fun y => y < x.1)).Nonempty) :
    (∀ y ∈ s, x.1 ≤ y) ∧ (∀ y ∈ s, y ≤ (cyclicPrev s x).1) := by
  unfold cyclicPrev; simp only [h, ↓reduceDIte]
  refine ⟨fun y hy => ?_, fun y hy => Finset.le_max' s y hy⟩
  by_contra hlt; push Not at hlt
  exact h ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩

/-- Cyclic successor as a permutation on `{r : ℝ // r ∈ s}`. -/
noncomputable def cyclicPerm (s : Finset ℝ) : Equiv.Perm {r : ℝ // r ∈ s} where
  toFun := cyclicNext s
  invFun := cyclicPrev s
  left_inv x := by
    apply Subtype.ext
    by_cases h : (s.filter (fun y => x.1 < y)).Nonempty
    · have ⟨hgt, hmin⟩ := cyclicNext_spec_gt h
      have hne : (s.filter (fun y => y < (cyclicNext s x).1)).Nonempty :=
        ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hgt⟩⟩
      have ⟨hlt, hmax⟩ := cyclicPrev_spec_lt hne
      have hle1 : x.1 ≤ (cyclicPrev s (cyclicNext s x)).1 := hmax x.1 x.2 hgt
      have hle2 : (cyclicPrev s (cyclicNext s x)).1 ≤ x.1 := by
        by_contra hgt2; push Not at hgt2
        linarith [hmin _ (cyclicPrev s (cyclicNext s x)).2 hgt2]
      linarith
    · have ⟨hmax_x, hmin_n⟩ := cyclicNext_spec_wrap h
      have hno : ¬ (s.filter (fun y => y < (cyclicNext s x).1)).Nonempty := by
        rintro ⟨y, hy⟩
        rcases Finset.mem_filter.mp hy with ⟨hys, hlt⟩
        linarith [hmin_n y hys]
      have ⟨_, hmax_p⟩ := cyclicPrev_spec_wrap hno
      linarith [hmax_x _ (cyclicPrev s (cyclicNext s x)).2, hmax_p x.1 x.2]
  right_inv x := by
    apply Subtype.ext
    by_cases h : (s.filter (fun y => y < x.1)).Nonempty
    · have ⟨hlt, hmax⟩ := cyclicPrev_spec_lt h
      have hne : (s.filter (fun y => (cyclicPrev s x).1 < y)).Nonempty :=
        ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hlt⟩⟩
      have ⟨hgt, hmin⟩ := cyclicNext_spec_gt hne
      have hle1 : (cyclicNext s (cyclicPrev s x)).1 ≤ x.1 := hmin x.1 x.2 hlt
      have hle2 : x.1 ≤ (cyclicNext s (cyclicPrev s x)).1 := by
        by_contra hlt2; push Not at hlt2
        linarith [hmax _ (cyclicNext s (cyclicPrev s x)).2 hlt2]
      linarith
    · have ⟨hmin_x, hmax_p⟩ := cyclicPrev_spec_wrap h
      have hno : ¬ (s.filter (fun y => (cyclicPrev s x).1 < y)).Nonempty := by
        rintro ⟨y, hy⟩
        rcases Finset.mem_filter.mp hy with ⟨hys, hgt⟩
        linarith [hmax_p y hys]
      have ⟨_, hmin_n⟩ := cyclicNext_spec_wrap hno
      linarith [hmin_x _ (cyclicNext s (cyclicPrev s x)).2, hmin_n x.1 x.2]

/-- `cyclicPerm s` is transitive on `{r : ℝ // r ∈ s}` (a single cycle!). -/
lemma cyclicPerm_trans (s : Finset ℝ) (x y : {r : ℝ // r ∈ s}) :
    ∃ k : ℕ, (cyclicPerm s)^[k] x = y := by
  classical
  -- First show every `a` reaches `s.min'` (the minimum element)!
  have hreach_min : ∀ a : {r : ℝ // r ∈ s},
      ∃ k : ℕ, ((cyclicPerm s)^[k] a).1 = s.min' ⟨a.1, a.2⟩ := by
    suffices h : ∀ (m : ℕ) (a : {r : ℝ // r ∈ s}),
        (s.filter (fun z => a.1 < z)).card ≤ m →
        ∃ k : ℕ, ((cyclicPerm s)^[k] a).1 = s.min' ⟨a.1, a.2⟩ by
      intro a; exact h _ a le_rfl
    intro m; induction m with
    | zero =>
      intro a hm
      have hno : ¬ (s.filter (fun z => a.1 < z)).Nonempty := by
        intro hne; have := Finset.card_pos.mpr hne; omega
      refine ⟨1, ?_⟩
      change (cyclicNext s a).1 = s.min' ⟨a.1, a.2⟩
      unfold cyclicNext; simp only [hno, ↓reduceDIte]
    | succ m ih =>
      intro a hm
      by_cases hne : (s.filter (fun z => a.1 < z)).Nonempty
      · have ⟨hgt, _⟩ := cyclicNext_spec_gt hne
        have hsub : s.filter (fun z => (cyclicNext s a).1 < z) ⊂ s.filter (fun z => a.1 < z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by
            simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hgt hz.2⟩, ?_⟩
          intro heq
          have hm1 : (cyclicNext s a).1 ∈ s.filter (fun z => a.1 < z) :=
            Finset.mem_filter.mpr ⟨(cyclicNext s a).2, hgt⟩
          rw [← heq, Finset.mem_filter] at hm1
          exact lt_irrefl _ hm1.2
        have hlt := Finset.card_lt_card hsub
        obtain ⟨k, hk⟩ := ih (cyclicNext s a) (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      · refine ⟨1, ?_⟩
        change (cyclicNext s a).1 = s.min' ⟨a.1, a.2⟩
        unfold cyclicNext; simp only [hne, ↓reduceDIte]
  let m : {r : ℝ // r ∈ s} := ⟨s.min' ⟨x.1, x.2⟩, Finset.min'_mem s ⟨x.1, x.2⟩⟩
  obtain ⟨kx, hkx⟩ := hreach_min x
  obtain ⟨ky, hky⟩ := hreach_min y
  have hkx' : (cyclicPerm s)^[kx] x = m := Subtype.ext hkx
  have hky' : (cyclicPerm s)^[ky] y = m := Subtype.ext hky
  -- Use periodicity of `m` under `cyclicPerm s` to go from `m` to `y`!
  obtain ⟨p, hp0, _, hpeq⟩ := exists_pos_iterate_eq (cyclicPerm s) m
  have hmul : ∀ q : ℕ, (cyclicPerm s)^[q * p] m = m := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpeq, ih]
  have hle : ky ≤ ky * p := Nat.le_mul_of_pos_right ky hp0
  have hmy : (cyclicPerm s)^[ky * p - ky] m = y := by
    apply (cyclicPerm s).injective.iterate ky
    rw [← Function.iterate_add_apply, show ky + (ky * p - ky) = ky * p by omega, hmul ky, hky']
  exact ⟨kx + (ky * p - ky), by rw [add_comm, Function.iterate_add_apply, hkx', hmy]⟩

/-- Inducing `cyclicPerm s` onto a nonempty subset `t ⊆ s` gives `cyclicPerm t`! -/
lemma cyclicPerm_induce {s t : Finset ℝ} (hts : t ⊆ s)
    (x : {r : ℝ // r ∈ t}) :
    let S_del : Finset {r : ℝ // r ∈ s} := Finset.univ.filter (fun z => z.1 ∉ t)
    (inducePerm (cyclicPerm s) S_del ⟨⟨x.1, hts x.2⟩, by simp [S_del, x.2]⟩).1.1 =
      (cyclicPerm t x).1 := by
  classical
  intro S_del
  set x' : {z : {r : ℝ // r ∈ s} // z ∉ S_del} := ⟨⟨x.1, hts x.2⟩, by simp [S_del, x.2]⟩
  -- Key step: no element of `t` lies strictly between `x` and `cyclicNext t x` in cyclic order!
  have hno_between : ∀ z : {r : ℝ // r ∈ s}, z.1 ∈ t →
      (x.1 < (cyclicNext t x).1 → ¬ (x.1 < z.1 ∧ z.1 < (cyclicNext t x).1)) ∧
      (¬ (x.1 < (cyclicNext t x).1) → ¬ (x.1 < z.1) ∧ ¬ (z.1 < (cyclicNext t x).1)) := by
    intro z hzt
    constructor
    · intro hlt ⟨h1, h2⟩
      have hne : (t.filter (fun y => x.1 < y)).Nonempty := ⟨z.1, Finset.mem_filter.mpr ⟨hzt, h1⟩⟩
      linarith [(cyclicNext_spec_gt hne).2 z.1 hzt h1]
    · intro hnot
      have hno : ¬ (t.filter (fun y => x.1 < y)).Nonempty := by
        intro hne; exact hnot (cyclicNext_spec_gt hne).1
      have ⟨hmax, hmin⟩ := cyclicNext_spec_wrap hno
      exact ⟨not_lt.mpr (hmax z.1 hzt), not_lt.mpr (hmin z.1 hzt)⟩
  -- Let `y := ⟨(cyclicNext t x).1, hts (cyclicNext t x).2⟩`. It suffices to show that stepping
  -- `cyclicNext s` from `x` hits `y` BEFORE any other element of `t`!
  -- Induct on distance in `s`: for any `a ∈ s` in the open cyclic arc from `x` to `y` (including `x`, excluding `y`),
  -- `cyclicNext s a` is either `y` or still in the open cyclic arc from `x` to `y` (and strictly closer to `y`)!
  set y : {r : ℝ // r ∈ s} := ⟨(cyclicNext t x).1, hts (cyclicNext t x).2⟩
  have hret_eq : ((cyclicPerm s)^[returnTime (cyclicPerm s) S_del x'] x'.1).1 = y.1 := by
    set k := returnTime (cyclicPerm s) S_del x'
    have hk0 : 0 < k := returnTime_pos _ _ _
    have hk_t : ((cyclicPerm s)^[k] x'.1).1 ∈ t := by
      have h : (cyclicPerm s)^[k] x'.1 ∉ S_del := returnTime_notMem (cyclicPerm s) S_del x'
      simp only [S_del, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
      exact h
    have hlt_not_t : ∀ j, 0 < j → j < k → ((cyclicPerm s)^[j] x'.1).1 ∉ t := by
      intro j hj0 hjlt
      have h : (cyclicPerm s)^[j] x'.1 ∈ S_del := returnTime_mem_of_lt (cyclicPerm s) S_del x' hj0 hjlt
      exact (Finset.mem_filter.mp h).2
    -- Show by induction on `j` (`1 ≤ j ≤ k`) that if `x < y` then `x < step(j) ≤ y`,
    -- and if `y ≤ x` then `x < step(j) ∨ step(j) ≤ y` (and for `j < k`, strict `≠ y`)!
    by_cases hxy : x.1 < y.1
    · have hinv : ∀ j, 1 ≤ j → j ≤ k →
          x.1 < ((cyclicPerm s)^[j] x'.1).1 ∧ ((cyclicPerm s)^[j] x'.1).1 ≤ y.1 := by
        intro j hj1 hjk; induction j with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero =>
            change x'.1.1 < (cyclicNext s x'.1).1 ∧ (cyclicNext s x'.1).1 ≤ y.1
            have hne : (s.filter (fun z => x'.1.1 < z)).Nonempty := ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hxy⟩⟩
            exact ⟨(cyclicNext_spec_gt hne).1, (cyclicNext_spec_gt hne).2 y.1 y.2 hxy⟩
          | succ j =>
            have ⟨h1, h2⟩ := ih (by omega) (by omega)
            have hne_y : ((cyclicPerm s)^[j + 1] x'.1).1 ≠ y.1 := fun heq =>
              hlt_not_t (j + 1) (by omega) (by omega) (heq ▸ (cyclicNext t x).2)
            have hlt_y : ((cyclicPerm s)^[j + 1] x'.1).1 < y.1 := lt_of_le_of_ne h2 hne_y
            rw [Function.iterate_succ_apply' (cyclicPerm s)]
            have hne : (s.filter (fun z => ((cyclicPerm s)^[j + 1] x'.1).1 < z)).Nonempty :=
              ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hlt_y⟩⟩
            have ⟨hs1, hs2⟩ := cyclicNext_spec_gt hne
            exact ⟨lt_trans h1 hs1, hs2 y.1 y.2 hlt_y⟩
      have ⟨h1, h2⟩ := hinv k hk0 le_rfl
      by_contra hne
      exact (hno_between _ hk_t).1 hxy ⟨h1, lt_of_le_of_ne h2 hne⟩
    · have hinv : ∀ j, 1 ≤ j → j ≤ k →
          x.1 < ((cyclicPerm s)^[j] x'.1).1 ∨ ((cyclicPerm s)^[j] x'.1).1 ≤ y.1 := by
        intro j hj1 hjk; induction j with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero =>
            change x'.1.1 < (cyclicNext s x'.1).1 ∨ (cyclicNext s x'.1).1 ≤ y.1
            by_cases hne : (s.filter (fun z => x'.1.1 < z)).Nonempty
            · exact Or.inl (cyclicNext_spec_gt hne).1
            · exact Or.inr ((cyclicNext_spec_wrap hne).2 y.1 y.2)
          | succ j =>
            have hprev := ih (by omega) (by omega)
            have hne_y : ((cyclicPerm s)^[j + 1] x'.1).1 ≠ y.1 := fun heq =>
              hlt_not_t (j + 1) (by omega) (by omega) (heq ▸ (cyclicNext t x).2)
            rw [Function.iterate_succ_apply' (cyclicPerm s)]
            rcases hprev with hgt | hle
            · by_cases hne : (s.filter (fun z => ((cyclicPerm s)^[j + 1] x'.1).1 < z)).Nonempty
              · exact Or.inl (lt_trans hgt (cyclicNext_spec_gt hne).1)
              · exact Or.inr ((cyclicNext_spec_wrap hne).2 y.1 y.2)
            · have hlt_y : ((cyclicPerm s)^[j + 1] x'.1).1 < y.1 := lt_of_le_of_ne hle hne_y
              have hne : (s.filter (fun z => ((cyclicPerm s)^[j + 1] x'.1).1 < z)).Nonempty :=
                ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hlt_y⟩⟩
              exact Or.inr ((cyclicNext_spec_gt hne).2 y.1 y.2 hlt_y)
      have h1 := hinv k hk0 le_rfl
      have ⟨hnot1, hnot2⟩ := (hno_between _ hk_t).2 hxy
      rcases h1 with hgt | hle
      · exact absurd hgt hnot1
      · exact le_antisymm hle (le_of_not_gt hnot2)
  exact hret_eq

/-- If 4 rays `u₀, u₁, u₂, u₃` satisfy strict CCW ordering `0 < cross2 u_i u_{i+1}`,
then their polar angles `{θ₀, θ₁, θ₂, θ₃}` have cyclic successor `θ₀ → θ₁ → θ₂ → θ₃ → θ₀`! -/
lemma cyclicPerm_four_of_cross_pos {u₀ u₁ u₂ u₃ : P2}
    (h01 : 0 < cross2 u₀ u₁) (h12 : 0 < cross2 u₁ u₂)
    (h23 : 0 < cross2 u₂ u₃) (h30 : 0 < cross2 u₃ u₀) :
    let θ₀ := polarAngle u₀; let θ₁ := polarAngle u₁
    let θ₂ := polarAngle u₂; let θ₃ := polarAngle u₃
    let s : Finset ℝ := {θ₀, θ₁, θ₂, θ₃}
    s.card = 4 ∧
    (cyclicNext s ⟨θ₀, by simp [s]⟩).1 = θ₁ ∧
    (cyclicNext s ⟨θ₁, by simp [s]⟩).1 = θ₂ ∧
    (cyclicNext s ⟨θ₂, by simp [s]⟩).1 = θ₃ ∧
    (cyclicNext s ⟨θ₃, by simp [s]⟩).1 = θ₀ := by
  intro θ₀ θ₁ θ₂ θ₃ s
  have hsum_ang : ccwAngle u₀ u₁ + ccwAngle u₁ u₂ + ccwAngle u₂ u₃ + ccwAngle u₃ u₀ = 2 * Real.pi := by
    have ha01 := ccwAngle_pos_lt_pi h01
    have ha12 := ccwAngle_pos_lt_pi h12
    have ha23 := ccwAngle_pos_lt_pi h23
    have ha30 := ccwAngle_pos_lt_pi h30
    have hu0 : u₀ ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h01)
    have hu1 : u₁ ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h12)
    have hu2 : u₂ ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h23)
    have hu3 : u₃ ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h30)
    have hexp_each : ∀ (a b : P2), a ≠ (0, 0) → b ≠ (0, 0) →
        Complex.exp (Complex.I * ccwAngle a b) = (toC b / toC a) / ‖toC b / toC a‖ := by
      intro a b ha hb
      unfold ccwAngle
      have hz : toC b / toC a ≠ 0 := div_ne_zero (toC_ne_zero hb) (toC_ne_zero ha)
      have hnorm : (‖toC b / toC a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul := Complex.norm_mul_exp_arg_mul_I (toC b / toC a)
      rw [mul_comm (Complex.arg (toC b / toC a) : ℂ) Complex.I] at hmul
      exact (eq_div_iff hnorm).mpr (by rw [mul_comm, hmul])
    have hprod : (toC u₁ / toC u₀) * (toC u₂ / toC u₁) * (toC u₃ / toC u₂) * (toC u₀ / toC u₃) = 1 := by
      have hz0 := toC_ne_zero hu0; have hz1 := toC_ne_zero hu1
      have hz2 := toC_ne_zero hu2; have hz3 := toC_ne_zero hu3
      field_simp [hz0, hz1, hz2, hz3]
    have hnorm_prod : ‖toC u₁ / toC u₀‖ * ‖toC u₂ / toC u₁‖ * ‖toC u₃ / toC u₂‖ * ‖toC u₀ / toC u₃‖ = 1 := by
      rw [← norm_mul, ← norm_mul, ← norm_mul, hprod, norm_one]
    have hexp : Complex.exp (Complex.I * ↑(ccwAngle u₀ u₁ + ccwAngle u₁ u₂ + ccwAngle u₂ u₃ + ccwAngle u₃ u₀)) =
        Complex.exp (Complex.I * ↑(2 * Real.pi)) := by
      push_cast
      rw [mul_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        hexp_each _ _ hu0 hu1, hexp_each _ _ hu1 hu2, hexp_each _ _ hu2 hu3, hexp_each _ _ hu3 hu0]
      have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
        have : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
        rw [this]; exact Complex.exp_two_pi_mul_I
      rw [h2pi]
      have hdiv :
          (toC u₁ / toC u₀ / ↑‖toC u₁ / toC u₀‖) * (toC u₂ / toC u₁ / ↑‖toC u₂ / toC u₁‖) *
          (toC u₃ / toC u₂ / ↑‖toC u₃ / toC u₂‖) * (toC u₀ / toC u₃ / ↑‖toC u₀ / toC u₃‖) =
          ((toC u₁ / toC u₀) * (toC u₂ / toC u₁) * (toC u₃ / toC u₂) * (toC u₀ / toC u₃)) /
          ↑(‖toC u₁ / toC u₀‖ * ‖toC u₂ / toC u₁‖ * ‖toC u₃ / toC u₂‖ * ‖toC u₀ / toC u₃‖) := by
        push_cast; ring
      rw [hdiv, hprod, hnorm_prod]; simp
    exact eq_of_exp_I_eq hexp (by linarith) (by linarith)
  -- Express each `ccwAngle` as `θ_{i+1} - θ_i + wrap_i`:
  have hf01 := ccwAngle_eq_polarAngle_sub h01
  have hf12 := ccwAngle_eq_polarAngle_sub h12
  have hf23 := ccwAngle_eq_polarAngle_sub h23
  have hf30 := ccwAngle_eq_polarAngle_sub h30
  change ccwAngle u₀ u₁ = if θ₀ < θ₁ then θ₁ - θ₀ else θ₁ - θ₀ + 2 * Real.pi at hf01
  change ccwAngle u₁ u₂ = if θ₁ < θ₂ then θ₂ - θ₁ else θ₂ - θ₁ + 2 * Real.pi at hf12
  change ccwAngle u₂ u₃ = if θ₂ < θ₃ then θ₃ - θ₂ else θ₃ - θ₂ + 2 * Real.pi at hf23
  change ccwAngle u₃ u₀ = if θ₃ < θ₀ then θ₀ - θ₃ else θ₀ - θ₃ + 2 * Real.pi at hf30
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Exactly one of the 4 transitions wraps (`¬ (θ_i < θ_{i+1})`), and the other 3 are strictly `<`!
  -- Case split on the 4 booleans `θ₀ < θ₁`, `θ₁ < θ₂`, `θ₂ < θ₃`, `θ₃ < θ₀`:
  -- Only the 4 single-wrap patterns survive (`θ₀ < θ₁ < θ₂ < θ₃`, `θ₁ < θ₂ < θ₃ < θ₀`, `θ₂ < θ₃ < θ₀ < θ₁`, `θ₃ < θ₀ < θ₁ < θ₂`)!
  have hsorted :
      (θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θ₃) ∨
      (θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₀) ∨
      (θ₂ < θ₃ ∧ θ₃ < θ₀ ∧ θ₀ < θ₁) ∨
      (θ₃ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂) := by
    by_cases b0 : θ₀ < θ₁ <;> by_cases b1 : θ₁ < θ₂ <;> by_cases b2 : θ₂ < θ₃ <;> by_cases b3 : θ₃ < θ₀
    all_goals simp only [b0, b1, b2, b3, ↓reduceIte] at hf01 hf12 hf23 hf30
    all_goals try linarith
    · exact Or.inl ⟨b0, b1, b2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨b3, b0, b1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨b2, b3, b0⟩))
    · exact Or.inr (Or.inl ⟨b1, b2, b3⟩)
  -- Helper for any strictly sorted 4-tuple `a < b < c < d`:
  have h4 : ∀ a b c d : ℝ, a < b → b < c → c < d →
      let t : Finset ℝ := {a, b, c, d}
      t.card = 4 ∧
      (cyclicNext t ⟨a, by simp [t]⟩).1 = b ∧
      (cyclicNext t ⟨b, by simp [t]⟩).1 = c ∧
      (cyclicNext t ⟨c, by simp [t]⟩).1 = d ∧
      (cyclicNext t ⟨d, by simp [t]⟩).1 = a := by
    intro a b c d hab hbc hcd t
    have hcard : t.card = 4 := by
      dsimp [t]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; linarith
      · simp; constructor <;> linarith
      · simp; refine ⟨by linarith, by linarith, by linarith⟩
    refine ⟨hcard, ?_, ?_, ?_, ?_⟩
    · have hne : (t.filter (fun y => a < y)).Nonempty := ⟨b, by simp [t, hab]⟩
      have ⟨hgt, hmin⟩ := cyclicNext_spec_gt (x := ⟨a, by simp [t]⟩) hne
      have hmem := (cyclicNext t ⟨a, by simp [t]⟩).2
      have hle : (cyclicNext t ⟨a, by simp [t]⟩).1 ≤ b := hmin b (by simp [t]) hab
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> linarith
    · have hne : (t.filter (fun y => b < y)).Nonempty := ⟨c, by simp [t, hbc]⟩
      have ⟨hgt, hmin⟩ := cyclicNext_spec_gt (x := ⟨b, by simp [t]⟩) hne
      have hmem := (cyclicNext t ⟨b, by simp [t]⟩).2
      have hle : (cyclicNext t ⟨b, by simp [t]⟩).1 ≤ c := hmin c (by simp [t]) hbc
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> linarith
    · have hne : (t.filter (fun y => c < y)).Nonempty := ⟨d, by simp [t, hcd]⟩
      have ⟨hgt, hmin⟩ := cyclicNext_spec_gt (x := ⟨c, by simp [t]⟩) hne
      have hmem := (cyclicNext t ⟨c, by simp [t]⟩).2
      have hle : (cyclicNext t ⟨c, by simp [t]⟩).1 ≤ d := hmin d (by simp [t]) hcd
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> linarith
    · have hno : ¬ (t.filter (fun y => d < y)).Nonempty := by
        rintro ⟨y, hy⟩; simp only [t, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy.1 with rfl | rfl | rfl | rfl <;> linarith [hy.2]
      have ⟨_, hmin⟩ := cyclicNext_spec_wrap (x := ⟨d, by simp [t]⟩) hno
      have hmem := (cyclicNext t ⟨d, by simp [t]⟩).2
      have hle : (cyclicNext t ⟨d, by simp [t]⟩).1 ≤ a := hmin a (by simp [t])
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> linarith
  have hcongr : ∀ {s₁ s₂ : Finset ℝ} (hs : s₁ = s₂) (r : ℝ) (h1 : r ∈ s₁) (h2 : r ∈ s₂),
      (cyclicNext s₁ ⟨r, h1⟩).1 = (cyclicNext s₂ ⟨r, h2⟩).1 := by
    intro s₁ s₂ hs r h1 h2; subst hs; rfl
  rcases hsorted with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact h4 θ₀ θ₁ θ₂ θ₃ h1 h2 h3
  · have hseq : ({θ₁, θ₂, θ₃, θ₀} : Finset ℝ) = s := by ext x; simp [s]; tauto
    have ⟨hc, r1, r2, r3, r4⟩ := h4 θ₁ θ₂ θ₃ θ₀ h1 h2 h3
    exact ⟨hseq ▸ hc,
      (hcongr hseq θ₀ (by simp) (by simp [s])).symm.trans r4,
      (hcongr hseq θ₁ (by simp) (by simp [s])).symm.trans r1,
      (hcongr hseq θ₂ (by simp) (by simp [s])).symm.trans r2,
      (hcongr hseq θ₃ (by simp) (by simp [s])).symm.trans r3⟩
  · have hseq : ({θ₂, θ₃, θ₀, θ₁} : Finset ℝ) = s := by ext x; simp [s]; tauto
    have ⟨hc, r1, r2, r3, r4⟩ := h4 θ₂ θ₃ θ₀ θ₁ h1 h2 h3
    exact ⟨hseq ▸ hc,
      (hcongr hseq θ₀ (by simp) (by simp [s])).symm.trans r3,
      (hcongr hseq θ₁ (by simp) (by simp [s])).symm.trans r4,
      (hcongr hseq θ₂ (by simp) (by simp [s])).symm.trans r1,
      (hcongr hseq θ₃ (by simp) (by simp [s])).symm.trans r2⟩
  · have hseq : ({θ₃, θ₀, θ₁, θ₂} : Finset ℝ) = s := by ext x; simp [s]; tauto
    have ⟨hc, r1, r2, r3, r4⟩ := h4 θ₃ θ₀ θ₁ θ₂ h1 h2 h3
    exact ⟨hseq ▸ hc,
      (hcongr hseq θ₀ (by simp) (by simp [s])).symm.trans r2,
      (hcongr hseq θ₁ (by simp) (by simp [s])).symm.trans r3,
      (hcongr hseq θ₂ (by simp) (by simp [s])).symm.trans r4,
      (hcongr hseq θ₃ (by simp) (by simp [s])).symm.trans r1⟩

/-! ### Orientation-preserving perturbation to general position -/

/-- Orientation-preserving general-position perturbation of any `StraightPlanar` graph:
preserves `StraightPlanar` AND every strict positive orientation `0 < orient u v w`. -/
theorem straightPlanar_to_general_position_orient {V : Finset P2} {G : SimpleGraph V}
    (hG : StraightPlanar V G) :
    ∃ (V' : Finset P2) (e : V ≃ V'),
      InGeneralPosition V' ∧
      StraightPlanar V' (G.map e.toEmbedding) ∧
      (∀ u v w : V, 0 < orient u v w → 0 < orient (e u) (e v) (e w)) := by
  classical
  have step : ∀ (S : Finset V) (pos : V → P2),
      Function.Injective pos →
      (∀ u v w : V, G.Adj u v → pos w ∉ openSeg (pos u) (pos v)) →
      (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSeg (pos u₁) (pos v₁)) (openSeg (pos u₂) (pos v₂))) →
      (∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → (a ∉ S ∨ b ∉ S ∨ c ∉ S) →
        orient (pos a) (pos b) (pos c) ≠ 0) →
      ∃ pos' : V → P2,
        Function.Injective pos' ∧
        (∀ u v w : V, G.Adj u v → pos' w ∉ openSeg (pos' u) (pos' v)) ∧
        (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSeg (pos' u₁) (pos' v₁)) (openSeg (pos' u₂) (pos' v₂))) ∧
        (∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → orient (pos' a) (pos' b) (pos' c) ≠ 0) ∧
        (∀ a b c : V, 0 < orient (pos a) (pos b) (pos c) → 0 < orient (pos' a) (pos' b) (pos' c)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro pos hinj hnv hdisj hgp
      exact ⟨pos, hinj, hnv, hdisj,
        fun a b c hab hbc hac => hgp a b c hab hbc hac (Or.inl (Finset.notMem_empty a)),
        fun _ _ _ h => h⟩
    | @insert v₀ S hv₀ ih =>
      intro pos hinj hnv hdisj hgp
      have hclosed_disj : ∀ u₁ v₁ u₂ v₂ : V,
          G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          Disjoint (closedSeg (pos u₁) (pos v₁)) (closedSeg (pos u₂) (pos v₂)) := by
        intro u₁ v₁ u₂ v₂ ha1 ha2 h1 h2 h3 h4
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases hx1 with ⟨t, ht0, ht1, rfl⟩
        rcases hx2 with ⟨s, hs0, hs1, hxeq⟩
        have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := by
          intro heq
          have : u₁ ∈ s(u₂, v₂) := heq ▸ Sym2.mem_mk_left u₁ v₁
          rw [Sym2.mem_iff] at this
          rcases this with rfl | rfl <;> contradiction
        by_cases ht0' : t = 0
        · subst ht0'
          have hpos_eq : ((1 - (0 : ℝ)) * (pos u₁).1 + 0 * (pos v₁).1,
              (1 - (0 : ℝ)) * (pos u₁).2 + 0 * (pos v₁).2) = pos u₁ := by ext <;> dsimp <;> ring
          rw [hpos_eq] at hxeq
          by_cases hs0' : s = 0
          · subst hs0'; exact h1 (hinj (by rw [hxeq]; ext <;> dsimp <;> ring))
          · by_cases hs1' : s = 1
            · subst hs1'; exact h2 (hinj (by rw [hxeq]; ext <;> dsimp <;> ring))
            · exact hnv u₂ v₂ u₁ ha2 ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'),
                lt_of_le_of_ne hs1 hs1', hxeq⟩
        · by_cases ht1' : t = 1
          · subst ht1'
            have hpos_eq : ((1 - (1 : ℝ)) * (pos u₁).1 + 1 * (pos v₁).1,
                (1 - (1 : ℝ)) * (pos u₁).2 + 1 * (pos v₁).2) = pos v₁ := by ext <;> dsimp <;> ring
            rw [hpos_eq] at hxeq
            by_cases hs0' : s = 0
            · subst hs0'; exact h3 (hinj (by rw [hxeq]; ext <;> dsimp <;> ring))
            · by_cases hs1' : s = 1
              · subst hs1'; exact h4 (hinj (by rw [hxeq]; ext <;> dsimp <;> ring))
              · exact hnv u₂ v₂ v₁ ha2 ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'),
                  lt_of_le_of_ne hs1 hs1', hxeq⟩
          · by_cases hs0' : s = 0
            · subst hs0'
              have hpos_eq : ((1 - (0 : ℝ)) * (pos u₂).1 + 0 * (pos v₂).1,
                  (1 - (0 : ℝ)) * (pos u₂).2 + 0 * (pos v₂).2) = pos u₂ := by ext <;> dsimp <;> ring
              rw [hpos_eq] at hxeq
              exact hnv u₁ v₁ u₂ ha1 ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
                lt_of_le_of_ne ht1 ht1', hxeq.symm⟩
            · by_cases hs1' : s = 1
              · subst hs1'
                have hpos_eq : ((1 - (1 : ℝ)) * (pos u₂).1 + 1 * (pos v₂).1,
                    (1 - (1 : ℝ)) * (pos u₂).2 + 1 * (pos v₂).2) = pos v₂ := by ext <;> dsimp <;> ring
                rw [hpos_eq] at hxeq
                exact hnv u₁ v₁ v₂ ha1 ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
                  lt_of_le_of_ne ht1 ht1', hxeq.symm⟩
              · exact Set.disjoint_left.mp (hdisj u₁ v₁ u₂ v₂ ha1 ha2 hne_s)
                  ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩
                  ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hxeq⟩
      have hsep : ∃ δ : ℝ, 0 < δ ∧
          (∀ u : V, u ≠ v₀ → δ ≤ distSq2 (pos v₀) (pos u)) ∧
          (∀ v₁ u₂ v₂ : V, G.Adj v₀ v₁ → G.Adj u₂ v₂ →
            v₀ ≠ u₂ → v₀ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
            ∀ p ∈ closedSeg (pos v₀) (pos v₁), ∀ q ∈ closedSeg (pos u₂) (pos v₂),
              δ ≤ distSq2 p q) ∧
          (∀ a b : V, 0 < orient (pos a) (pos b) (pos v₀) →
            δ ≤ (orient (pos a) (pos b) (pos v₀)) ^ 2 / (distSq2 (pos a) (pos b) + 1)) := by
        let P_vert : Finset V := Finset.univ.filter (fun u => u ≠ v₀)
        let P_edge : Finset (V × V × V) :=
          (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter (fun t =>
            G.Adj v₀ t.1 ∧ G.Adj t.2.1 t.2.2 ∧
            v₀ ≠ t.2.1 ∧ v₀ ≠ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)
        let P_ori : Finset (V × V) :=
          (Finset.univ ×ˢ Finset.univ).filter (fun ab => 0 < orient (pos ab.1) (pos ab.2) (pos v₀))
        have h_each_edge : ∀ t ∈ P_edge, ∃ δ : ℝ, 0 < δ ∧
            ∀ p ∈ closedSeg (pos v₀) (pos t.1), ∀ q ∈ closedSeg (pos t.2.1) (pos t.2.2),
              δ ≤ distSq2 p q := by
          intro ⟨v₁, u₂, v₂⟩ ht
          simp only [P_edge, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
          exact closedSeg_disjoint_pos_dist
            (hclosed_disj v₀ v₁ u₂ v₂ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2)
        choose δe hδe_pos hδe_le using h_each_edge
        let vals : Finset ℝ :=
          insert 1 (P_vert.image (fun u => distSq2 (pos v₀) (pos u)) ∪
            (P_edge.attach.image (fun t => δe t.1 t.2) ∪
             P_ori.image (fun ab => (orient (pos ab.1) (pos ab.2) (pos v₀)) ^ 2 / (distSq2 (pos ab.1) (pos ab.2) + 1))))
        have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        refine ⟨vals.min' hvals_ne, ?_, ?_, ?_, ?_⟩
        · rw [Finset.lt_min'_iff]
          intro r hr
          simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and] at hr
          rcases hr with rfl | ⟨u, hu, rfl⟩ | ⟨t, rfl⟩ | ⟨ab, hab, rfl⟩
          · norm_num
          · simp only [P_vert, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact distSq2_pos (fun h => hu (hinj h.symm))
          · exact hδe_pos t.1 t.2
          · simp only [P_ori, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
            exact div_pos (sq_pos_of_pos hab) (by linarith [distSq2_nonneg (pos ab.1) (pos ab.2)])
        · intro u hu
          apply Finset.min'_le
          simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          right; left; exact ⟨u, by simp [P_vert, hu], rfl⟩
        · intro v₁ u₂ v₂ ha1 ha2 h1 h2 h3 h4 p hp q hq
          have hmem : (v₁, u₂, v₂) ∈ P_edge := by simp [P_edge, ha1, ha2, h1, h2, h3, h4]
          calc vals.min' hvals_ne
              ≤ δe (v₁, u₂, v₂) hmem := by
                apply Finset.min'_le
                simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists]
                right; right; left; exact ⟨(v₁, u₂, v₂), hmem, rfl⟩
            _ ≤ distSq2 p q := hδe_le (v₁, u₂, v₂) hmem p hp q hq
        · intro a b hor
          apply Finset.min'_le
          simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          right; right; right; exact ⟨(a, b), by simp [P_ori, hor], rfl⟩
      obtain ⟨δ, hδ_pos, hδ_vert, hδ_edge, hδ_ori⟩ := hsep
      have hpick_q : ∃ q : P2, distSq2 q (pos v₀) < δ / 4 ∧
          (∀ a b : V, a ≠ v₀ → b ≠ v₀ → a ≠ b → orient (pos a) (pos b) q ≠ 0) := by
        set r := Real.sqrt (δ / 16)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = δ / 16 := Real.sq_sqrt (by linarith)
        let curve : ℝ → P2 := fun t => ((pos v₀).1 + r * t, (pos v₀).2 + r * t ^ 2)
        let pairs : Finset (V × V) :=
          (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 ≠ v₀ ∧ ab.2 ≠ v₀ ∧ ab.1 ≠ ab.2)
        have hfin_bad : ∀ ab ∈ pairs,
            ({t : ℝ | orient (pos ab.1) (pos ab.2) (curve t) = 0}).Finite := by
          intro ⟨a, b⟩ hab
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
          have hne_pos : pos a ≠ pos b := fun h => hab.2.2 (hinj h)
          set dx := (pos b).1 - (pos a).1
          set dy := (pos b).2 - (pos a).2
          have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
            by_contra h; push Not at h
            exact hne_pos (Prod.ext (by linarith) (by linarith))
          let P : Polynomial ℝ :=
            Polynomial.C (orient (pos a) (pos b) (pos v₀)) +
            Polynomial.C (-r * dy) * Polynomial.X +
            Polynomial.C (r * dx) * Polynomial.X ^ 2
          have hP_eval : ∀ t, P.eval t = orient (pos a) (pos b) (curve t) := by
            intro t
            simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_pow, curve, orient, cross2, sub2, dx, dy]
            ring
          have hP_ne : P ≠ 0 := by
            intro hP0
            have hc1 : P.coeff 1 = 0 := by rw [hP0]; simp
            have hc2 : P.coeff 2 = 0 := by rw [hP0]; simp
            simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc1 hc2
            norm_num at hc1 hc2
            rcases hd_ne with hdx | hdy
            · rcases hc2 with hr0 | hdx0
              · exact ne_of_gt hr_pos hr0
              · exact hdx hdx0
            · rcases hc1 with hr0 | hdy0
              · exact ne_of_gt hr_pos hr0
              · exact hdy hdy0
          have hsub : {t : ℝ | orient (pos a) (pos b) (curve t) = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
            intro t ht
            change orient (pos a) (pos b) (curve t) = 0 at ht
            rw [← hP_eval t] at ht
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
              Polynomial.IsRoot.def, ht]
          exact (P.roots.toFinset.finite_toSet).subset hsub
        have hall_fin : (⋃ ab ∈ (pairs : Set (V × V)),
            {t : ℝ | orient (pos ab.1) (pos ab.2) (curve t) = 0}).Finite :=
          pairs.finite_toSet.biUnion hfin_bad
        have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
        obtain ⟨t, ht_mem, ht_good⟩ := (hinf.sdiff hall_fin).nonempty
        refine ⟨curve t, ?_, ?_⟩
        · unfold distSq2 normSq2 sub2 curve
          have ht0 : 0 < t := ht_mem.1; have ht1 : t < 1 := ht_mem.2
          have ht_sq : t ^ 2 < 1 := by nlinarith
          have ht_4 : t ^ 4 < 1 := by nlinarith
          have hcalc : ((pos v₀).1 + r * t - (pos v₀).1) ^ 2 +
              ((pos v₀).2 + r * t ^ 2 - (pos v₀).2) ^ 2 = r ^ 2 * (t ^ 2 + t ^ 4) := by ring
          rw [hcalc, hr_sq]; nlinarith
        · intro a b ha hb hab hzero
          apply ht_good
          refine Set.mem_biUnion (x := (a, b)) ?_ hzero
          simp [pairs, ha, hb, hab]
      obtain ⟨q, hq_close, hq_gp⟩ := hpick_q
      let pos' : V → P2 := Function.update pos v₀ q
      have hpos'_self : pos' v₀ = q := Function.update_self v₀ q pos
      have hpos'_ne : ∀ u, u ≠ v₀ → pos' u = pos u := fun u hu => Function.update_of_ne hu q pos
      have hinj' : Function.Injective pos' := by
        intro u₁ u₂ heq
        by_cases h1 : u₁ = v₀ <;> by_cases h2 : u₂ = v₀
        · rw [h1, h2]
        · rw [h1, hpos'_self, hpos'_ne u₂ h2] at heq
          have hle := hδ_vert u₂ h2
          have hsym : distSq2 (pos v₀) q = distSq2 q (pos v₀) := by unfold distSq2 normSq2 sub2; ring
          rw [← heq, hsym] at hle; linarith
        · rw [h2, hpos'_self, hpos'_ne u₁ h1] at heq
          have hle := hδ_vert u₁ h1
          have hsym : distSq2 (pos v₀) q = distSq2 q (pos v₀) := by unfold distSq2 normSq2 sub2; ring
          rw [heq, hsym] at hle; linarith
        · rw [hpos'_ne u₁ h1, hpos'_ne u₂ h2] at heq; exact hinj heq
      have hgp' : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → (a ∉ S ∨ b ∉ S ∨ c ∉ S) →
          orient (pos' a) (pos' b) (pos' c) ≠ 0 := by
        intro a b c hab hbc hac hmem
        by_cases ha : a = v₀
        · subst ha; rw [hpos'_self, hpos'_ne b hab.symm, hpos'_ne c hac.symm, orient_cycle]
          exact hq_gp b c hab.symm hac.symm hbc
        · by_cases hb : b = v₀
          · subst hb; rw [hpos'_self, hpos'_ne a ha, hpos'_ne c hbc.symm, orient_cycle2]
            exact hq_gp c a hbc.symm ha hac.symm
          · by_cases hc : c = v₀
            · subst hc; rw [hpos'_self, hpos'_ne a ha, hpos'_ne b hb]; exact hq_gp a b ha hb hab
            · rw [hpos'_ne a ha, hpos'_ne b hb, hpos'_ne c hc]
              have hmem' : a ∉ insert v₀ S ∨ b ∉ insert v₀ S ∨ c ∉ insert v₀ S := by
                rcases hmem with h | h | h
                · exact Or.inl (by simp [ha, h])
                · exact Or.inr (Or.inl (by simp [hb, h]))
                · exact Or.inr (Or.inr (by simp [hc, h]))
              exact hgp a b c hab hbc hac hmem'
      have hseg_shift : ∀ (v₁ : V) (p : P2), p ∈ closedSeg q (pos v₁) →
          ∃ p₀ ∈ closedSeg (pos v₀) (pos v₁), distSq2 p p₀ < δ / 4 := by
        intro v₁ p hp
        rcases hp with ⟨t, ht0, ht1, rfl⟩
        refine ⟨((1 - t) * (pos v₀).1 + t * (pos v₁).1, (1 - t) * (pos v₀).2 + t * (pos v₁).2),
          ⟨t, ht0, ht1, rfl⟩, ?_⟩
        have hcalc : distSq2 ((1 - t) * q.1 + t * (pos v₁).1, (1 - t) * q.2 + t * (pos v₁).2)
            ((1 - t) * (pos v₀).1 + t * (pos v₁).1, (1 - t) * (pos v₀).2 + t * (pos v₁).2) =
            (1 - t) ^ 2 * distSq2 q (pos v₀) := by unfold distSq2 normSq2 sub2; ring
        rw [hcalc]
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hnn : 0 ≤ distSq2 q (pos v₀) := distSq2_nonneg _ _
        nlinarith
      have hnv' : ∀ u v w : V, G.Adj u v → pos' w ∉ openSeg (pos' u) (pos' v) := by
        intro u v w huv hw
        have huv_ne : u ≠ v := huv.ne
        have hwu : w ≠ u := fun h =>
          (ne_endpoints_of_mem_openSeg (fun h' => huv_ne (hinj' h')) hw).1 (congrArg pos' h)
        have hwv : w ≠ v := fun h =>
          (ne_endpoints_of_mem_openSeg (fun h' => huv_ne (hinj' h')) hw).2 (congrArg pos' h)
        by_cases h_any : u = v₀ ∨ v = v₀ ∨ w = v₀
        · have hne0 : orient (pos' u) (pos' v) (pos' w) ≠ 0 := by
            rcases h_any with rfl | rfl | rfl
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inl hv₀)
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inr (Or.inl hv₀))
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inr (Or.inr hv₀))
          exact hne0 (orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg _ _ hw))
        · push Not at h_any
          rw [hpos'_ne u h_any.1, hpos'_ne v h_any.2.1, hpos'_ne w h_any.2.2] at hw
          exact hnv u v w huv hw
      have hdisj' : ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSeg (pos' u₁) (pos' v₁)) (openSeg (pos' u₂) (pos' v₂)) := by
        intro u₁ v₁ u₂ v₂ ha1 ha2 hne_s
        by_cases h1 : u₁ = u₂
        · subst h1
          have hv_ne : v₁ ≠ v₂ := fun h => hne_s (by rw [h])
          by_cases h_any : u₁ = v₀ ∨ v₁ = v₀ ∨ v₂ = v₀
          · apply openSeg_disjoint_shared
            rcases h_any with rfl | rfl | rfl
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inl hv₀)
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inr (Or.inl hv₀))
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inr (Or.inr hv₀))
          · push Not at h_any
            rw [hpos'_ne u₁ h_any.1, hpos'_ne v₁ h_any.2.1, hpos'_ne v₂ h_any.2.2]
            exact hdisj u₁ v₁ u₁ v₂ ha1 ha2 hne_s
        · by_cases h2 : u₁ = v₂
          · subst h2; rw [openSeg_symm (pos' u₂) (pos' u₁)]
            have hv_ne : v₁ ≠ u₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
            by_cases h_any : u₁ = v₀ ∨ v₁ = v₀ ∨ u₂ = v₀
            · apply openSeg_disjoint_shared
              rcases h_any with rfl | rfl | rfl
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inl hv₀)
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inr (Or.inl hv₀))
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inr (Or.inr hv₀))
            · push Not at h_any
              rw [hpos'_ne u₁ h_any.1, hpos'_ne v₁ h_any.2.1, hpos'_ne u₂ h_any.2.2,
                openSeg_symm (pos u₁) (pos u₂)]
              exact hdisj u₁ v₁ u₂ u₁ ha1 ha2 hne_s
          · by_cases h3 : v₁ = u₂
            · subst h3; rw [openSeg_symm (pos' u₁) (pos' v₁)]
              have hv_ne : u₁ ≠ v₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
              by_cases h_any : v₁ = v₀ ∨ u₁ = v₀ ∨ v₂ = v₀
              · apply openSeg_disjoint_shared
                rcases h_any with rfl | rfl | rfl
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inl hv₀)
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inr (Or.inl hv₀))
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inr (Or.inr hv₀))
              · push Not at h_any
                rw [hpos'_ne v₁ h_any.1, hpos'_ne u₁ h_any.2.1, hpos'_ne v₂ h_any.2.2,
                  openSeg_symm (pos v₁) (pos u₁)]
                exact hdisj u₁ v₁ v₁ v₂ ha1 ha2 hne_s
            · by_cases h4 : v₁ = v₂
              · subst h4
                rw [openSeg_symm (pos' u₁) (pos' v₁), openSeg_symm (pos' u₂) (pos' v₁)]
                by_cases h_any : v₁ = v₀ ∨ u₁ = v₀ ∨ u₂ = v₀
                · apply openSeg_disjoint_shared
                  rcases h_any with rfl | rfl | rfl
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inl hv₀)
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inr (Or.inl hv₀))
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inr (Or.inr hv₀))
                · push Not at h_any
                  rw [hpos'_ne v₁ h_any.1, hpos'_ne u₁ h_any.2.1, hpos'_ne u₂ h_any.2.2,
                    openSeg_symm (pos v₁) (pos u₁), openSeg_symm (pos v₁) (pos u₂)]
                  exact hdisj u₁ v₁ u₂ v₁ ha1 ha2 hne_s
              · have dis_case : ∀ (a b c d : V), G.Adj a b → G.Adj c d →
                    a = v₀ → c ≠ v₀ → d ≠ v₀ → b ≠ c → b ≠ d →
                    Disjoint (openSeg (pos' a) (pos' b)) (openSeg (pos' c) (pos' d)) := by
                  intro a b c d hab hcd ha hc hd hbc hbd
                  subst ha
                  rw [hpos'_self, hpos'_ne b hab.ne.symm, hpos'_ne c hc, hpos'_ne d hd, Set.disjoint_left]
                  intro p hp1 hp2
                  obtain ⟨p₀, hp₀, hclose⟩ := hseg_shift b p (openSeg_subset_closedSeg _ _ hp1)
                  have hfar := hδ_edge b c d hab hcd hc.symm hd.symm hbc hbd p₀ hp₀ p
                    (openSeg_subset_closedSeg _ _ hp2)
                  have hsym : distSq2 p p₀ = distSq2 p₀ p := by unfold distSq2 normSq2 sub2; ring
                  linarith
                by_cases hu1 : u₁ = v₀
                · exact dis_case u₁ v₁ u₂ v₂ ha1 ha2 hu1 (by rw [← hu1]; exact Ne.symm h1)
                    (by rw [← hu1]; exact Ne.symm h2) h3 h4
                · by_cases hv1 : v₁ = v₀
                  · rw [openSeg_symm (pos' u₁) (pos' v₁)]
                    exact dis_case v₁ u₁ u₂ v₂ ha1.symm ha2 hv1 (by rw [← hv1]; exact Ne.symm h3)
                      (by rw [← hv1]; exact Ne.symm h4) h1 h2
                  · by_cases hu2 : u₂ = v₀
                    · exact (dis_case u₂ v₂ u₁ v₁ ha2 ha1 hu2 hu1 hv1 (Ne.symm h2) (Ne.symm h4)).symm
                    · by_cases hv2 : v₂ = v₀
                      · rw [openSeg_symm (pos' u₂) (pos' v₂)]
                        exact (dis_case v₂ u₂ u₁ v₁ ha2.symm ha1 hv2 hu1 hv1 (Ne.symm h1) (Ne.symm h3)).symm
                      · rw [hpos'_ne u₁ hu1, hpos'_ne v₁ hv1, hpos'_ne u₂ hu2, hpos'_ne v₂ hv2]
                        exact hdisj u₁ v₁ u₂ v₂ ha1 ha2 hne_s
      -- Check strict orientation preservation under `pos → pos'`!
      have hori_step : ∀ a b c : V, 0 < orient (pos a) (pos b) (pos c) →
          0 < orient (pos' a) (pos' b) (pos' c) := by
        have hbase : ∀ a b : V, 0 < orient (pos a) (pos b) (pos v₀) →
            0 < orient (pos a) (pos b) q := by
          intro a b hor
          have hδb := hδ_ori a b hor
          have hden : 0 < distSq2 (pos a) (pos b) + 1 := by linarith [distSq2_nonneg (pos a) (pos b)]
          have hcs : (orient (pos a) (pos b) q - orient (pos a) (pos b) (pos v₀)) ^ 2 ≤
              distSq2 (pos a) (pos b) * distSq2 q (pos v₀) := by
            have hid : distSq2 (pos a) (pos b) * distSq2 q (pos v₀) -
                (orient (pos a) (pos b) q - orient (pos a) (pos b) (pos v₀)) ^ 2 =
                (((pos b).1 - (pos a).1) * (q.1 - (pos v₀).1) +
                 ((pos b).2 - (pos a).2) * (q.2 - (pos v₀).2)) ^ 2 := by
              unfold distSq2 normSq2 orient cross2 sub2; ring
            linarith [sq_nonneg (((pos b).1 - (pos a).1) * (q.1 - (pos v₀).1) +
              ((pos b).2 - (pos a).2) * (q.2 - (pos v₀).2))]
          have hlt : distSq2 (pos a) (pos b) * distSq2 q (pos v₀) <
              (orient (pos a) (pos b) (pos v₀)) ^ 2 / 4 := by
            have h1 : δ * (distSq2 (pos a) (pos b) + 1) ≤ (orient (pos a) (pos b) (pos v₀)) ^ 2 :=
              (le_div_iff₀ hden).mp hδb
            have hnn := distSq2_nonneg (pos a) (pos b)
            nlinarith
          nlinarith
        intro a b c hor
        have hab : a ≠ b := by
          intro h; rw [h] at hor
          have h0 : orient (pos b) (pos b) (pos c) = 0 := by unfold orient cross2 sub2; ring
          linarith
        have hbc : b ≠ c := fun h => by rw [h, orient_self_right] at hor; linarith
        have hac : a ≠ c := fun h => by rw [h, orient_self_ends] at hor; linarith
        by_cases hc : c = v₀
        · subst hc; rw [hpos'_self, hpos'_ne a hac, hpos'_ne b hbc]; exact hbase a b hor
        · by_cases ha : a = v₀
          · subst ha; rw [hpos'_self, hpos'_ne b hab.symm, hpos'_ne c hac.symm, orient_cycle]
            exact hbase b c (by rwa [← orient_cycle])
          · by_cases hb : b = v₀
            · subst hb; rw [hpos'_self, hpos'_ne a ha, hpos'_ne c hbc.symm, orient_cycle2]
              exact hbase c a (by rwa [← orient_cycle2])
            · rw [hpos'_ne a ha, hpos'_ne b hb, hpos'_ne c hc]; exact hor
      obtain ⟨pos'', hinj'', hnv'', hdisj'', hgp'', hori''⟩ := ih pos' hinj' hnv' hdisj' hgp'
      exact ⟨pos'', hinj'', hnv'', hdisj'', hgp'', fun a b c h => hori'' a b c (hori_step a b c h)⟩
  obtain ⟨pos', hinj', hnv', hdisj', hgp', hori'⟩ :=
    step Finset.univ Subtype.val Subtype.val_injective hG.no_vert_on_edge hG.disjoint_edges
      (fun a _ _ _ _ _ h => by simp at h)
  let V' : Finset P2 := Finset.univ.image pos'
  let e : V ≃ V' :=
    { toFun := fun v => ⟨pos' v, Finset.mem_image_of_mem pos' (Finset.mem_univ v)⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun v => hinj' (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem pos' (Finset.mem_univ v)))).2
      right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  refine ⟨V', e, ?_, ?_, fun u v w h => hori' u v w h⟩
  · intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨va, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨vb, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨vc, _, rfl⟩
    exact hgp' va vb vc (fun h => hab (congrArg pos' h)) (fun h => hbc (congrArg pos' h))
      (fun h => hac (congrArg pos' h))
  · constructor
    · intro u v w huv
      rcases huv with ⟨_, u0, v0, hadj, rfl, rfl⟩
      have hwu : (w : P2) = pos' (e.symm w) := (congrArg Subtype.val (e.apply_symm_apply w)).symm
      rw [hwu]; exact hnv' u0 v0 (e.symm w) hadj
    · intro u₁ v₁ u₂ v₂ ha1 ha2 hne_s
      rcases ha1 with ⟨_, a1, b1, h1, rfl, rfl⟩
      rcases ha2 with ⟨_, a2, b2, h2, rfl, rfl⟩
      exact hdisj' a1 b1 a2 b2 h1 h2 (fun heq => hne_s (congrArg (Sym2.map e) heq))

/-! ### Canonical planar rotation system of `MaxStraightPlanar` & any `StraightPlanar` -/

/-- Isomorphic rotation systems have the same `IsPlanar` property. -/
lemma rotSys_isPlanar_of_iso {V₁ D₁ V₂ D₂ : Type*}
    [Fintype V₁] [Fintype D₁] [DecidableEq V₁] [DecidableEq D₁]
    [Fintype V₂] [Fintype D₂] [DecidableEq V₂] [DecidableEq D₂]
    (R₁ : RotSys V₁ D₁) (R₂ : RotSys V₂ D₂)
    (eV : V₁ ≃ V₂) (eD : D₁ ≃ D₂)
    (hsrc : ∀ d, R₂.src (eD d) = eV (R₁.src d))
    (hα : ∀ d, R₂.α (eD d) = eD (R₁.α d))
    (hσ : ∀ d, R₂.σ (eD d) = eD (R₁.σ d)) :
    R₁.IsPlanar ↔ R₂.IsPlanar := by
  classical
  have hV_eq : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr eV
  have hD_eq : Fintype.card D₁ = Fintype.card D₂ := Fintype.card_congr eD
  have hphi : ∀ d, R₂.phi (eD d) = eD (R₁.phi d) := by
    intro d
    change R₂.σ.symm (R₂.α (eD d)) = eD (R₁.σ.symm (R₁.α d))
    rw [hα]; apply R₂.σ.injective
    rw [Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply]
  have hiter_phi : ∀ (m : ℕ) (d : D₁), R₂.phi^[m] (eD d) = eD (R₁.phi^[m] d) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro d; rw [Function.iterate_succ_apply' R₂.phi, Function.iterate_succ_apply' R₁.phi, ih, hphi]
  have hcyc_eq : numCycles R₁.phi = numCycles R₂.phi := by
    unfold numCycles
    refine Finset.card_bij (fun C _ => C.image eD) ?_ ?_ ?_
    · intro C hC; rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
      have himg : (orbitFinset R₁.phi d).image eD = orbitFinset R₂.phi (eD d) := by
        ext z; simp only [Finset.mem_image, mem_orbitFinset_iff]
        constructor
        · rintro ⟨w, ⟨m, rfl⟩, rfl⟩; exact ⟨m, hiter_phi m d⟩
        · rintro ⟨m, rfl⟩; exact ⟨R₁.phi^[m] d, ⟨m, rfl⟩, (hiter_phi m d).symm⟩
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eD d))
    · intro C₁ _ C₂ _ heq; ext d
      have : eD d ∈ C₁.image eD ↔ eD d ∈ C₂.image eD := by rw [heq]
      simpa [eD.injective.eq_iff] using this
    · intro C hC; rcases Finset.mem_image.mp hC with ⟨z, _, rfl⟩
      refine ⟨orbitFinset R₁.phi (eD.symm z), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      ext w; simp only [Finset.mem_image, mem_orbitFinset_iff]
      constructor
      · rintro ⟨x, ⟨m, rfl⟩, rfl⟩; exact ⟨m, by rw [← hiter_phi m, eD.apply_symm_apply]⟩
      · rintro ⟨m, rfl⟩; exact ⟨R₁.phi^[m] (eD.symm z), ⟨m, rfl⟩, by rw [← hiter_phi m, eD.apply_symm_apply]⟩
  have hiso_eq : R₁.numIso = R₂.numIso := by
    unfold RotSys.numIso
    refine Finset.card_bij (fun v _ => eV v) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro d hd; exact hv (eD.symm d) (eV.injective (by rw [← hsrc, eD.apply_symm_apply, hd]))
    · intro v₁ _ v₂ _ h; exact eV.injective h
    · intro v₂ hv₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₂
      refine ⟨eV.symm v₂, ?_, eV.apply_symm_apply v₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hd; exact hv₂ (eD d) (by rw [hsrc, hd, eV.apply_symm_apply])
  have hreach_iff : ∀ u v : V₁, R₁.reach u v ↔ R₂.reach (eV u) (eV v) := by
    intro u v; constructor
    · intro h; induction h with
      | refl => exact R₂.reach_refl _
      | tail _ hs ih =>
        rcases hs with ⟨d, rfl, rfl⟩
        exact R₂.reach_trans ih (Relation.ReflTransGen.single ⟨eD d, hsrc d, by rw [hα, hsrc]⟩)
    · intro h
      have hlift : ∀ a b : V₂, R₂.reach a b → R₁.reach (eV.symm a) (eV.symm b) := by
        intro a b hab; induction hab with
        | refl => exact R₁.reach_refl _
        | tail _ hs ih =>
          rcases hs with ⟨d, rfl, rfl⟩
          refine R₁.reach_trans ih (Relation.ReflTransGen.single ⟨eD.symm d, ?_, ?_⟩)
          · apply eV.injective; rw [eV.apply_symm_apply, ← hsrc, eD.apply_symm_apply]
          · apply eV.injective; rw [eV.apply_symm_apply, ← hsrc, ← hα, eD.apply_symm_apply]
      simpa [eV.symm_apply_apply] using hlift (eV u) (eV v) h
  have hcomp_eq : R₁.numComp = R₂.numComp := by
    unfold RotSys.numComp
    refine Finset.card_bij (fun C _ => C.image eV) ?_ ?_ ?_
    · intro C hC; rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
      have himg : (R₁.compFinset u).image eV = R₂.compFinset (eV u) := by
        ext v₂; simp only [Finset.mem_image, R₁.mem_compFinset, R₂.mem_compFinset]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact (hreach_iff u w).mp hw
        · intro hv; exact ⟨eV.symm v₂, (hreach_iff u (eV.symm v₂)).mpr (by simpa using hv), eV.apply_symm_apply v₂⟩
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eV u))
    · intro C₁ _ C₂ _ heq; ext u
      have : eV u ∈ C₁.image eV ↔ eV u ∈ C₂.image eV := by rw [heq]
      simpa [eV.injective.eq_iff] using this
    · intro C hC; rcases Finset.mem_image.mp hC with ⟨u₂, _, rfl⟩
      refine ⟨R₁.compFinset (eV.symm u₂), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      ext v₂; simp only [Finset.mem_image, R₁.mem_compFinset, R₂.mem_compFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using (hreach_iff (eV.symm u₂) w).mp hw
      · intro hv; exact ⟨eV.symm v₂, (hreach_iff (eV.symm u₂) (eV.symm v₂)).mpr (by simpa using hv), eV.apply_symm_apply v₂⟩
  unfold RotSys.IsPlanar RotSys.eulerChar
  rw [hV_eq, hD_eq, hcyc_eq, hiso_eq, hcomp_eq]

lemma cyclicNext_congr {s₁ s₂ : Finset ℝ} (hs : s₁ = s₂) {r₁ r₂ : ℝ} (hr : r₁ = r₂)
    (h1 : r₁ ∈ s₁) (h2 : r₂ ∈ s₂) :
    (cyclicNext s₁ ⟨r₁, h1⟩).1 = (cyclicNext s₂ ⟨r₂, h2⟩).1 := by
  subst hs; subst hr; rfl

open Classical in
/-- Set of polar angles of `G`-neighbors of `u` (independent of `DecidableRel`). -/
noncomputable def polarAngSet {V : Finset P2} (G : SimpleGraph V) (u : V) : Finset ℝ :=
  (Finset.univ.filter (fun v : V => G.Adj u v)).image (fun v : V => polarAngle (sub2 v u))

lemma mem_polarAngSet_of_adj {V : Finset P2} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    polarAngle (sub2 v u) ∈ polarAngSet G u := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)

lemma mem_polarAngSet_iff {V : Finset P2} {G : SimpleGraph V} {u : V} {r : ℝ} :
    r ∈ polarAngSet G u ↔ ∃ v : V, G.Adj u v ∧ polarAngle (sub2 v u) = r := by
  classical
  unfold polarAngSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical polar-angle rotation system of a straight-line graph in general position
(using `cyclicPerm` on neighbor polar angles at each vertex). -/
noncomputable def polarRotSys {V : Finset P2} (hgp : InGeneralPosition V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    RotSys V {p : V × V // G.Adj p.1 p.2} := by
  let nbrEquiv : ∀ u : V, {v : V // G.Adj u v} ≃ {r : ℝ // r ∈ polarAngSet G u} := fun u =>
    { toFun := fun v => ⟨polarAngle (sub2 v.1 u), mem_polarAngSet_of_adj v.2⟩
      invFun := fun r =>
        ⟨(mem_polarAngSet_iff.mp r.2).choose, (mem_polarAngSet_iff.mp r.2).choose_spec.1⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hsp := (mem_polarAngSet_iff.mp (mem_polarAngSet_of_adj v.2)).choose_spec
        exact polarAngle_sub2_inj hgp hsp.1.ne.symm v.2.ne.symm hsp.2
      right_inv := fun r => Subtype.ext (mem_polarAngSet_iff.mp r.2).choose_spec.2 }
  let σStep : ∀ u : V, Equiv.Perm {v : V // G.Adj u v} := fun u =>
    (nbrEquiv u).trans ((cyclicPerm (polarAngSet G u)).trans (nbrEquiv u).symm)
  exact
    { src := fun d => d.1.1
      α :=
        { toFun := fun d => ⟨(d.1.2, d.1.1), d.2.symm⟩
          invFun := fun d => ⟨(d.1.2, d.1.1), d.2.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      α_invol := fun _ => rfl
      α_ne := fun d h => d.2.ne (congrArg (fun z => z.1.1) h).symm
      σ :=
        { toFun := fun d => ⟨(d.1.1, (σStep d.1.1 ⟨d.1.2, d.2⟩).1), (σStep d.1.1 ⟨d.1.2, d.2⟩).2⟩
          invFun := fun d => ⟨(d.1.1, ((σStep d.1.1).symm ⟨d.1.2, d.2⟩).1), ((σStep d.1.1).symm ⟨d.1.2, d.2⟩).2⟩
          left_inv := fun d => by
            apply Subtype.ext; apply Prod.ext; rfl
            exact congrArg Subtype.val ((σStep d.1.1).symm_apply_apply ⟨d.1.2, d.2⟩)
          right_inv := fun d => by
            apply Subtype.ext; apply Prod.ext; rfl
            exact congrArg Subtype.val ((σStep d.1.1).apply_symm_apply ⟨d.1.2, d.2⟩) }
      σ_src := fun _ => rfl
      σ_trans := fun d₁ d₂ hsrc => by
        rcases d₁ with ⟨⟨u, v₁⟩, h1⟩; rcases d₂ with ⟨⟨u₂, v₂⟩, h2⟩
        dsimp at hsrc; subst hsrc
        obtain ⟨k, hk⟩ := cyclicPerm_trans (polarAngSet G u) (nbrEquiv u ⟨v₁, h1⟩) (nbrEquiv u ⟨v₂, h2⟩)
        have hstep_iter : ∀ m : ℕ,
            (⟨(u, ((σStep u)^[m] ⟨v₁, h1⟩).1), ((σStep u)^[m] ⟨v₁, h1⟩).2⟩ : {p : V × V // G.Adj p.1 p.2}) =
            ({ toFun := fun d => ⟨(d.1.1, (σStep d.1.1 ⟨d.1.2, d.2⟩).1), (σStep d.1.1 ⟨d.1.2, d.2⟩).2⟩
               invFun := fun d => ⟨(d.1.1, ((σStep d.1.1).symm ⟨d.1.2, d.2⟩).1), ((σStep d.1.1).symm ⟨d.1.2, d.2⟩).2⟩
               left_inv := fun d => by
                 apply Subtype.ext; apply Prod.ext; rfl
                 exact congrArg Subtype.val ((σStep d.1.1).symm_apply_apply ⟨d.1.2, d.2⟩)
               right_inv := fun d => by
                 apply Subtype.ext; apply Prod.ext; rfl
                 exact congrArg Subtype.val ((σStep d.1.1).apply_symm_apply ⟨d.1.2, d.2⟩) } : Equiv.Perm _)^[m]
              ⟨(u, v₁), h1⟩ := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply' (σStep u), Function.iterate_succ_apply', ← ih]
            rfl
        have hconj : ∀ m : ℕ, nbrEquiv u ((σStep u)^[m] ⟨v₁, h1⟩) =
            (cyclicPerm (polarAngSet G u))^[m] (nbrEquiv u ⟨v₁, h1⟩) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply' (σStep u), Function.iterate_succ_apply' (cyclicPerm _), ← ih]
            simp [σStep]
        have heq_v : (σStep u)^[k] ⟨v₁, h1⟩ = ⟨v₂, h2⟩ := (nbrEquiv u).injective ((hconj k).trans hk)
        refine ⟨k, (hstep_iter k).symm.trans ?_⟩
        exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val heq_v)) }

/-- Polar angle characterizing `(polarRotSys hgp G).σ`! -/
lemma polarRotSys_σ_angle {V : Finset P2} (hgp : InGeneralPosition V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : {p : V × V // G.Adj p.1 p.2}) :
    polarAngle (sub2 ((polarRotSys hgp G).σ d).1.2 d.1.1) =
      (cyclicNext (polarAngSet G d.1.1) ⟨polarAngle (sub2 d.1.2 d.1.1), mem_polarAngSet_of_adj d.2⟩).1 := by
  dsimp [polarRotSys]
  exact (mem_polarAngSet_iff.mp (cyclicNext (polarAngSet G d.1.1)
    ⟨polarAngle (sub2 d.1.2 d.1.1), mem_polarAngSet_of_adj d.2⟩).2).choose_spec.2

/-- Polar angle characterizing `(polarRotSys hgp G).σ.symm`! -/
lemma polarRotSys_σ_symm_angle {V : Finset P2} (hgp : InGeneralPosition V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : {p : V × V // G.Adj p.1 p.2}) :
    polarAngle (sub2 ((polarRotSys hgp G).σ.symm d).1.2 d.1.1) =
      (cyclicPrev (polarAngSet G d.1.1) ⟨polarAngle (sub2 d.1.2 d.1.1), mem_polarAngSet_of_adj d.2⟩).1 := by
  dsimp [polarRotSys]
  exact (mem_polarAngSet_iff.mp (cyclicPrev (polarAngSet G d.1.1)
    ⟨polarAngle (sub2 d.1.2 d.1.1), mem_polarAngSet_of_adj d.2⟩).2).choose_spec.2

/-- **Euler Formula for `MaxStraightPlanar` Rotation Systems:**
For any `MaxStraightPlanar V G` on `≥ 3` vertices in general position, `polarRotSys hgp G`
is connected (`numComp = 1`) and has `eulerChar = 2`, hence `IsPlanar`! -/
theorem polarRotSys_maxStraightPlanar_planar {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : MaxStraightPlanar V G) (hV : 3 ≤ V.card) :
    (polarRotSys hgp G).IsPlanar := by
  classical
  set R := polarRotSys hgp G
  obtain ⟨hH3, hNext, hPrev, hNP, hsingle_hull, _⟩ := hull_cycle_and_angle_sum hgp hG hV
  obtain ⟨_, hE_eq, hT_eq⟩ := maxStraightPlanar_euler hgp hG hV
  -- Step 1: Classify `R.phi d` for EVERY dart `d = (u, v)`!
  -- `R.phi (u, v) = R.σ.symm (v, u) = (v, w)` where `polarAngle (w - v) = cyclicPrev S_v (polarAngle (u - v))`!
  have hphi_class : ∀ d : {p : V × V // G.Adj p.1 p.2},
      let u := d.1.1; let v := d.1.2; let w := (R.phi d).1.2
      (R.phi d).1.1 = v ∧
      ((IsHullEdge V v u ∧ u = hNext v ∧ w = hPrev v) ∨
       (¬ IsHullEdge V v u ∧ (u, v, w) ∈ emptyTriSet V G)) := by
    intro d
    rcases d with ⟨⟨u, v⟩, huv⟩
    set d' := R.phi ⟨(u, v), huv⟩
    have hd'_src : d'.1.1 = v := rfl
    set w := d'.1.2
    have hvw : G.Adj v w := hd'_src ▸ d'.2
    have hwu : w ≠ u := by
      intro heq
      -- `R.σ.symm (v, u) = (v, u)` contradicts `2 ≤ deg v`!
      have hdeg2 := vertex_deg_ge_two hgp hG hV v
      have hfix : R.σ ⟨(v, u), huv.symm⟩ = ⟨(v, u), huv.symm⟩ := by
        have h1 : R.σ.symm ⟨(v, u), huv.symm⟩ = ⟨(v, u), huv.symm⟩ :=
          Subtype.ext (Prod.ext hd'_src heq)
        exact (R.σ.symm_apply_eq.mp h1).symm
      have hsub : (G.neighborFinset v) ⊆ {u} := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        obtain ⟨k, hk⟩ := R.σ_trans ⟨(v, u), huv.symm⟩ ⟨(v, z), hz⟩ rfl
        have hiter : ∀ m : ℕ, R.σ^[m] ⟨(v, u), huv.symm⟩ = ⟨(v, u), huv.symm⟩ := by
          intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
        rw [hiter k] at hk
        exact Finset.mem_singleton.mpr (congrArg (fun q => q.1.2) hk.symm)
      have := Finset.card_le_card hsub
      have hcard_eq : (G.neighborFinset v).card = (Finset.univ.filter (fun z : V => G.Adj v z)).card := by
        congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
      rw [hcard_eq, Finset.card_singleton] at this
      omega
    refine ⟨hd'_src, ?_⟩
    -- Key angle property of `(w, u)` at `v`: `polarAngle (u - v) = cyclicNext S_v (polarAngle (w - v))`!
    set S_v : Finset ℝ := polarAngSet G v
    have hθ_u_mem : polarAngle (sub2 u v) ∈ S_v := mem_polarAngSet_of_adj huv.symm
    have hθ_w_mem : polarAngle (sub2 w v) ∈ S_v := mem_polarAngSet_of_adj hvw
    have hθ_prev : polarAngle (sub2 w v) = (cyclicPrev S_v ⟨polarAngle (sub2 u v), hθ_u_mem⟩).1 :=
      polarRotSys_σ_symm_angle hgp G ⟨(v, u), huv.symm⟩
    have hθ_next : polarAngle (sub2 u v) = (cyclicNext S_v ⟨polarAngle (sub2 w v), hθ_w_mem⟩).1 := by
      have hinv := (cyclicPerm S_v).apply_symm_apply ⟨polarAngle (sub2 u v), hθ_u_mem⟩
      have heq_sub : (⟨polarAngle (sub2 w v), hθ_w_mem⟩ : {r // r ∈ S_v}) =
          cyclicPrev S_v ⟨polarAngle (sub2 u v), hθ_u_mem⟩ := Subtype.ext hθ_prev
      rw [heq_sub]; exact (congrArg Subtype.val hinv).symm
    -- Helper: for ANY neighbor `z` of `v`, `polarAngle (z - v)` is NOT strictly between `w` and `u` in CCW order!
    have hno_between_ang : ∀ z : V, G.Adj v z →
        (polarAngle (sub2 w v) < polarAngle (sub2 u v) →
          ¬ (polarAngle (sub2 w v) < polarAngle (sub2 z v) ∧ polarAngle (sub2 z v) < polarAngle (sub2 u v))) ∧
        (¬ (polarAngle (sub2 w v) < polarAngle (sub2 u v)) →
          ¬ (polarAngle (sub2 w v) < polarAngle (sub2 z v)) ∧ ¬ (polarAngle (sub2 z v) < polarAngle (sub2 u v))) := by
      intro z hz
      have hzm : polarAngle (sub2 z v) ∈ S_v := mem_polarAngSet_of_adj hz
      constructor
      · intro hlt ⟨h1, h2⟩
        have hne : (S_v.filter (fun y => polarAngle (sub2 w v) < y)).Nonempty :=
          ⟨polarAngle (sub2 z v), Finset.mem_filter.mpr ⟨hzm, h1⟩⟩
        have hle := (cyclicNext_spec_gt (x := ⟨polarAngle (sub2 w v), hθ_w_mem⟩) hne).2 _ hzm h1
        rw [← hθ_next] at hle; linarith
      · intro hnot
        have hno : ¬ (S_v.filter (fun y => polarAngle (sub2 w v) < y)).Nonempty := by
          intro hne; have hgt := (cyclicNext_spec_gt (x := ⟨polarAngle (sub2 w v), hθ_w_mem⟩) hne).1
          rw [← hθ_next] at hgt; exact hnot hgt
        have ⟨hmax, hmin⟩ := cyclicNext_spec_wrap (x := ⟨polarAngle (sub2 w v), hθ_w_mem⟩) hno
        rw [← hθ_next] at hmin
        exact ⟨not_lt.mpr (hmax _ hzm), not_lt.mpr (hmin _ hzm)⟩
    have hor_ne : orient v w u ≠ 0 :=
      hgp v v.2 w w.2 u u.2 (Subtype.coe_ne_coe.mpr hvw.ne)
        (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr huv.ne.symm)
    rcases lt_or_gt_of_ne hor_ne with hneg | hpos
    · -- `orient v w u < 0` ⇒ reflex gap `> π` between `w` and `u`, so `IsHullEdge V v u` (`u = hNext v, w = hPrev v`)!
      left
      -- Gap from `w` to `u` is `> π`:
      have hgap_gt_pi : Real.pi < (if polarAngle (sub2 w v) < polarAngle (sub2 u v)
          then polarAngle (sub2 u v) - polarAngle (sub2 w v)
          else polarAngle (sub2 u v) - polarAngle (sub2 w v) + 2 * Real.pi) := by
        have hsw : 0 < cross2 (sub2 u v) (sub2 w v) := by
          change 0 < orient v u w; rw [orient_swap]; linarith
        have hccw := ccwAngle_eq_polarAngle_sub hsw
        have hlt_pi := (ccwAngle_pos_lt_pi hsw).2
        have hne_θ : polarAngle (sub2 w v) ≠ polarAngle (sub2 u v) := fun heq =>
          hwu (polarAngle_sub2_inj hgp hvw.ne.symm huv.ne heq)
        by_cases hlt : polarAngle (sub2 w v) < polarAngle (sub2 u v)
        · have hnot : ¬ (polarAngle (sub2 u v) < polarAngle (sub2 w v)) := not_lt.mpr (le_of_lt hlt)
          simp only [hlt, ↓reduceIte]; simp only [hnot, ↓reduceIte] at hccw; linarith
        · have hlt' : polarAngle (sub2 u v) < polarAngle (sub2 w v) := lt_of_le_of_ne (le_of_not_gt hlt) hne_θ.symm
          simp only [hlt, ↓reduceIte]; simp only [hlt', ↓reduceIte] at hccw; linarith
      have hgap_le_ccw : ∀ z : V, G.Adj v z → 0 < orient v w z →
          (if polarAngle (sub2 w v) < polarAngle (sub2 u v)
            then polarAngle (sub2 u v) - polarAngle (sub2 w v)
            else polarAngle (sub2 u v) - polarAngle (sub2 w v) + 2 * Real.pi) ≤
          ccwAngle (sub2 w v) (sub2 z v) := by
        intro z hz hzo
        rw [ccwAngle_eq_polarAngle_sub hzo]
        have ⟨hb1, hb2⟩ := hno_between_ang z hz
        by_cases hlt : polarAngle (sub2 w v) < polarAngle (sub2 u v)
        · simp only [hlt, ↓reduceIte]
          split_ifs with h1
          · by_contra hlt2; push Not at hlt2; exact hb1 hlt ⟨h1, by linarith⟩
          · linarith [polarAngle_range (sub2 u v), polarAngle_range (sub2 z v)]
        · simp only [hlt, ↓reduceIte]
          have ⟨hn1, hn2⟩ := hb2 hlt
          simp only [hn1, ↓reduceIte]; linarith [not_lt.mp hn2]
      have hgap_le_ccw_r : ∀ z : V, G.Adj v z → 0 < orient v z u →
          (if polarAngle (sub2 w v) < polarAngle (sub2 u v)
            then polarAngle (sub2 u v) - polarAngle (sub2 w v)
            else polarAngle (sub2 u v) - polarAngle (sub2 w v) + 2 * Real.pi) ≤
          ccwAngle (sub2 z v) (sub2 u v) := by
        intro z hz hzo
        rw [ccwAngle_eq_polarAngle_sub hzo]
        have ⟨hb1, hb2⟩ := hno_between_ang z hz
        by_cases hlt : polarAngle (sub2 w v) < polarAngle (sub2 u v)
        · simp only [hlt, ↓reduceIte]
          split_ifs with h1
          · by_contra hlt2; push Not at hlt2; exact hb1 hlt ⟨by linarith, h1⟩
          · linarith [polarAngle_range (sub2 w v), polarAngle_range (sub2 z v)]
        · simp only [hlt, ↓reduceIte]
          have ⟨hn1, hn2⟩ := hb2 hlt
          simp only [hn2, ↓reduceIte]; linarith [not_lt.mp hn1]
      have hhin : IsHullEdge V w v := by
        refine ⟨hvw.ne.symm, fun z hzw hzv => ?_⟩
        have hne0 := hgp v v.2 w w.2 z z.2 (Subtype.coe_ne_coe.mpr hvw.ne)
          (Subtype.coe_ne_coe.mpr hzw.symm) (Subtype.coe_ne_coe.mpr hzv.symm)
        have hnot : ¬ (0 < orient v w z) := by
          intro hp
          obtain ⟨z', hz', hzo⟩ := left_neighbor_exists hgp hG ⟨z, hp⟩
          linarith [hgap_le_ccw z' hz' hzo, (ccwAngle_pos_lt_pi hzo).2]
        have hlt := lt_of_le_of_ne (le_of_not_gt hnot) hne0
        have : orient w v z = -orient v w z := by unfold orient cross2 sub2; ring
        linarith
      have hhout : IsHullEdge V v u := by
        refine ⟨huv.ne.symm, fun z hzv hzu => ?_⟩
        have hne0 := hgp v v.2 u u.2 z z.2 (Subtype.coe_ne_coe.mpr huv.ne.symm)
          (Subtype.coe_ne_coe.mpr hzu.symm) (Subtype.coe_ne_coe.mpr hzv.symm)
        have hnot : ¬ (orient v u z < 0) := by
          intro hn
          obtain ⟨z', hz', hzo⟩ := right_neighbor_exists hgp hG ⟨z, hn⟩
          have hzo' : 0 < orient v z' u := by rw [orient_swap]; linarith
          linarith [hgap_le_ccw_r z' hz' hzo', (ccwAngle_pos_lt_pi hzo').2]
        exact lt_of_le_of_ne (le_of_not_gt hnot) hne0.symm
      have hvH : v ∈ hullVerts V := by
        simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, hhout⟩
      exact ⟨hhout, (hNP v hvH).2.2.2.2.2.2.1 u hhout, (hNP v hvH).2.2.2.2.2.2.2 w hhin⟩
    · -- `0 < orient v w u` ⇒ `(u, v, w) ∈ emptyTriSet V G` and `¬ IsHullEdge V v u`!
      right
      have hu_pos : 0 < orient u v w := by rw [← orient_cycle2]; exact hpos
      have hnot_hull : ¬ IsHullEdge V v u := by
        intro hh
        have h1 := hh.2 w hvw.ne.symm hwu
        have : orient v u w = -orient v w u := by unfold orient cross2 sub2; ring
        linarith
      obtain ⟨z, hz_pos, hvz, hwz, hempty, hz_min⟩ := left_triangle_exists hgp hG hvw ⟨u, hpos⟩
      have hle1 : ccwAngle (sub2 w v) (sub2 z v) ≤ ccwAngle (sub2 w v) (sub2 u v) :=
        hz_min u huv.symm hpos
      -- Show `ccwAngle (w - v) (u - v) ≤ ccwAngle (w - v) (z - v)` since no neighbor lies strictly between `w` and `u`!
      have hle2 : ccwAngle (sub2 w v) (sub2 u v) ≤ ccwAngle (sub2 w v) (sub2 z v) := by
        rw [ccwAngle_eq_polarAngle_sub hpos, ccwAngle_eq_polarAngle_sub hz_pos]
        have ⟨hb1, hb2⟩ := hno_between_ang z hvz
        by_cases hlt : polarAngle (sub2 w v) < polarAngle (sub2 u v)
        · simp only [hlt, ↓reduceIte]
          split_ifs with h1
          · by_contra hlt2; push Not at hlt2; exact hb1 hlt ⟨h1, by linarith⟩
          · linarith [polarAngle_range (sub2 u v), polarAngle_range (sub2 z v)]
        · simp only [hlt, ↓reduceIte]
          have ⟨hn1, hn2⟩ := hb2 hlt
          simp only [hn1, ↓reduceIte]; linarith [not_lt.mp hn2]
      have hang_eq : ccwAngle (sub2 w v) (sub2 z v) = ccwAngle (sub2 w v) (sub2 u v) := le_antisymm hle1 hle2
      have hzu : z = u := by
        have h1 : sub2 w v ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt hpos)
        have h2 : sub2 z v ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hz_pos)
        have h3 : sub2 u v ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hpos)
        have hexp_eq : Complex.exp (Complex.I * (polarAngle (sub2 z v) - polarAngle (sub2 w v))) =
            Complex.exp (Complex.I * (polarAngle (sub2 u v) - polarAngle (sub2 w v))) := by
          rw [← exp_I_arg_div h1 h2, ← exp_I_arg_div h1 h3, hang_eq]
        have hexp_θ : Complex.exp (Complex.I * ↑(polarAngle (sub2 z v))) =
            Complex.exp (Complex.I * ↑(polarAngle (sub2 u v))) := by
          have hmul := congrArg (· * Complex.exp (Complex.I * ↑(polarAngle (sub2 w v)))) hexp_eq
          rw [← Complex.exp_add, ← Complex.exp_add] at hmul
          have hs1 : Complex.I * (↑(polarAngle (sub2 z v)) - ↑(polarAngle (sub2 w v))) +
              Complex.I * ↑(polarAngle (sub2 w v)) = Complex.I * ↑(polarAngle (sub2 z v)) := by ring
          have hs2 : Complex.I * (↑(polarAngle (sub2 u v)) - ↑(polarAngle (sub2 w v))) +
              Complex.I * ↑(polarAngle (sub2 w v)) = Complex.I * ↑(polarAngle (sub2 u v)) := by ring
          rwa [hs1, hs2] at hmul
        have hθ_eq := eq_of_exp_I_eq hexp_θ
          (by linarith [polarAngle_range (sub2 z v), polarAngle_range (sub2 u v)])
          (by linarith [polarAngle_range (sub2 z v), polarAngle_range (sub2 u v)])
        exact polarAngle_sub2_inj hgp hvz.ne.symm huv.ne hθ_eq
      subst hzu
      refine ⟨hnot_hull, ?_⟩
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨hu_pos, huv, hvw, hwz, fun q hq => hempty q ⟨hq.2.1, hq.2.2, hq.1⟩⟩
  -- Step 2: Count `numCycles R.phi = 2 * V.card - (hullVerts V).card - 1`!
  -- Partition `D = D_outer ∪ D_inner`:
  -- `D_outer` forms ONE single orbit of `R.phi`; `D_inner` consists of 3-cycles!
  let D_outer : Finset {p : V × V // G.Adj p.1 p.2} :=
    Finset.univ.filter (fun d => IsHullEdge V d.1.2 d.1.1)
  let D_inner : Finset {p : V × V // G.Adj p.1 p.2} :=
    Finset.univ.filter (fun d => ¬ IsHullEdge V d.1.2 d.1.1)
  have houter_closed : ∀ d ∈ D_outer, R.phi d ∈ D_outer := by
    intro d hd
    simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rcases (hphi_class d).2 with ⟨_, _, hw⟩ | ⟨hnot, _⟩
    · have hvH : d.1.2 ∈ hullVerts V := by
        simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d.1.1, hd⟩
      rw [(hphi_class d).1, hw]; exact (hNP d.1.2 hvH).2.2.2.2.2.1
    · exact absurd hd hnot
  have houter_ne : D_outer.Nonempty := by
    have hne : (hullVerts V).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨v, hv⟩
    have hh := (hNP v hv).2.2.2.2.1
    exact ⟨⟨(hNext v, v), (hull_edge_adj hG hh).symm⟩, by simp [D_outer, hh]⟩
  have houter_single : ∀ d₁ ∈ D_outer, ∀ d₂ ∈ D_outer, d₂ ∈ orbitFinset R.phi d₁ := by
    -- Along `D_outer`, `R.phi (hNext v, v) = (v, hPrev v) = (hNext (hPrev v), hPrev v)`!
    -- Since `hNext` is a single cycle on `hullVerts V`, `hPrev` is also a single cycle!
    intro d₁ hd₁ d₂ hd₂
    simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    have hv1 : d₁.1.2 ∈ hullVerts V := by
      simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d₁.1.1, hd₁⟩
    have hv2 : d₂.1.2 ∈ hullVerts V := by
      simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d₂.1.1, hd₂⟩
    have hstep_prev : ∀ d : {p : V × V // G.Adj p.1 p.2}, d ∈ D_outer →
        (R.phi d).1.2 = hPrev d.1.2 := by
      intro d hd
      simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases (hphi_class d).2 with ⟨_, _, hw⟩ | ⟨hnot, _⟩
      · exact hw
      · exact absurd hd hnot
    have hiter_prev : ∀ m : ℕ, (R.phi^[m] d₁) ∈ D_outer ∧ (R.phi^[m] d₁).1.2 = hPrev^[m] d₁.1.2 := by
      intro m; induction m with
      | zero => exact ⟨by simp [D_outer, hd₁], rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply' R.phi, Function.iterate_succ_apply' hPrev]
        exact ⟨houter_closed _ ih.1, (hstep_prev _ ih.1).trans (congrArg hPrev ih.2)⟩
    -- Since `hsingle_hull` gives `k` with `hNext^[k] d₂.1.2 = d₁.1.2`, we get `hPrev^[k] d₁.1.2 = d₂.1.2`!
    obtain ⟨k, hk⟩ := hsingle_hull d₂.1.2 hv2 d₁.1.2 hv1
    have hpk : hPrev^[k] d₁.1.2 = d₂.1.2 := by
      rw [← hk]
      have hinv : ∀ m : ℕ, ∀ x ∈ hullVerts V, hPrev^[m] (hNext^[m] x) = x := by
        intro m; induction m with
        | zero => intro x _; rfl
        | succ m ih =>
          intro x hx
          have hm : hNext^[m] x ∈ hullVerts V := by
            clear ih; induction m with
            | zero => exact hx
            | succ j ij => rw [Function.iterate_succ_apply']; exact (hNP _ ij).1
          rw [Function.iterate_succ_apply' hNext, Function.iterate_succ_apply hPrev,
            (hNP _ hm).2.2.1, ih x hx]
      exact hinv k d₂.1.2 hv2
    have hdst : R.phi^[k] d₁ = d₂ := by
      have hm_out := (hiter_prev k).1
      have hm_v : (R.phi^[k] d₁).1.2 = d₂.1.2 := (hiter_prev k).2.trans hpk
      simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at hm_out
      have hm_u : (R.phi^[k] d₁).1.1 = d₂.1.1 := by
        have h1 := (hNP d₂.1.2 hv2).2.2.2.2.2.2.1 (R.phi^[k] d₁).1.1 (hm_v ▸ hm_out)
        have h2 := (hNP d₂.1.2 hv2).2.2.2.2.2.2.1 d₂.1.1 hd₂
        exact h1.trans h2.symm
      exact Subtype.ext (Prod.ext hm_u hm_v)
    exact (mem_orbitFinset_iff R.phi d₁ d₂).mpr ⟨k, hdst⟩
  -- Every inner dart `d ∈ D_inner` lies in a 3-cycle of `R.phi` contained in `D_inner`!
  have hinner_3cycle : ∀ d ∈ D_inner, (orbitFinset R.phi d).card = 3 ∧ orbitFinset R.phi d ⊆ D_inner := by
    intro d hd
    simp only [D_inner, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have htri : (d.1.1, d.1.2, (R.phi d).1.2) ∈ emptyTriSet V G := by
      rcases (hphi_class d).2 with ⟨hh, _⟩ | ⟨_, ht⟩
      · exact absurd hh hd
      · exact ht
    set u := d.1.1; set v := d.1.2; set w := (R.phi d).1.2
    simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at htri
    rcases htri with ⟨hor, huv, hvw, hwu, hempty⟩
    -- Helper: any `(a, b, c) ∈ emptyTriSet V G` has `R.phi (a, b) = (b, c)`!
    have hstep_tri : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), (a, b, c) ∈ emptyTriSet V G →
        R.phi ⟨(a, b), hab⟩ = ⟨(b, c), hbc⟩ := by
      intro a b c hab hbc hmem
      have hnot : ¬ IsHullEdge V b a := by
        intro hh
        simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
        have h1 := hh.2 c hmem.2.2.1.ne.symm hmem.2.2.2.1.ne
        have : orient b a c = -orient a b c := by unfold orient cross2 sub2; ring
        linarith
      rcases (hphi_class ⟨(a, b), hab⟩).2 with ⟨hh, _⟩ | ⟨_, ht2⟩
      · exact absurd hh hnot
      · simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem ht2
        have hceq := empty_left_triangle_unique hgp hG.toStraightPlanar
          ht2.1 ht2.2.2.2.1.symm ht2.2.2.1 ht2.2.2.2.2
          hmem.1 hmem.2.2.2.1.symm hmem.2.2.1 hmem.2.2.2.2
        exact Subtype.ext (Prod.ext (hphi_class ⟨(a, b), hab⟩).1 hceq)
    have ht1 : (u, v, w) ∈ emptyTriSet V G := by
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hor, huv, hvw, hwu, hempty⟩
    have ht2 : (v, w, u) ∈ emptyTriSet V G := by
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by rw [← orient_cycle]; exact hor, hvw, hwu, huv, fun q hq => hempty q ⟨hq.2.2, hq.1, hq.2.1⟩⟩
    have ht3 : (w, u, v) ∈ emptyTriSet V G := by
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by rw [← orient_cycle2]; exact hor, hwu, huv, hvw, fun q hq => hempty q ⟨hq.2.1, hq.2.2, hq.1⟩⟩
    let d1 : {p : V × V // G.Adj p.1 p.2} := ⟨(u, v), huv⟩
    let d2 : {p : V × V // G.Adj p.1 p.2} := ⟨(v, w), hvw⟩
    let d3 : {p : V × V // G.Adj p.1 p.2} := ⟨(w, u), hwu⟩
    have hd_eq : d = d1 := Subtype.ext rfl
    have hp1 : R.phi d1 = d2 := hstep_tri u v w huv hvw ht1
    have hp2 : R.phi d2 = d3 := hstep_tri v w u hvw hwu ht2
    have hp3 : R.phi d3 = d1 := hstep_tri w u v hwu huv ht3
    have horb_eq : orbitFinset R.phi d = {d1, d2, d3} := by
      rw [hd_eq]; ext z; rw [mem_orbitFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have h3 : ∀ m : ℕ, R.phi^[m] d1 = d1 ∨ R.phi^[m] d1 = d2 ∨ R.phi^[m] d1 = d3 := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply' R.phi]
            rcases ih with h | h | h
            · right; left; rw [h, hp1]
            · right; right; rw [h, hp2]
            · left; rw [h, hp3]
        exact h3 k
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, hp1⟩
        · exact ⟨2, by change R.phi (R.phi d1) = d3; rw [hp1, hp2]⟩
    have h12 : d1 ≠ d2 := fun h => huv.ne (congrArg (fun q => q.1.1) h)
    have h13 : d1 ≠ d3 := fun h => hwu.ne (congrArg (fun q => q.1.1) h).symm
    have h23 : d2 ≠ d3 := fun h => hvw.ne (congrArg (fun q => q.1.1) h)
    refine ⟨?_, ?_⟩
    · rw [horb_eq, Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    · rw [horb_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [D_inner, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      · exact hd
      · intro hh; have h1 := hh.2 u hwu.ne.symm huv.ne
        have : orient w v u = -orient v w u := by unfold orient cross2 sub2; ring
        have : orient v w u = orient u v w := (orient_cycle u v w).symm
        linarith
      · intro hh; have h1 := hh.2 v huv.ne.symm hvw.ne
        have : orient u w v = -orient w u v := by unfold orient cross2 sub2; ring
        have : orient w u v = orient u v w := (orient_cycle2 u v w).symm
        linarith
  -- Compute `numCycles R.phi` from the partition of orbits into `{D_outer}` + 3-cycles on `D_inner`!
  have hD_card : Fintype.card {p : V × V // G.Adj p.1 p.2} = 2 * G.edgeFinset.card := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have h1 : Fintype.card {p : V × V // G.Adj p.1 p.2} = ∑ u : V, G.degree u := by
      rw [← Finset.card_univ]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun d : {p : V × V // G.Adj p.1 p.2} => d.1.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro u _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun d _ => d.1.2) ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [SimpleGraph.mem_neighborFinset, ← hd]; exact d.2
      · intro d₁ h1 d₂ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
      · intro v hv; rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨⟨(u, v), hv⟩, by simp, rfl⟩
    omega
  have hD_outer_card : D_outer.card = (hullVerts V).card := by
    refine Finset.card_bij (fun d _ => d.1.2) ?_ ?_ ?_
    · intro d hd; simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d.1.1, hd⟩
    · intro d₁ h1 d₂ h2 heq
      simp only [D_outer, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hv : d₁.1.2 ∈ hullVerts V := by
        simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d₁.1.1, h1⟩
      have hu1 := (hNP d₁.1.2 hv).2.2.2.2.2.2.1 d₁.1.1 h1
      have hu2 := (hNP d₁.1.2 hv).2.2.2.2.2.2.1 d₂.1.1 (heq ▸ h2)
      exact Subtype.ext (Prod.ext (hu1.trans hu2.symm) heq)
    · intro v hv
      have hh := (hNP v hv).2.2.2.2.1
      exact ⟨⟨(hNext v, v), (hull_edge_adj hG hh).symm⟩, by simp [D_outer, hh], rfl⟩
  have hD_split : D_outer.card + D_inner.card = Fintype.card {p : V × V // G.Adj p.1 p.2} := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {p : V × V // G.Adj p.1 p.2}))
      (p := fun d => IsHullEdge V d.1.2 d.1.1)
  have hF_eq : numCycles R.phi = 2 * V.card - (hullVerts V).card - 1 := by
    rcases houter_ne with ⟨d₀, hd₀⟩
    have horb_outer : orbitFinset R.phi d₀ = D_outer := by
      ext z; constructor
      · intro hz; rcases (mem_orbitFinset_iff R.phi d₀ z).mp hz with ⟨k, rfl⟩
        clear hz
        induction k with
        | zero => exact hd₀
        | succ k ih => rw [Function.iterate_succ_apply' R.phi]; exact houter_closed _ ih
      · exact houter_single d₀ hd₀ z
    let O_all := Finset.univ.image (orbitFinset R.phi)
    have hD_outer_mem : D_outer ∈ O_all := by
      rw [← horb_outer]; exact Finset.mem_image_of_mem _ (Finset.mem_univ d₀)
    have hsum : ∑ C ∈ O_all, C.card = Fintype.card {p : V × V // G.Adj p.1 p.2} := sum_card_orbitFinset R.phi
    have hsplit_sum : ∑ C ∈ O_all, C.card = D_outer.card + ∑ C ∈ O_all.erase D_outer, C.card :=
      (Finset.add_sum_erase O_all Finset.card hD_outer_mem).symm
    have heach3 : ∀ C ∈ O_all.erase D_outer, C.card = 3 := by
      intro C hC
      rcases Finset.mem_erase.mp hC with ⟨hne, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨d, _, rfl⟩
      by_cases hd : d ∈ D_outer
      · exact absurd ((orbitFinset_eq_of_mem R.phi (houter_single d₀ hd₀ d hd)).trans horb_outer) hne
      · have hd_in : d ∈ D_inner := by
          simp only [D_outer, D_inner, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd
        exact (hinner_3cycle d hd_in).1
    rw [Finset.sum_congr rfl heach3, Finset.sum_const, smul_eq_mul, hsum, hD_card, hE_eq, hD_outer_card] at hsplit_sum
    have hcard_erase : (O_all.erase D_outer).card + 1 = O_all.card := by
      have hpos := Finset.card_pos.mpr ⟨D_outer, hD_outer_mem⟩
      have := Finset.card_erase_of_mem hD_outer_mem; omega
    have hH_le : (hullVerts V).card ≤ V.card := by
      have := Finset.card_le_univ (hullVerts V); rwa [Fintype.card_coe] at this
    change O_all.card = 2 * V.card - (hullVerts V).card - 1
    omega
  -- Step 3: `R.numIso = 0` (every vertex has `deg ≥ 2`)!
  have hiso0 : R.numIso = 0 := by
    unfold RotSys.numIso
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hall
    have hdeg2 := vertex_deg_ge_two hgp hG hV v
    have hne : (Finset.univ.filter (fun u : V => G.Adj v u)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨u, hu⟩
    exact hall ⟨(v, u), (Finset.mem_filter.mp hu).2⟩ rfl
  -- Step 4: `R.numComp = 1` (all vertices reach `hullVerts V`, which is a single connected cycle)!
  have hconn : ∀ u v : V, R.reach u v := by
    -- Pick a base hull vertex `v₀ ∈ hullVerts V`:
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (hullVerts V).card)
    have hreach_hull_all : ∀ u ∈ hullVerts V, R.reach u v₀ := by
      intro u hu
      obtain ⟨k, hk⟩ := hsingle_hull u hu v₀ hv₀
      rw [← hk]
      have hiter : ∀ m : ℕ, hNext^[m] u ∈ hullVerts V ∧ R.reach u (hNext^[m] u) := by
        intro m; induction m with
        | zero => exact ⟨hu, R.reach_refl u⟩
        | succ m ih =>
          rw [Function.iterate_succ_apply' hNext]
          have hh := (hNP _ ih.1).2.2.2.2.1
          have hadj : R.adj (hNext^[m] u) (hNext (hNext^[m] u)) :=
            ⟨⟨(hNext^[m] u, hNext (hNext^[m] u)), hull_edge_adj hG hh⟩, rfl, rfl⟩
          exact ⟨(hNP _ ih.1).1, R.reach_trans ih.2 (Relation.ReflTransGen.single hadj)⟩
      exact (hiter k).2
    -- Every vertex `u : V` reaches `v₀` (otherwise the component of `u` is disjoint from `hullVerts V`;
    -- its lex-minimal vertex `w` has all neighbors in `[0, π)`, forcing a wrap gap `> π` so `w ∈ hullVerts V`!)
    have hall_v0 : ∀ u : V, R.reach u v₀ := by
      intro u; by_contra hnu
      let C : Finset V := R.compFinset u
      have hC_ne : C.Nonempty := ⟨u, (R.mem_compFinset u u).mpr (R.reach_refl u)⟩
      have hC_disj : ∀ w ∈ C, w ∉ hullVerts V := by
        intro w hw hwH
        exact hnu (R.reach_trans ((R.mem_compFinset u w).mp hw) (hreach_hull_all w hwH))
      -- Pick `w ∈ C` minimizing `w.1.2`, and among those minimizing `w.1.1`:
      obtain ⟨w1, hw1C, hw1_min⟩ := Finset.exists_min_image C (fun z : V => z.1.2) hC_ne
      let C_bot : Finset V := C.filter (fun z : V => z.1.2 = w1.1.2)
      have hCb_ne : C_bot.Nonempty := ⟨w1, Finset.mem_filter.mpr ⟨hw1C, rfl⟩⟩
      obtain ⟨w, hwCb, hw_min⟩ := Finset.exists_min_image C_bot (fun z : V => z.1.1) hCb_ne
      rcases Finset.mem_filter.mp hwCb with ⟨hwC, hwy⟩
      -- Every neighbor `z` of `w` lies in `C`, so `polarAngle (sub2 z w) < π`!
      have hnbr_lt_pi : ∀ z : V, G.Adj w z → polarAngle (sub2 z w) < Real.pi := by
        intro z hz
        have hzC : z ∈ C := (R.mem_compFinset u z).mpr
          (R.reach_trans ((R.mem_compFinset u w).mp hwC) (Relation.ReflTransGen.single ⟨⟨(w, z), hz⟩, rfl, rfl⟩))
        have hlex : w.1.2 < z.1.2 ∨ (z.1.2 = w.1.2 ∧ w.1.1 < z.1.1) := by
          have hy_le := hw1_min z hzC
          rcases eq_or_lt_of_le (hwy.symm ▸ hy_le) with heq | hlt
          · right; refine ⟨heq.symm, lt_of_le_of_ne (hw_min z (Finset.mem_filter.mpr ⟨hzC, heq.symm.trans hwy⟩)) ?_⟩
            intro hx; exact hz.ne (Subtype.ext (Prod.ext hx heq))
          · left; exact hlt
        have hne0 : toC (sub2 z w) ≠ 0 := toC_ne_zero (sub2_ne_zero (Subtype.coe_ne_coe.mpr hz.ne.symm))
        have him_nn : 0 ≤ (toC (sub2 z w)).im := by
          simp only [toC, sub2]; rcases hlex with h | ⟨h, _⟩ <;> linarith
        have harg_nn : 0 ≤ Complex.arg (toC (sub2 z w)) := Complex.arg_nonneg_iff.mpr him_nn
        have hpa_eq : polarAngle (sub2 z w) = Complex.arg (toC (sub2 z w)) := by
          unfold polarAngle; change (if 0 ≤ Complex.arg (toC (sub2 z w)) then Complex.arg (toC (sub2 z w)) else _) = _
          simp only [harg_nn, ↓reduceIte]
        rw [hpa_eq]
        by_contra hge; push Not at hge
        have hpi : Complex.arg (toC (sub2 z w)) = Real.pi := le_antisymm (Complex.arg_le_pi _) hge
        have hnorm_pos : 0 < ‖toC (sub2 z w)‖ := norm_pos_iff.mpr hne0
        have him0 : (toC (sub2 z w)).im = 0 := by
          have hs := Complex.sin_arg (toC (sub2 z w)); rw [hpi, Real.sin_pi] at hs
          exact (div_eq_zero_iff.mp hs.symm).resolve_right (ne_of_gt hnorm_pos)
        have hre_neg : (toC (sub2 z w)).re < 0 := by
          have hc := Complex.cos_arg hne0; rw [hpi, Real.cos_pi] at hc
          have hm := (div_eq_iff (ne_of_gt hnorm_pos)).mp hc.symm; linarith
        simp only [toC, sub2] at him0 hre_neg
        rcases hlex with h | ⟨_, h⟩ <;> linarith
      -- Pick the neighbor `z_max` of `w` maximizing `polarAngle (sub2 z w)`!
      -- Its `cyclicNext` neighbor `z_min` wraps around to `min`, with `orient w z_max z_min < 0` (since both in `[0, π)` and `θ_min < θ_max`),
      -- contradicting `w ∉ hullVerts V` via `hphi_class`!
      have hdeg2 := vertex_deg_ge_two hgp hG hV w
      have hNw_card : (G.neighborFinset w).card = (Finset.univ.filter (fun z : V => G.Adj w z)).card := by
        congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
      have hNw_ne : (G.neighborFinset w).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z_max, hzmax_mem, hzmax_max⟩ :=
        Finset.exists_max_image (G.neighborFinset w) (fun z : V => polarAngle (sub2 z w)) hNw_ne
      have hzmax_adj : G.Adj w z_max := (SimpleGraph.mem_neighborFinset G w z_max).mp hzmax_mem
      set d_next := R.σ ⟨(w, z_max), hzmax_adj⟩
      set z_min := d_next.1.2
      have hzmin_adj : G.Adj w z_min := d_next.2
      have hθ_min : polarAngle (sub2 z_min w) < polarAngle (sub2 z_max w) := by
        have hS_no : ¬ ((polarAngSet G w).filter (fun y => polarAngle (sub2 z_max w) < y)).Nonempty := by
          rintro ⟨y, hy⟩
          rcases Finset.mem_filter.mp hy with ⟨hym, hlt⟩
          rcases mem_polarAngSet_iff.mp hym with ⟨z, hz_adj, rfl⟩
          have hz_nb : z ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w z).mpr hz_adj
          linarith [hzmax_max z hz_nb]
        have hθ_eq := polarRotSys_σ_angle hgp G ⟨(w, z_max), hzmax_adj⟩
        have ⟨_, hle_min⟩ := cyclicNext_spec_wrap (x := ⟨polarAngle (sub2 z_max w),
          mem_polarAngSet_of_adj hzmax_adj⟩) hS_no
        have hle : polarAngle (sub2 z_min w) ≤ polarAngle (sub2 z_max w) := by
          rw [hθ_eq]; exact hle_min _ (mem_polarAngSet_of_adj hzmax_adj)
        have hne : z_min ≠ z_max := by
          intro heq
          have hfix : R.σ ⟨(w, z_max), hzmax_adj⟩ = ⟨(w, z_max), hzmax_adj⟩ :=
            Subtype.ext (Prod.ext rfl heq)
          have hsub : G.neighborFinset w ⊆ {z_max} := by
            intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz
            obtain ⟨k, hk⟩ := R.σ_trans ⟨(w, z_max), hzmax_adj⟩ ⟨(w, z), hz⟩ rfl
            have hiter : ∀ m : ℕ, R.σ^[m] ⟨(w, z_max), hzmax_adj⟩ = ⟨(w, z_max), hzmax_adj⟩ := by
              intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
            rw [hiter k] at hk; exact Finset.mem_singleton.mpr (congrArg (fun q => q.1.2) hk.symm)
          have := Finset.card_le_card hsub
          rw [hNw_card, Finset.card_singleton] at this; omega
        exact lt_of_le_of_ne hle (fun heq => hne (polarAngle_sub2_inj hgp hzmin_adj.ne.symm hzmax_adj.ne.symm heq))
      -- Since `0 ≤ θ_min < θ_max < π`, `0 < orient w z_min z_max`, so `orient w z_max z_min < 0`!
      have hor_neg : orient w z_max z_min < 0 := by
        have hne0 := hgp w w.2 z_max z_max.2 z_min z_min.2
          (Subtype.coe_ne_coe.mpr hzmax_adj.ne)
          (Subtype.coe_ne_coe.mpr (fun h => ne_of_lt hθ_min (by rw [h])))
          (Subtype.coe_ne_coe.mpr hzmin_adj.ne)
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact hlt
        · exfalso
          have hccw := ccwAngle_eq_polarAngle_sub hgt
          have hnot : ¬ (polarAngle (sub2 z_max w) < polarAngle (sub2 z_min w)) := not_lt.mpr (le_of_lt hθ_min)
          simp only [hnot, ↓reduceIte] at hccw
          have hlt_pi := (ccwAngle_pos_lt_pi hgt).2
          have h1 := hnbr_lt_pi z_max hzmax_adj
          have h2 := polarAngle_range (sub2 z_min w)
          linarith
      -- Apply `hphi_class` to `⟨(z_min, w), hzmin_adj.symm⟩`: `R.phi (z_min, w) = R.σ.symm (w, z_min) = (w, z_max)`!
      have hphi_eq : R.phi ⟨(z_min, w), hzmin_adj.symm⟩ = ⟨(w, z_max), hzmax_adj⟩ := by
        change R.σ.symm d_next = ⟨(w, z_max), hzmax_adj⟩
        exact R.σ.symm_apply_apply _
      rcases (hphi_class ⟨(z_min, w), hzmin_adj.symm⟩).2 with ⟨hh, _⟩ | ⟨_, htri⟩
      · exact hC_disj w hwC (by simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨z_min, hh⟩)
      · rw [hphi_eq] at htri
        simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at htri
        have : orient z_min w z_max = orient w z_max z_min := orient_cycle z_min w z_max
        linarith [htri.1]
    intro u v; exact R.reach_trans (hall_v0 u) (R.reach_symm (hall_v0 v))
  have hcomp1 : R.numComp = 1 := by
    unfold RotSys.numComp
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
    obtain ⟨v₀⟩ := hneV
    have heq : Finset.univ.image R.compFinset = {R.compFinset v₀} := by
      ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩; exact R.compFinset_eq_of_reach (hconn w v₀)
      · rintro rfl; exact ⟨v₀, rfl⟩
    rw [heq, Finset.card_singleton]
  -- Step 5: Assemble `2 * R.numComp ≤ R.eulerChar`!
  unfold RotSys.IsPlanar RotSys.eulerChar
  have hH_le : (hullVerts V).card ≤ V.card := by
    have := Finset.card_le_univ (hullVerts V); rwa [Fintype.card_coe] at this
  have hV_coe : Fintype.card V = V.card := Fintype.card_coe V
  rw [hcomp1, hV_coe, hD_card, hE_eq, hF_eq, hiso0]
  omega

/-- **Planar Rotation System of ANY `StraightPlanar` Graph:**
Every straight-line planar graph `G` on `V` (`3 ≤ V.card`) admits a planar rotation system `R`
whose darts are directed edges of `G` and such that at EVERY degree-4 vertex `x` with neighbors
`a, b, c, d` in strict CCW order (`0 < orient x a b`, `orient x b c`, `orient x c d`, `orient x d a`),
`R.σ` is the 4-cycle `(x, a) → (x, b) → (x, c) → (x, d) → (x, a)`! -/
theorem rotSys_of_straightPlanar {V : Finset P2} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : StraightPlanar V G) (hV : 3 ≤ V.card) :
    ∃ R : RotSys V {p : V × V // G.Adj p.1 p.2},
      (∀ d, R.src d = d.1.1) ∧
      (∀ d, R.α d = ⟨(d.1.2, d.1.1), d.2.symm⟩) ∧
      R.IsPlanar ∧
      (∀ (x a b c d : V) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c) (hd : G.Adj x d),
        (∀ y : V, G.Adj x y → y = a ∨ y = b ∨ y = c ∨ y = d) →
        0 < orient x a b → 0 < orient x b c → 0 < orient x c d → 0 < orient x d a →
        R.σ ⟨(x, a), ha⟩ = ⟨(x, b), hb⟩ ∧
        R.σ ⟨(x, b), hb⟩ = ⟨(x, c), hc⟩ ∧
        R.σ ⟨(x, c), hc⟩ = ⟨(x, d), hd⟩ ∧
        R.σ ⟨(x, d), hd⟩ = ⟨(x, a), ha⟩) := by
  classical
  -- Step 1: Perturb `V` to general position `V'` preserving `StraightPlanar` AND all `orient > 0`!
  obtain ⟨V', e, hgp', hSP', hori'⟩ := straightPlanar_to_general_position_orient hG
  let G' : SimpleGraph V' := G.map e.toEmbedding
  have hV' : 3 ≤ V'.card := by
    have := Fintype.card_congr e; rw [Fintype.card_coe, Fintype.card_coe] at this; omega
  -- Step 2: Extend `G'` to `Gmax` (`MaxStraightPlanar V' Gmax`), which has `polarRotSys hgp' Gmax` planar!
  obtain ⟨Gmax, hle_max, hmax⟩ := exists_maxStraightPlanar hgp' hSP'
  -- Step 3: Prove by induction on `(H.edgeFinset \ G'.edgeFinset).card` that `polarRotSys hgp' H` is planar
  -- for every `H` with `G' ≤ H ≤ Gmax`!
  have hsub_planar : ∀ (k : ℕ) (H : SimpleGraph V'), [DecidableRel H.Adj] →
      H ≤ Gmax → (Gmax.edgeFinset \ H.edgeFinset).card ≤ k →
      (polarRotSys hgp' H).IsPlanar := by
    intro k; induction k with
    | zero =>
      intro H _ hHG hk
      have heq : H = Gmax := by
        ext u v; constructor
        · exact fun h => hHG h
        · intro h
          have hmem : s(u, v) ∈ Gmax.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
          by_contra hna
          have hdiff : s(u, v) ∈ Gmax.edgeFinset \ H.edgeFinset :=
            Finset.mem_sdiff.mpr ⟨hmem, fun hm => hna (SimpleGraph.mem_edgeFinset.mp hm)⟩
          have := Finset.card_pos.mpr ⟨_, hdiff⟩; omega
      subst heq
      convert polarRotSys_maxStraightPlanar_planar hgp' hmax hV'
    | succ k ih =>
      intro H _ hHG hk
      by_cases hemp : (Gmax.edgeFinset \ H.edgeFinset).card = 0
      · exact ih H hHG (by omega)
      · -- Pick an edge `s(u₀, v₀) ∈ Gmax.edgeFinset \ H.edgeFinset` and add it to `H` to get `H₁`!
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        induction e₀ using Sym2.ind with
        | _ u₀ v₀ =>
          rcases Finset.mem_sdiff.mp he₀ with ⟨hmG, hmH⟩
          have huv_G : Gmax.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp hmG
          have huv_notH : ¬ H.Adj u₀ v₀ := fun h => hmH (SimpleGraph.mem_edgeFinset.mpr h)
          let H₁ : SimpleGraph V' :=
            { Adj := fun a b => H.Adj a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)
              symm := ⟨fun a b h => by
                rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl h.symm
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              loopless := ⟨fun a h => by
                rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
                · exact H.loopless.irrefl a h
                · exact huv_G.ne h2
                · exact huv_G.ne h2.symm⟩ }
          let : DecidableRel H₁.Adj := Classical.decRel _
          have hH₁G : H₁ ≤ Gmax := by
            intro a b h
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hHG h
            · exact huv_G
            · exact huv_G.symm
          have hdiff_lt : (Gmax.edgeFinset \ H₁.edgeFinset).card ≤ k := by
            have hss : Gmax.edgeFinset \ H₁.edgeFinset ⊂ Gmax.edgeFinset \ H.edgeFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun s hs => by
                rcases Finset.mem_sdiff.mp hs with ⟨h1, h2⟩
                refine Finset.mem_sdiff.mpr ⟨h1, fun hH => h2 ?_⟩
                induction s using Sym2.ind with
                | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (Or.inl (SimpleGraph.mem_edgeFinset.mp hH)), ?_⟩
              intro heq
              have hm1 : s(u₀, v₀) ∈ Gmax.edgeFinset \ H₁.edgeFinset := heq ▸ he₀
              exact (Finset.mem_sdiff.mp hm1).2 (SimpleGraph.mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have := Finset.card_lt_card hss; omega
          have hP₁ : (polarRotSys hgp' H₁).IsPlanar := ih H₁ hH₁G hdiff_lt
          -- Delete `d₀ := (u₀, v₀)` from `polarRotSys hgp' H₁`, and show the result is isomorphic to `polarRotSys hgp' H`!
          let d₀ : {p : V' × V' // H₁.Adj p.1 p.2} := ⟨(u₀, v₀), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          have hPdel : ((polarRotSys hgp' H₁).deleteEdge d₀).IsPlanar :=
            rotSys_deleteEdge_planar (polarRotSys hgp' H₁) d₀ hP₁
          -- Biject darts of `H` with darts of `(polarRotSys hgp' H₁).deleteEdge d₀`!
          let Rdel := (polarRotSys hgp' H₁).deleteEdge d₀
          let RH := polarRotSys hgp' H
          have hmem_iff : ∀ p : V' × V', H.Adj p.1 p.2 ↔
              ∃ h : H₁.Adj p.1 p.2, (⟨p, h⟩ : {p : V' × V' // H₁.Adj p.1 p.2}) ∉ ({d₀, (polarRotSys hgp' H₁).α d₀} : Finset _) := by
            intro ⟨a, b⟩; constructor
            · intro hab
              refine ⟨Or.inl hab, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              constructor
              · intro heq; have h1 := congrArg (fun z => z.1.1) heq; have h2 := congrArg (fun z => z.1.2) heq
                dsimp [d₀] at h1 h2; subst h1; subst h2; exact huv_notH hab
              · intro heq; have h1 := congrArg (fun z => z.1.1) heq; have h2 := congrArg (fun z => z.1.2) heq
                dsimp [d₀, polarRotSys] at h1 h2; subst h1; subst h2; exact huv_notH hab.symm
            · rintro ⟨h1, hnot⟩
              rcases h1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact absurd (by simp [d₀]) hnot
              · exact absurd (by simp [d₀, polarRotSys]) hnot
          let eD : {p : V' × V' // H.Adj p.1 p.2} ≃
              {d : {p : V' × V' // H₁.Adj p.1 p.2} // d ∉ ({d₀, (polarRotSys hgp' H₁).α d₀} : Finset _)} :=
            { toFun := fun d => ⟨⟨d.1, (hmem_iff d.1).mp d.2 |>.choose⟩, (hmem_iff d.1).mp d.2 |>.choose_spec⟩
              invFun := fun d => ⟨d.1.1, (hmem_iff d.1.1).mpr ⟨d.1.2, d.2⟩⟩
              left_inv := fun d => Subtype.ext rfl
              right_inv := fun d => Subtype.ext (Subtype.ext rfl) }
          -- `eD` commutes with `src`, `α`, AND `σ` (by `cyclicPerm_induce`!)!
          have heD_src : ∀ d, Rdel.src (eD d) = RH.src d := fun _ => rfl
          have heD_α : ∀ d, Rdel.α (eD d) = eD (RH.α d) := fun _ => rfl
          have heD_σ : ∀ d, Rdel.σ (eD d) = eD (RH.σ d) := by
            intro d
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · exact Rdel.σ_src (eD d)
            · -- Compare polar angles at `u = d.1.1` using `cyclicPerm_induce`!
              set u := d.1.1
              have hsrc_eq : (Rdel.σ (eD d)).1.1.1 = u := Rdel.σ_src (eD d)
              have hadj1 : H.Adj u (Rdel.σ (eD d)).1.1.2 := by
                have := (hmem_iff (Rdel.σ (eD d)).1.1).mpr ⟨(Rdel.σ (eD d)).1.2, (Rdel.σ (eD d)).2⟩
                rwa [hsrc_eq] at this
              have hadj2 : H.Adj u (RH.σ d).1.2 := (RH.σ d).2
              apply polarAngle_sub2_inj hgp' hadj1.ne.symm hadj2.ne.symm
              -- RHS is `cyclicNext (angSet H u) (polarAngle (d.1.2 - u))`:
              rw [polarRotSys_σ_angle hgp' H d]
              -- LHS is the polar angle of `inducePerm (polarRotSys hgp' H₁).σ {d₀, α d₀} (eD d)`!
              -- Show return time in `R₁.σ` equals return time in `cyclicPerm (angSet H₁ u)`!
              set s₁ : Finset ℝ := polarAngSet H₁ u
              set t : Finset ℝ := polarAngSet H u
              have hts : t ⊆ s₁ := by
                intro r hr
                rcases mem_polarAngSet_iff.mp hr with ⟨w, hw_adj, rfl⟩
                exact mem_polarAngSet_of_adj (Or.inl hw_adj)
              let S₁ : Finset {p : V' × V' // H₁.Adj p.1 p.2} := {d₀, (polarRotSys hgp' H₁).α d₀}
              let S_ang : Finset {r : ℝ // r ∈ s₁} := Finset.univ.filter (fun z => z.1 ∉ t)
              have hiter_ang : ∀ m : ℕ,
                  let dm := ((polarRotSys hgp' H₁).σ^[m] (eD d).1)
                  dm.1.1 = u ∧
                  (polarAngle (sub2 dm.1.2 u) =
                    ((cyclicPerm s₁)^[m] ⟨polarAngle (sub2 d.1.2 u), hts (mem_polarAngSet_of_adj d.2)⟩).1) := by
                intro m; induction m with
                | zero => exact ⟨rfl, rfl⟩
                | succ m ih =>
                  rw [Function.iterate_succ_apply' (polarRotSys hgp' H₁).σ,
                    Function.iterate_succ_apply' (cyclicPerm s₁)]
                  refine ⟨(polarRotSys hgp' H₁).σ_src _ |>.trans ih.1, ?_⟩
                  have hstep := polarRotSys_σ_angle hgp' H₁ ((polarRotSys hgp' H₁).σ^[m] (eD d).1)
                  have hu_m := ih.1
                  have h1 : polarAngle (sub2 ((polarRotSys hgp' H₁).σ ((polarRotSys hgp' H₁).σ^[m] (eD d).1)).1.2 u) =
                      polarAngle (sub2 ((polarRotSys hgp' H₁).σ ((polarRotSys hgp' H₁).σ^[m] (eD d).1)).1.2
                        ((polarRotSys hgp' H₁).σ^[m] (eD d).1).1.1) := by rw [hu_m]
                  rw [h1, hstep]
                  exact cyclicNext_congr (by rw [hu_m]) (by rw [hu_m]; exact ih.2) _ _
              have hmem_S_iff : ∀ m : ℕ,
                  ((polarRotSys hgp' H₁).σ^[m] (eD d).1) ∈ S₁ ↔
                  ((cyclicPerm s₁)^[m] ⟨polarAngle (sub2 d.1.2 u), hts (mem_polarAngSet_of_adj d.2)⟩) ∈ S_ang := by
                intro m
                have ⟨hu_m, hθ_m⟩ := hiter_ang m
                set dm := (polarRotSys hgp' H₁).σ^[m] (eD d).1
                simp only [S_ang, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hθ_m]
                constructor
                · intro hdm ht_mem
                  rcases mem_polarAngSet_iff.mp ht_mem with ⟨w, hw_adj, hweq⟩
                  have hdm_adj : H₁.Adj u dm.1.2 := hu_m ▸ dm.2
                  have hweq' : w = dm.1.2 := polarAngle_sub2_inj hgp' hw_adj.ne.symm hdm_adj.ne.symm hweq
                  have hH_dm : H.Adj dm.1.1 dm.1.2 := by rw [hu_m, ← hweq']; exact hw_adj
                  exact ((hmem_iff dm.1).mp hH_dm).choose_spec (by convert hdm)
                · intro hnot_t
                  by_contra hnot_S1
                  have hH_dm : H.Adj dm.1.1 dm.1.2 := (hmem_iff dm.1).mpr ⟨dm.2, hnot_S1⟩
                  rw [hu_m] at hH_dm
                  exact hnot_t (mem_polarAngSet_of_adj hH_dm)
              have hrt_eq : returnTime (polarRotSys hgp' H₁).σ S₁ (eD d) =
                  returnTime (cyclicPerm s₁) S_ang ⟨⟨polarAngle (sub2 d.1.2 u),
                    hts (mem_polarAngSet_of_adj d.2)⟩, by
                    simp only [S_ang, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
                    exact mem_polarAngSet_of_adj d.2⟩ := by
                apply returnTime_eq_of_spec
                · exact returnTime_pos _ _ _
                · rw [hmem_S_iff]; exact returnTime_notMem _ _ _
                · intro j hj0 hjlt; rw [hmem_S_iff]; exact returnTime_mem_of_lt _ _ _ hj0 hjlt
              have hfin := (hiter_ang (returnTime (polarRotSys hgp' H₁).σ S₁ (eD d))).2
              change polarAngle (sub2 ((polarRotSys hgp' H₁).σ^[returnTime (polarRotSys hgp' H₁).σ S₁ (eD d)] (eD d).1).1.2 u) = _
              rw [hfin, hrt_eq]
              exact cyclicPerm_induce hts ⟨polarAngle (sub2 d.1.2 u), mem_polarAngSet_of_adj d.2⟩
          exact (rotSys_isPlanar_of_iso RH Rdel (Equiv.refl V') eD heD_src heD_α heD_σ).mpr hPdel
  have hPG' : (polarRotSys hgp' G').IsPlanar := hsub_planar _ G' hle_max le_rfl
  -- Step 4: Transport `polarRotSys hgp' G'` back along `e : V ≃ V'` to `V`!
  let eD : {p : V × V // G.Adj p.1 p.2} ≃ {p : V' × V' // G'.Adj p.1 p.2} :=
    { toFun := fun d => ⟨(e d.1.1, e d.1.2), ⟨fun h => d.2.ne (e.injective h), d.1.1, d.1.2, d.2, rfl, rfl⟩⟩
      invFun := fun d => ⟨(e.symm d.1.1, e.symm d.1.2), by
        rcases d.2 with ⟨_, a, b, hab, ha, hb⟩
        have h1 : e.symm d.1.1 = a := by rw [← ha]; exact e.symm_apply_apply a
        have h2 : e.symm d.1.2 = b := by rw [← hb]; exact e.symm_apply_apply b
        rwa [h1, h2]⟩
      left_inv := fun d => Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun d => Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  set R' := polarRotSys hgp' G'
  let R : RotSys V {p : V × V // G.Adj p.1 p.2} :=
    { src := fun d => d.1.1
      α := { toFun := fun d => ⟨(d.1.2, d.1.1), d.2.symm⟩, invFun := fun d => ⟨(d.1.2, d.1.1), d.2.symm⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      α_invol := fun _ => rfl
      α_ne := fun d h => d.2.ne (congrArg (fun z => z.1.1) h).symm
      σ := eD.trans (R'.σ.trans eD.symm)
      σ_src := fun d => by
        change e.symm (R'.σ (eD d)).1.1 = d.1.1
        have hs : (R'.σ (eD d)).1.1 = e d.1.1 := R'.σ_src (eD d)
        rw [hs, e.symm_apply_apply]
      σ_trans := fun d₁ d₂ hsrc => by
        obtain ⟨k, hk⟩ := R'.σ_trans (eD d₁) (eD d₂) (by change e d₁.1.1 = e d₂.1.1; rw [hsrc])
        refine ⟨k, ?_⟩
        have hiter : ∀ m : ℕ, (eD.trans (R'.σ.trans eD.symm))^[m] d₁ = eD.symm (R'.σ^[m] (eD d₁)) := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' R'.σ, ih]; simp
        rw [hiter k, hk, eD.symm_apply_apply] }
  refine ⟨R, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · exact (rotSys_isPlanar_of_iso R R' e eD (fun _ => rfl) (fun _ => rfl) (fun d => by
      change R'.σ (eD d) = eD (eD.symm (R'.σ (eD d)))
      exact (eD.apply_symm_apply _).symm)).mpr hPG'
  · -- Degree-4 CCW 4-cycle property from `hori'` + `cyclicPerm_four_of_cross_pos`!
    intro x a b c d ha hb hc hd hnbrs hab hbc hcd hda
    have hab' : 0 < cross2 (sub2 (e a) (e x)) (sub2 (e b) (e x)) := hori' x a b hab
    have hbc' : 0 < cross2 (sub2 (e b) (e x)) (sub2 (e c) (e x)) := hori' x b c hbc
    have hcd' : 0 < cross2 (sub2 (e c) (e x)) (sub2 (e d) (e x)) := hori' x c d hcd
    have hda' : 0 < cross2 (sub2 (e d) (e x)) (sub2 (e a) (e x)) := hori' x d a hda
    have ⟨_, r1, r2, r3, r4⟩ := cyclicPerm_four_of_cross_pos hab' hbc' hcd' hda'
    have hS_eq : polarAngSet G' (e x) =
        {polarAngle (sub2 (e a) (e x)), polarAngle (sub2 (e b) (e x)),
         polarAngle (sub2 (e c) (e x)), polarAngle (sub2 (e d) (e x))} := by
      ext θ; unfold polarAngSet
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rcases hv with ⟨_, x0, y0, hxy, hx0, rfl⟩
        have hx_eq : x0 = x := e.injective hx0
        subst hx_eq
        rcases hnbrs y0 hxy with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨e a, ⟨fun h => ha.ne (e.injective h), x, a, ha, rfl, rfl⟩, rfl⟩
        · exact ⟨e b, ⟨fun h => hb.ne (e.injective h), x, b, hb, rfl, rfl⟩, rfl⟩
        · exact ⟨e c, ⟨fun h => hc.ne (e.injective h), x, c, hc, rfl, rfl⟩, rfl⟩
        · exact ⟨e d, ⟨fun h => hd.ne (e.injective h), x, d, hd, rfl, rfl⟩, rfl⟩
    have hstep : ∀ (u v : V) (hu : G.Adj x u) (hv : G.Adj x v),
        (cyclicNext (polarAngSet G' (e x))
          ⟨polarAngle (sub2 (e u) (e x)),
            mem_polarAngSet_of_adj (G := G') ⟨fun h => hu.ne (e.injective h), x, u, hu, rfl, rfl⟩⟩).1 =
          polarAngle (sub2 (e v) (e x)) →
        R.σ ⟨(x, u), hu⟩ = ⟨(x, v), hv⟩ := by
      intro u v hu hv hθ
      apply Subtype.ext; apply Prod.ext
      · exact R.σ_src ⟨(x, u), hu⟩
      · apply e.injective
        have hv' : G'.Adj (e x) (e v) := ⟨fun h => hv.ne (e.injective h), x, v, hv, rfl, rfl⟩
        have hσ_val : e (R.σ ⟨(x, u), hu⟩).1.2 = (R'.σ (eD ⟨(x, u), hu⟩)).1.2 := e.apply_symm_apply _
        rw [hσ_val]
        have hadj_σ : G'.Adj (e x) (R'.σ (eD ⟨(x, u), hu⟩)).1.2 := (R'.σ (eD ⟨(x, u), hu⟩)).2
        apply polarAngle_sub2_inj hgp' hadj_σ.ne.symm hv'.ne.symm
        exact (polarRotSys_σ_angle hgp' G' (eD ⟨(x, u), hu⟩)).trans hθ
    refine ⟨hstep a b ha hb ((cyclicNext_congr hS_eq rfl _ (by simp)).trans r1),
      hstep b c hb hc ((cyclicNext_congr hS_eq rfl _ (by simp)).trans r2),
      hstep c d hc hd ((cyclicNext_congr hS_eq rfl _ (by simp)).trans r3),
      hstep d a hd ha ((cyclicNext_congr hS_eq rfl _ (by simp)).trans r4)⟩

end JSP000528
